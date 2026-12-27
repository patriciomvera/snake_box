import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1335396) (lf 548869) (lf 548869)) (lf 1368103) (lf 1679555) (lf 139105067180253)) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 1540279456911376406) (lf 3309861)) (node (lf 100615582834835) (lf 99517749035156) (lf 70925010329681) (lf 3277149)) (node (lf 18144022470673) (lf 106115691372703) (lf 7584211023) (lf 10200834072))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 31338833174565) (lf 15906480269) (lf 1148555360443678942)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 6376104027) (lf 3375413)) (node (lf 84628054252196339615170568) (lf 1107989974220161174) (lf 827491) (lf 3424615)) (node (lf 53328528744465) (lf 35738356260897) (lf 62129856716849) (lf 86871887822876))) (node (node (node (lf 79187223900077411688054791) (lf 131953475846196) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 128104447402121) (lf 8781650092566125265038) (lf 3326211)) (node (lf 29139004465157) (lf 106114751733905) (lf 139103322218715) (lf 3408193)) (node (lf 50029859676187) (lf 4228358203) (lf 1908841) (lf 3391859)) (node (lf 106113677893777) (lf 581699) (lf 958563) (lf 10603487262))) (node (node (node (lf 79790579942186610048679940) (lf 12885606464) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 123709085556881) (lf 3408153)) (node (lf 47830433718291) (lf 12282388627) (lf 69825364451415) (lf 3293515)) (node (lf 121506840682645) (lf 35738356244535) (lf 1007723) (lf 85771570872336)) (node (lf 1859747) (lf 5839118407) (lf 2023607) (lf 11275624488)))) (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1106053) (lf 1106053)) (lf 3691323431) (lf 1794243) (lf 139105000063196)) (node (node (lf 113810124972175) (lf 17046683715) (lf 113810124972175) (lf 113810124972175)) (lf 12819243183) (lf 729175) (lf 3408169)) (node (lf 100615985488007) (lf 31339772698647) (lf 106390194929471084095471648) (lf 3440993)) (node (lf 35736342749209) (lf 140200686117023) (lf 8523735119) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 131952670539816) (lf 4630814725) (lf 4630814725)) (lf 31339370061861) (lf 7449747535) (lf 1148553160883421374)) (node (node (lf 12013756563) (lf 1925220) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 14967070931) (lf 3506485)) (node (lf 119307817394327) (lf 35737953558581) (lf 107598678076773038304280612) (lf 3178861)) (node (lf 88521357631633) (lf 96718788228421268288241696) (lf 111225344864161882050265136) (lf 98966515908636))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 1044928033423917192) (lf 62128917192783) (lf 3482023)) (node (lf 83417800140907063963435012) (lf 8855234388183685070992) (lf 139103322218653) (lf 3522881)) (node (lf 102814874558611) (lf 12550824091) (lf 925801) (lf 3252619)) (node (lf 123705863905425) (lf 1859779) (lf 811059) (lf 100066161770526))) (node (node (node (lf 84122371432581) (lf 15772155968) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 119860928987282) (lf 3522841)) (node (lf 47830433718279) (lf 29140480991253) (lf 69825364418591) (lf 3375445)) (node (lf 1302559) (lf 69823350956087) (lf 2056427) (lf 98965710602256)) (node (lf 29139809902597) (lf 4765294601) (lf 2015464) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 7315529805) (lf 69827243663455)) (node (node (lf 44531361898505) (lf 876630) (lf 44531361898505) (lf 44531361898505)) (lf 16040583343) (lf 5973401625) (lf 3522857)) (node (lf 819742003734659206) (lf 11437233557518980268054) (lf 123710025179297) (lf 3539297)) (node (lf 53330676293663) (lf 105015642808479) (lf 140203907735727) (lf 10201251864))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582308) (lf 5302181903) (lf 70926084087873)) (node (node (lf 1677893651) (lf 16107044971) (lf 1677893651) (lf 1677893651)) (lf 132504104607919) (lf 6510321755) (lf 3473719)) (node (lf 720660063086346376) (lf 35737953558553) (lf 7047012391) (lf 3285391)) (node (lf 106113677910169) (lf 106115624206496) (lf 132507192107185) (lf 13087506460))) (node (node (node (lf 1677795335) (lf 12214632502) (lf 1677795335) (lf 1677795335)) (lf 10994736881380318609442) (lf 62128917192781) (lf 3457287)) (node (lf 86321931657349) (lf 3557187603) (lf 53332690034775) (lf 3424585)) (node (lf 981886983818403986) (lf 35738222026781) (lf 62129454227497) (lf 3416479)) (node (lf 1335331) (lf 565253) (lf 2023603) (lf 10603905054))) (node (node (node (lf 1155085) (lf 704579) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 1531287651155116052) (lf 3326235)) (node (lf 47830836371463) (lf 93091568025198314593337380) (lf 123710025097375) (lf 3539285)) (node (lf 88521357615255) (lf 69823216705567) (lf 13429734148749316948012) (lf 9664380944)) (node (lf 55528894275589) (lf 7046995977) (lf 2056315) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 105564391079976) (lf 1597587) (lf 1597587)) (lf 819750800968704162) (lf 100344827939109294114897932) (lf 14093889002893577273406)) (node (node (lf 7674638256168252850316) (lf 17046683734) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 6510288921) (lf 3260715)) (node (lf 31337759301653) (lf 100617327796375) (lf 1013431976714764448) (lf 3506533)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 1974385) (lf 15771828248))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (lf 89464347826477860678565896) (lf 14966989007) (lf 3227907)) (node (node (lf 29139004497941) (lf 17047576702) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 6510321693) (lf 3178813)) (node (lf 972865490711134344) (lf 31339638497305) (lf 1612349146718289990) (lf 3457393)) (node (lf 123708011454623) (lf 106115624206496) (lf 1085498367919587504) (lf 10469859356))) (node (node (node (lf 22541666230281) (lf 16912924726) (lf 22541666230281) (lf 22541666230281)) (lf 1532067) (lf 62128917192721) (lf 3178773)) (node (lf 702645114753925252) (lf 12282405043) (lf 69825498701911) (lf 3162443)) (node (lf 33537319477269) (lf 35738221912093) (lf 16108036264) (lf 3441023)) (node (lf 811043) (lf 5839118407) (lf 958565) (lf 131951999451166))) (node (node (node (lf 95118293082253) (lf 819267) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 52232641372183) (lf 3440927)) (node (lf 84023517438318590189256710) (lf 93091568025198314593222676) (lf 1144036915530023070) (lf 3473751)) (node (lf 8191075032088930599054) (lf 106115691405495) (lf 139104127393965) (lf 16912613392)) (node (lf 95119098552453) (lf 12101532535098593296392) (lf 17114833147) (lf 1335382))))) (node (node (node (node (node (lf 548871) (lf 1925155) (lf 548871) (lf 548871)) (lf 30239724216359) (lf 1794253) (lf 139105000063196)) (node (node (lf 9961593105863934074886) (lf 16107724912) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449600047) (lf 1540282755446259734) (lf 3227943)) (node (lf 87421443301511) (lf 12148048020) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 35736342749213) (lf 140200686117047) (lf 7584210991) (lf 10939990040))) (node (node (node (lf 4630585349) (lf 11275108392) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 1695823) (lf 1148555360443678910)) (node (node (lf 10403094675) (lf 16913268832) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 6241869851) (lf 3391797)) (node (lf 84628054252200188107210760) (lf 1107986125593821334) (lf 128658095751330) (lf 3457383)) (node (lf 53330676293657) (lf 35738221944865) (lf 70926084186193) (lf 10469269532))) (node (node (node (lf 9597689991) (lf 16912908340) (lf 9597689991) (lf 9597689991)) (lf 128104984289417) (lf 1712209) (lf 3350935)) (node (lf 1946329093) (lf 132504104607913) (lf 139103053766813) (lf 3440961)) (node (lf 10404369013426366930962) (lf 4228341811) (lf 7584161893) (lf 3424627)) (node (lf 123705863938193) (lf 811075) (lf 958515) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 123158187999296) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 132505178579089) (lf 3424537)) (node (lf 30238650343447) (lf 6863008549520194945170) (lf 52232909938719) (lf 3342667)) (node (lf 990879889489084564) (lf 69823350956091) (lf 1941739) (lf 86871082516496)) (node (lf 1351717) (lf 5839052807) (lf 17114783927) (lf 12080021539)))) (node (node (node (node (lf 1204357) (lf 16107462768) (lf 1204357) (lf 1204357)) (lf 2751782919) (lf 1053962173398220994) (lf 16980476124)) (node (node (lf 113810124955783) (lf 17047249022) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 5973401625) (lf 3424553)) (node (lf 711652314142883974) (lf 34638307581975) (lf 106390194929471083827036192) (lf 3473761)) (node (lf 53328528793625) (lf 105015911309471) (lf 8523735087) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 16912810024) (lf 10000343173) (lf 10000343173)) (lf 31338833158153) (lf 5436465167) (lf 70927023743073)) (node (node (lf 14161240211) (lf 16107044964) (lf 14161240211) (lf 14161240211)) (lf 97318524493969) (lf 16846119067) (lf 3522869)) (node (lf 119307817394325) (lf 31339772813353) (lf 107598678058756990325784612) (lf 3244397)) (node (lf 106113677910173) (lf 96718788228421268288176160) (lf 111225898279995991730552880) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915957384) (lf 6510223437) (lf 3514795)) (node (lf 86321931657363) (lf 1466419) (lf 139103053652125) (lf 3547567)) (node (lf 102815008776339) (lf 16845856923) (lf 7584161833) (lf 3449251)) (node (lf 123708011454617) (lf 1613893) (lf 1666398940121808946) (lf 105563719991326))) (node (node (node (lf 92919001325701) (lf 131954281152576) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 6241689621) (lf 3244315)) (node (lf 47832447000599) (lf 31339638464533) (lf 140202833862875) (lf 3391829)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 1941613) (lf 100065222246416)) (node (lf 55528894308389) (lf 7047094343) (lf 2015448) (lf 12885426211)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 6241755205) (lf 69826438225983)) (node (node (lf 6493974569610265067656) (lf 1925206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 794713) (lf 3162411)) (node (lf 1253401) (lf 11437260579666835849238) (lf 123709890961617) (lf 3375461)) (node (lf 18143888220177) (lf 140200551833775) (lf 132507191861423) (lf 123155503644696))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347790445215167578120) (lf 7449862223) (lf 3162371)) (node (node (lf 29139004465171) (lf 2064491) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849681) (lf 53332555816989) (lf 3506487)) (node (lf 7969714099905612644488) (lf 31339772715033) (lf 7449894951) (lf 3375473)) (node (lf 123705863954585) (lf 12953567408) (lf 132507057856721) (lf 10469687324))) (node (node (node (lf 2751537159) (lf 12214689846) (lf 2751537159) (lf 2751537159)) (lf 1433773) (lf 7584096337) (lf 3178761)) (node (lf 99516339658901) (lf 3959873587) (lf 69825498701915) (lf 3457353)) (node (lf 981886983952621714) (lf 33539064504349) (lf 7047258153) (lf 3359103)) (node (lf 303139) (lf 6778626117) (lf 2056371) (lf 123155906297886))) (node (node (node (lf 24740957921293) (lf 1597526) (lf 24740957921293) (lf 24740957921293)) (lf 11611185293) (lf 1531287650886516756) (lf 3440925)) (node (lf 47832447049751) (lf 93091568025198314593337364) (lf 140202833862815) (lf 3359063)) (node (lf 122606352326811) (lf 69823216672815) (lf 13429720636300764741676) (lf 123154966773776)) (node (lf 88253503491431971867082756) (lf 7047094281) (lf 8523833435) (lf 1335363)))) (node (node (node (node (lf 873787397950718084) (lf 11274838056) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 14832771277) (lf 14093889002892771967038)) (node (node (lf 7674638256168252850312) (lf 15033204832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446959) (lf 15101272217) (lf 3309867)) (node (lf 31337759301641) (lf 105015642742935) (lf 1013431976714698912) (lf 3539301)) (node (lf 53328528777233) (lf 9371810785588751483038) (lf 70926084202605) (lf 131951596797976))) (node (node (node (lf 1543626759) (lf 12080414772) (lf 1543626759) (lf 1543626759)) (lf 128104447402149) (lf 16040730831) (lf 3252619)) (node (node (lf 1946361877) (lf 16913399920) (lf 1946361877) (lf 1946361877)) (lf 106114751766673) (lf 53332555702301) (lf 3277119)) (node (lf 972865490711117960) (lf 35737953443865) (lf 1612349146718289958) (lf 3482023)) (node (lf 88521223381137) (lf 12953452704) (lf 1085498367650955440) (lf 131951865233436))) (node (node (node (lf 1677860873) (lf 139650191573046) (lf 1677860873) (lf 1677860873)) (lf 1053944579064430754) (lf 132506252353743) (lf 3211543)) (node (lf 810733704834072708) (lf 12550840499) (lf 53332690001951) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 33538661785629) (lf 893035) (lf 3473791)) (node (lf 1351843) (lf 647239) (lf 7852564533) (lf 16912728094))) (node (node (node (lf 112710479126669) (lf 1597540) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 1540282755513507910) (lf 3522847)) (node (lf 84023517546404981246148614) (lf 12148162724) (lf 1843297) (lf 3490135)) (node (lf 8191210140627843072142) (lf 106115691405471) (lf 1080994218401956012) (lf 139647641436176)) (node (lf 99517145063557) (lf 12101532535098593280008) (lf 16980599003) (lf 15033172003))))) (node (node (node (node (node (lf 548883) (lf 1335403) (lf 548883) (lf 548883)) (lf 3154452519) (lf 1695939) (lf 16980590828)) (node (node (lf 87420906365063) (lf 2064451) (lf 87420906365063) (lf 87420906365063)) (lf 7449468943) (lf 1777753) (lf 3309863)) (node (lf 100615985504407) (lf 1499191) (lf 106389051217826615441096736) (lf 3375457)) (node (lf 53328528793629) (lf 106115691307167) (lf 69826572574799) (lf 92369177608216))) (node (node (node (lf 2483200005) (lf 11275165736) (lf 2483200005) (lf 2483200005)) (lf 31339370061863) (lf 5436465223) (lf 1148555360443547838)) (node (node (lf 14161191059) (lf 139653010145376) (lf 14161191059) (lf 14161191059)) (lf 62125695639569) (lf 14967087323) (lf 3424565)) (node (lf 84628054252200188107194376) (lf 1107989974220062870) (lf 59930162274341) (lf 3506535)) (node (lf 53330676293649) (lf 96716463925156082222497824) (lf 111225898279995991999184976) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 139650057355316) (lf 10134560903) (lf 10134560903)) (lf 792726454291169416) (lf 6510223439) (lf 3416479)) (node (lf 3557007381) (lf 132503030800529) (lf 139103322218701) (lf 3473729)) (node (lf 87421711769747) (lf 12819325083) (lf 860261) (lf 3506547)) (node (lf 123708011454621) (lf 1630403) (lf 1007715) (lf 92369580261406))) (node (node (node (lf 92918464454791) (lf 12885721152) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 132506252353681) (lf 3473689)) (node (lf 47830836387863) (lf 1482805) (lf 69825364418639) (lf 3391821)) (node (lf 990878240020267148) (lf 35738356211759) (lf 1958123) (lf 9663963152)) (node (lf 29140078370853) (lf 13356253318) (lf 16577798361) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 2064419) (lf 1335429) (lf 1335429)) (lf 3691372583) (lf 1679437) (lf 2089087)) (node (node (lf 113811198828687) (lf 15033172054) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 6510288983) (lf 3457321)) (node (lf 819742003801809042) (lf 11437260579666835947558) (lf 106390194929469984315408416) (lf 3490145)) (node (lf 35736342749201) (lf 140200551866551) (lf 110621361578709332567638062) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 31339370061833) (lf 6375989319) (lf 70927023743041)) (node (node (lf 7748434236364146507923) (lf 2064484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 9224371956933029675162) (lf 3359031)) (node (lf 119307280490633) (lf 31339772813337) (lf 107598678076773038304034852) (lf 3309933)) (node (lf 123705863954589) (lf 96718788228421268019740704) (lf 111225898279994892218925104) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 12214517814) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 7583965261) (lf 3547567)) (node (lf 99516071190675) (lf 3691421747) (lf 1008927827197264028) (lf 3375433)) (node (lf 981871590655615122) (lf 1126004372998078618) (lf 860201) (lf 3187075)) (node (lf 123708011454609) (lf 630853) (lf 2056439) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 16913006656) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 1531287651155116100) (lf 3277083)) (node (lf 47832446984211) (lf 33538661720085) (lf 123710025195679) (lf 3473749)) (node (lf 86441664369572614550798350) (lf 69823350956063) (lf 62129722662989) (lf 105562780467216)) (node (lf 55528088969221) (lf 7047094341) (lf 16510681304) (lf 12886237248)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 7315497029) (lf 14093889002893577404510)) (node (node (lf 7674566190327676371080) (lf 16107044950) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 6510288921) (lf 3195179)) (node (lf 18143619768341) (lf 11437260579116744491030) (lf 123709890961569) (lf 3391845)) (node (lf 35736342732825) (lf 140200551833759) (lf 1080995317913600174) (lf 10201366552))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 89464347826474012186542088) (lf 7449731087) (lf 3187075)) (node (node (lf 1946329107) (lf 2064619) (lf 1946329107) (lf 1946329107)) (lf 106114751766697) (lf 6241869853) (lf 3522871)) (node (lf 972865490711134356) (lf 35737953542185) (lf 6644359207) (lf 3408241)) (node (lf 106113677910161) (lf 12953567392) (lf 132507057856689) (lf 123155772080156))) (node (node (node (lf 22541666164741) (lf 15772074038) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 6510223377) (lf 3227913)) (node (lf 99516071190661) (lf 3691405331) (lf 53332690034719) (lf 3490121)) (node (lf 1286173) (lf 35738221977645) (lf 7584161833) (lf 3383707)) (node (lf 319523) (lf 6778560517) (lf 1728691) (lf 10604019742))) (node (node (node (lf 42333143965709) (lf 15033172035) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 1531287651154952212) (lf 3522845)) (node (lf 47832446984199) (lf 93091568007182266614972436) (lf 140202699514015) (lf 3408215)) (node (lf 122606352326807) (lf 69823216672799) (lf 139104396091597) (lf 9664495632)) (node (lf 88255274378863047984037892) (lf 12101532535098593296452) (lf 8523833403) (lf 1597603)))) (node (node (node (node (lf 1089541) (lf 13087604776) (lf 1089541) (lf 1089541)) (lf 819750800901554310) (lf 15906513101) (lf 14093884496544365527102)) (node (node (lf 7674638256168252833928) (lf 15033262176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 15034163352) (lf 3326251)) (node (lf 84628054144109948558278664) (lf 855784546461073558) (lf 1013431976446263456) (lf 3359079)) (node (lf 53330676293661) (lf 9371806279240076607646) (lf 62129856946257) (lf 16912678936))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 97318121824393) (lf 16040845519) (lf 3260675)) (node (node (lf 1677893637) (lf 139654083887216) (lf 1677893637) (lf 1677893637)) (lf 132504104607917) (lf 6241755165) (lf 3350935)) (node (lf 1269787) (lf 11511056563710617518104) (lf 1612345847780524070) (lf 3539313)) (node (lf 106113677893785) (lf 1597507) (lf 1085497268139327664) (lf 16912711708))) (node (node (node (lf 2751602697) (lf 12885450816) (lf 2751602697) (lf 2751602697)) (lf 1417261) (lf 123709085573265) (lf 3277079)) (node (lf 1237015) (lf 12148170899) (lf 69825498701903) (lf 3244363)) (node (lf 85837127663781805736230924) (lf 11658630518499585654812) (lf 909419) (lf 3506559)) (node (lf 1368227) (lf 712775) (lf 958517) (lf 139648580960286))) (node (node (node (lf 95118293049477) (lf 876611) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 12617996333166656798742) (lf 3178789)) (node (lf 84023517546408279781031942) (lf 12148162708) (lf 53332690051153) (lf 3539287)) (node (lf 1318945) (lf 140200686117051) (lf 1957999) (lf 85772107743256)) (node (lf 774711505958748292) (lf 12175328519692063703106) (lf 16980598971) (lf 15033720928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546759) (lf 1794255) (lf 16980590812)) (node (node (lf 96217938927759) (lf 2064579) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 6510288983) (lf 3375401)) (node (lf 100615582834823) (lf 34638441930791) (lf 106390194929471084095537184) (lf 3408225)) (node (lf 18144022437905) (lf 140200686117039) (lf 69826572574767) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 15771959336) (lf 4630683653) (lf 4630683653)) (lf 31338833174537) (lf 6376005711) (lf 1148555359906676926)) (node (node (lf 10403111059) (lf 876644) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 14832853147) (lf 3473717)) (node (lf 119307280507029) (lf 9076653868811560468630) (lf 107598678076773038304280644) (lf 3539303)) (node (lf 88521357631641) (lf 96718788228421268288241712) (lf 111225898279995991999184944) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957412) (lf 7583965263) (lf 3449251)) (node (lf 3556941829) (lf 132504104607889) (lf 123709890863261) (lf 3506497)) (node (lf 102815008792731) (lf 16845889723) (lf 7047258153) (lf 3539315)) (node (lf 106113677861009) (lf 1728707) (lf 1007667) (lf 98966650126366))) (node (node (node (lf 92919001325703) (lf 12885778496) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 1080987069898670284) (lf 3490073)) (node (lf 30238247673863) (lf 31339638579221) (lf 52232641437727) (lf 3359055)) (node (lf 990879889489035404) (lf 35738356211743) (lf 1925347) (lf 92368640737296)) (node (lf 55528357437477) (lf 7047012421) (lf 16510681304) (lf 12214255651)))) (node (node (node (node (lf 1597573) (lf 2064547) (lf 1597573) (lf 1597573)) (lf 3691307015) (lf 6241787981) (lf 70927023726655)) (node (node (lf 927837191354310790) (lf 819286) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 53332287348761) (lf 3506473)) (node (lf 819742003801809030) (lf 11437260579666835947542) (lf 123710025212121) (lf 3514795)) (node (lf 53328528793617) (lf 140200551866527) (lf 140203907735759) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 57728186064937) (lf 7449731143) (lf 70927023611969)) (node (node (lf 1220629) (lf 17046683748) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 1810525) (lf 3408183)) (node (lf 119307817394313) (lf 35737953558569) (lf 7449944103) (lf 3211631)) (node (lf 88521357598865) (lf 96718788228420168508112928) (lf 132507192107241) (lf 10469531676))) (node (node (node (lf 22541666164743) (lf 123157516910646) (lf 22541666164743) (lf 22541666164743)) (lf 385069) (lf 5436448785) (lf 3383707)) (node (lf 99516339626131) (lf 3959857203) (lf 1826911) (lf 3408201)) (node (lf 981886983952629915) (lf 35738222026805) (lf 7584161893) (lf 3219847)) (node (lf 8264866511433774596240) (lf 827461) (lf 2023635) (lf 13087522846))) (node (node (node (lf 756683911430455428) (lf 139650862661696) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686285) (lf 1531274456746983444) (lf 3293467)) (node (lf 30238650327047) (lf 93089501971846011145191444) (lf 140202833862863) (lf 3490133)) (node (lf 86441664369572614550765582) (lf 69823216705591) (lf 62129722662957) (lf 9664225296)) (node (lf 55528894341157) (lf 5436383241) (lf 1900760) (lf 548899)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 7315628109) (lf 14093889002893577404478)) (node (node (lf 7674638247921714299016) (lf 2064470) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 729113) (lf 3244331)) (node (lf 13745439023113) (lf 105015642841255) (lf 1013431976714764496) (lf 3457381)) (node (lf 53328528777241) (lf 140200551768223) (lf 1144045712696787118) (lf 10201423896))) (node (node (node (lf 1543577607) (lf 12080300084) (lf 1543577607) (lf 1543577607)) (lf 89464347826477860678582280) (lf 100949364644900102929432590) (lf 3195139)) (node (node (lf 3556941843) (lf 17046683755) (lf 3556941843) (lf 3556941843)) (lf 97318390276241) (lf 6510321741) (lf 3211577)) (node (lf 972861642219094152) (lf 35737953542169) (lf 7449665575) (lf 3441009)) (node (lf 123705863954577) (lf 106115624206496) (lf 1085498367919587536) (lf 10469802012))) (node (node (node (lf 1677795333) (lf 131953610063926) (lf 1677795333) (lf 1677795333)) (lf 1532079) (lf 7583965201) (lf 3326223)) (node (lf 99516339626117) (lf 92484965266054652776169490) (lf 53332690001999) (lf 3539273)) (node (lf 51129237069845) (lf 35738221977629) (lf 16175145129) (lf 3408255)) (node (lf 417827) (lf 1630279) (lf 1126035161941164210) (lf 10604077086))) (node (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 12544308438262711091220) (lf 3359007)) (node (lf 84022336846697872777953286) (lf 93091568025196665124454420) (lf 1008928926708908190) (lf 3424599)) (node (lf 7010483411371519295630) (lf 96114251527134608856825886) (lf 139104396091565) (lf 131951059927056)) (node (lf 99517413531813) (lf 12101532535097922191368) (lf 8255135803) (lf 704547)))) (node (node (node (node (lf 1409359877) (lf 11274993704) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 15906611405) (lf 140204310388927)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 1794139) (lf 3277107)) (node (lf 84628054252200188107210772) (lf 1107989974220161190) (lf 1013430876934635680) (lf 3408231)) (node (lf 35736342700049) (lf 1581121) (lf 62129856946225) (lf 139648178307096))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 128104984289447) (lf 16040714383) (lf 3293443)) (node (node (lf 3556974613) (lf 17047715966) (lf 3556974613) (lf 3556974613)) (lf 132503030833297) (lf 12839366271999406604316) (lf 3375425)) (node (lf 32437673631771) (lf 1531963) (lf 1612349146718060582) (lf 3359091)) (node (lf 123705863938201) (lf 565315) (lf 1007733) (lf 139648446742556))) (node (node (node (lf 2751668233) (lf 13087801408) (lf 2751668233) (lf 2751668233)) (lf 3288703013) (lf 132506252353741) (lf 3375385)) (node (lf 30238247673875) (lf 12550856883) (lf 69825498701855) (lf 3260747)) (node (lf 121506840682651) (lf 1564735) (lf 876643) (lf 3539327)) (node (lf 1466531) (lf 5839052807) (lf 2089207) (lf 11274616867))) (node (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 1540282755513507862) (lf 3227941)) (node (lf 87421443301523) (lf 99517749035156) (lf 53332690051105) (lf 3178845)) (node (lf 18144022470681) (lf 106115691372719) (lf 8523751535) (lf 86871619387416)) (node (lf 810742502000967812) (lf 1695949) (lf 17114816699) (lf 819235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23061ee848d08f5 0x230e1f084d708f5 0x231603180690035 0xc7618e85d10649) (w 0xc96331874b0e11 0xc0a463c2d90641 0x96a464c0d703f6 0x1c521bec37d070e)) (q (w 0x233639a88cb8ea2 0xb342ee80bf05e5 0x23463aa86f2919f 0x172418848d38d9a) (w 0x192c39186b30a7a 0x11f437c86fb0c92 0x19261ee854d0412 0x197c46ac7550d59))) (q (q (w 0xb3408f830f11af 0xc3246dc0bf11b3 0x7d412883730406 0x18d431d867d0d2e) (w 0x19f600386330c72 0x2376075848b023d 0x237e316857f0c2d 0x188431385e30731)) (q (w 0x238e468865e91c3 0x171c18748e588fe 0x192c3ac86b30c32 0x191e37b86fb0c8e) (w 0x239e07982cd061d 0x11c2474c5f90c05 0x35400d48eb8912 0x1d543a948ed819a)))) (q (q (q (w 0x3fc081801a91df 0x23ce079848091e3 0x191c23f48f58912 0x211247bc0f309d2) (w 0x1f6a474c84311d2 0x23e6451886d0372 0x96a47dc1b30271 0x14e247ec37b070a)) (q (w 0x17e430348ff8a42 0x240e3aa86e89203 0x1d2c33949058de6 0x1d4436046738d4a) (w 0x72c0d887d28d4b 0x24263aa8704920f 0x2436285890b8ea6 0x172a487c90508e5))) (q (q (w 0x96a39fc64f0e7e 0x1cec37c4911872e 0x235435049138e46 0x245e1ca831c922b) (w 0x24662f183950641 0x1c1c48dc7510dd5 0x121c282846f123b 0x242648486f2923f)) (q (w 0x242423d49218a0a 0x1c36387870c9247 0x1a9435149258d8e 0x21bc48c8846924f) (w 0x24ae2fc86049253 0x1afa496c3690c31 0x196c07b492f8eaa 0x24c646a86be81ef))))) (q (q (q (q (w 0xbf20bbc1a702ed 0xad412d49338ba2 0x24de2ef85e8926b 0x182249cc2c30775) (w 0x1ab4186493b8842 0xbe42e182ee927b 0xbe62ef889885df 0x1c7449fc7550e65)) (q (w 0x250e2f085ec9283 0xff434d87030dc1 0x854191494584a2 0x25262f085ea928f) (w 0x11ea4a5c2dd05f9 0xe241dc44318862 0x12bc303494d8362 0x944321869c929f))) (q (q (w 0x25462f183208d3b 0x254e0fb837d0765 0x96a4aac5fd04b5 0x1d44351495784da) (w 0x132c2ba860a92b3 0x1bbc38786a892b7 0x11cc4afc2f512bb 0x1774166832912c3)) (q (w 0x1c5c39d86ec92c7 0x259e295847312cb 0xc724b4c91d0a19 0xe3412d496b8426) (w 0x24be4978752871b 0x1bba23bc96908ed 0x17744b0496d8e1e 0x20e40e5883092df)))) (q (q (q (w 0x22340e5886092e3 0x6fc0de886292e7 0x6fc0d387d292eb 0x25e62b5860a92ef) (w 0xdec4bdc27104b5 0x1d5438e4385870a 0x18624bfc71312fb 0x175419149818be6)) (q (w 0x178c19149838b9e 0x1a6e34d8250930b 0x14724c3c5df0bd5 0x1d4a4c4c1b309e6) (w 0x1324303493f927e 0x263616183b89317 0x6a4c7c5cd0c0d 0x1f423e1c7c30f9e))) (q (q (w 0x1f3e3fc887311e2 0xeea4c8c2d905f9 0x1dc0494993837a 0x265e1b4830c932b) (w 0x1b0a4ccc0d10275 0x11ea4cdc68b0e96 0xc34359864b0df6 0x1bda325c36909b2)) (q (w 0x267e3ac899d8e96 0x171c49689a188f6 0xeb2325c4d90c96 0x1b42496c19106da) (w 0x269638489a38e96 0x26a628589a787f2 0x18e24d5c5f90c41 0x26b600386970e92)))))) (q (q (q (q (q (w 0xbc2345c74b0d15 0xb6417f49af859a 0x26ce26c847a9363 0x26d637587510d9d) (w 0xb3418649b787ea 0x14aa4ddc3291373 0x242c30c49bd83d6 0x19063218640937f)) (q (w 0x190e32286eb08d9 0x27063ae870d0a05 0x1acc4e1c70f0df5 0x252e067894a938b) (w 0x26ea4e3c2df04b5 0x31423849c986d2 0x192a4e5c5dd0972 0x154c295464b8c5e))) (q (q (w 0xde41da49cd83d6 0x274649283a8939f 0x2192491c9230a0d 0x249c1d449d3879e) (w 0x14324ebc2f313ab 0x242428349d988a6 0x17fe2ff825a93b7 0x1b524eec9c50621)) (q (w 0x193433449df8e1e 0xeea4f0c1250cd3 0x23f41da49e38356 0x27960d589e3056a) (w 0x11b24f3c4590a15 0x2ec3d449e9879e 0x18ec31c800693d7 0x18ee327893c8c73)))) (q (q (q (w 0x11c4327c9051365 0xa3414383b2927b 0x27be375847093db 0x16da4f8c287076d) (w 0x16409145b78886 0x27ce1e7883a80b3 0xbea4fac3cf10a1 0x11543b449f785b2)) (q (w 0x27ee1a385d693f3 0x8dc348c64d0d21 0x1ad632686b493fb 0x2fc19682cd05e9) (w 0x193632686aa93ff 0x1432355c9ad04a1 0x114c1fa49ad934a 0x1a5e34b82509403))) (q (q (w 0xfda501c5c90619 0x154c4554a0580be 0x1b7636e83fc940f 0x1c2c39cc73b0e71) (w 0x282e28685ad1413 0x283628689a507e9 0x283e22983cf0a9e 0x153e1e7854f07e9)) (q (w 0x1982508c4b908ed 0x1b3a351c6a30ea2 0x232c3444a139196 0x285e01882fc942b) (w 0x28662ee80bf05e9 0x286e071837511b5 0x27aa369c73b0da5 0x2a417149eb817e))))) (q (q (q (q (w 0x28764da847285c7 0x198250fc5c70c31 0x288e2398a219236 0x1a512c4b708d9) (w 0x27ba319c6350c66 0x1cec34646358c8a 0x12024f7c6650c8b 0x289e07588dd11c6)) (q (w 0x2862514c9dd0901 0x15a42ff4a2b8c9a 0x11c4510811e8bff 0x211c19d8816945b) (w 0xcc41998818945f 0x1d2c3314a2f945e 0xd9c18946638d86 0x13644ed89b29463))) (q (q (w 0x28ce2ec847093b7 0x1baa51ac5f90c45 0xd7c18946a58d4a 0x28e625c87aa946f) (w 0x20b251dc0e50f91 0x2b251ec81f09b2 0x24942864a3f828a 0x1f2419787c4924b)) (q (w 0x290e25c893c9483 0x291640f833510c1 0x14b2521c5dd1485 0x290a523c70f0e32) (w 0x5241cd4a43818a 0x1d543434a49828a 0x26a356c6ad1497 0x25a44e54a4d80da)))) (q (q (q (w 0x27564ea82f0949f 0x2946294896508e1 0x1202529c9090a05 0x26a52ac315138a) (w 0xb145264a57835e 0x296648a82f2949b 0x122c05d8195144d 0x29763aa871294b7)) (q (w 0x297e274836d0c31 0x14a2530c1050641 0x2952531c2f50b92 0x492532c37501e6) (w 0x17c2aa823713de 0x289e2458a2693df 0xeec06b826d03f9 0x299e0e282fd05f6))) (q (q (w 0xeec1d981b90739 0x7f4136825304aa 0x14f2534c2fd0062 0x1c64392852b0442) (w 0x14842ec86d50e1e 0x15344f9883b07ee 0x14e42e2861c94d7 0x29ae1ee8a6a94db)) (q (w 0x17c2f58485106e 0x362537c5e10672 0xc40508a6794ce 0x29c616c82fd13ee) (w 0x4e00b80130215 0xfda538c38114e2 0x1bcc3aa86cd13a6 0x121443083dd0902))))))) (q (q (q (q (q (q (w 0x29ce06e85e10bd6 0x29d61ee84e908f9 0x17c5394a778922 0xc8c18f8a710a9a) (w 0x87c2f08a6f05b2 0x2ec3d54a6f8226 0xeec15d837c94e7 0x27d41fb4a79876a)) (q (w 0x124437987550d9a 0xbea53dc84d07ba 0x9c430285d304da 0xed41dd88fd14fb) (w 0x3943e481b914ff 0x1fa442c8a7b0902 0x21341ee849110aa 0x29a653482fa90ab))) (q (q (w 0x29ee2e885df0fd2 0x28bc2a6805f10a9 0xce410f8a6f105e 0x21c04d48558666) (w 0x2a062bf861494df 0x4fe09f81411289 0x16aa0a0ca5d0ea5 0x288408e493f927e)) (q (w 0x2a163a587589507 0x2a1e23f899f0c39 0xfea544ca71063d 0x2a0c2394a8b936a) (w 0x145448088589507 0x5fc05d8a82951b 0xb6454483229507 0x42c05082fc9513)))) (q (q (q (w 0x6e41da4a8f8226 0x12418d8a8f1523 0x182c44b4a8f85b2 0x9d413683bb0a2a) (w 0xa341bc825b13ee 0x17ac4498a8f118e 0x27da547c5e103ba 0x218250bc2d9142e)) (q (w 0x215419c8837151e 0x17641e78472951f 0x2a5652586f29527 0x2a5e23f890508e1) (w 0x7744f6821f0435 0xb6453382fc9533 0x87c54c80110012 0x1c92533c1dd0226))) (q (q (w 0x13cc3124a998e1e 0x121402f8a6a9537 0x299c2f083390bd6 0x274c2ec847294cf) (w 0x24a43e54a9d90ca 0x1cec3768a9c9253 0x121402f82330d1a 0x17842f485eb0a82)) (q (w 0xbf405789f703c6 0x299c418820105b2 0x8ce19c8855151e 0x14fc346c9130901) (w 0x1b5654c86d494cf 0x17c1ee83f70a7a 0x150443289d30a42 0x2a3e24585e10bd2))))) (q (q (q (q (w 0x24a606e80e51251 0x8660ee89ed0431 0x95416d81fd05f5 0x8cc10c8a2e9533) (w 0x2a2210cc21f10aa 0x1d4438f42338bc2 0x2a2650983f690ab 0x2a7e2c4858b1289)) (q (w 0xf92550c8d307ed 0x1d2c39b43c5878a 0xc84146821a87cb 0x16aa2eac5d51306) (w 0x129c0a847378e66 0x23ac48284809547 0x17aa552c3dd0912 0x8643c58aa78936))) (q (q (w 0x2aae06982fc9553 0x35409d802d05fd 0x23c60d988f1155b 0x1cec557c6f90905) (w 0xf74290853d0e46 0x2ac6274854110ca 0x217c06e88f10f96 0x2ac2559c49b0fda)) (q (w 0x1ba454e4ab181e6 0x5e41a28aa2956b 0x11ec267851902f6 0xf7455a87550de6) (w 0x23b406680430912 0x6cc47d8135015e 0x2aac5598ab10f96 0x211c104832b1062)))) (q (q (q (w 0x177c2f0886f10c2 0x1fb442f8aa90ba2 0x10e10c878b0936 0x17ba0bcc8cd0b4d) (w 0x8643c5849b0086 0x1c3c392853c8087 0x1e1a476c6fb0b92 0x17843c4832b14d2)) (q (w 0x1e0c10f85d10bbe 0x14f2554c49b1547 0x1b3c38f83f7044e 0x89e4e687150ea2) (w 0x1c562f78aa90bd1 0x14841e78489044d 0xac44e7825a844f 0x14aa4e6c3bb057a))) (q (q (w 0x1b3438983f70456 0x14f4115c71d0eaa 0x89c3c382330402 0x87c29085d9079e) (w 0x171429c49cf87ba 0x15044e787949553 0x17ac3c884850e2a 0x3cc548877e939f)) (q (w 0x14f42908794956f 0x120437d870f0e4a 0xf742428541156e 0x23b452a46fb8412) (w 0x18143ce48ed8902 0x29a41dd85d304e2 0x1dfc0dc838911fa 0x1bec1af88ed01e6)))))) (q (q (q (q (q (w 0x1e24104832b0f0e 0x12143c883dd139e 0x1c542a0821f0bd6 0x2aba37dc7990f06) (w 0x1bea4e7c0f309d2 0x76c53446fb9546 0x29a441b4a5585f6 0x174410f83dd0ff2)) (q (w 0x149a551c5e10bbe 0xcac5514aaf92ca 0x2ade2b586049547 0x178455183dd1099) (w 0x2ae6534882e9547 0x2ae255dc7e90bb6 0x1c8255cc7e9043e 0x15041134a85950a))) (q (q (w 0x2aec55c85e1109a 0x174410c8715043e 0x17842ef80431546 0x1d4e4818752844f) (w 0x89e2f0822710a1 0x29a2481c5990ab1 0x2952534c8451026 0x29562f085df0ba2)) (q (w 0xed41dd82bd11f9 0x1cec4e787c71573 0x20ec290853d0e46 0x1f9441f88371082) (w 0x1c8a41fc54114aa 0x273c29e87238e76 0x240c41f4a558a42 0x177c2e881cb14d2)))) (q (q (q (w 0x2154375483f8bc2 0x27cc244847290ab 0x824195883e9207 0x1c5410f8aa3044e) (w 0x89e02182190df6 0x211238aca4b0e39 0x17aa38ec85b0656 0x86437d849b044e)) (q (w 0x291c37740438086 0x1bbe4ae8474844f 0x1c5a37dc0dd0645 0xac09a47178e76) (w 0x34c181483f8272 0x4d406688c4948f 0x1b42462c1c90272 0xaec47e43e587ca))) (q (q (w 0xbf2368c3b50776 0x29a63038a4b8ba6 0x11cc2578aa3815e 0x2adc2964abb88da) (w 0xc0c17e81e30ba6 0x15ec13883ba957b 0x1814303841f0a2a 0x2b061bc825a957f)) (q (w 0xc7a561c1470699 0xc0a562c5e30706 0x22d2563c02b005a 0x15a62b485630c0a) (w 0xeec13688b584b6 0x29743794ac993ee 0xf741e784810a56 0xa244ab4a5d8a42))))) (q (q (q (q (w 0xbf418182db12af 0x115c1fd4acb8776 0x19063208006959b 0x56c0ae8073027d) (w 0x1741fd40738302 0x2b3e1af83b4827f 0x27c61bf89f1063d 0x2522568c39f0085)) (q (w 0xf744764ad38936 0x2b5e0e583ba95ab 0x2b465688ad9852e 0x5aa1c6c3930719) (w 0x19e4239846d02ae 0x1bdc3aa874b0dd2 0x12241e7847f0de6 0xa3c18f46798bb2))) (q (q (w 0x231c14683228de7 0x24bc30d428d85b2 0x18b42bf83ab0def 0x2b76146825a95b7) (w 0xfe256fc5cd0bfa 0x115c2bf85ab07ca 0x2b8e290853a95c3 0x218443782251565)) (q (w 0x240884ab38086 0x19e44284ae58016 0x9d4262857a95cf 0xbec2e686050c0e) (w 0x2b9a574c5eb0ba2 0xbf406987ab0306 0x23c452084e906da 0xcbc425884d10b6)))) (q (q (q (w 0x2b4410f80dd1566 0x17842ef85d10bde 0x25f455a48f18bd6 0x14841ee84890a7a) (w 0x6cc09a80af10ca 0x211c1128ab10f96 0x2b44021886110de 0x17842ef85ef0a82)) (q (w 0xfda520c8f10bd6 0x122402e8a1d943a 0x21444fa85d907ba 0x1dac17e80af0a82) (w 0xcbc425884d118a 0x17442f088f11482 0x169a462c5ef0bd6 0x1b2c36448f18afe))) (q (q (w 0x29061c688c68d93 0x14f2558c02f02cd 0x2902559c3dd0a42 0x126c4624a418bc6) (w 0xe0c2f188c6918b 0x15fc1ee8a66956b 0x894547886095a3 0x2a3e462878b0086)) (q (w 0x2bae3bc82a51175 0xa5c10f8a710765 0x29c654788c50086 0x2aca547c0a50bad) (w 0x2a7437587510e3e 0x218424280af10ca 0x8bc2f085eb05fa 0x1bae16c8043044a)))))))) (q (q (q (q (q (q (q (w 0x71406c80110435 0xa3450b82fd0776 0x29c437582330bc2 0x10c14b821f05b2) (w 0x28bc3c54233918a 0x43c008810c8dd7 0x43e52e8794821b 0x29563ca83dd14a9)) (q (w 0x12143ca85d9021d 0x1e7a087c7910bd6 0x3cc08785df14aa 0x1e241dd81b90efe) (w 0x2b9a087c2970f22 0x1f2442d80e509d2 0x7140dc8a8d0f56 0xecc1dd835f02fa))) (q (q (w 0x213453d82970bd6 0x8cc375810f0666 0x10c114822f044a 0x8aa087c8c5043e) (w 0x148455983cf0bb2 0x8a62a0879507ba 0x2972115c049063d 0x80411085d90df6)) (q (w 0x15042f082290f2a 0x8be542861a8443 0x8ce1ee857f0a7e 0x882375c5f10c0d) (w 0x17842f485eb090a 0xcec197878905b2 0x11fa110c8c5021e 0x1d2c39046fb8912)))) (q (q (q (w 0xcec11087908e43 0xbea087c8c5021e 0x43c110c1db03be 0x23162678518821f) (w 0x29aa52ac3dd08f5 0x1b2c33d4a6b8912 0x89e113846c8cf7 0x20c4538c2970775)) (q (w 0xcbc02184fb12e2 0x29ee0878ad3105e 0xcd40218ad9108d 0x29ee53d832b15a6) (w 0xcec10c822d14d5 0x43c53d8787021e 0x17a2087c10f106e 0x122402182250452))) (q (q (w 0xcd419587890bc2 0x1e4453d810f0672 0x10e53d810f0672 0x18a431285910bfd) (w 0x216210cc911021f 0x1892112c7db01e6 0x8a62ff825b071e 0x2b2c2e985630c09)) (q (w 0x18a2116c3b505fa 0x22b2313c6270b9a 0xb740884629879e 0x9cc0fe411185b2) (w 0x165a017c1db005e 0x15942ca42738aca 0x148e1e485228acb 0x872234c3c708d1))))) (q (q (q (q (w 0x77410d421d83ba 0x158e2b1857a8437 0x7fa0fec1db03f9 0x178446341ff83b6) (w 0xb8e1a482e28af7 0x255a2cac5e10bd1 0x156c2b9459783b6 0x15c62ad85708ae7)) (q (w 0xb5a108c1d50421 0x74c0f942d783ae 0x16362ae858c83e7 0x233a0fac1d303e9) (w 0x17744ff48cf865a 0x255e24389b29223 0x2aca4ffc5e114c1 0x39453b4a618a8a))) (q (q (w 0x28c60798a3094d7 0x286a49ec4871279 0x3ac4944a1b865a 0x96612c8a989253) (w 0x1752368c1b50da1 0xcb446d45d58b9e 0x10c6272843091b7 0x8ca507c493141d)) (q (w 0x152456842338a92 0x29ee2ae8a9e94ef 0x2b824a9c1db12a5 0x74c33e4a858a92) (w 0x18fe31f80068cfb 0x1a31bc637000d 0x194402040078c7a 0x18f634982508083)))) (q (q (q (w 0x942328c69504a1 0x1a7c16b42518d32 0x1a4e36c83fc85af 0xff234ac6db07f9) (w 0x1b841fe46998dbe 0xff637183fc8d3f 0x10da20cc6e50831 0x1d042e544378dce)) (q (w 0x1b6e3a185ca8db3 0x172a36fc7470b95 0x1d5433b45cb8e8a 0x10de3aa84368cef) (w 0x1b6220cc7510831 0x1cec02046d98ea2 0x1b6e3a586da8083 0x19d2333c70f0ccd))) (q (q (w 0x1d3431e46758d96 0x1a4e3a686928c7b 0x194231bc74f0c6d 0x1d3c34a46518e9e) (w 0x19563a486548d2b 0x1a0a33fc7490cfd 0x1cc400346838e92 0x9463988250800f)) (q (w 0x19ba34cc7310d31 0x1c0c31f466f8e06 0x1a7e381869e8c7f 0x19c232bc6bd0cad) (w 0x101400d46718d7a 0xf1e1e3801a880b 0x6a35ec7f10035 0xf2400d43bd877a)))))) (q (q (q (q (q (w 0x1006200801a8793 0x6a204c4090035 0x21ec00d46cb903a 0x1b8e42f801a8dc3) (w 0x6a372c8870035 0x220c00d46e79116 0x1c3e439801a8e07 0x6a398c84b0035)) (q (w 0x21dc00d473b8f1e 0x1d0e41a801a8e83 0x102a00dc7b10035 0x1fd420540198032) (w 0x3e007840a8e8b 0x1d1200ac0150815 0x784291440b900e 0xb8e0ef82e28a47))) (q (q (w 0xef235ec1d10d79 0x7841e443bd8fe6 0xf263f086ca83c3 0x1b8a365c8010dc1) (w 0x203c37246e18fda 0x1b9640986e68dc7 0x1c3a373c80b0e05 0x1fa439847038ff2)) (q (w 0x1cc63c1873a8e1f 0x1d0a39dc7fd0e81 0x1e9400d47418fca 0x1d0e2438a428037) (w 0x298a3a2c54514b9 0x7ac296474783d6 0x1d2e1ab87bc8e93 0x7a416882cf0d55)))) (q (q (q (w 0xc3a3a6c2ef05e6 0xc3a3a7c36701e6 0xe344a847518d6a 0x189414883988eab) (w 0x21023c7c5f91356 0xf3c45747a58afe 0xb640fd82fe8f63 0x260c10a83c68fe3)) (q (w 0xb3452c88e68feb 0x1d02403c3670652 0x2b0240ec1070202 0xeec1da82af0576) (w 0x212e2578508906b 0x68c42fc49913b1 0xc417d48738c62 0x96612c82db10ef))) (q (q (w 0xed453e828904b6 0x59a43dc22d0776 0x11ba441c303005e 0x288423748878176) (w 0xfea4a8c1251117 0x1a4411c4983935a 0x260c50587110a4a 0xa8c31881a310e6)) (q (w 0x11b24d6c45300be 0x9d42b149d98bb2 0x276648d89d89487 0x181c17d841f1485) (w 0x29662e685d10c0a 0x255252ec91b08e5 0x2556305860704e2 0x82e102820b0d55))))) (q (q (q (q (w 0x7f2531c5f90c49 0xbec17e803104ea 0x2a3630586070ba6 0x96616d825905f9) (w 0xabe15d82af04b5 0x14ea15dc0df0c71 0x2a66290857f0412 0xff254fc4d31301)) (q (w 0x2b8a559c44908a2 0x13542834ac18412 0x2b0e16d8ac29597 0x2b462be84cf0c41) (w 0x2b662ad855d0b4d 0x2b860ea81d30461 0x1972573c4b107f9 0x2c401e80fd000e))) (q (q (w 0x4940918237017a 0x3f63488ae10cd2 0x15ce34f872d0ae5 0x2f405880e70c81) (w 0x47a570c1250246 0x1902576c0df0162 0x2bb45708055009e 0x12dc26e83fc80ab)) (q (w 0x154559850d0a16 0x242c2834055892a 0x2b8625884d3153e 0x37c576c2d5061d) (w 0x2bbe258846c81bf 0x12c4578c4d30a0d 0x2bd6257897895e7 0x1f2257bc56b1255)))) (q (q (q (w 0x1f7257cc85b0712 0x2be657c83810706 0x1c1a565c4b11595 0x2bf62838afb8c6a) (w 0x38c5164aff895e 0x2bc0f183009603 0x2124239852b05b2 0x2c0e1df83c310f2)) (q (w 0x2bc2582c0890131 0x6a43d644b38966 0x82429e476d8eda 0xdd426f861a95e3) (w 0x2c2620f8606960f 0x3c00a80190dc1 0x8e429285ac9617 0x2c3602f845307f6))) (q (q (w 0xfea2e3c5c70619 0xc42587c05f079e 0x543724b11840e 0x11c2589c8b9001e) (w 0x15fc29c4b15895e 0x24a58cc521162f 0x1432049c08500f2 0xdc430c445188a2)) (q (w 0xaee07382ba86e3 0x7060e081ab0ec5 0x1aea3b1c67b02d5 0xdde1a0837704a2) (w 0x1aee13d827d0c2d 0x15c258dc3bf08d9 0x156c3498b1d8e52 0x1aea590c265163f))))))) (q (q (q (q (q (q (w 0x171e13d82790b8e 0x298a35dc2650ae1 0x157c2944b23872a 0x2c9e2e4853c964b) (w 0x2ca60ea81d30469 0x2b8a595c03f0a79 0x14e213cc27d04f2 0x7f2596c42d0866)) (q (w 0xf45954b2f8062 0x2cc620886ba9657 0x8d2599c5210a4d 0x2c431c4b3580be) (w 0x174c3034b378dba 0x185259dc3011673 0x149a59ec5610aba 0x15ac3014b3f882e))) (q (q (w 0x2d0e02f83f89683 0x7f2592c55b1649 0x9411a4b458aee 0x6400a86ca968f) (w 0xd7c30c4b49801e 0x2c2e4348b0a9697 0x149a5a6c1e30a59 0x185a5a7c55b0abe)) (q (w 0x163c4d54b518bea 0x2d562bb892a96a7 0x1a6a5abc25904b5 0x225a5acc299053a) (w 0x543814b5b9202 0x2d764498019001e 0x2cba5afc3810765 0x26444fb8b5f14fa)))) (q (q (q (w 0x23e0478096965f 0x269628589a507f5 0x266e1d6899b046d 0x14325afc20306ca) (w 0x17d430c49a7934e 0x2d8e4a2836316c3 0x186a331c6630249 0x1bdc1d64b6591de)) (q (w 0x43e1be810e8def 0xfea5b3c715046d 0x8d25b4c6650da6 0x1484104852b142a) (w 0x2db6104823496d7 0x151c560842f0a79 0x14a25b7c2090a42 0xd7c1d94b7184ca))) (q (q (w 0x2bc57f860a96e7 0x285c17e81fd04ea 0x37a57fc2d913ee 0x285c0fe4b7591ae) (w 0x15dc3024b7793ee 0x1ad43934b7984b6 0x1374269869e96f7 0x2d7e14c8b5e89a7)) (q (w 0x235e09188d70625 0xaec31c8b750245 0x149c5988b0e96eb 0x1abc35888cb0da6) (w 0x1cac34b82d3061a 0x14845b581ed16ea 0x39c1e785530bb2 0x18ec343472b91ae))))) (q (q (q (q (w 0x1a5c11b82d30c77 0x7b45ba81e70e56 0x17641e7855316d6 0x14aa073c8d701ce) (w 0x74c0ec8b29142a 0x22e400c8b1285a7 0x22e607188d68e57 0x186a46bcb650e09)) (q (w 0x232c5a74a158ebe 0x22e61b388b89627 0x14841048b670a79 0x15545034b298a8e) (w 0x246c4658b02940f 0x2c3c36b86cf01fa 0x2bc4c840fd8bb2 0x181c25786428daf))) (q (q (w 0x1ce45864b038bf2 0x1b0c362868b1346 0xaf4158825a8d17 0x1b0e5aa837c8563) (w 0x142a362c16101b1 0x1412192c125064a 0x232c2934b0d8e0e 0x2c0e2ec8b02961f)) (q (w 0x1dd2598c2c70775 0x175a5b2c8a90da2 0x159c2914b758a46 0x159e104899a8a47) (w 0x22ea43bc87705f9 0xa442b2499b8c62 0x2c26584892a96fb 0x19a43868af300a9)))) (q (q (q (w 0x15624a87270e4a 0x44c5bfc4fb0939 0x2625c0c5df0bce 0xe5c3114087810e) (w 0x16bc31140998b22 0x2645bc838f1256 0x213410488b90fa2 0x225c2fc8b5516ee)) (q (w 0x68c3fc8893043e 0x2e042ef805f0932 0x12bc5ad48b990c2 0x218445c8895135a) (w 0x22e644785530932 0x17844d6c49d0bd5 0x13ec089884d16b7 0xda410480e69703))) (q (q (w 0x1fdc2cc8b8116be 0x12640d1889110e2 0x18bc447855300be 0x39e43088b91132) (w 0xeb41b4836d01f9 0x225422982a30d16 0x22e444c862f01ce 0x223c24c805f0aa6)) (q (w 0x27da073c8610346 0x17e45bb860504ea 0x137c1b686f681fb 0x1bde07187d08d17) (w 0xbea45cc6d10ee1 0x17443028877168a 0x225c4d68b458b9a 0x2d7e10f84fb0226)))))) (q (q (q (q (q (w 0x62c0d088b90fa1 0x18ac2ec8afe9173 0x1f4444c848509be 0x2cbc07e85eb02fa) (w 0x87c2f0889710f6 0x39c44787f91126 0x22e257fcb5f112a 0x2c02449c7f91126)) (q (w 0xe2405787d10bb2 0x29f413a83b30606 0x17e44958b090ac6 0x17ac24284af111e) (w 0x15454c48b994b2 0x2a3445c88990c56 0x2bfc42688971126 0x39c5af88950aa2))) (q (q (w 0x1fdc4388891111e 0x2cb42854055843e 0xd94106830c81cf 0xaec10783109127) (w 0x22e634d86970c7e 0x39c21484250a71 0x1636397858c81cf 0x1cbe1e083bf07e9)) (q (w 0xc7254cc4db103d 0x20a257fc20101ba 0x16645744b01968a 0x2c06413849b1602) (w 0x28d2596c5650c45 0x126c09a4b2f8bc6 0x36c008806e96bf 0x2e0e1c183b49703)))) (q (q (q (w 0x2e163f0882710f5 0xc244be8a611045 0x207c4758aa50dd2 0x2e1440a85dd018a) (w 0x205c25784c90f4e 0xd7c5364b8595a6 0x126c4c785ea970f 0x16925c2cb85131f)) (q (w 0x18b42bf86f90e72 0x133c2b5882908f6 0x146430184430b66 0x186a5c4c5410a3e) (w 0xc245304b8b8eba 0x1ba4468897d0902 0x208c1e785d908da 0x12241ee8b89095e))) (q (q (w 0x17bc2e6882d103e 0x206424d85eb130e 0xc265698817170a 0x205424d8b010bd5) (w 0xc240e588190652 0x2a12184cad3102e 0x126c4c34a8587ba 0xc26184882a9603)) (q (w 0x141c5c2c90908fd 0x2e361ee89229713 0x28d41d985b11255 0x2e3e034813a8b63) (w 0x18125c8c8d11181 0xe164f183b5070a 0xe143d383dd0e85 0x20b441585eb0b9a))))) (q (q (q (q (w 0x1f8441381b1130e 0xc2441083291032 0x2e4e4a48817103e 0x16d4414862b11e1) (w 0x20b42a082970ad6 0x17bc4c985cd0c0a 0x1e9c41585eb130e 0x1be448d87391396)) (q (w 0x3cc26d847f0dea 0x207c2438b930f8a 0xca440c83091042 0x17aa478c949102e) (w 0x2e5617e8b938ba2 0x2e5e15384591415 0x18c0d781030271 0x16041ed85389733))) (q (q (w 0x2e762bf861a9737 0x14325cfc36d09be 0x29625d0c5ab1412 0x2e962f58ba3968a) (w 0x23c647888151056 0x11609a80450275 0xf744608ad10a71 0xdfc4aa83ba95a3)) (q (w 0xed40de87e1104e 0x6f41da4ba7837a 0x1adc5b086509753 0x23bc30d8587067a) (w 0x97431585030e0a 0x1f1412d882d09be 0xe041bf83790706 0x2e9c2578ba906be)))) (q (q (q (w 0x1f8441287df104e 0xe7c47884850226 0xc244108453060a 0x26440958ac8867b) (w 0xdfc1bc89cb102a 0x142c383891b0fc2 0x137c2428453030a 0x20b431583810f8a)) (q (w 0x2e0c41646518706 0x140c282862b02fa 0x264409388c68d6f 0x133c5318a3c918f) (w 0x272c48d87070d6e 0x12e42f088c7102a 0x121419e87a70ca2 0xc24410845311e2))) (q (q (w 0xaf44a6433d9056 0x28f426d810f0f8a 0x207c3f08827099e 0x208c1e7891e857b) (w 0x205425c80c508aa 0x71c4c887a70ece 0x27340be812b037a 0x209c2f0881f057a)) (q (w 0x23c419e88290fc2 0xed215ec3091042 0x19460d8833d8712 0x208440f84db0f8a) (w 0xc244108a3d0612 0x231e0798a968d6f 0x247e25c80c5152d 0x208440f80f30bba))))))))) (q (q (q (q (q (q (q (q (w 0x205c47884850612 0x6f43d386b7057a 0x20aa5b0c1b10f8a 0x3cc3e281b110f6) (w 0x11b437488d10df6 0x1f8441385d9079e 0x20a40e38b30974f 0x2cc622a84530ece)) (q (w 0x208a5d4c8d10df5 0x1adc242881f174e 0x2e9e47882bd102e 0x174c25c8aab0f4d) (w 0x2e9c41584af0c0e 0x18625d3c3091042 0x20b42f8862b1382 0x9c4414892b0c0a))) (q (q (w 0x2554257825b0562 0x208a4e0c8270fc2 0x1bd448d846d079e 0xdec3e280f308fe) (w 0xa244aa84af1382 0x2cc41da83bb06be 0x2d8440f85dd1056 0x205c35b8ba7102a)) (q (w 0x20843f08827057a 0xaf647884850612 0x18643ac899d1181 0x17c42fc882d0c5e) (w 0x17641e7864286f7 0x27065c887048d6f 0xf3c32186f51181 0x12bc4118b318bb2)))) (q (q (q (w 0x207c1bd8b618c0e 0x23c424283091042 0x2e9e1af82bd1032 0x205a5d5cb910dd1) (w 0xdb41b487c513fe 0x174c2fc837b105a 0xc24410881f16c2 0xaf440c88f1090a)) (q (w 0xf3c113437b974e 0xf3c3218734844f 0x114c41185a50bb2 0x15f42d788290c62) (w 0x18842b584af0a82 0x177c49586070bd2 0x133c2428a3d0bf2 0x23c4184882106f6))) (q (q (w 0x14aa15ec2bd1032 0x2e2a184c47305d6 0xdee460857f1386 0x176448d88cb0611) (w 0x64426d850a8613 0x23c626d89c10c87 0x14aa4f4c5d913d1 0x4c25b0c6ed0e2e)) (q (w 0x20aa5c5c0d100d2 0xa4437942bd857a 0x234423f881e8523 0xe7c4c88a2e8de7) (w 0xaf43c28337102a 0x246c5198822974f 0x12540d185070e0e 0x2eb615e8785015e))))) (q (q (q (q (w 0xb642f0822b0af5 0x2eb42578a8c8457 0x1e144158337102a 0x142a5d3cba7057a) (w 0x3f44154b85970a 0x20545d3862f105a 0x1e141cf8337145e 0x25f45304ba7857a)) (q (w 0x13dc2528900975b 0xa3c2b2417582ea 0x16c40ba831d175f 0x28d45c18a63087a) (w 0x13ec1c185e31056 0xb220bacba71032 0xecc1458271055e 0x2ec63f08827146a))) (q (q (w 0x245638467011d 0x13340e780d9080e 0x9dc181887b02c2 0xe241be827514fa) (w 0xb6c16e8bb1070e 0x240415e87e1104e 0x23c52182fa811f 0x20ac2fc892b1612)) (q (w 0x16c2047c5df09f6 0xf3c44341cf8d86 0x23c0e7882a870f 0x205c19688150bbe) (w 0x1e143f0882702ea 0x23e5d38819057a 0x5d615e84950f09 0xc7c05080490791)))) (q (q (q (w 0x26fc28340498642 0x119e02d811c8793 0x207a443c0eb08fd 0x141c38288d11182) (w 0x1c1408d86f2937f 0x1e14229850b134a 0xdfc40b46f3857a 0x20541d9825b065a)) (q (w 0x2a342da85770bfa 0x209c415860b0c0e 0x12bc15e87850fc2 0x2c7a4d2cba71032) (w 0x26944144a4384d2 0x1bce2a089bf0de6 0x16141ec8431086d 0xf3c379443191a2))) (q (q (w 0x1bce24e85ee886f 0x10de21b84fb057a 0x11f44d2c9130a71 0x27064e0850a937f) (w 0x14f221bc4371045 0xaf424e4ac79226 0x20525d8c5eb09f6 0x178440b832d168a)) (q (w 0x18ac41588291762 0x20b415e8785086e 0x1b443b3408f811e 0x23c0c587c50342) (w 0x1f8415e878502ea 0x23e5d38819104e 0x177c53141759532 0x189414885fe886f)))))) (q (q (q (q (q (w 0xc7a148c38d0c4e 0x1f141ca822b0436 0x209c148825302ea 0xb6404784cf0fc2) (w 0x20642f08337102a 0x5d615e8785145e 0x1514148c3cf12cd 0x28f2313c5d90a42)) (q (w 0x23a0bac08f02ea 0x298c4154a3d947a 0x207c26d87c50712 0x177c0ba808f099e) (w 0x1244c8408f947a 0x2a12024c2d910ee 0x2344240417580b6 0x17e40e78abe947b))) (q (q (w 0x177c3f088271056 0x2a660478821130e 0x29f41ce81b90775 0x4721cec25304aa) (w 0x1d9c3d3805b0176 0x1e140be81cd038a 0x2d160478821057a 0x1bec37e866910f6)) (q (w 0xe7447e87c509d2 0x20b424287e1104e 0x207c07583051532 0xaf43c2808f1042) (w 0x197c2748ba8873b 0x20840dc8b450f8a 0xe74415408f811e 0x1e14075808f076a)))) (q (q (q (w 0x20b440f8485057a 0x23c1dd439d9532 0xde43e2859701ca 0x17844fb80490702) (w 0x209c40f839d102e 0x2a6441682bd0f0a 0x9d456e4049890a 0x181c30585cd0bfa)) (q (w 0x1244a4439d93ee 0x20b4075808e904f 0x205c40f848b1532 0x23e15e8785104e) (w 0x23c1dd826d03f9 0x17ac2e8887705f6 0x2abc23940498092 0xfdc08d8480811f))) (q (q (w 0xc2436786f50237 0x208c1e7852107ba 0x205440f84850a82 0x17a415e87850092) (w 0x205419688170bc2 0xc2615e87850092 0x1bb446886d30235 0x20d208dc4730dd2)) (q (w 0xc242f54827839a 0x205419688170bc2 0x12615e87850092 0x4644d881e30e89) (w 0x17641e7811b015e 0x143c4d5411987ba 0x464411411b9202 0x121440f85950a82))))) (q (q (q (q (w 0x205451785e10bd6 0x1e140248819066e 0x125c1c34049857a 0xaf62498a328233) (w 0xc2629085430a51 0xc321c3c4a108e1 0x1202287c1d503ae 0x16c3b7483581d6)) (q (w 0x70e0be81c30246 0xeec1da83450b2d 0x222e445811e8b2f 0x47a4ccc06b1331) (w 0x68c08f4a338172 0x15042f44a998662 0x12ac303888495bb 0x177423944ab894e))) (q (q (w 0x191c2414b45817e 0x2bc440d4ba789d2 0xfd422988810aae 0xf0c1df83c10a82) (w 0x17a45d4c7230da6 0x12e40ce89da9763 0x2ed60d985189767 0x2ede1e0848b1069)) (q (w 0x141a5dac49b1769 0x136431784b9033a 0x25741794bb9890e 0x2ef646889b29777) (w 0x3cc26d81851711 0x2f0607187cc977f 0x23ca5e1c4650a35 0x1d8c37e48f38782)))) (q (q (q (w 0x6fc0d9814c8ec7 0x3cc1e08ba6978b 0xf043b18482974f 0x6400783bc8ec7) (w 0x106c5e4c45b178f 0x3141794bcb90fe 0x2f3e1618992979b 0x2bc25e8c1450f5d)) (q (w 0x2f22578c3c30782 0x165c1814bc988be 0x2f4e2fc898a8b2f 0x1f323a8c7510df9) (w 0x13d40074bd197a2 0x95412b82291612 0x21fc3f98151029a 0x1d8a5eac5f90bbe))) (q (q (w 0x4ea5ebc0f309b6 0x1a941d44bd982e2 0x3141ab85dd08ea 0x20ca23ac3bf0652) (w 0x11d623a86a590ee 0x67444483690c5e 0x21743d78bd50972 0x7d42a2853897b7)) (q (w 0x2fc48889510446 0x1a5c32e867f01f2 0x171c26f861104a2 0xc3c2fa850706aa) (w 0x1c1c1d483ad1376 0x19344be88ef0e7e 0x1ba448d86c90d6a 0xf044ed846d0de2))))))) (q (q (q (q (q (q (w 0xc000887d0fde 0xda41e183bf000a 0x62ee8329059a 0x6000848710e1) (w 0x21c437488d112ad 0xefc1e0848508da 0xc5ec81328007 0x1e343b780d100d2)) (q (w 0x6440d181a50f9a 0x20cc2ee800102fa 0x65ed885d10ee 0x11b4374897d15e1) (w 0xe2a083bf090e 0x21e41e183bf1379 0xefc23686ed0e2e 0x1bb2002c5410bba))) (q (q (w 0x17ac242846d1762 0x1a942ef83bf0bba 0x184651388708b8f 0x42e3c5c71111) (w 0x431785c68003 0x17c439f400190ba 0x1ba430385c78786 0x255c43846a588e6)) (q (w 0x17e444486d90dea 0xf0c1e086070be2 0x1fbe42485dd059a 0x20ca43ec5f90131) (w 0x425788770fde 0x642484ab077a 0x147c278841d001d 0x254624d8bb50fdf)))) (q (q (q (w 0xc023f7c7ef0a31 0x11cc41980af1562 0x246c18785c3059a 0x2edc37e86f50d6a) (w 0x1fbc242887101d6 0x6b44a8878d0662 0x22242fe836902a6 0x1324480860b0c0e)) (q (w 0x222a3f7c3bf10fe 0x3ac19881950176 0x121424d88710f1a 0x66423a488b877e) (w 0x1174440876f0c5a 0x13c41b4851d1796 0x184223ac4af1116 0x6cc3c683310176))) (q (q (w 0x1314007847502fa 0x2f541a588890c0e 0x1fbc3d78151029a 0x21fc1e0800110ea) (w 0x21741de84ab1092 0x206c2ec80028003 0x23242f4887110f2 0x262c43a8607095e)) (q (w 0xd240a885d10ba6 0x12ac424800105c6 0x57c2cb4001877a 0x174c171860701ae) (w 0x17a424280048007 0xe1440d85cd0bd6 0xed41a2815313ca 0x21fc3f984af02be))))) (q (q (q (q (w 0xed41448954800b 0x17f40a981ab13c6 0x21fc3f980050c0e 0xb8e3748472800b) (w 0xefc2ee80bf0b8e 0x144194349859a 0x12ac43f800310ee 0x1472001c001077a)) (q (w 0x2a44266400588ba 0x193438d43bd883e 0x181c1de860488eb 0x5440a6834b068a) (w 0x625580010006 0x20ca001c3c10c21 0xc19683bd85fa 0xed2001c0bb02fe))) (q (q (w 0x1334001878d0396 0x52c0a487cd0f5e 0x107c05480a3068a 0x126c0e581348007) (w 0xeec144897a8293 0x52e43f87f3076a 0x57c0a781b90999 0x12020a5c41f0296)) (q (w 0xc0a5414f8782 0x1812001c6070c0a 0xef20a5c607083e 0x13d4312415f8652) (w 0xd9c44487cd0bbe 0x2dd22cbc35f06d2 0x21fc31788890bbe 0x177c29185d68b8f)))) (q (q (q (w 0x18461e089db1112 0x1fbe0c8819d17a1 0x2ac24385c70c22 0x12055c4af0152) (w 0x6643e6876f09e2 0x289a002c17d0306 0x19cc0ad41838176 0xd5c2ee80c505e6)) (q (w 0x1417e8833059a 0x2ac43a84c90f5e 0x2a40af813d095e 0x181a002c6070146) (w 0x1f340a280ab899a 0x4f443a87ef17ae 0x21fc0a580190b2e 0x132444587ae82b7))) (q (q (w 0x140ad8607095e 0x2174438814b0032 0xbca001c87f0006 0x1774062873f0d42) (w 0xef41e182cd06ae 0x126c28f400582be 0x22043b7878d08ca 0x18b40be818d0312)) (q (w 0x3cc2748ba70ec6 0x1ebc0a284c90f9a 0x2a40af813d000a 0x4f643883690146) (w 0x22243e68ba710e1 0x51400287ae8297 0x4f443a862f0296 0x2a4051815f06d2)))))) (q (q (q (q (q (w 0x1d0c41940059112 0xd2209ec3c105fa 0x21d40a4878d0916 0x20cc2fc8889027a) (w 0x29c3d7887105fa 0x17c42fc800510ba 0xc3a002c0a30152 0xb34071813d865a)) (q (w 0x1bd42ee86d88297 0x21c407984e90906 0xb3400281450f9a 0x17e444482fd1066) (w 0xf0c1e080030be2 0x4c2001c0a90146 0x8e2002c1af00da 0xc00040a38d12))) (q (q (w 0x2bc2000c4ab1092 0x1fcc10c40038a9a 0xa841d640a990fe 0x57e2a2887882b7) (w 0x18920c6c87f1791 0x17ba0ccc34b068a 0x26940a742198936 0x21c407584910afe)) (q (w 0x120a0a7c3c30782 0x52a1a4c3c101d6 0x2fc487414b86ea 0xefc2428871176e) (w 0x600088848697 0xefc1e084931401 0x12ae0df8518877b 0x165e29388cd0b49)))) (q (q (q (w 0xefc1a58abb1065 0x1bd448d8885090a 0x21d424d878d176e 0x171e1df8b448697) (w 0xd2e1a585d910f1 0x145a308c87f15d1 0x11ec2578443099e 0x277c4e1846d07ea)) (q (w 0x2bc438f87251236 0x17642f785571036 0xefc1e084890c22 0x21d41a588790a8a) (w 0xefc05786a48c23 0x19ce41985dd059a 0x133c3c68bb50f99 0xf0423d8bb711ea))) (q (q (w 0x6fc09d46a58912 0x31440d87af00ce 0x171c23980030f1a 0x1bd437c891b0e46) (w 0xd2c1df86730d4a 0x20cc2ee848910ea 0x2f140bd46738c22 0x2a945db80dd0f1a)) (q (w 0xd1406284f111a2 0x1ebc00a86e90116 0x131458d814d02a2 0x19cc25784a70992) (w 0x184441984890bba 0x221443a801110fe 0x2df4312408b90e2 0x265a0a6c5df0c42))))) (q (q (q (q (w 0x22c00041518d6a 0x123c41a408b9092 0x9bc054417b8782 0x6bc04a809b0332) (w 0x1dbc44085df010a 0x133c3e6878d1112 0x110c22a8453009a 0x2304479817b1366)) (q (w 0x277c4e183f507ee 0xf042a680030e4a 0x295a04ac48d077e 0x1dbc44082c5010a) (w 0x19c221845508a6 0x2b442fc88848137 0xfd436680a992fa 0x22242ef809b15ba))) (q (q (w 0x5ec4d987cd0f1a 0xf0c1df83c111e6 0xb142dd409b891a 0x114c2be876f1102) (w 0xfd429c844308aa 0x57c1e183bf0782 0x1b4c3918ba902bf 0x25440d809b0df2)) (q (w 0x21244388001091a 0xb3436c40018116 0x6b45e081c28117 0x26e0c483a8812b) (w 0x1f320bdc0150319 0x20d4479878d0366 0x545e3418d8782 0x116c43f817a8333)))) (q (q (q (w 0x120a0e1c41b02f7 0x13c443887cd01e6 0x662137c4cf0782 0x9bc28e419990fe) (w 0x11ca0e1c1c30332 0x1314442426f9776 0x13e2247c517068b 0x100c1ff851f0366)) (q (w 0x129e1a2848f130e 0x145e1a480eb0ea1 0x13e2308c9871111 0x21c227cc1b9130e) (w 0x19ce26783690a2e 0x21c43e683670a2d 0x2174339888909e6 0x147a27cc4cf09f2))) (q (q (w 0x100c1ff84f9068a 0x2c6a1a2c4a70f1a 0x1eba201c4af0916 0xf042458183012a) (w 0x246c201851f02fa 0xd2437e86f50cd2 0x170c43884a70f1a 0x220204ac4cf068a)) (q (w 0x15044448557029e 0xccc2f789871036 0x123c253878d012a 0x2c5c44440959092) (w 0xf042a085eb0bbe 0xc3a0c1c97d0786 0x60c2f7434586d2 0x115c31685aa8307)))))))) (q (q (q (q (q (q (q (w 0x72c3b7885d054e 0x13c43e643498392 0x1294241819901e6 0xd2428e851f099e) (w 0x270c438814f0f1a 0x18442bf85390e4a 0x25442483c30782 0x17bc2a081830e66)) (q (w 0x6cc248878c829f 0x13b40e14183831a 0x1f340c1851d0a3e 0x261c4388889139e) (w 0xc39287231386 0x22042f785571036 0x25442483c1029e 0xc4a085a8812b))) (q (q (w 0x1dbc2aa82a50afe 0x6640bd845d1102 0x212430184ad0ad6 0x2d9a000c4430002) (w 0x1554152800300ba 0x5ec22e88810ede 0x82400084c10332 0x17342e785df1112)) (q (w 0x25442488850bd6 0x82418940018086 0x120c37e86b5029f 0x1f34079837502f7) (w 0x66427584ed1112 0x4267843910e2 0x25442483c10086 0x277c244872e8003)))) (q (q (q (w 0xf042a485390e4a 0x22242bf88710786 0x155c44081838bbe 0x440d85eb0bde) (w 0x17aa000c0950886 0x117c44084430306 0x2c5a000c0950002 0xf042ef88890a92)) (q (w 0xd2c43840958786 0x642484fb0002 0x150400083bd10e9 0x177c05441838da6) (w 0x26cc39788890d9a 0x1be42298871091a 0xf0c1e085410306 0x17a2054c00110ea))) (q (q (w 0x256054897d012a 0x25436685490e5d 0x443a8453091a 0x2a615185aa812b) (w 0x285204ac09510e1 0x243430d41838d6a 0xda43178646831b 0x1364460419989b2)) (q (w 0x261c43888890387 0x206c00187251386 0x21d442485ef0aae 0xd2604a88810002) (w 0x27a44ef84fd0e5d 0x1bb437c87251182 0x15045d4800310f2 0x121400088750bd2))))) (q (q (q (q (w 0xd2e424834910e2 0x206c1dec5570bd1 0x25604a88810696 0x1c8c001815f1035) (w 0x22244d986f90da6 0x21c404a85df0bca 0x21241e08349090a 0x1bd2000c00110ea)) (q (w 0x6741d44003961e 0x7240578130812b 0x80448b87cc82bf 0xd2644484db01ba) (w 0xd2e29384af1681 0x22142fc85d91636 0x1c4c37483c3077e 0x120e17486d88807))) (q (q (w 0x26c430188330be2 0x2bc442856b03c6 0x11cc293852b095e 0xf0c1df85d91636) (w 0x22244d986f50002 0xf0437487130806 0x12041a4853c8807 0x23444be89b308f6)) (q (w 0x41e183c10806 0xd2643c84870a8a 0x21c2201c3830639 0x2b4c00043498692) (w 0x2d4a1a4c34910ea 0xf0458b448f89de 0x122444b44a78786 0x13ae05f88dc895b)))) (q (q (q (w 0x24d2277c38f1585 0x88c1fb44f98552 0xff227eca6107ba 0x279a28bc4170942) (w 0x18ac42f45e58c56 0x14f414082108c23 0x15245cd46478a72 0x170e2e1830e8ce7)) (q (w 0x1a9605b80c70c81 0x3c00a80190e61 0xe34597472f8f32 0x1d8e46888868e63) (w 0x1dbe18181610775 0x142a3d7c17f1465 0x7d23f7c455031e 0x18fc33f80f51622))) (q (q (w 0x159233fc69b0d2e 0x192a149c293087e 0x7542ef881107ba 0x2bc0d78130887f) (w 0x1d3c23980dd0f82 0x1d9435a896d0622 0x13402e871b0e32 0xf3c2ec82d30a56)) (q (w 0x75c0ea85410ffe 0x10fc2f481d903a6 0x121424d87fb0fee 0x1d964e1883485a7) (w 0xf7424d86b30f02 0x10fc40887fb132e 0x12140eb81d50bbe 0x1acc4e186fa887f)))))) (q (q (q (q (q (w 0x212647380f30df7 0x13642e589c308fd 0x172e0ec81d7090e 0xf74530891308f9) (w 0x2bc2578a9690bf 0x17c440689910c0e 0x172e24a84d90b96 0x17c436d87590c31)) (q (w 0x20344fb82750c12 0x68c3178afd095e 0xe0412d80af0fd6 0x1f041af838b1322) (w 0x374072857b051a 0x75c2ec84950b96 0x17840ec880303a2 0x12563ff87f709b2))) (q (q (w 0x13a43ff849110bd 0x75408387810fee 0x75442f45cb81ba 0x12142f546db89d2) (w 0x1fdc3ff86db10bf 0x217a36dc0dd0bc2 0x1b6c408487f8bc2 0xa341c883930f82)) (q (w 0x172c3e046db8bc2 0xbf405086bd0212 0x3f22e5ca1705b2 0x200c17d838d03ee) (w 0x2a3a443c2d903a2 0x1af42918347868e 0x7440fb821504b6 0x22262f082d91006)))) (q (q (q (w 0x20442e583230436 0x285c17e85e1110e 0x222e16c86db05f6 0xeec1ce812b0d89) (w 0x178440181d10bd6 0x233616c82fd142e 0xbf4473ca1701b1 0x13643fb48f385b2)) (q (w 0x17642f5848515fa 0x1fec317819d0972 0x2bc3d188f315a6 0x4446687eb0ffe) (w 0x22245ab826d1116 0x178440885cb0646 0x1b6c17e8a1705f6 0x221c16c81d11006))) (q (q (w 0x1fec264839c8db7 0x1b6c0698781092a 0xbf444388110b96 0xe7616c81d11006) (w 0x8ac0508a170d79 0xb6417e839d0af6 0x1256346853c873b 0x7640ea83dd0a79)) (q (w 0xe761ce880c8b97 0x74c346c3cf0a55 0x3543f841d983b2 0x854053810a8d7b) (w 0x1b6e2a085ca814f 0x15043ff85d903b1 0x1b6e36d871f1196 0x18123f8c7f70bde))))) (q (q (q (q (w 0x1fc2443c4c50ac6 0x3ac18847f18936 0x12443b287249113 0x1ffc3fb8a6107ba) (w 0x1f9c0ea87f10f02 0x277c2a74765873a 0x29841ee84530e4a 0x155c3ff8809091a)) (q (w 0x1fdc3b287fb03aa 0x1c8c53087fe8fe3 0x13641ee847b0df2 0x17bc2ef84851022) (w 0x7543fb87f10bd2 0x255a3f8c7650ff6 0xf742e587251386 0x277423f48098a9a))) (q (q (w 0x204440487f69117 0x1d943fd85e90bbe 0x2cd2404c7f10fbe 0x3ac18886b10c8a) (w 0x74c0eb81d50666 0x20242a087f10fbe 0x172a466c39d0fce 0x20242a086b10e46)) (q (w 0x177c16985ea8b97 0x75c0ea89971022 0x20260d883b485a7 0xd7c3e082d30fd6) (w 0x172c188850f01e6 0x1fc43ef81d703aa 0x23343c0839d0fce 0x7440d88a7e85a7)))) (q (q (q (w 0xa2c5ab450f9006 0x29f42fc85df0c46 0xd7c1ba83b31022 0x143c3e0880303a2) (w 0x1f9c169832f0fd6 0x1e043f887df073a 0x1bec18a428b919a 0x1f0407984db0516)) (q (w 0xb4c19787eb0a1e 0x75c0ea88cd0f02 0x1d943fd839d0fce 0xa2e3fb87f10fbe) (w 0x1432117c22f0a75 0x64c09242d388aa 0xa2e145880c862b 0x4c21cec3831319))) (q (q (w 0x2222287c10700ce 0x1f8c0eb81d5065a 0x25fc0ec45cb8516 0x15040ea87ff14c2) (w 0x244448a85ca83b3 0x74e14587e303a6 0x108621082770ac5 0x17a2228c4b708a1)) (q (w 0x27a22e5c5e10db6 0xa5c1d946fb92ca 0x1e8c0d883848ecb 0xf7453287430f82) (w 0x177c408849b0ff6 0x1b6c2f485ef0b9a 0x200c0e881d703aa 0x1e04406828b0fc6))))))) (q (q (q (q (q (q (w 0x7462e587e703a6 0x1b6c2f4843f0bdd 0x1fac14587e30652 0x16543f341d183a2) (w 0x1f8c2ee81d903a2 0x29ba0e8c4890516 0x10e428f41d38556 0x75e2f986d883ab)) (q (w 0x9ca0ecc06b0275 0x9ce2dc85bd0876 0x264a145c04d0469 0x119428e4385852e) (w 0x7443fb44398392 0xd261a4878c83a3 0x177c312443f8b8e 0x145e2ad85168b73))) (q (q (w 0x1d222e3c5431631 0x18b45cf45cb8bb6 0x1d262fc8b088db7 0x1d12275c32d09d5) (w 0x177452e47458912 0x15ce2ad85728f03 0x29da345c1910d15 0x176c3a3478d8912)) (q (w 0x1e8e2a38b6a8e8f 0x10c21bdc62b06f5 0x13645c2443189ca 0x1f7e2a38ac08f83) (w 0x1a2a3a2c5d90e89 0x13641bd468b8c5e 0x10c6223843086f7 0x27da3e0c62f0f81)))) (q (q (q (w 0x4436247e383ee 0x2b9c23646c58012 0x112c22280530d4a 0x1f9e0e883f507ee) (w 0x1fae25884b707f9 0x14840f585db0a55 0x120e24184728fe3 0xd0404f8b2b0d55)) (q (w 0x8c417a82f104f6 0x1a4432689b90622 0x74410482cd0d6a 0x8c413082f084f7) (w 0xb34348864d04f6 0x18ec118427b8412 0x8242a382790506 0x27c31f42798fbe))) (q (q (w 0x14ac18880271656 0x256446588d505ea 0xb342ed86890d0e 0x7ac29083050002) (w 0xa0e0e882090a8e 0x193413d801f05e9 0x9ee1828001059a 0x14a420a859f0d75)) (q (w 0x8c413d871b0a56 0x18f43948283046a 0x8242a385db0d36 0x7ac16682790a42) (w 0x9e60e887df0aba 0x1b7a141c415163d 0x99413c82830bee 0x1c6c29585290b3e))))) (q (q (q (q (w 0xc1400085db04f6 0x8c43ef855d16de 0x14841048547046a 0xa0e545846c84f7) (w 0x8a21a0c489079e 0x1f2c2ef8b5510fa 0x133c26c84db10de 0xc422cfc8690fda)) (q (w 0x176443245f78412 0x1e2c0758a970c77 0x17342f4463d908e 0x6b40a946ab8c0e) (w 0x7f40b281670016 0x126c5ca4153805e 0x1eb2394c8630d77 0x2ec55187f78992))) (q (q (w 0x2bc43187290f16 0x17ec26186068e53 0x17341de8a8c8ff7 0x298443047ff8c0e) (w 0x219440c88470412 0x78c5b0846e9007 0x200c4c889f7015e 0x176424989d90e3e)) (q (w 0x155c43289d30a42 0x167c31e48038a82 0x24cc43080af01a6 0x16542f485ef090a) (w 0x12bc26488631006 0x2154530459f8ffe 0x13f627e852a8c7b 0x1bb44be86d30e2e)))) (q (q (q (w 0x148424489e90dd2 0x200e43087ff8bb2 0x155c40c8541095e 0x14e2406c86513a6) (w 0xf6c2fc886f0b12 0x79c2b58b1f0c06 0x1c5c391852b0a4e 0x2182408c52110ba)) (q (w 0x20443768a9d0912 0x12d425c84bd0e52 0x274c2ec880d1006 0x15042cf87ad0b32) (w 0x1ca643285571032 0x200e37a891b1539 0x121443083dd106a 0x1ca42ca88470bde))) (q (q (w 0x1e2c2cf87ad0176 0x4844718834901b 0x2046075805f07ba 0x1bd448d89e910c9) (w 0x218c1ee84b91366 0x177c242849b10de 0x20342f485ef10c2 0x167e2cf87ad0e52)) (q (w 0xf7424880e10901 0x20362ab85948e53 0x176c17a84750a55 0x21a62f18b2288eb) (w 0x2a92444c8e5023d 0x280c29d48cd81d6 0x14e61ee853891c7 0x3ac09048e58a42)))))) (q (q (q (q (w 0x22a64548b4891e7 0x123c48084c1098a 0x4400480da891f 0x24d61ee8480922b) (w 0x254607682d50621 0x74431986590191 0x196606a8b8e8193 0x25ee26f84db1131)) (q (w 0x25ec3e884d90fb9 0x25fe0798a7492f7 0x3220eac1d50a31 0x26ee07580ed01ea) (w 0x15ca4dec3891535 0x273e2d285ab04ca 0x3e2486c90d1501 0x3e6187830d007a))) (q (q (w 0x251249fc93f0c35 0x14ac29484150ade 0x138430a441583a2 0x62409149dd8be6) (w 0x103c28349e581ca 0x74403949e78a16 0x28060e88a7a80e7 0x82a3a6c1d10e99)) (q (w 0x744319420b83a2 0x1e0e880068c67 0x190231bc1d10c6d 0x74431c464183a2) (w 0x18fe0e8863e8c73 0x1a7234dc1d10d35 0x74434b469d83a2 0x9460e882508d2f)))) (q (q (q (w 0x2512501c1d116c5 0x7445ac494583a2 0x28ce0e88b36942b 0xaea1bbc1d106ed) (w 0x74445c42bb83a2 0x1a960e886a49173 0x26a0e8c1d10cfd 0x155c2dd409b86da)) (q (w 0x168446088950cff 0xa5c2be850b0886 0x1a743f5850894af 0x18bc14f85a10b0a) (w 0x295a284c27d0aba 0x1c3436083ab0926 0x1a84354895911a2 0x18bc26f861b0322))) (q (q (w 0x1fac57e45a186da 0xd242df81910b12 0x157413e869d066e 0x137c30c85f50c36) (w 0x97c249836d0c5e 0xcd402485a105ee 0x16fc50f819113ae 0xdb431784df0c32)) (w 0x14af 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,103669669163025493486485572),(2,6235715653377287422097),(3,1805979735667294212),(7,1053962173398220933),(9,89620802109591),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,11275640973),(32,128450951049373550557331463),(33,15099961385),(34,972865490711117959),(36,11274756136),(42,6678158251129471049753),(44,693273020434064477219409018897),(57,3166850113202627131669033295454382120826470417),(67,62870636662092569238446220),(69,15385134060406556778549),(71,287234733948715503540240941076),(73,435807185773826451725500874887),(74,792320314347832162433349648413),(76,9408965512754818834591),(77,792320315454636805756142477337),(81,125732122414916735919751176),(83,55314591999054208163840151),(84,911162558709727164256689332265),(85,9335178524363809456284),(100,163423802254450952530827460612),(111,11437260579666835742739),(115,7261974186584418511328205823664160),(123,118476722705714804257079302),(124,51513223559479732412972876681357492242),(126,1148557005482795176),(134,100066162573463),(135,631423777865834847792350462114),(136,815249949449183366),(140,1531279404817424409),(141,9408979023553500029145),(158,93694038664126020943290390),(159,99135754527527676150095889),(160,3137893),(164,1013416029299327124),(165,11437553313092724842521),(166,1148555360040894670),(167,11437260579666835873814),(168,130870905739043096184111142),(169,4564086920332231545213303087407252),(173,792320313167227027617246085137),(175,8301723966385389895701),(186,316951037621190640108017229841),(187,57429843203460139597349006),(188,107901352276055761768742960),(189,232759024105051534151836311574),(193,11474451344426015637566),(198,2596462899286431431994423353262112),(204,849265253923603832262216835094),(224,869283249304879120),(225,188025011970135),(231,77078356160951922109980834),(232,231979223440663917566649083371293077455485437705601028),(233,62870599741582824055120008),(234,1013430876934627488),(235,15385156578404693925938),(236,7969754636150751002757),(240,124804368744580),(249,10773132750418941878276),(250,10773348923201055662084),(254,94569275629700),(255,98967590576260),(261,262463237744544753136515039236),(264,10846928735012546469894),(268,15571099801),(269,95668787273862),(270,100067236438150),(272,1482915),(274,1135007172259405847),(275,35062833733974060088098852),(276,631423777607526361175199858847),(277,104465887043719),(278,9334921795541790883988),(279,316951037510582239310199111718),(281,38690312209621296595058726),(296,1806001728584532012),(300,12550840488),(311,287228687991267186410464362516),(313,9372031486712591286446),(316,886395595645352090584001904681),(317,7261835529137998185228618292338724),(321,35062686105971127252189192),(325,89465565527763905669283876),(326,1107986125795221654),(328,35062686146509021993271316),(329,16108085391),(343,8633945523490613641361),(344,8892384591956164354210),(349,14647012062339038109700),(350,1531279405153484820),(361,106390194929469984315015185),(363,14757656497436332810258),(369,1855546824057192468),(375,11363464596172608667668),(380,16576921686),(388,13134604260167631282212),(394,693273020434010430175254290440),(398,104465886920854),(402,21269615559049534883906320337264082952),(414,140200685863071),(416,35062686146505723391639560),(418,93696436785893249061896214),(419,74357276694911356073320595),(420,548888),(421,7221164292122016912313637610954820),(440,115457138711704185023717407),(443,311992928795602618697247981598),(445,572019281593294910),(446,9408893426020367302818),(450,106113409425457),(451,12544308439912180023316),(454,9408893424920318804130),(462,9408924951217222000800),(478,16510754985),(482,1630342),(483,950348591616016516),(484,2596462902913208890840510437507104),(498,3023177),(510,15053020595190753755202),(512,923326993851793540),(513,1148524020133838998),(514,932334193106534532),(516,986377388634980484),(517,119860593524899),(522,32519705027659348935003224510071125509804759826468),(524,126034501605920164077404172),(528,16108069005),(536,15237582624165078949967),(539,140204712902846),(540,8892344075504449691793),(543,186922882850869),(552,106390195001530327132381216),(563,84628054144109948558278673),(564,14631461010),(570,2109620692288900960889202582781972),(571,2596435660676373745414097042931732),(577,8458606640825978209645372193021989),(583,9408979023553701355620),(586,31435687268183406276821014),(595,1612358493171155011),(597,8302034753247350333593),(598,2064473),(601,871548477969045275582340005917),(617,122408425186410819356295234),(629,10330568524685056933913),(631,9408965480315199152285),(636,8633945523490613698722),(638,487343506729513891958556758219345277517865),(644,479138676411301579317193318342006902497312),(647,6752269527285920596103),(651,15053034108739421585474),(657,227),(668,1612349146718290007),(679,12101573074642602164294),(689,131957301805228),(690,131957436039342),(691,21269757464108379263771526593719304200),(692,235),(696,1639371844329504812),(697,32946918338680239438708780),(701,104465887043734),(710,14462814868921438027822),(714,1900727),(715,21270000971880375883730585089565392964),(719,1139543209762267200),(720,945879585769167267523857973279),(728,9408979023553701093566),(731,1085498367919587409),(732,140204511576254),(737,11437508280944943357974),(739,1612358493171130438),(741,107598382910851808959569961),(746,7785350250207089180806),(754,871548175221081539510446325777),(763,11437233557518980292630),(767,1148555905367113890),(776,106390158108042179981344793),(787,55531243077652),(788,2064453),(793,1751936540138848260),(794,1878064822462644244),(795,1769950938648330244),(796,1787965337157812228),(797,12885860416),(798,187473511243814),(799,1823994134176776196),(800,1842008532686258180),(801,871548476862200096563560718367),(802,3481897),(803,886453928013438110653714071558),(804,28413003779744716084813846),(805,2576106206630961587893010451324966),(806,3547445),(807,12581251468754810495046),(808,140200685854873),(810,3252489),(811,3350799),(812,7969808679346279424133),(817,97019543903250137147932680),(819,3514649),(820,3547417),(823,3318043),(824,3350811),(825,196820165476431),(826,3547421),(827,3383583),(828,250092300902420468911854297110),(829,3547423),(830,231981141728482844655400983932343267865469223761395716),(831,1085498366040080553),(833,3252519),(837,38387453493345594139607071),(838,13134604255219359170596),(840,3547433),(841,14352044320389790793794),(842,14499618272979467206722),(843,1783483730447679532),(844,14794766178158820032578),(845,1819512527466643500),(846,1842030525603495980),(847,14942340130748496445506),(849,2531609),(850,1842008535035191302),(853,16980443356),(854,2548009),(858,3547447),(859,229254953140312),(861,123707206082708),(862,824258248953766021),(865,77078356138430072930951330),(866,995384038536683655),(868,3547457),(869,80273342496868),(872,1053948426549715089),(873,3481929),(874,2941257),(875,12282404885),(876,1878068122608222258),(877,14093884491595690549279),(878,14610298737421724516418),(879,1945622117018779698),(880,864771401797632064),(881,138548264091780),(882,1143994578694602878),(883,1080944183911415920),(885,16980344955),(887,1391676062706466836),(889,15571091608),(891,711616023815725079),(893,196269604307032),(897,80273342496854),(902,3514721),(903,819735405523927094),(906,2941225),(907,3481957),(910,9371765743541136334889),(912,3449191),(913,3481959),(916,188022327025683),(917,1144034165945630846),(919,981897982155882520),(920,77078356124919273377595554),(923,124524082295756912652320816),(924,3481969),(925,1008886589873487968),(927,1860053724098740274),(928,810728206269186100),(929,4685909891719534911517),(930,55531175968790),(931,7221300422609028972431230869250068),(932,17114833101),(933,1134992872366907445),(934,3434472669205577010997255577311419464090288134),(935,93694961046367352297766943),(936,12654745688531666354198),(937,3137877),(938,77077654900915705845399702),(945,15237433991633413005337),(946,12953567281),(950,7084274891259944075280),(951,8154330174825319137437),(960,1878049427688955924),(966,572019280921804822),(967,631425893670432554441829171358),(977,287232617000162919006211440648),(978,1080962875139153972),(983,693273020434118519865450110998),(984,17046683717),(992,314466089676631058707153944598),(993,711649014467035166),(999,689133764974657566),(1007,1612349146516611113),(1009,100617462063273),(1011,31060567273402878665893897481685491627932558630933),(1013,15053020599040051101762),(1015,106390194929471083826634769),(1016,13134550210372348321833),(1018,63777589254200074196631684),(1019,9335065932722111774748),(1021,16980336797),(1023,3837377681477325062185),(1025,1544840231210450964),(1027,287228385649131817761157406740),(1028,106115624067225),(1030,16174735529),(1032,26599578017222485759696916),(1038,6752319063033396625460),(1043,8634089642527382847633),(1050,12617969311017995788313),(1055,972865490711134341),(1060,28412966773666577981546527),(1061,106393626163482031922216992),(1066,2941269),(1071,2015321),(1076,1148557008100057247),(1081,12987016787981905698841),(1083,12148162693),(1085,76473192036146036530757792),(1086,9408979023553700946079),(1087,1499225),(1089,8117382636334472208532),(1091,9335178533160372379820),(1092,232759326963668701521337565204),(1093,232759326963668714167399137302),(1097,11437274090465718059055),(1108,119860593524836),(1114,102266259734690),(1116,3456759796463128548495021526298933375638061060),(1120,188022998679639),(1121,1540284404780949583),(1122,1013430876934242399),(1123,287230502265566441724415565844),(1124,99517144998021),(1125,3416421),(1126,4280059004098781061140),(1127,1387141674270367769),(1128,3383639),(1129,2810185),(1130,3383607),(1131,13023977846617617973310),(1132,1785005566613209239622736215719956),(1133,26598655675514100539138070),(1134,84628017358724685541613588),(1135,14093884496544566616126),(1136,631424986680919938290595250334),(1137,886458763938104515254779568166),(1138,1612349146718314583),(1139,6752323568282358685842),(1140,1062970470419120180),(1141,1531287651155107860),(1142,257518127749439373908791050262),(1143,3383679),(1144,38689205292383034577264671),(1145,693273021577830176428195479560),(1146,1540278906014588959),(1147,316951036698848919079554048031),(1148,1134995623226376222),(1149,8302007698110253547656),(1150,8633945526239057166495),(1151,1612349146718314566),(1152,17114833116),(1153,12544596681832935096340),(1154,2810197),(1155,869283249036984350),(1156,2892119),(1157,3137889),(1158,2596462902913799200162767537045536),(1159,1544798449768628244),(1160,1387138925356941337),(1161,2941271),(1162,98966516703367),(1163,1148518521434792086),(1164,1148518522240098454),(1165,3416405),(1166,2892117),(1167,287231409033718128991000567830),(1168,103668968123693699798007840),(1169,316941969976585270539126882336),(1170,97021019827456608211435552),(1171,2629941),(1172,58035006949893827085934615),(1173,17114833132),(1174,792320315454780923692997541919),(1175,3137857),(1176,2629943),(1177,16577372308),(1178,188022394642454),(1179,2089192),(1180,132504104542368),(1181,1139548159443837069),(1182,38387674854289324141756436),(1183,2596462900193605457090606491222064),(1184,3023207),(1185,15571026103),(1186,262470492037476332793191841836),(1187,9076622340864785694855),(1188,1769655),(1189,12147990675),(1190,1148524019664019609),(1191,16980590685),(1192,11437373169657520111635),(1193,77077654945953351655039141),(1194,9335106464567996563618),(1195,1540300898059345990),(1196,3416373),(1197,139104395829405),(1198,2793781),(1199,103065206019002957306298388),(1200,287228687991249170362485997588),(1201,26598877081480082248466452),(1202,2924885),(1203,287233524912201908171026235412),(1204,103065648925529754084966432),(1205,855784546259771542),(1206,3514709),(1207,26598877040946585889177620),(1208,6641553030194527731764),(1209,725163659089330240),(1210,725165861937872960),(1211,725165861937872926),(1212,16980344941),(1213,139648580722783),(1214,3383655),(1215,12618144951954359902239),(1216,14093889002891698200638),(1217,2596405950115430896287499463950344),(1218,1148518522240155798),(1219,2089176),(1220,9408852906269245431961),(1221,139104999973021),(1222,1085473625820438688),(1223,139103322210457),(1224,12282405012),(1225,106114684526745),(1226,53198639728292136364343429),(1227,93696436785893249061896230),(1228,7969754636151019479173),(1229,1135039056150536257),(1230,3449175),(1231,3137879),(1232,1724930340235698246),(1233,3449161),(1234,1544795152307732550),(1235,2596405950115430896287499598168072),(1236,2596405950115504683263794436374536),(1237,1148557009711120606),(1238,16510615704),(1239,93091568025198314727579684),(1240,100617461989524),(1241,12618144956902229598278),(1242,2793801),(1243,12581147881015041638468),(1244,11437260579666835972134),(1245,215421516141055859897210675204),(1246,9408965512753745240223),(1247,272378244330078866032745299990),(1248,38689205319405182567186464),(1249,3514711),(1250,2810167),(1251,8633900483645847994530),(1252,11437553318590417379366),(1253,1531277205525930013),(1254,8892384591955962904736),(1255,500916914047738640329096488782097111679042),(1256,106692426240241958979567648),(1257,12885467200),(1258,21270000853023623231395072899421601824),(1259,21270000853023623231395072899421569044),(1260,1878056576125435972),(1261,316951037030912844700194488352),(1262,14093889002892771942487),(1263,3514697),(1264,130869466852459754039705608),(1265,106114684543133),(1266,693273021577870709375000322056),(1267,106390194929471083827011616),(1268,186923755470936),(1269,98966515687445),(1270,12953444519),(1271,2292130179586285531538783794831380),(1272,9076667379610442653856),(1273,12080160820),(1274,12214378550),(1275,12282405028),(1276,810727104274112564),(1277,9076816013242425368754),(1278,130870057148278909912268808),(1279,855784546461016217),(1280,38387490355314592152240172),(1281,4259616578594857141790073091914923799635935276),(1282,99135754527522178591957017),(1283,16106987561),(1284,3023201),(1285,21269940112270350741253668589885849632),(1286,2596405950115430896287499598463008),(1287,38689795646745686802219040),(1288,2596435660676226135426110861844500),(1289,2924873),(1290,14905446628855839596585),(1291,12282404997),(1292,11363446580124630417433),(1293,38386641647448567889256473),(1294,35062686087946832332357640),(1295,14093889002891697963059),(1296,2793753),(1297,1265575272871657492),(1298,12544308441011490234436),(1299,26296719373020321737285652),(1300,217903743633599948705191215126),(1301,15975132598552018321433),(1302,287229897654938536393492840468),(1303,864791195288018969),(1304,93694961046367352297668639),(1305,2150158270771006118223683948429316),(1306,1148557009711120574),(1307,11437841544018766643222),(1308,819740900598718518),(1309,6715326459403781218327),(1310,1860035030454681622),(1311,63475173286816934754680979),(1312,77077654900917355112841366),(1313,33853944744784538091667493),(1314,864783493203697717),(1315,99516809453721),(1316,76773873955536453938405523),(1317,16845807764),(1318,72845455238512379174199438),(1319,316941969902780275445450670109),(1320,2353026940507877405003854154858516),(1321,103670111835338168452448336),(1322,188022797303895),(1323,7748194934683766061167132086099988),(1324,139104798769333),(1325,26296719413553269682970649),(1327,115457138711704184554004511),(1328,196819360079910),(1329,1148557009710989502),(1330,314463369556566862705524523039),(1331,33249297358534234553499670),(1332,139102986346644),(1333,1540300897387798553),(1334,945894393560854487196217425982),(1336,12953321521),(1337,819740897712480277),(1339,4685981949864469381142),(1340,9408893426018421047441),(1342,139100369068205),(1344,14093889002893577429086),(1345,287228687991136567175984365576),(1346,316951037621190640108017164296),(1347,314473646274691918979630874646),(1348,13171443691373076185096),(1350,139102986346664),(1352,123708011692191),(1353,186923755438100),(1354,2810153),(1355,35062317171089653530542100),(1356,693275741697858329887904022548),(1357,9408965512753745215647),(1358,1531329432328339476),(1359,14093889002891899527230),(1360,12654934857309208739848),(1362,522468140148506644),(1363,16510623897),(1364,1612356293946572870),(1365,99517748977817),(1366,7969808689242353901701),(1367,103065206253218178899132484),(1369,123314603042287727034376258),(1370,1148524020133961878),(1371,16980590701),(1372,8892384591954553602207),(1373,12544925480341807497284),(1374,881489779207669332229839691844),(1375,76473782543654718606614721),(1378,1148524020133937318),(1379,1544791853369966630),(1380,58337533809459526922158240),(1381,106390194929469434559201311),(1382,99136086640982995006267400),(1383,12953321535),(1385,15100993689),(1386,31435318328784587556438038),(1387,123708011577497),(1388,13577380161132121882672),(1389,314470925601171357020625174560),(1390,2015337),(1391,626473528607483721824894992534),(1392,38690312137562053356797984),(1393,1612349146718314534),(1394,100066162565253),(1397,1135039057156775977),(1398,11437260579666835718163),(1399,12544308441011691651140),(1401,106390195064580722116984864),(1402,16979435613),(1403,17114833005),(1404,869299739899117598),(1405,1589834446310932500),(1406,316947712484917913868308840468),(1407,104465885880343),(1408,17114603673),(1409,15385733114473745154116),(1410,62871780364728738858016908),(1411,115457138711697588155244575),(1413,981897982156210240),(1414,125731864331660682236395552),(1417,15385107033861393260612),(1418,1531345377126187028),(1422,1747458235386396716),(1423,33853944744784538091667500),(1424,33853944744784538091667505),(1426,13134604256868827963428),(1427,1612345845901320230),(1428,30527959741671524922630152),(1429,1612345847780139015),(1430,77078245480486928217784494),(1432,3726679203736405606487),(1433,13134604257418583777348),(1434,89464347826474012186542105),(1436,16980345011),(1437,1139531664151838868),(1438,1720445434923409502),(1439,881448370657337264750505599044),(1440,139104999932013),(1441,99135754527527676284313625),(1443,732891937394475107831146151941),(1445,14094172730220193202270),(1446,107600485893723258083909700),(1447,13134604256868827963460),(1448,14093889002892771704891),(1450,140204713058477),(1453,15033884824),(1454,119860593524822),(1455,1013397887357468820),(1458,869283799195484176),(1459,108504929485408270180204552),(1460,10367538592169895428104),(1462,89464347826481708969263112),(1464,881448370657337264747552546852),(1465,12953452607),(1467,100617462055080),(1468,76473782548158315616387234),(1469,2941239),(1471,14563868769),(1472,54407860691310544421986436),(1473,140200686051488),(1474,316941969976567255590391513110),(1475,945894395922114293123911499846),(1476,316941969976585270539126571030),(1477,5903665252851260727429),(1478,38689205319407381657608224),(1480,227055661465687),(1481,1769651),(1483,21269940112270350741253668588879085585),(1484,972864940955279495),(1486,14093889002892973293630),(1488,21269940117222110898395189689482346528),(1489,139104798285992),(1490,139102717911208),(1493,187473242865751),(1494,227055929843750),(1495,131957436039335),(1497,316951037030894829750788300829),(1500,12987079838376353341469),(1502,15237582615368985927750),(1503,316941969902780279293875576861),(1505,8892344075504718184593),(1510,93091568025198314593337373),(1511,1085473624411054233),(1513,140204712927389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc194859513e9 0xeac360891b090a 0x16fc4eb85ef0c5e 0x29763178a1f0c32) (w 0x2b6c45581ef1401 0xeac363870d13ce 0x29742ab84930c5e 0x17d454f861b14ae)) (q (w 0x1242d082f70692 0x6444eb8337066a 0x137c30c85bf143e 0xbc217bc36d0c5e) (w 0x26e19b809b124e 0x5ac0b6803b0c81 0x2ce06081570166 0xee0b5803b02d9))) (q (q (w 0x55e35280c18286 0xff433880b3016e 0x141c28589e70852 0x1c3435f86770aba) (w 0xcd402440b38d8e 0x18fc34282108b43 0x55a52bc09f1656 0x5aa0abc3fd0ce2)) (q (w 0x19ac32d814301f6 0x3ee1a486390c6e 0x142c4f3842902ad 0x1bf4468867b0e0a) (w 0x55e05b80c50aba 0x1faa32dc8c11129 0x1c14283850b0852 0x157435280fb0cee)))) (q (q (q (w 0x31c05b80c50692 0xf3420c870681f7 0x99413189e70896 0x19c412886990fd6) (w 0x110c33f42518cda 0xec33b87050a16 0x3ec2c482510286 0xa5c2ae857d1182)) (q (w 0x55c05b80c504fa 0xee26f861b0692 0x196a07dc5950f11 0x17d41a481570076) (w 0x64430d8a9f0c32 0xee1b6862f09be 0x19ec33780c10c7d 0x142414f87110d36))) (q (q (w 0x31405b80c70076 0x17d454f855d0322 0x186c13e83490c32 0xeac31784df06da) (w 0xd2419485a10166 0x287c0c8809b13aa 0x17d42df8a9f0c36 0xdb431784df0c32)) (q (w 0x10fa01dc49305ee 0xea436080b31236 0xbdc249803b05d6 0x64454f86190bea) (w 0x18bc26f836d0c36 0x26e05f87888077 0x2ce44781eb103d 0x215c2ab86ab10b1))))) (q (q (q (q (w 0x141c28584af08a6 0x121c42640c189be 0xca43ae870d0182 0x1d7c36483a90b42) (w 0x18bc0c8836d0076 0x55e10082448183 0x2b2c1e78b210a4d 0x114c45585db0a42)) (q (w 0x124c28589e7088a 0x1c343ab88cb09be 0xcdc1a483ab0eba 0xea42d085570a82) (w 0xdb401d875f0d92 0x3042ca862f0322 0x30622a87788077 0x94623986a507f9))) (q (q (w 0x14842bf8543045d 0x98e31f8680845f 0x1b409c426583ea 0x203445d427d8376) (w 0x17a42ef885a85d7 0x1a0c10842f78b2a 0x177c4d542118d2e 0x1066272861a8757)) (q (w 0x16aa214c453127d 0x1484148450988a6 0x196e07588888523 0x19ae45286311179) (w 0x19ac316862f1141 0x3c00a873a8cd7 0xff2337c89f0032 0xfc21286718c82)))) (q (q (q (w 0x140c01383d3013e 0x11c4236847b08fe 0x1d7448d899d0e1a 0x13642ec87570eb2) (w 0x11141ec83f4807f 0x129421e872e8cff 0x107c0878a35113f 0x1e0c361892b1202)) (q (w 0x43e2ef8b550f32 0x107c51a889f14c5 0x227e2ef892b1202 0xeec3b785110999) (w 0x177c4d585eb094a 0x9d41388901083e 0x1e643c1889f06fa 0x2afc266499d9256))) (q (q (w 0x107c2fc85eb0ede 0x9d4138810f1202 0x1e643c1837d1256 0x43e44f899d0c3e) (w 0x176454b80af0605 0x13043c984db090e 0x240425780f3021e 0x24ac13a83830f12)) (q (w 0xdf43ca83890efe 0x1e443cc8783113e 0x5940b98166821f 0x92c016824682cb) (w 0x107e2e9860282e7 0x149a260c17f1435 0x122c23f461f9512 0xbcc01282648f33)))))) (q (q (q (q (q (w 0x18dc07b489f85e2 0x624072888881ef 0x135c26886dc8c6f 0x1d5410989c6933b) (w 0xd5c5e64755863a 0xf3433849c78bba 0xcb4075830e93ab 0x3cc4764a1b859a)) (q (w 0x4e4050813a94bb 0x29d62578aa494df 0x48253dc2091371 0x172429c4a7f8cd2) (w 0x2a2e2ef86229513 0xbc41b7826b04f1 0x23544ac82cd14f6 0x232c294868712fa))) (q (q (w 0x151c29081eb0d12 0x9e648988c084d7 0x8c2547c3cf0ffd 0x12844a24aa384d6) (w 0x2afe1ee83f49563 0x4d2560c0d10261 0x122561c0cd01fe 0x66423e4ad18086)) (q (w 0x12f436e447d89b2 0x1b7631c80c9096a 0x287e4778a1f0619 0x251256dc1050639) (w 0xd5434e4ae786ca 0x249c1d34ae9869e 0x7ac2ed8aa2924f 0x1fc2551c5470412)))) (q (q (q (w 0x3d424047f1879e 0x3fc0024af187c6 0x2c9c1864b098196 0x2c4635a897d161f) (w 0x2c5e2a7859d11c9 0x1b4c3918b198a4e 0x2c6e37a86f91196 0x192e104832f0c95)) (q (w 0x86a590c5d105f5 0x1ffa023c047047a 0xf7452d423d8a9a 0x2c8e469854e94b7) (w 0x1714593c97d0a71 0x1524285890d0e0a 0x243626c857f08a6 0x282a0ccc19908fd))) (q (q (w 0x18fc3424b2f8ada 0x13640cc4b378c8e 0x824075878c8333 0x123426c8502968b) (w 0x2fc3c04b4988a6 0x250429c4b53892e 0x149c50983f496af 0x2436246890c96b3)) (q (w 0xeba5b0cb910e65 0x268454046638cc6 0x2d0e1f28b429343 0xbc25b1c3dd1341) (w 0x159a5b5c1eb0bb6 0x24bc1d3456786d2 0xaee15d8696925f 0x2dbe05f83cf0f01))))) (q (q (q (q (w 0x8e25bac20b0a79 0x14aa14ec1e7053a 0x2d425bec1ed07aa 0x3a43204b8f86c6) (w 0x195434b4b9581c2 0x1a5e25b850c8cab 0x1a6a5cdc40f0b59 0xee25cfc36b06c6)) (q (w 0x2aa446f4ba78702 0x2ea6264860a9553 0x2a045d8c5c50a75 0x1ac5604a818afe) (w 0x2ed607a86389583 0x3e607c80070cb9 0x1f9c23583ef0a05 0x28fe1708a3e8cbb))) (q (q (w 0x16aa0adc1a502b5 0x21a2219c433084e 0x5641d3486989e6 0x19041f1848082b3) (w 0x2cfc2364bb7972a 0x1c0425f4b3f87a6 0x157433846998d32 0x1c0610487df12a2)) (q (w 0x2eee0d581c50fa5 0x4825e0c99110a1 0xfa6239848107d2 0x210c41c88691089) (w 0x186a5e2c82f0f8e 0xa745cf4bc78a6e 0x2f260698882853b 0x19c25e5c0d31321)))) (q (q (q (w 0x43c3cf4bcd87b2 0x2f22087c7870f3a 0xc825e4c7bd037a 0x15a456f4bd18706) (w 0x17c45a5832095bf 0x77412d4b4b8b9a 0xc84191837906fe 0x15ac5a6425b8ad2)) (q (w 0x19c25a6c60b1676 0x12d606184b5097a 0x2612338c01f168d 0x157c39f498585b2) (w 0x884116473f8ac2 0x1e2442781cb168f 0xd541774bd59322 0x17d41b84bd783ca))) (q (q (w 0x10bc2f983fc86e3 0xed2217c61b0c32 0x27344554bd98702 0x2f6e2b488511002) (w 0x7ac16681e50cf9 0x12e042804a97bb 0xc2c1ae82610461 0x21a43ea408586d2)) (q (w 0x986428889b115e 0x1a4a1aec5e317a1 0x104c25f86ff07b2 0x226c26487b6897f) (w 0x1bfe3fb88628d27 0x1fde4188985108d 0x1ee24c2cbdb10c9 0x1caa5edc89d0992))))))) (q (q (q (q (q (q (w 0x6cc3d04bdf8bf6 0x1a6420b8b9a97c3 0x298a219c4330942 0x2194250c5e30706) (w 0x77418f4b9b90a2 0xd6c1774be383be 0x184c29f42ef83ca 0x18921adc20914f6)) (q (w 0xfda309c5e30706 0x14fa5f2c3df00a6 0x41c39d4be78412 0x2fae05a84b497d3) (w 0xdf2576c0ed15d9 0x15a447e437d8ad2 0x254e2b4895291fb 0xe3255cc5691571))) (q (q (w 0x15a4368438d8ad2 0x8a62b482288da3 0x3a520c5691481 0x15a443d400f8ad2) (w 0x29e62b48a7890f7 0xaba4aac56912a9 0x15a400a42af8ad2 0x662b48018802b)) (q (w 0x73a5bcc56916f1 0x15a415841cf8ad2 0x1b0e2b486c28563 0x209a4e6c5691399) (w 0x15a439848278ad2 0x13e62b484f88e63 0x2fa22b4c5690ea9 0x27c07b47558202)))) (q (q (q (w 0x3fc37140f78692 0x6e43bf4be9826a 0x1ed2483c9070f26 0x1d025f6c1bd0396) (w 0xa8c2d64bef801e 0x2fce1b2869a97e3 0x2f564518bd51071 0x1b825fac22110f5)) (q (w 0x643874bf7819a 0x643714bf9801e 0x6d40d5876097f7 0xb0c5d347618eda) (w 0x1dfc483833c8edb 0xfd25d3c78b0f3e 0xed2213c42d084e 0x2ff61dd82b506fa))) (q (q (w 0x1fda5ffc9051269 0x211c0838847042a 0x1ed40dc87a08fef 0x545f74c019776) (w 0x3145f64bef8032 0x174c312497192e2 0x178c08283951232 0x1f7457c8a908c4b)) (q (w 0x254c16d84f897db 0x254e110830305fa 0x13e44aa85fd110d 0xeec49c82a914fa) (w 0xed41bc84f8910f 0xe5c45a4c038776 0x26e04d882e980b 0xd3418f8171014d))))) (q (q (q (q (w 0x178c2b488b505be 0x1dfc05f87c6814f 0xd36595864682e3 0x2fea019c0770065) (w 0xe9a5fdc00f002a 0x97e178889f04be 0x227e1a783550d35 0x301e3c980bf1071)) (q (w 0x30260ef81db05fd 0x2102605c5210a55 0x1e1a606c79b017e 0x303e4f5877d018a) (w 0x304641d80bf0f29 0x182403c807b0ac5 0x34387407982ce 0x1f43874609802e))) (q (q (w 0x58c0a38145116a 0x1ed203ec60902ce 0x23920a3c97717c2 0x1d54520460990aa) (w 0x1c3e3fe81f703f6 0x22d203bc07702cd 0x17fa156c2ad0572 0x21a43e242b9856a)) (q (w 0x22d23aac82b102e 0x300a1c5c3910716 0x21542394391838a 0x26de4db847292ef) (w 0x1e617e85d300f1 0x24a2087c10f0f15 0xad40534ab5956a 0x29e1c183b30552)))) (q (q (q (w 0x20c25f0c0c701ed 0x20c45fb88471322 0x10f427b47f78fee 0x15a227bca63146a) (w 0x130c5854569871a 0x2fde0de8bfc9617 0x2cb2609c80f0f7a 0x246431285d309ea)) (q (w 0x1e2248cc5e3072a 0xb6455a4a7394e6 0xae41d94ab581ba 0x2f8c1098bfd014e) (w 0xb642f18383158a 0x29c480886c814f 0x3945e242b9895e 0x30560a28162965b))) (q (q (w 0x1c3e16c870f05f5 0x305e1aa81ef05e1 0x9925fcc01517f1 0x22d2014c02906aa) (w 0x12e43df426586f2 0x2e5421283fc9833 0x2f42858af313ce 0x4561e084d9022a)) (q (w 0x7dc03f85d31275 0xc0c0b382fd00f2 0x76c4fb40799192 0x12bc2b58a5080ff) (w 0x10960dc8c0282cf 0x24ee03381030261 0x11a528c5fd1169 0x2b6c1d881310426)))))) (q (q (q (q (q (w 0x23f2023c381020a 0x20241dd83b1856a 0x9961bf82649013 0x2aea60dc221110d) (w 0xf444ea4c1d9236 0x2c405e864093ab 0x246c2908b3e983f 0x13c45f74c219196)) (q (w 0xf45f04bef89da 0x51c0984c238a7e 0x146a612c0af018a 0x161c2d34c2788b6) (w 0xf74550847a9853 0x1e0c1c8878a9857 0x30b617280bf181e 0x22ec3ed88f90ed9))) (q (q (w 0x6f44e6476d89f6 0x30c60de8c02985f 0x26c60ed89b10fc9 0x30ce49a891314c1) (w 0x27cc1fa86d50b8d 0x146c22183dd1076 0x210c40684c91082 0x1f1a61ac1ad1322)) (q (w 0x264441c4c379322 0x30d661b8c351873 0x264461bcad3181d 0x13a461a8c39015e) (w 0x30d626780af09b2 0x6fc24d89991039 0x23fc48989349873 0x6fc5af4c3b87ba)))) (q (q (q (w 0x21145e9884296bf 0x28242d54c3d9322 0xe5421b88429413 0x211441c84db0f8e) (w 0x30fe2678c3d1322 0x31063df80bb0f3d 0x310e26d86250f8d 0x21146078c371072)) (q (w 0x133c61a8c3f0dae 0x244c2e34c35815e 0x21041ee883b08f6 0x30fe36b8c35101a) (w 0x1340d283dd1351 0x69c00281310ed2 0x11fc08a847a988b 0x30f208ac9c30e1a))) (q (q (w 0x114c5c24c3d815e 0x1f1c0c8880d1082 0x31125c2c0dd020a 0x20ea4fcc00513f2) (w 0x181c25783dd141e 0x210c40685f91082 0x2e144fc87c70322 0x30f441c8845015e)) (q (w 0x2e1624e898693f3 0x1b5c4228c3d13f2 0x2e324fccc35187e 0x30dc41c84b9033a) (w 0x30d436b89f90f52 0x1e8405d877e93f3 0x13a45dd8c02986b 0x30e40a44bbb89b2))))) (q (q (q (q (w 0x1da416083ba986f 0x1f1c46887050fde 0x6f406e810508fe 0x96c15a83ba8fdf) (w 0x4c4035874105c2 0x143c61b88390fde 0x143e5dd85e1037a 0x2bc28783911359)) (q (w 0x2072287c5e11062 0x52424d81cb03b2 0x2e240c287c68e83 0x24323f7c0dd020a) (w 0x2034601884102fa 0x143c60787411072 0x2bc4d886d71062 0x300c0de8b848a1f))) (q (q (w 0x207641888450722 0x2f425ddc4cf1885 0x5f450747ef8fde 0x21041ee83b91076) (w 0x1fbc16f880d09f2 0x1d0441c84b91776 0xe0c40e87a9181e 0x1b5c42288310bc2)) (q (w 0x2bc4d889f90a1e 0x1d0620986988a1f 0x2bea3f7c7e30715 0x294240ecbb90972) (w 0xf1c18f85d70426 0x4241c581e10dc6 0x161c2c2841493f3 0xdc430d85c50be6)))) (q (q (q (w 0x270c465875d14be 0x13a43cd847f0dea 0xd243ca877f101a 0x294614887d4941f) (w 0x195c3e080910105 0xefc20983fd0d32 0x186c2518285086a 0x4740b5816f08e6)) (q (w 0x19a433d891b0eba 0x1e6437e86f51386 0x29442748189152e 0xd4115835f141e) (w 0x78c0fb89f90216 0x33c06b89f70442 0xb6428780dd1322 0xd65e581550bc2))) (q (q (w 0xe6c3fa81e113f5 0x26443f780cf01ae 0xa3419181dd042a 0xb6430680350af6) (w 0x17fa01ac5e1073e 0xf1c18f85d70426 0x4241c586e503c2 0xe3414888ae8107)) (q (w 0x7dc041810b0456 0x178416c89f703c6 0x2f8a041c0d7019e 0x20c4098013072a) (w 0x7dc52040138bc2 0x854372808393ee 0x35c009832303ba 0x2f2c01a8991019e)))))))) (q (q (q (q (q (q (q (w 0xd62f082d90a1e 0x239c2f081270bd5 0xd4048c9910142 0x2074569866e823b) (w 0x6c2048401080a 0x11ca00dc0d5019a 0x1c7c48d80e113aa 0x3a427084e50a7e)) (q (w 0xf7453b82330afe 0x1e74442880d1176 0x29456f85d682d7 0x27dc06c81f70a46) (w 0x264400d816b142e 0xd7c10081dd042a 0x143c08e857b0646 0x6e01a85e105b2))) (q (q (w 0x284004810701b1 0x22d41a386e4806b 0x27dc0fb85230ad2 0x77410a82fd142e) (w 0x4742bd828d0646 0x6e16c85e10036 0x1e6208ec1f704c9 0x4243e584e91006)) (q (w 0x42606e878b0dc2 0x99411589f90215 0x7dc2f082d90212 0x33c06989f70026) (w 0x474370401381ae 0x15ec191821513ee 0x33c06b82210026 0xb6428785e11322)))) (q (q (q (w 0x27ec45a40138036 0x1b840fb8523014a 0x15ec17e8a1713ee 0xc8c10a81dd051a) (w 0x96a052c2d90bc2 0x178404880a50fc6 0x4e16c801b0026 0x6e48d89f308e5)) (q (w 0x2a5c25789011085 0x23842be8c3a8123 0x24604884cf1076 0x230437a891b1205) (w 0x1e1c580883909b6 0x21141cf809101ca 0x240a048c3930f8e 0x804052c83b0c7a))) (q (q (w 0x35e42a85c6819f 0x21041ee883b1206 0xb7c0484109901a 0xc8c18e89170ba6) (w 0x1bd2048c8450bc2 0x24200dc9350036 0x42400d80dd019e 0x11ca048c50f0026)) (q (w 0x1e9441d89f30c12 0x2bfc05240cf901a 0x33c42283830036 0x143c00980911062) (w 0x1c8c29c40138912 0x24d42bf801b8df2 0x24606e880d1156 0x242067c1270939))))) (q (q (q (q (w 0x22aa084c5d90b82 0x1d6c46f811d901a 0x8041ee853d0e46 0x4242bd832306be) (w 0x17642f082d90b82 0x24412d41098b7e 0x178416c88650fc6 0x2462ec85c10212)) (q (w 0x132405080350215 0x2404569899110d2 0x22bc04188ad115e 0x33c4c840359002) (w 0x20e01a85e10bd6 0xc8c2ca823b13ed 0x20e2f082d90106 0x20ec24485d90122))) (q (q (w 0x259a009c0130bb2 0xbec17e81e3015e 0x33e02683f68123 0x17fc27741098da6) (w 0x288446e410b916a 0x694169412788e6 0x776563883482d7 0x78626d81911711)) (q (w 0x309a115c3d30d31 0x114c4b4423389e2 0x2ffc4f4428d93d2 0x34c0dd807885a7) (w 0x199c4e183e8868f 0xe3635786b31236 0x221a049c0650125 0x3b44ea43938396)))) (q (q (q (w 0xf1e1ee8a268737 0x23ea21ac55710ad 0x155c2f744a38206 0x25fc25187da89df) (w 0x1b8c374806711a2 0x2bc06680d508e6 0x2bc420c8bea8947 0x270c3ad89e908e6)) (q (w 0x1c7c39287231236 0xda41ee857f0b8e 0x128c5c982fe8833 0x126c5808629117e) (w 0x6cc49d8be88a1f 0x14f411287448a7b 0x7ec31488bf0946 0x2c0442c850f03c6))) (q (q (w 0x2162251c0130936 0x2bc4320450f8026 0x1b8a2ffc8c307fa 0x26ea32bc06b00ce) (w 0x1d141488c2b003e 0x426c8a4703c6 0x19be0aa88a30c52 0x24d4370c0251375)) (q (w 0x232c46884730a56 0xfd436786cd1236 0x114c372c52107ba 0x22fc2ef83bd1176) (w 0x18a400081550cde 0x1b443ed466f9146 0x66c0c2886d0ef2 0xef445d828d033a)))))) (q (q (q (q (q (w 0x23440e188bf0bbe 0x1ef425c89e90dd2 0x143c40788a30cde 0x1f520e1c0130946) (w 0x5f40d3892309b6 0x143e49d87d48947 0x22b2337c937117d 0x18e44ce41c38386)) (q (w 0x70c2ec88ac8fdf 0x215c0ce890c8387 0x1fd63d5884f108e 0x218c45083cf0831) (w 0xa3220cc5d90f6a 0x290a401c4b9033a 0x14ac293867f0b8e 0x3084369872315de))) (q (q (w 0x1bd437c891b1196 0xf3c29083dd1182 0x1fd420c84d90bb2 0x35c23944198002) (w 0x27d442b83dd01af 0x13447d47f58bb2 0x171c1fb80dd0fb2 0x23861e783dd126a)) (q (w 0xfd2473c7f512fe 0xf7458c49038b3a 0x239c45e87b10a42 0x23444be86d30e2e) (w 0x12bc23886e90dda 0x13bc55385cd0c0e 0x239e2ec849b1602 0x4ac16d84f90775)))) (q (q (q (w 0x25a62f5822105f6 0x2c8452383bd0832 0x16744d588bc8833 0x11ec1fa857d099e) (w 0x14841ee88e50a4e 0x23444be86d30e2e 0xf3c23986e90dda 0x2c841de80af0bb2)) (q (w 0xc0c05788e70832 0xfd4268839a8833 0xf7446088c3126a 0x23444d1839b95e2) (w 0x114c28687050e12 0x29645534709833a 0x2192473c49b09de 0xef44b488ab0e12))) (q (q (w 0x1edc473889b0972 0x21441818b21148e 0x153a20cc0010832 0x14841ee852b1426) (w 0x215c22987098bb2 0xef455389f5109e 0x2af44b28aba92ff 0x7c36e49a38bb2)) (q (w 0x11ec1fb89e9084e 0x1c6446889df12da 0x14ac07680f50e26 0x14841ee82910e8a) (w 0x4213c3cf0bb2 0x1b760f181130026 0x27e63a485631255 0x10640f186dd12fd))))) (q (q (q (q (w 0x27a236ec0130386 0x24cc36e491d923a 0x2bc2ec82908dbb 0x70c20c81e30dba) (w 0x5f428746dd8026 0x1b2c1bd890d06ea 0x2aac4fc82dd115e 0x2a9c44d81fb03ee)) (q (w 0x26ca16ec3bd1156 0x22ba287cb491212 0xf74455850f13f2 0xb72484c3bd0972) (w 0x226c48487b701a6 0x296216ec1f7154e 0x243624d890989de 0x66c3ea8b6510c9))) (q (q (w 0x12e44918bbf033a 0x1edc486889b09b2 0x22bc1ee893301a6 0x1b7442882dd0bbe) (w 0x70c009841903b6 0x20d43ce41c38912 0x22ec2e387251386 0x20d42e3879a85bb)) (q (w 0x11cc37488d112fa 0x10662ec83cf07ba 0x2e9a36ec2010491 0x23441ee883511ea) (w 0xc0c05784730dd2 0x24d2181c4fb073e 0x3ac29083dd1636 0xef41e7879d1176)))) (q (q (q (w 0x1764047490d8bb2 0x22b44868858811f 0x2392486c1c30026 0x15f42db49139226) (w 0x16de1ee88e507ea 0x1e74491c3dd1069 0x11cc37488d110b2 0xbfc05785d9079e)) (q (w 0x24340e180130ba2 0x3ac3a2490d915a 0x70c00988590f3a 0x237a486c90d03c6) (w 0x1bf24bfc935133e 0x2434456499f94fe 0xef42e88090921b 0x27ee29083cf0bb2))) (q (q (w 0x2c5a507c0af1345 0x1ba4376897d0da6 0x215c507808f08e6 0x176429083dd13f6) (w 0x65409349fb879e 0x283a509c0bb0662 0x1cb42b84a21879e 0x84208859d0c7e)) (q (w 0x23941fb83f501da 0x25f43698af1126a 0x1ba4376826911a2 0x109c5108473011e) (w 0xf7429083cf0bb2 0xbfa2b8c0130002 0x149c057856b083e 0x12bc48d88cb08e6))))))) (q (q (q (q (q (q (w 0x1d1416986f503c6 0xf742b880eb106a 0x27ec1e785d90a42 0x262a20fc90d0026) (w 0x176404845719496 0x2ec2b887b68e5b 0xfbc0904a21815e 0x185c2728307139e)) (q (w 0x29dc2bf8b6313ba 0x17342f883bd1156 0x1ce437e86690c0e 0x24d44e1875d0df2) (w 0x2404457412181d6 0x11cc25784130242 0x24d437a891b119a 0xeb2090ca2101d6))) (q (q (w 0xa5c1988369032a 0x144c44385bb10ca 0x262c30387b70a2a 0x155c27783bd0b9a) (w 0x15f4400857f1156 0x177c08d8986860f 0x14e42be8307115e 0x1b2439181210b82)) (q (w 0x3ac49a86fd0df2 0x2d8c2e289be8237 0x22ac26c857f07ba 0x226c4c384ef115e) (w 0x1e54075811b093a 0x4486841f10a2 0x23b208dc1c30026 0x2b8a090c3e3041e)))) (q (q (q (w 0xadc04941c396f6 0xf8c1078ac68127 0x2bc0b34307976e 0x1484302860703c6) (w 0x17a42e68b211266 0x14ea0b3c89b0bb2 0x46a1f7c583041a 0x2a8449a44138912)) (q (w 0x78c36e441f87ba 0x11b236ec7451866 0x1484183490d955e 0x1f1c1c485b8860f) (w 0x16e620988428713 0x12bc2ec885508d9 0x181c41d89f30b8e 0x13bc2e688451082))) (q (q (w 0xf7424d8aa71602 0x9242ab8840937f 0x78c100804d0b3a 0x30cc20f83f50a4e) (w 0x176429087451876 0x1b4c1ee883b13e6 0x92637a86f91196 0x26fc3c380eb106a)) (q (w 0x16e4009882f07ba 0x92423f45b98826 0x104c2dc883909b2 0x277633f87ea8493) (w 0x190448d86d313d2 0x30ac01086f50df2 0x1052520c4271182 0x1b3433f44158b8a))))) (q (q (q (q (w 0x3d45204a4b8862 0x13641248a5181da 0x20e4009882f0002 0x104c4f9883b0b72) (w 0x1b3c25c86b694ef 0xf74229854f0dca 0x21142ef83bd1082 0x20bc00089f314ee)) (q (w 0x17642dc88390026 0x14e253bc4131076 0x261c4224a7f8f4a 0x44c2dc849d0492) (w 0x104c4178a7701d6 0xd2c23640138026 0x122400942498bb2 0x27a44828af08027))) (q (q (w 0x2bc41ef8aa08697 0x16e65b481228827 0x248a482c5f91535 0x29b2491c6e911a2) (w 0x1be44e187230eba 0xf84272858908f6 0x178455388a087c3 0x126c2774a77901a)) (q (w 0x213c557c8571543 0x2b4c42d4abd94ee 0x2b1e2cc862d0cd6 0x2bee29083cf0121) (w 0xb643ca8aff8bb2 0x1c3c4274b178f12 0x4ac601470f9602 0x1ff44318bd51633)))) (q (q (q (w 0x2c6e2f085eb0936 0x213c423839310b1 0x1c3c5638b1b0fd2 0x1c3e0098b17157a) (w 0x181c06c80a115bd 0xe4416c899110ee 0x2bec45547e38fc6 0x24a4169487785b2)) (q (w 0x2bfc455492990ca 0x2af616c880d0c5a 0x7dc31489f90f61 0x203429089f70122) (w 0x23fa048c5d905b2 0x11cc2cd86e912fa 0xf7429080bb011e 0x2b1e2ec86290f7a))) (q (q (w 0x166e4be859b11c9 0x11cc29086e9011e 0x2b7e2ec86d70f62 0x2af4041c0910105) (w 0x21dc2ec88aa8123 0x2194290872c90ef 0xe4616c839113a6 0xf742e380bb12ed)) (q (w 0x1cb62ec89d30f5a 0x1f8e44385150fc5 0x44c24e8ac70e5a 0x21943f188ac8e5b) (w 0x203443b83910e5a 0x17842f58113093a 0x29c15c89288723 0x21dc1c8803515be)))))) (q (q (q (q (q (w 0x17ac24e809100fe 0x44c40682d90bc2 0x21644fd8850806b 0x1224009870f006a) (w 0x121c3178082806b 0x21bc35e87f68107 0x24458c89908123 0x20c03f88770c56)) (q (w 0x20342f085eb093a 0xbda041c48709f6 0x246318862f086a 0x17643e480e5152d) (w 0x7dc428878911fa 0x2c8425780af0256 0x24e435583b31266 0x155c16184ef077a))) (q (q (w 0x121c31584d910ae 0x216404888470fd2 0x254c095849c814f 0x29c42d898717fa) (w 0x20c3f48091108e 0xd6009803509f6 0x14842db856b1219 0x1b4c374897d079e)) (q (w 0x268a041c9e90dda 0x14041cd409181a6 0x17641e78aba814f 0x228c55088ba8573) (w 0x2c0445e43918c5a 0x2c0445f44359142 0xe461c885019146 0x22b431480cf0db9)))) (q (q (q (w 0x24d437c86d307ba 0x122c07585570d7b 0xe44316879d1176 0x1cb62ef88be8e1f) (w 0x1b9449a85a30005 0x3ac2ec85211426 0x22ec4568629095a 0x1c3c33785570f3a)) (q (w 0xe18280010722 0x126c2e88aff1135 0xe4627783bd090a 0x23444be86d311c1) (w 0x27a407986e90dda 0x181c45584af05a6 0x126c55385cd0912 0xd400183910cd6))) (q (q (w 0x168e009862d0c1a 0x24d436e81090df1 0x19be1e7810987ba 0x12d42578b41011d) (w 0x1df41f085210106 0x19bc07580ed01ea 0xda41828001079e 0x262c24285570bb2)) (q (w 0xef42e684ef093a 0x1edc1988a5a896b 0x12744c584b50f2a 0x12d61de85cd09de) (w 0x22ac337c48b0571 0x3ac49a86f51236 0x168c25a879b0916 0x4c01a80030c5a))))) (q (q (q (q (w 0xf1e0ca83c6896b 0x262c1988a5b0f7d 0x24dc2e6879f114a 0xc2ab83bd0722) (w 0xe4625a8013006a 0x27a4486859b0dd1 0x12242cdc607095e 0x17342ec85210b47)) (q (w 0x2c0455388af0f62 0x14841e785a28dbb 0x19ac44d85f90bb2 0x166a2d1c4350dba) (w 0x17643cd879f0bf2 0x19ba2cdc521079e 0x166c41a86f51236 0x262c3db459b87ba))) (q (q (w 0xcc451385f9032a 0xf743ca8a21115e 0xe4400185a30b36 0x166e0098035096a) (w 0x121424589870f3d 0x166c5c2866a8cdf 0x12d41c885a30cde 0xe01a80130006)) (q (w 0x155c2f7849b1145 0x1e7407586bc8723 0xe442ab85ef090a 0x1b4c47a88e08723) (w 0x1ba437688d112fa 0x78c17f80af08e6 0x41ee83cf084e 0x22b42ec8113060a)))) (q (q (q (w 0xd424d85eb0ba2 0xd41c888a30912 0x166e1e7890c896b 0xb7225ac4b50a01) (w 0xe4445683dd0912 0xc0a16ec4b5006a 0x43c5842703c6 0xf3c2ec8035060a)) (q (w 0x78c181886c8723 0xf3c1c880eb0e8a 0xc0e45685d9006a 0xc0a1c8cb851149) (w 0x12d416e83910cde 0x14540b342dd8006 0x167c24286ab1272 0xb720b3c55709de))) (q (q (w 0x182415c430391ce 0xae6450857f1136 0xc16e81670606 0x283c20c43038912) (w 0x197c23344b5879e 0x5f40e68a3d0eea 0x1e54510888701d6 0xf7425a88651002)) (q (w 0xc0c24481670572 0xae616e8003006a 0x2ff44c3812b12a5 0x1b743fe88a510c6) (w 0xb4a181c167086a 0x21bc43285f9129e 0x176402d8a8288cf 0x1efc3ee877b0a03))))))))) (q (q (q (q (q (q (q (q (w 0x145448088af0f62 0x7140dc81cd0bd6 0xe442338c1b14b2 0x43c075866f02ce) (w 0xc16e82b90606 0x29420b3c0350026 0x44c35e88ad0c52 0x121c01a83050002)) (q (w 0x18ac45d855709b2 0x17bc24e81670026 0x4c31588bb0aae 0xef215cc16709f6) (w 0x266c45f82dd8bbe 0x12e411282d28607 0x22b45fe8c130362 0x121c182880f117e))) (q (q (w 0x17aa233c30310da 0xae4233849d0e5a 0x59c27d80350026 0x119e09589328573) (w 0x13bc1de859f1272 0xf3c60e86f48b47 0x168c45588c10bb2 0x127427745a3890e)) (q (w 0x182425a88aa8c13 0x18bc31584d90b46 0x20a25ac48709f6 0x1ec42ec80911832) (w 0x121c2ab8937115e 0x234436980a68cdf 0x3b437486ed1482 0x253c16989e90696)))) (q (q (q (w 0x19ac45585f9079e 0x13ec18280010c62 0x27a2053c113090e 0x114c4a7854f136a) (w 0x21ac43283dd0bf2 0x25a21a5c48710de 0x1ec421389a303c6 0x44c24383050002)) (q (w 0x19bc053834b14b2 0xae401a8167096a 0x4ac5fe46dd8026 0x1b7445746e592a6) (w 0x88452c85eb0dca 0x12d433780a70696 0x4c01a81670572 0x127448485ea806b))) (q (q (w 0x59c27d82b9006a 0x27cc084883a806b 0x133c26d8388814f 0x59e01a88428213) (w 0xc3a15cc0eb014d 0x1be435a87231512 0x1e1a1a5c9350dfa 0x294215cc9bf0572)) (q (w 0x127405389f30226 0x20e426c883b1066 0x20bc27784850572 0x59c49b8845101a) (w 0x2cb2053c0350aae 0x181c25782d301d6 0x20e441d89bf0f0e 0xae624488450bf2))))) (q (q (q (q (w 0xb4e420862d0c62 0x39441784250f8d 0x26fc61d878701d6 0x13ec15c84890f4a) (w 0x230215cc83b0fca 0x4241ee84531646 0x121c31588450bf2 0xb4c41882b91072)) (q (w 0xd2a084c8411076 0x10dc4d5835f0afa 0x29c08442b98bbe 0xd6009803502ce) (w 0x1d1437a891b0905 0xf3c24485dd126a 0xba429540a78a42 0x246c46586d908e6))) (q (q (w 0x7c44b141098bba 0xb4e14d8c2882cf 0x14f21c4c0af011d 0x195a0ecc1b303b2) (w 0x126c09c8b5f0196 0xf742e34425837e 0x12d65ca83fc8907 0x2d7c02281010d95)) (q (w 0x1edc24d81bf1332 0xb9405780c51822 0x1b24326825e8a57 0x199c4b683e884bf) (w 0xfa635086a911a2 0x2664371453d919e 0x6b424d810301fe 0xd7c2e2897e8b8f)))) (q (q (q (w 0x804391831d0a72 0x15fc49a878d0df2 0x19be02689a68caf 0x2302354c1a5172d) (w 0x31440e46dd9226 0x190c5f0470f8bba 0x1c2c23984811656 0x1b4c48d88d112fa)) (q (w 0xf742a786cf0d9a 0x14842ee83cf08a6 0xf640d289a88c87 0x1fac0608779009a) (w 0x2bc35280050262 0x28a2385c885006a 0xe61ef84130072 0x267433f88d308fd))) (q (q (w 0x31c35286390fd6 0x2b9a209c4b7016e 0x1b4c187867f06c2 0x1bc437681ef0d6a) (w 0x12c4209847312c6 0xf3c01c85dd096e 0x182209c329059a 0x741b083650caa)) (q (w 0x1934371830f182e 0x69408180ff0d6a 0xa3414187db0de2 0xe420981e113d2) (w 0x177410f83cf08a6 0xb341948113110a 0x271a07fc0dd006a 0xca44e5828d92ba)))))) (q (q (q (q (q (w 0x1fbc3854655859a 0x12dc4428035018e 0x1b4c32089dc8cff 0x11cc4b186ed03e2) (w 0x3b407a81a70cfe 0x22142ee8413044a 0xd442c86550f7a 0x1b4c1cd4413879e)) (q (w 0xe6e37486ed11a2 0x2214229841313d2 0x243c460467f90b2 0xf744db470b879e) (w 0xfd2396c3cf08a6 0x69c560477b91a6 0x69433781308f1b 0x1eec3bb81a708aa))) (q (q (w 0x136c1b388488cdf 0x27543f5846c8fc7 0xd3c4498a9f0d3a 0x1ad448d875d06aa) (w 0x1bf437a89c304be 0x255c1f080ed01ea 0x177410f836908fa 0xf7401a82cd0652)) (q (w 0x1f8e19487e288fb 0xfda3f2c6b51435 0x23023fbc04d13aa 0x269240ec45314a6) (w 0xf7446088498b8a 0x21de2bf84d916c6 0x2462137c5dd04dd 0x14e22b4c56904a6)))) (q (q (q (w 0x177429e48878e3e 0x47a29ec0eb017e 0x278437848e18312 0xda41c68a1a91cf) (w 0x22fc406885901d6 0x1e7405f83370bba 0x18d2484c0351542 0x286c5e186af095e)) (q (w 0x17740cf83a10ef2 0xf645584635817e 0x196c5168365079a 0x18d446d8127144e) (w 0x177429e8355069e 0x3ac05f8337110a 0x19844ac89c68c6b 0x5f40d6811f0f7a))) (q (q (w 0x216416680eb0c6a 0x2fc19b84f3101a 0x1d3a31acaa10f3a 0x23544068859059a) (w 0x3940c4811f0cbe 0x2fc48486350fb6 0x2a84436879d066e 0x27143a74635806a)) (q (w 0x171c212490991ea 0x764057826f0e96 0xca416689090fb6 0x18a41ee8ad310b2) (w 0xd4436879d0936 0x10962bf88e483b3 0xf744728903011d 0x1bb44be86d30a42))))) (q (q (q (q (w 0x22b431484730dd2 0x1bc41d087e48b8f 0xf3c29e8473024e 0x1d2e19b80bf0bba) (w 0x1f960c4836711b5 0x76405f85c71175 0x76601a85dd0c6a 0x16da31ac4db0fb1)) (q (w 0x190c45d45b78aae 0xc14456880d1336 0x21b40ec88a3006a 0x20c06e84128c87) (w 0xd42ee85570d7a 0x1e7443681d91146 0x3fc33f44138c86 0x76445184131176))) (q (q (w 0x190c42c879d10da 0x3fc317830281ff 0x3fe43681d91146 0x22b2181c62f08f9) (w 0x1cb445d40ff81fe 0x177437985570827 0x2fc08981d91146 0x3fe456803501fe)) (q (w 0x28720ecc1c517f9 0x52409c80af009a 0x267223ec49b0396 0x2a843ca46438d06) (w 0x30c43db467f9136 0x226c10c87948d07 0x214440086828d7b 0x240e60083b48d07)))) (q (q (q (w 0xcb41c68b731435 0x243e05f85dd01d6 0x244e1af817d0769 0x24d248cc987115d) (w 0x1c9406e89299386 0x18a41ee842508fa 0x257655088bb115a 0x1ef24b4c62b10ed)) (q (w 0xb0c1ee87431326 0x257445189691176 0x3fc01a85dd0f3a 0x171c535876c92bb) (w 0x244c2754977873e 0x23444bb88591436 0x1bc437486b50cd2 0x11ca4bbc0bf0bba))) (q (q (w 0x17744bb897f8c52 0xd44ae80bf01fe 0x22ec39688ac92ef 0x228c24e85ef0aae) (w 0x44c05f89771337 0x257601a85dd12ba 0x177420985570105 0x2fdc3de84b9018a)) (q (w 0x104e58088a3101e 0x171c3b680e51269 0x99c1bb45c7873e 0x24443d7831104fe) (w 0x3ac1968a1b119e 0x23442e38859059a 0x1ba435a86690c9a 0x18a43de84730de2))))))) (q (q (q (q (q (q (w 0x203c1cf85dd03b2 0x22b4209879d017e 0xd407f895d117e 0x104c3ce80bf1336) (w 0x3fc4ae88bf115a 0x2f3207fc0350bba 0x10ec0a641d987c6 0x3fe25680fe84ff)) (q (w 0x80446f835f15b5 0x23bc29c853f0b8a 0x104e2bf83dd12fa 0x1b4c33e802107ed) (w 0x1bb41aa834f0d6a 0x258c239826f0de2 0x9be19482cd0bba 0x275427085f316c5))) (q (q (w 0xd2c07a80ed04de 0xca41ee857f07c2 0xa1450145c786d2 0x1d740b7861b0856) (w 0x103c37e89c30cf6 0x13643e081e108fe 0x5be1b6819115c2 0x136c3a789c508fd)) (q (w 0x69415383ac83c3 0x78607981e08857 0x19ee352844d07f9 0x103c1fa83e50b49) (w 0x27541fe846d082e 0x15fc1a580f50d4a 0xd42ee80b707ba 0x246c27084e506d2)))) (q (q (q (w 0x11cc3a084708697 0x177448d834b07cb 0xd2e27084e5006a 0x27541fa867b04dd) (w 0xc3c5768af108f2 0xd2c35786cf0dea 0xd416684e509c2 0xd540fa434b86d2)) (q (w 0x11c20fac2f305ea 0x246c4e384730456 0x1202115c5dd12b2 0x271c2398471097e) (w 0x1acc4ac891b1386 0xb342ee830f0d5e 0x59e1ea8166882f 0xaae15b82ab1169))) (q (q (w 0x186c37485371779 0xfe2ee803f08da 0x272401f83e10fd5 0x66407a86a506d2) (w 0x12dc217403f806a 0x270c3af846d12ae 0x1abc35986b51236 0x2a7c3a98aee856f)) (q (w 0xda42ee82b7007e 0xd40cc80f50d4a 0xade3a8847e807f 0x23444778bc712ad) (w 0x1bc437486b51392 0x12061b485dd08e6 0x286225fcab30a15 0x2fc2ee82f30052))))) (q (q (q (q (w 0x15c25a4029866e 0x1b4c1fa83f7089a 0x3844ea84730dda 0x14de1f18a28896b) (w 0xca41a2467b841e 0xd540b74345859a 0x18c45cb416f8076 0x1d3e0c785e48cfb)) (q (w 0x50c35f867702d9 0x18bc1e7803e8287 0x5b61b08bf2807f 0x105a33bc1b11011) (w 0x105e19484e106d2 0x231a154c2a912a9 0x13a431b475189b6 0x1db621687408ea7))) (q (q (w 0xe8437e864d119d 0x2fc32d8799056e 0xe8607582cd066e 0x6544e386a309d5) (w 0x233a275c2cd066e 0xd944ac869d06aa 0x28b433087eb06c2 0x68c54c84d711b6)) (q (w 0x12e40cb8a2c86cb 0xa9c03083fa8d3b 0x194c4f48433081e 0x246c369873907fa) (w 0x1abc35886a50c66 0x139410f83450072 0x31c05b82cd09c2 0xca4062834b079e)))) (q (q (q (w 0x12bc1414039806a 0xfee07584168507 0x1341ee845507f1 0x69c00281310eee) (w 0x215c3dd87d9020a 0x6942f243f98f36 0xd545008a6c8867 0xdb4565837113ce)) (q (w 0x10ca2f2c1910076 0x10ce22c82a71412 0x1a8e4278aaf0f11 0x1dde4068a770f35) (w 0x1a8c1a289290d65 0x30523ccc0bf0eee 0x1ed43e9844f0506 0x1b424d873b0ee6))) (q (q (w 0x4d4026806b00ce 0x2bc2ee8147184a 0x17ec3034283818a 0x13240d682330e5e) (w 0x301c3cd877d0efe 0x1a941fe840d0506 0xb943cc80dd01ea 0x13942748349018a)) (q (w 0x3fc3bb86a309c2 0xa0e01a80bf09b2 0x3d437e86b50689 0x2dc14189d515e2) (w 0x1a8c27084e50692 0xd405f84d90eee 0x11b422686988507 0x103637486cd07ea)))))) (q (q (q (q (q (w 0x226c28ec49b0a39 0x10341e689cf0886 0x1be43998723084a 0xd242ee8935147a) (w 0x138427284cf017e 0x31427481470c5a 0xf74141857f006a 0xa9c54246cd89b2)) (q (w 0xdc24d806d0ee6 0x37407b8135184a 0x2fc05781470d9a 0x136401a80c7018a) (w 0xde141862d09d2 0x10941ee897d0819 0x177401b8795079e 0xd405f8349018a))) (q (q (w 0xa0c27084e509b2 0x10344be8424806f 0xe41a58479079e 0x3142ee80370652) (w 0x136401a80bf0692 0xa0c31684e109ca 0x173c2e880ac806f 0x1ed43e98145077a)) (q (w 0x19c24d873b1142 0x51c612813500d6 0x1a6201cc0c5015e 0x29b4207853303ae) (w 0x1d744e4846d07ea 0x1ad448d86d30e46 0x1bf437a86f91386 0x17741ee83e108f6)))) (q (q (q (w 0xb3401b83690692 0x2fc06287770d46 0xf3c3ca40ad806a 0x3740798039015a) (w 0xb3401b8369056e 0x2fc3bb86a30652 0x212423d4039806a 0x2b62bf83dd1342)) (q (w 0xe407bc62d006e 0x1f40e9876a8073 0x134257844308aa 0xf74615846d07ea) (w 0x1be436986f51236 0x69c49d89f51182 0xfe440687ab0f92 0x179446086f90da6))) (q (q (w 0x270c39187050eba 0xf7446086f911a2 0x1f631783490bba 0x1f4194803f0605) (w 0x2fc1a480c5015e 0xde01c8037006a 0x2fc01b86090f35 0x3dc01c84fb006a)) (q (w 0xfd42278060806f 0x1b3c32983fd07ee 0x59c11586330c82 0xb341a489d504de) (w 0x3b423c80398652 0x1394270841701ea 0xd2401b8035043e 0x187429989c8807f))))) (q (q (q (q (w 0x17cc35a875d0db2 0xe437e86f51386 0x3b41ee83e108f6 0x1a8a01cc2b701ea) (w 0x11ca030c777007e 0x1f62ee891b13ea 0x10fc23981950e81 0x1bd4334891b023e)) (q (w 0x177449a8aa50dfa 0x14840fa40f7866e 0x1a0434286470b92 0x1b4c1fb80570c7e) (w 0x1ba4376864d12fa 0x17744ea84730de2 0x20344404057866e 0x3a402b41678002))) (q (q (w 0x87c1ee80f701c2 0x13940b38037006a 0x1841fd806109c2 0x1860b38037006a) (w 0xb3419483690071 0x177410f87770d46 0xe60308037006a 0x11cc1e7811d00f9)) (q (w 0xf7423d86f51236 0x177403080390742 0xe8201cc037006a 0x1c2c08e406187f6) (w 0x1364385885080fb 0xd42ee807d80fa 0x74e01c84d9006e 0x18bc26c83cf0901)))) (q (q (q (w 0xdc01a81d30606 0xb8a01cc03902ce 0x226c3e983cf0826 0x1fd442841d395a6) (w 0x35a0e9c59903a6 0xf740e98795079e 0x10fc42a84a681af 0x3dc07080e900ae)) (q (w 0x139427080d707ba 0xd42ee821f09d2 0x18b40568039006e 0xe431688770072) (w 0x18b401f80ac80af 0xd403080570072 0x15c1828001006e 0xde01c862d10ee))) (q (q (w 0x92201cc7770d45 0x1bd42f8891b1196 0x14841e78935014e 0x4242f88248807f) (w 0x295a02bc91b1196 0x1c7c53088ff0b06 0xf3c290803f00ae 0x226a030c0c707ba)) (q (w 0x2c0442740a78a56 0x184053885b0136 0xe41728349043e 0x153c2ce88fe8137) (w 0x23c02b86cf0e3e 0x1e5206bc3cf0a42 0x22bc084c89b1602 0xf7401c809b01ae)))))))) (q (q (q (q (q (q (w 0x1c7c342834c8137 0x15c07080e90c7e 0xf3c290803f03e2 0xf7405f85dd0522) (w 0x74c08e885083a7 0x59e04d821f02ce 0x39427184e701ed 0x35c13081d7817e)) (q (w 0x26c05f83dd02ce 0x59e01a80ff006e 0x18da0fac0e511c1 0x982115c337017e) (w 0x1bd448d843f03a6 0x59c11583dd08f6 0x3fc01a821f0136 0x4142b4409b806e))) (q (q (w 0x15a431a88c082cf 0x37440588bd0dea 0x148401f806100ae 0x1f52130c21f079e) (w 0x18c4229816711e2 0x203408e8801115e 0x22f431287d8823b 0x1c2c39684cf09b6)) (q (w 0x17ac24e811d04c2 0x13ec2ee880d0bc2 0x214403080d6823b 0x216c2ef83bd10ae) (w 0xf7410f8349023a 0x40e98850823b 0x474089849d1292 0xd410f809b09f6)))) (q (q (q (w 0x1e7a04dc03701fe 0x303a08ec8a5154e 0x3143df416797a6 0x22bc30380d70992) (w 0x2a8421a85cd07ba 0x476452879f023a 0x2394267857d1355 0x15c37a871f08f6)) (q (w 0xf742ef8521079e 0x9be580889a84c3 0xa0e08e82610211 0x37436780cf0261) (w 0x14841e7803f00ae 0xb8e45780cf87ba 0x19543df81a7015e 0xca414181e10fba))) (q (q (w 0x3fc04d879f059a 0x16da181c037006a 0xd2e367871f0ad6 0xf3c02b808f117a) (w 0x22bc2ee85210e5a 0x3fc01b82830606 0x1b43ba4303806a 0x9c413a86a9048a)) (q (w 0x18144fc84af0ad6 0x18c42fc821d0c0e 0x8762ef83bd1156 0x24ec10e825313f1) (w 0x69c1de8305015e 0x177c3ea86550f6e 0x1e54166832903c2 0x26c141830304c2))))) (q (q (q (q (w 0x78601a80ff006e 0x78410ec94f08e1 0xef445584530736 0xc1400085dd04c2) (w 0xd401b809b0506 0x3fc18185f90bbe 0xa0e3a588ae83c3 0x419485dd06c9)) (q (w 0x3ac1d080bf060a 0xe1c3b688348607 0x246c4e1847308e2 0xd7c50d86af0d66) (w 0xc0c14185df14c6 0x2fc1d084eb099e 0x26c182800103c2 0x3fc01a85dd006e))) (q (q (w 0x1840538850806f 0x2a9c44d40a7843e 0x3fc2f0885081ff 0xe41a480a701ae) (w 0x35c3ca40a787ba 0x29c3c48793185a 0x1e2201cc03907ba 0x1a0c43240a796b6)) (q (w 0x14841e7805683c3 0x1d0c37a81e100af 0xa0e26c83dd1182 0x23041a6844b0c85) (w 0x1b3c37a871f07ea 0xfc1e7830380ae 0xf7401a821f0a42 0x272c2678baa869b)))) (q (q (q (w 0xd3445781e11736 0xd240538283006a 0xe601a803909f6 0xb0c1ba837b1155) (w 0x1edc33b89930faa 0x2c2a053c80110ca 0x15c05341e18996 0xe43a189b30dea)) (q (w 0x2192141c3dd006a 0xd36457880117ee 0x21bc40986770fb9 0xd9601f826101e6) (w 0x1f5425c80c50ea1 0x21941a686770f6e 0x177414183651002 0x1e6a141c039006a))) (q (q (w 0x261c277879f12d2 0xa0e27d8283093a 0x23a1a6c8fd0769 0xf3c02b84190696) (w 0x303c3ca834b8a42 0x13e21bdc03505ca 0x7144c583bb0bfa 0x1e7c1308794870f)) (q (w 0x1e2c3c9838706f6 0xd401c82830f06 0x3cc23e87d286f7 0x177401f83cf01ba) (w 0x29d430343f987ba 0x1f542e680c501e6 0x17741fc80ff0f6e 0x200406d80ce81ff)))))) (q (q (q (q (q (w 0x6c433b8017001a 0x3601a82e501fe 0x31443580d710c9 0x3443187ad1542) (w 0xe414183dd06f6 0x1ce42d4400d806a 0x15fc30286f90ad6 0x22842fe88f508ae)) (q (w 0xe1c27c87d30ee6 0xb0414b83dd0cee 0x262a06dc9930586 0x36c3fe8aa70b9a) (w 0x218c37f898e81b7 0xa0c006815501b6 0x472006c37b0072 0xdec006836504de))) (q (q (w 0x3601a80390506 0xd7c48d83b51539 0x11fc15b817d0dea 0x3ac16680bf1112) (w 0xec41da4039865a 0x3fe0d589e301b7 0xf7446684ff144d 0x2fc2ee832d0072)) (q (w 0x13644b4807c823b 0x1f608e80bf0bba 0x12744c3894910b5 0x13ec089811d00fa) (w 0x6e406d83ba80fb 0x289c4898a1a81b7 0x2fc2ee83dd071a 0x47601a832d01d6)))) (q (q (q (w 0x44c08e834b10c9 0x47601a800d017e 0x12bc40982a9121d 0x2fc2ee88cd0572) (w 0x9be01a832d01d6 0x47413782b910dd 0xe4267832d01d6 0x213a01cc035001a)) (q (w 0x15fc5c3411d96b6 0xef427c88ab0766 0x200430385cd0bfa 0x1c8c3ae8471095e) (w 0x1be44e1891b00ae 0x2fc2ee847b0dea 0x74c3ea426f87ba 0x2002141c21f0f9a))) (q (q (w 0x36c10f87f303a6 0x47413784e90506 0x44c01a807d0072 0x74c432426f801a) (w 0x87c137828390ba 0x9be00680350072 0x21445c185111735 0x2202154c8af1232)) (q (w 0xf7415481d301ae 0x44c08e80bf043e 0xa0c17b855700fa 0x3410f803904de) (w 0x25f413d400d806a 0x9ac17a86a10073 0xcac16685dd03d6 0x4760f48bdc80fb))))) (q (q (w 0xd7c11b86ad14f5 0x9be07a867a84d7 0x47417a865d0469 0x2544137860f06de) (w 0x8241958be714f6 0x1b4c39187051046 0x1a44326891b00ae 0x1bd437c88d10d6a)) (q (w 0x177426c89b30dfa 0x11f2141c3dd059a 0x177401f83cf01ba 0x1e14410882307ba) (w 0x553 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,448185375248364548366182916148),(2,6235715653377287422097),(3,1805979735667294212),(6,76470793567560950140821568),(7,119860593524869),(9,6235576015947228176436),(10,119860593524871),(12,119860593524883),(13,1544795152307732567),(20,419244492796193188819439892204349544349702),(23,11275640973),(25,59243416400319521383055493),(26,761166618121920564),(27,6235476935654840655937),(28,8377368057338840058545717113069604),(29,4685909879624235917343),(31,76468395468304573601849366),(32,128450951049373550557331463),(33,15099961385),(34,972865490711117959),(35,58337423065933144002863252),(36,11274756136),(37,59847953106111429574983815),(42,6678158251129471049753),(43,15385724025360874143797),(44,693273020434064477219409018897),(48,344384532779050876228927302159652729716757),(57,3166850113202627131669033295454382120826470417),(59,8117288054694178070661),(60,626470203544961933733667250324),(62,4685927888524717400084),(63,12282405027),(65,596757220913203995986885279831),(66,28867958020455438804472517324531712233944385814551),(67,62870636662092569238446220),(69,15385134060406556778549),(71,32644834507279763644121108),(72,626452369564706728138282565700),(73,52292277418492987725455495),(74,792320314347832162433349648413),(76,9408965512754818834591),(77,51081027056884454653435958),(81,125732122414916735919751176),(82,6641350331924459339796),(83,3428106071056238186487419712757788),(84,911162558709727164256689332265),(85,9335178524363809456284),(86,38690312209626794623172695),(89,92364748529701),(96,138548129570897),(100,163423802254450952530827460612),(103,5131845816783317243881898744930357),(107,626431815870184211650303139860),(109,1013416030373167263),(111,11437260579666835742739),(115,7261974186584418511328205823664160),(123,144295676136062095571524805776225702428692),(124,3456732573873856003056359062939966033562222596),(125,127553549811736),(126,1148557005482795176),(127,869287647687991453),(132,140194444214296),(133,77075699505508196780597405),(134,100066162573463),(135,684616416888258584),(136,815249949449183366),(138,71282447736864191190079033402181492757),(140,1531279404817424409),(141,448185376060030299206771728436),(142,3456788386828252150479423600743773566494982150),(144,31435318328784587556306951),(147,2352977417767153582150290294120468),(158,93694038664126020943290390),(159,99135754527527676150095889),(160,3137893),(161,436969416320105756062311413913323630116878),(163,725163659088871452),(164,1013416029299327124),(165,11437553313092724842521),(166,1148555360040894670),(167,11437260579666835873814),(168,130870905739043096184111142),(169,4564086920332231545213303087407252),(171,792726454156722215),(172,6490688005465923810244328287346709),(173,792320314347832162433081090065),(175,8301723966385389895701),(178,8228238736214193242252),(179,9408979012004735025173),(181,106390194929469984315285521),(182,14905446628856175190060),(183,174245675508129183787006637917866738049046),(184,810734804546076693),(185,1044931881915957381),(186,316951037621190640108017229841),(187,57429843203460139597349006),(188,107901352276055761768742960),(189,232759024105051534151836311574),(193,11474451344426015637566),(198,2596462899286431431994423353262112),(204,314466089676631050460212944918),(224,869283249304879120),(225,1400679964231901222),(231,9408979023553701093538),(232,231979223440663917566649083371293077455485437705601028),(233,42038944987387231768016062258205753369),(234,1013430876934627488),(235,2150173131189855092604510314684441),(236,262470492369517728869279481860),(238,257521150100958464220858728473),(240,9335047910077265846336),(249,10773132750418941878276),(250,693273021577870709375000322068),(254,94569275629700),(255,98967590576260),(261,262463237744544753136515039236),(264,262460819745340580137078677510),(268,15571099801),(269,95668787273862),(270,12544925518274958655508),(272,1482915),(274,1135007172259405847),(275,35062833733974060088098852),(276,77078097798411661318832287),(277,28413003779749663752839193),(278,9334921795541790883988),(279,38690312209625145355517990),(281,8892344074404334141599),(286,454914145738326057),(292,7221379694600490660604196099391556),(296,462803294968573465383741070605769349963782),(300,12550840488),(301,9076667379610442629270),(303,324020760296389846006423735119481955235769413093441542),(304,77078355521363799410663477),(305,1319590975911280644),(306,869299743725289634),(309,3874197742752631265241191791509512),(311,3247018800930479292423),(313,9372031486712591286446),(316,197368847515735),(317,7261835529137998185228618292338724),(318,7969754634501483577489),(319,9408965509456150118609),(321,344393671688029702646007101824053434310709),(325,89465565527763905669283876),(326,12580972223035576041501),(328,4280113054993105584148),(329,16108085391),(334,549945488956209093231999295982409355698184),(340,42040750287730758066343699577267617816),(341,837766848812695697),(342,1085469776657326242),(343,869296994543485073),(344,1085473625552068770),(347,232759326963695736315254816790),(349,2150098843603716468584700197396484),(350,1531279405153484820),(361,911162559226249511320072757295),(363,14757656497436332810258),(366,17114734761),(369,42208120711987862282038836903715463221),(373,138550747406448),(375,93089354384378223936118804),(380,16576921686),(385,1550964815474027711112025214176190667858171094790824067095),(387,556719234295341803844733341544849883586564),(388,13134604260167631282212),(394,693273020434010430175254290440),(398,104465886920854),(402,21269615559049534883906320337264082952),(414,140200685863071),(416,35062686146505723391639560),(418,11437553318590417379350),(419,626470203544961933733465890961),(420,548888),(422,869289296955441311),(429,59489240672820322885270016547111739433),(430,1148524020133937302),(440,14093889002891697938463),(443,311992928795602618697247981598),(446,1148524020670759074),(450,106113409425457),(452,45036471745794751182078020),(453,860288145685758111),(454,770033766531294156161787543572),(456,123155503890528),(457,76472859994752709825937561),(461,6916564149569198489879550831902775),(462,9408924951217222000800),(464,28413003779749663887237145),(469,140204713033950),(478,16510754985),(482,1630342),(483,26296534905579584440442900),(484,2596462902913208890840510437507104),(496,4685941417467823382590),(498,56494542842845254061162640242181898260),(500,765082006374152635062191046676),(503,13208377720715113586735),(510,15053020595190753755202),(512,923326993851793540),(513,1148524020133838998),(514,932334193106534532),(516,986377388634980484),(517,119860593524899),(518,37634960758317509148703739606259836072498039373852),(522,32519783084352095310304041002267783739944772943908),(523,1416241615782932043631107450749210249950052372),(527,3837319131932114731016),(528,16108069005),(531,17614380564839402603408608075243094040),(532,2596462900193605457092256698187824),(533,792320314938272089629532815377),(535,67798375982450341819159346552366448702),(536,15237582624165078949967),(537,21270224078386015904499766873299623953),(539,140204712902846),(540,8892344075504449691793),(543,186922882850869),(552,106390195001530327132381216),(563,1112508417120149657),(564,14631461010),(570,2109620692288900960889202582781972),(571,2596435660676373745414097042931732),(577,1612358493171130455),(583,9408979023553701355620),(586,31435687268183406276821014),(592,1148557008100139191),(593,26753898132327546591785423548522881094),(597,8302034753247350333593),(598,2064473),(601,871548477969045275582340005917),(602,86811828281751703562175220061578761284497768813068294),(607,555399311443214344427040748572495107866656),(608,38386641647448567822131225),(617,122408425186410819356295234),(629,3210026233041367834649),(631,16175005865),(635,77078356160942575187378334),(636,869296994543542434),(638,487343506729513891958556758219345277517865),(640,250090486812575158929010638865),(644,111225898279995991730692144),(647,316951037621231175256127496262),(651,15053034108739421585474),(654,1013431975908999321),(657,227),(667,217903743117086608292111892487),(668,1612349146718290007),(670,26599578035237434964746265),(689,131957301805228),(690,131957436039342),(691,21270224056089493010815649794511601672),(696,1139534412930850964),(697,32946918338680239438708780),(701,104465887043734),(710,14462814868921438027822),(714,1900727),(715,21270000971880375883730585089565392964),(717,35062833733974060490784856),(719,1139543209762267200),(720,92363339276341),(721,5131897815100855011779296700850240),(728,9408979023553701093566),(732,2109588500407713352724677369446408),(737,11437508280944943357974),(739,11693429349792574269025515187810737740385526128660),(741,107598382910851808959569961),(746,7785350250207089180806),(763,11437233557518980292630),(767,465523892186404555514073945283099405467652),(772,132506184917144),(776,106390158108042179981344793),(777,1148555358832697527),(783,2353026940507877405001653923905544),(787,55531243077652),(788,2064453),(793,1751936540138848260),(796,1787965337157812228),(797,12885860416),(798,187473511243814),(799,1823994134176776196),(800,1842008532686258180),(802,3481897),(804,28413003779744716084813846),(805,314466089676631053209595994153),(806,3547445),(807,12581251468754810495046),(808,140200685854873),(811,3712052377867605507012696975351830),(812,7969808679346279424133),(813,232759326963668714166191071252),(817,21269432945554116374103402128552919048),(819,3514649),(820,3547417),(821,1144046261780881473),(823,1471314711133827302506517141242968103056126993750039207964),(824,89464347826474012186419205),(825,196820165476431),(826,3547421),(827,869287647687991449),(828,250092300902420468911854297110),(830,2292179711696774792755624393572369),(831,1085460425640509464),(837,38387453493345594139607071),(838,13134604255219359170596),(840,3547433),(841,1139532208471277596),(842,14499618272979467206722),(843,106390194929467784755257376),(845,1819512527466643500),(846,287231408812213053030693781524),(847,14942340130748496445506),(850,1842008535035191302),(853,16980443356),(858,3547447),(859,229254953140312),(861,123707206082708),(862,127550060494872),(865,9408979020801700782242),(866,995384038536683655),(868,3547457),(869,80273342496868),(872,106113745019025),(873,3481929),(874,2941257),(875,12282404885),(876,1878068122608222258),(877,14093884491595690549279),(878,4058752126109195419735),(879,1945622117018779698),(880,215421516141055864845348560917),(881,138548264091780),(882,77077027756654845060464793),(883,1080944183911415920),(885,16980344955),(887,1391676062706466836),(889,15571091608),(891,711616023815725079),(893,196269604307032),(895,9335047902374241239068),(896,32704555888273756857168882846982243626494988435460),(897,80273342496854),(900,279805884676444589976407539748),(901,35062575448027982203641876),(902,3514721),(903,38386973837479376276856861),(906,2941225),(907,3481957),(910,9371765743541136334889),(912,3449191),(913,3481959),(916,188022327025683),(917,1144034165945630846),(918,287236245105990021276953665556),(920,9408979019151762096290),(923,124524082295756912652320816),(924,3481969),(927,227056936640562),(929,4685909891719534911517),(930,55531175968790),(931,7221300422609028972431230869250068),(932,17114833101),(933,30528623964075264942972953),(934,3434472669205577010997255577311419464090288134),(935,871548175221081539510446317585),(937,314463369556544345255868309524),(938,9408852879870630625310),(944,725166955476254736),(945,15237433991633413005337),(946,12953567281),(951,8154330174825319137437),(957,12654934857309879844932),(960,1878049427688955924),(966,6235715655576512020613),(967,631425893670432554441829171358),(977,287232617000162919006211440648),(978,1080962875139153972),(984,17046683717),(993,711649014467035166),(999,689133764974657566),(1007,1612349146516611113),(1009,3579060199205053571103),(1010,26598766355978542729338902),(1011,31060567273402878665893897481685491627932558630933),(1013,15053020599040051101762),(1015,2150175607069896720337864199553028),(1016,1603338648726970409),(1019,446473230579892017467597306287362431664134),(1021,16980336797),(1023,3837377681477325062185),(1025,38689795646745686533742621),(1027,287228385649131817761157406740),(1030,16174735529),(1032,26599578017222485759696916),(1038,38689795628729639025442903),(1043,1013416031312691345),(1050,12617969311017995788313),(1055,972865490711134341),(1061,106393626163482031922216992),(1066,2941269),(1071,2015321),(1076,1148557008301383839),(1081,12987016787981905698841),(1083,38690312209626794824499287),(1085,9334921795542193553568),(1086,9408979023553700946079),(1087,1499225),(1089,8117382636334472208532),(1091,1873557925105778775),(1092,232759326963668701521337565204),(1093,232759326963668714167399137302),(1097,11437274090465718059055),(1103,14905446628856040955950),(1108,119860593524836),(1114,102266259734690),(1116,3456759796463128548495021526298933375638061060),(1120,188022998679639),(1121,1540284404780949583),(1122,1013430876934242399),(1124,99517144998021),(1125,3416421),(1126,4280059004098781061140),(1128,3383639),(1129,2810185),(1130,3383607),(1131,13023977846617617973310),(1132,1785005566613209239622736215719956),(1134,84628017358724685541613588),(1135,14093884496544566616126),(1137,886458763938104515254779568166),(1138,1612349146718314583),(1139,103064173001323283021463560),(1140,1062970470419120180),(1141,1531287651155107860),(1142,257518127749439373908791050262),(1143,3383679),(1145,693273021577830176428195479560),(1147,316951036698848919079554048031),(1148,1134995623226376222),(1149,8302007698110253547656),(1150,869299742987010207),(1152,17114833116),(1153,869299188129841180),(1154,9408979023552627327135),(1155,869283245211238424),(1156,26296719413553269683142687),(1157,3137889),(1158,287234733948715503540509540420),(1160,1387138925356941337),(1162,98966516703367),(1163,1148518521434792086),(1165,3416405),(1166,194070581051480),(1167,287231409033718128991000567830),(1168,103668968123693699798007840),(1169,1535775857283883033),(1170,97021019827456608211435552),(1171,93394242224481038057799728),(1173,17114833132),(1174,792320315454780923692997541919),(1175,115759369887351677789863984),(1176,2629943),(1177,16577372308),(1178,188022394642454),(1179,2089192),(1180,132504104542368),(1182,38387674854289324141756436),(1183,2596462900193605457090606491222064),(1184,3023207),(1185,15571026103),(1186,262470492037476332793191841836),(1187,9076622340864785694855),(1188,1769655),(1189,12147990675),(1190,1148524019664019609),(1191,16980590685),(1192,11437373169657520111635),(1193,1148524019999645844),(1194,1139531663883485346),(1195,1540300898059345990),(1196,3416373),(1197,139104395829405),(1199,103065206019002957306298388),(1200,287228687991249170362485997588),(1202,2924885),(1203,287233524912201908171026235412),(1204,4685981958661233901655),(1205,855784546259771542),(1206,3514709),(1207,26598877040946585889177620),(1208,58337312349436052207304725),(1209,725163659089330240),(1210,725165861937872960),(1212,16980344941),(1213,139648580722783),(1214,3383655),(1215,1531362419556417556),(1216,14093889002891698200638),(1217,2596405950115430896287499463950344),(1218,720637519741845558),(1219,2089176),(1220,9408852906269245431961),(1221,139104999973021),(1222,1085473625820438688),(1224,12282405012),(1225,106114684526745),(1226,53198639728292136364343429),(1227,93696436785893249061896230),(1228,7969754636151019479173),(1230,119687567288493311217205314),(1231,103668635911126749116792840),(1233,76471236478569904392044612),(1237,1148557009711120606),(1238,16510615704),(1239,93091568025198314727579684),(1240,100616253898804),(1241,12618144956902229598278),(1242,2793801),(1244,11437260579666835972134),(1245,215421516141055859897210675204),(1246,9408965512753745240223),(1247,626465668597344800981044092980),(1248,38689205319405182567186464),(1249,3514711),(1251,11363487114170745634845),(1252,11437553318590417379366),(1253,1531277205525930013),(1254,1085473625350619296),(1256,106692426240241958979567648),(1257,12885467200),(1258,32039854985039649364393990),(1259,21270000853023623231395072899421569044),(1260,1878056576125435972),(1261,316951037030912844700194488352),(1263,3514697),(1265,106114684543133),(1266,693273021577870709375000322056),(1268,186923755470936),(1269,98966515687445),(1270,12953444519),(1271,2292130179586285531538783794831380),(1272,9076667379610442653856),(1273,12080160820),(1274,12214378550),(1275,12282405028),(1276,140204713050284),(1278,130870057148278909912268808),(1279,855784546461016217),(1280,38387490355314592152240172),(1282,99135754527522178591957017),(1283,16106987561),(1285,21269940112270350741253668589885849632),(1286,2596405950115430896287499598463008),(1288,2596435660676226135426110861844500),(1290,14905446628855839596585),(1291,12282404997),(1293,11437373172956055117849),(1294,35062686087946832332357640),(1295,8377402727822808944895961646686246),(1296,9335065910725704884245),(1297,1265575272871657492),(1298,12544308441011490234436),(1299,26296719373020321737285652),(1300,217903743633599948705191215126),(1301,15975132598552018321433),(1302,287229897654938536393492840468),(1303,864791195288018969),(1304,93694961046367352297668639),(1305,2150158270771006118223683948429316),(1306,1148557009711120574),(1307,11437841544018766643222),(1308,819740900598718518),(1309,6715326459403781218327),(1310,1860035030454681622),(1311,63475357754257671850197139),(1312,79328117748185091750094517903972193423421459556089862),(1313,33853944744784538091667493),(1314,864783493203697717),(1315,99516809453721),(1316,76773873955536453938405523),(1317,314470925970250367978355417156),(1318,72845455238512379174199438),(1319,316941969902780275445450670109),(1322,188022797303895),(1324,139104798769333),(1326,257518127749439373908791050271),(1327,115457138711704184554004511),(1328,196819360079910),(1329,1148557009710989502),(1330,314463369556566862705524523039),(1331,33249297358534234553499670),(1332,139102986346644),(1335,972865490711109768),(1336,12953321521),(1337,819740904289386517),(1340,1148524018724503697),(1341,11437260579666835972137),(1342,139100369068205),(1343,886437610318909035447551975476),(1344,945894393597824541485775437862),(1347,314473646274691918979630874646),(1349,140204511707326),(1350,139102986346664),(1351,468429892758462505),(1352,123708011692191),(1353,186923755438100),(1354,2810153),(1355,35062317171089653530542100),(1356,693275741697858329887904022548),(1357,9408965512753745215647),(1360,132506252026009),(1361,38387121267299184886022185),(1362,522468140148506644),(1363,16510623897),(1364,7748766872050630666602950733340734),(1365,99517748977817),(1366,7969808689242353901701),(1369,123314603042287727034376258),(1370,631404735070080165552253509655),(1371,16980590701),(1372,1085473623941316767),(1373,12544925480341807497284),(1375,12101532535099063140420),(1377,7969808679346682142867),(1378,1148524020133937318),(1380,58337533809459526922158240),(1382,99136086640982995006267400),(1383,12953321535),(1384,15100870713),(1385,15100993689),(1386,31435318328784587556438038),(1387,123708011577497),(1388,13577380161132121882672),(1390,2015337),(1392,38690312137562053356797984),(1393,1612349146718314534),(1394,100066162565253),(1396,15089914069593136472110),(1397,1135039057156775977),(1398,11437373172956122243091),(1399,12544308441011691651140),(1401,106390195064580722116984864),(1402,16979435613),(1403,17114833005),(1404,869299739899117598),(1406,316947712484917913868308840468),(1408,17114603673),(1409,15385733114473745154116),(1410,62871780364728738858016908),(1411,115457138711697588155244575),(1412,6235715655576511996049),(1414,125731864331660682236395552),(1415,886458763716590463982934351910),(1416,1072180899449252581919051669542),(1417,15385107033861393260612),(1418,1531345377126187028),(1420,65591346981557736028971157),(1422,1747458235386396716),(1423,33853944744784538091667500),(1424,16577372324),(1426,13134604256868827963428),(1427,1860047126223667287),(1428,30527959741671524922630152),(1430,445696498848221464792806924311),(1431,174243349318581647217507659110908426584096),(1432,3726679203736405606487),(1433,13134604257418583777348),(1434,89464347826474012186542105),(1435,59485062424631171423160680453444255748),(1436,16980345011),(1437,1139531664151838868),(1438,1720445434923409502),(1439,881516070945971054201803571277),(1441,111527244178577625325051929),(1442,4685981949312566108185),(1443,1139516820744831124),(1445,945862056861521402186974617694),(1446,7221164283057471540100131386597444),(1447,13134604256868827963460),(1448,14093889002892771704891),(1449,229252738228249),(1450,140204713058477),(1451,1661888742619365463),(1452,2353026940507877405001654595010628),(1453,15033884824),(1454,119860593524822),(1456,202866405654615),(1459,108504929485408270180204552),(1461,93091014622876103306788905),(1462,89464347826481708969263112),(1463,1878056575856713753),(1464,881448370657337264747552546852),(1465,12953452607),(1466,487301963811341286000979146616945768546308),(1467,100617462055080),(1468,9335178533707510562978),(1470,107598678058756990325563397),(1471,14563868769),(1472,54407860691310544421986436),(1473,140200686051488),(1474,17114595480),(1476,316941969976585270539126571030),(1477,5903665252851260727429),(1478,38689205319407381657608224),(1479,14093889002892771729467),(1480,227055661465687),(1482,15089828501747556081668),(1484,972864940955279495),(1486,14093889002892973293630),(1487,14905541226988472623148),(1488,21269940117222110898395189689482346528),(1489,139104798285992),(1490,139102717911208),(1492,139104060448925),(1494,227055929843750),(1495,131957436039335),(1496,1612356293946572838),(1497,316951037030894829750788300829),(1498,119989097627488584571437060),(1504,99515735244854),(1506,6641395372868669702174),(1508,76170444072408315369562140),(1509,100617461932185),(1511,1085473624411054233),(1513,140204712927389),(1515,93089686439286747905204244),(1516,106115154313375),(1517,1139532208941039644),(1519,9372085538152712339582),(1520,16322454054790491575328774),(1522,99135754527531524440793095),(1523,13208364209914352427049),(1525,32039965665502439871258630),(1526,9371959405471938822174),(1527,8302039248048468779060),(1528,911162558709718157057434591273),(1530,1139516820744896672),(1531,9408708765239559299225),(1532,981897982156128310),(1533,138553096519884),(1534,1148524019194282144),(1537,869295344739172512),(1538,9408699767386824523935),(1539,1008905282778824725),(1540,12148039828),(1541,13134604255219358924836),(1542,1080962876816883733),(1543,98966516727829),(1544,98966247866389),(1546,8117288055794293702803),(1548,1144000075715584093),(1549,9335065917328211648672),(1551,1842008533156143110),(1552,15385107032211924385869),(1553,59485184133944073361881420569929506837),(1554,46246947236024008235532309),(1557,3837346154080910213128),(1559,8892199938872273248409),(1561,454911946714824726),(1562,711654513232298005),(1568,1144000077460652053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23444be835b08f5 0x1e0a15cc32b11aa 0x25542f587fd0936 0xed430382890b9a) (w 0x177423884af0776 0x1ed41c2823685ef 0x2bc6128149009a 0xa244aa434b818a)) (q (w 0x13244f1835b876a 0x1e0c603877f0efa 0x1ba417b80c50696 0x37448382b90d0e) (w 0x8241958a2914ca 0x341ee82830552 0xa0e16682e50692 0x17740f583cf12c1))) (q (q (w 0xd2e4af84708553 0xbc21b2c2070a6d 0x29ec1b7811d010a 0xb3435a86910c9a) (w 0x21437e88c0810b 0x8242ee84d91116 0x31c31986b9018a 0x2064195826f0692)) (q (w 0x295208ec0b7059a 0x133c44580850dfa 0x1bfc4ba849b0a32 0x18cc35c811d10c6) (w 0x31406380b70f5a 0xb34195826f0bba 0x20641a4878b0412 0x2192042c00d0506)))) (q (q (q (w 0xa0c40c808500fa 0xd6c1dd407d801a 0x4760e284c9010b 0xb946078b7f180e) (w 0x1e242f085eb0f06 0xbc65bf85ea8507 0xa462ee81eb0521 0x1e14141835b8f2a)) (q (w 0xdee48e85028507 0x1bd209fc455027d 0x26121c2c8c100ae 0x25a41c3c7b7037a) (w 0x1f414184d9070a 0x1eaa1c2c0c5001a 0x17342f0884f1316 0x2a9c067889a8763))) (q (q (w 0x3141c289710762 0x1f414182e5015e 0x1d0c1c34385801a 0x13641ee89690e16) (w 0x3403e82830bba 0x246c17b4387870a 0x1b4403742f78dea 0x20fc09c87c9122a)) (q (w 0x11ec06e84e90292 0xec40aa82f7126a 0x1fa40e5849b154e 0x1be1ee82e5109e) (w 0x2b4c41082911135 0xa0c1c2838700de 0x2192037c07d001a 0x136446086f500ae))))) (q (q (q (q (w 0x1e2c4238ad310c6 0xe2037c07d00de 0x14a438d87130d22 0xe6166852103d6) (w 0xb94607898b1709 0x12bc480407d8bf2 0xbde2ee84710507 0x1e143cf807d06b5)) (q (w 0xb8a03ec06f001a 0x31405787bf037a 0xd6e37d85ca85c7 0x15643db85b51325) (w 0xb8c13085e91256 0x1f72171c00d018a 0xed451488fd01e6 0xb34104860504e2))) (q (q (w 0x1c741ee8993037a 0x20b440987bf10b6 0xb8c2e685df0bc2 0xb8e172800d018a) (w 0x129431085af0299 0x1d2448084cd080e 0x22ba1c2c5f91256 0x1562148c82d0522)) (q (w 0x24ac1c289930b6a 0xa441c3caa70bd2 0xa421d8c00d05c6 0x1f417183b10bbe) (w 0xd6a03ec06f001a 0x298a148c86513a6 0xb8e2fc8623087a 0x181c2b584af0521)))) (q (q (q (w 0x3440c85f91256 0x1be037807d10de 0x24cc2f585150939 0x1e0c3c3822d14d2) (w 0xa461e789a280fb 0x232c369872309f9 0x176429086f50df2 0x20e441d89f31366)) (q (w 0x208a1adc3dd102a 0x2f043ea8a650412 0x21ec16581b10522 0xf741ad8c0905fa) (w 0x25a442043b1954e 0x211414888ae87f3 0x27cc3ff43b18762 0x205425783fb9076))) (q (q (w 0xec42e689330c0e 0x1454546407d80fa 0x29f447e43b190f6 0x1272207c3bb076a) (w 0x2e8c3c185eb0762 0xd6c42244138f0e 0x17ac553812b17ea 0x27cc3ff88148833)) (q (w 0x181c2578ba31076 0x29220cc4190b9a 0x104a052c83b0bb2 0x1bc006807d0832) (w 0xe1e2ef838680fb 0x3403e860d021e 0x25a4435407d80de 0x15642f4410f8b3e)))))) (q (q (q (q (q (w 0x2f9a20cc59f0827 0x298c2be84cf04f2 0x9e61ee85f90c46 0x23ec27284e10fed) (w 0x277c4e187cb08f6 0x37407980f501da 0x2f9c533849b0e4a 0x25a42bf820910c6)) (q (w 0x1784437884707ba 0x167c43584190bbe 0x1f43c588191062 0x1be1a4800d00de) (w 0x16203ec37511ed 0x62c44440598342 0xabc1db41a181ca 0xce619c8048855f))) (q (q (w 0x13ec03781131359 0x86c0508322876f 0x1b1412980d90143 0x2ddc50b8a8d02c2) (w 0x88416c899110f6 0xaa42e4896682c3 0x10664cf847e8553 0x3ac166838d0bed)) (q (w 0xaa2212c0bf0bba 0xaa62ee81eb079e 0x214221ac99f1269 0xce405f82a9084a) (w 0x17f41af82ae889f 0x181c0be8a1b0ece 0x12bc513838d00b6 0x3ac46683dd086a)))) (q (q (q (w 0x177422787e1102e 0x1062157c339017e 0x273220cc0e509d2 0xe04548444f8372) (w 0x200422787d488af 0x17c21a444f8ab2 0x11f61df89d488f3 0x17c20c82a9089d)) (q (w 0xce405f8113093a 0x113e15785e90bd6 0x16c20c84570f89 0x1f8441088270ece) (w 0x2fc19c82af089e 0x113e1d885ea855f 0x20bc10480eb1865 0x129e05782910903))) (q (q (w 0x8b453485150bd5 0x2bc253883b0442 0x129e408882e845b 0x8b42538221089d) (w 0x8b61578113135a 0x20543f0844f1041 0x213a116c2af045a 0x8b40248ad10666)) (q (w 0x174c4f88954845b 0x262c26481c50776 0x2ec4c889b10f52 0x115c3e341c5815e) (w 0x44c02f841902c2 0x1f841d84161838a 0x5820e2c5eb102a 0x8b44d681c515a2))))) (q (q (q (q (w 0x44c00683b7055e 0x2e8c40a416180de 0x8b619c8424838b 0x14a438c896d0439) (w 0x7ac29086050ad6 0x2fc2ee822d10a2 0x1bc0b085e10b9a 0x3ac01f421d801a)) (q (w 0x3410e88171046 0x8760b085e100de 0x17845d184811075 0x13a41ba82b6855f) (w 0x1bc00682ae8833 0x8740e2821d02c2 0x6820b0c00d02c2 0x7941bb41a189b6))) (q (q (w 0xc3c29e89110406 0x6841c683e90622 0x2fc2ee80eb059a 0x716177874c8343) (w 0x9d4138876f0709 0x68619981a0843b 0x216c0d08ba31089 0xedc2ef85e1105a)) (q (w 0x6860b0806f001a 0x8b6006822d00dd 0x17c21a80e517d9 0x39421a42af914a) (w 0x2e0a177c7c900be 0x26f417784a10a22 0xabc2fc85eb0722 0x3405f8339045a)))) (q (q (q (w 0x6840b0806f0226 0x22942278844845b 0xf8c38042af9026 0xf4c1ea88d512fa) (w 0x49c32f842d09c6 0x5fc46e8a270cb6 0x1f1c4c587a913d6 0x20e441d89bd0bb2)) (q (w 0x49e2fc83050002 0x24ac4fc85150439 0x2a340e7887b0bd6 0xabc09382210bd2) (w 0x6840b0806f001a 0xec44174127845a 0x16c42ac421d8fd2 0x17a4157821d0706))) (q (q (w 0x3409389ad0bd6 0x6840b0806f0226 0x2b444d64127845a 0x44c0068127043b) (w 0xe34188412780de 0x8b607585dd059a 0x1efc157c0bb08f1 0x216c568898b01d6)) (q (w 0x17342ef85e1114a 0x584037800d024e 0x246c17b41278342 0x1240bf811f0cc2) (w 0x3944c587a70176 0x17e42ef89bd0f8a 0x113c40a42ef9042 0x1f8441085df05de))))))) (q (q (q (q (q (q (w 0x5840d08127105a 0x1d1a093c06f001a 0xaa440c416192f2 0x340378339017e) (w 0x234452a41a1824e 0x68443242ef8dd2 0x43c41841a1824e 0x218a087c1270342)) (q (w 0x2ec3d680af0ae2 0x49c0d0883100de 0x20640378479021e 0x2cd2087c127001a) (w 0x176423886f10d22 0x9d43058865095e 0x2bc10089f703c6 0x15ec4c883230716))) (q (q (w 0x39442387cb05b2 0x1bc08780dd01d6 0x20c43f6800d1032 0x17fa087c1270342) (w 0x1acc26889c31842 0xb2c18782b70d5e 0x27e442382750602 0x2174006886501fa)) (q (w 0x49c0d088310b3e 0x2c405e80af06be 0x1eb40f082e31256 0x1bc2fc86070176) (w 0x18ec093810f10de 0x53c42342f7824e 0xd7c35a87cb072a 0x28b417186f10316)))) (q (q (q (w 0x181c25781e108e2 0x18ec2fc869d0f5a 0x3440c806f05ee 0x53e093810f10de) (w 0x218c4c582af0f59 0x3440c806f029e 0x49c087886f0bf2 0x3ac55a8846829f)) (q (w 0x1bc087886f029e 0x87409381a11062 0x43e006806f0226 0x2bcc02784491465) (w 0x2f4091850b08a2 0x234438286fd0cd2 0x8b2027c4d908fe 0x2d14435414f817e))) (q (q (w 0x8240a788310b3e 0x17844378847145e 0x49c40c810f0bbe 0x11fa006c00d00de) (w 0x157c2ae84d90036 0xed4138837c8037 0x1be0de89931256 0x1ee42ee80c51549)) (q (w 0x34402886700de 0x20f43728386821f 0x1ee425c810f024f 0x17ac00d88b700de) (w 0xbc40068867100a 0x1b6417482388037 0x20943af87570d22 0xd7c02682430c3a))))) (q (q (q (q (w 0x264c1da8131052e 0x2bc06287b9037a 0x17742af855d0ac2 0x23e1e7808e821f) (w 0x17a4087814f914e 0x26b426c855f0ab6 0x37427d800d10ce 0xf3c1c4410f8036)) (q (w 0x157c2ad88a70522 0x34087818b907a 0x272c59386e8821f 0x1574402806f0f72) (w 0x68600688670abe 0x188c17185b1175d 0x214c3eb8af9122e 0x17e406e80eb01ca))) (q (q (w 0x68409341e1916e 0x22dc0f087970bd6 0x219c402801b021e 0x156c0a7401b801a) (w 0x1e5c05f810f8abe 0x2f6c5344127954e 0x156c0a780af0176 0x227455387970abe)) (q (w 0x53c093883c829f 0x6e006801b113a 0x2d3c173873f0e25 0x177445383cf011e) (w 0x3400d855f0ab6 0x187200dc00d0316 0x1d5c23f853b0616 0x22a093c6f50e3e)))) (q (q (q (w 0x1764453408b8bba 0x174417e80af08e2 0x20f430384af1236 0x158426c81270116) (w 0x22dc2e6855f0aba 0x49e2f088530bbe 0x15742b0808b110d 0xe4c5fa414f8abe)) (q (w 0x6e41a6418b8396 0x13a41ba8a868343 0x1e5c07581a10fae 0x2c8430282750316) (w 0x49c44e814f107a 0x177c2f088b710a6 0x1574433801b0b9a 0x3600688050ac2))) (q (q (w 0x1514006401b95ba 0x53e5bf85ee824f 0x13642d187431075 0x22bc053854907ba) (w 0x53c2f085df10a2 0x342a0854d1046 0x49c35e81270036 0x2962053c00d0a82)) (q (w 0x296449c85150c12 0x5f4513414f8d56 0xc441af8531076a 0xb34196838d1436) (w 0x68605f85dd01d6 0x21420f0c54910ad 0x29c09385e10342 0x20ea0d0c00d0036)))))) (q (q (q (q (q (w 0x150441185ef029e 0x15340d08113001a 0x6c00680a7024e 0x342a288648037) (w 0x3cc20c400d8036 0x29e0d88bd88037 0x105200dc2cd0035 0x186c30c85870b0a)) (q (w 0x1c8c13d412786e2 0xb340f586b10c8a 0x25f44778a80829f 0x57403a80728343) (w 0x1d62a982a880e7 0x50a10ec5750b79 0x19b4345892d050a 0x18fc0038a150d36))) (q (q (w 0xd541a78ae101e2 0xdb401d819102de 0x31c38784d9066a 0x151c01c40f1816e) (w 0xa3c14385ba8073 0x50e45a838b064e 0x5be1b4814f14f5 0x10ba116c3350f12)) (q (w 0x18fc34888ef053a 0x2c40748b95022e 0xf541e987110e0a 0x141c57e8b8913b6) (w 0x181c2b584af121a 0x18bc26c85d90c0a 0xb5a142c00d0346 0x23bc003842f0686)))) (q (q (q (w 0x3a45ca8c210db2 0x1c1c38280b1017a 0x141c57e8b8913b6 0x1e26c85210bb2) (w 0xa1e322828b0261 0x742145c5af0e61 0x29ec449895106c2 0x1bc40f281e90d6a)) (q (w 0xcd42ee84710696 0xa2a0e8c209059a 0xb3c5ba428b8aee 0x24aa147c5c905a2) (w 0x2004457829d8516 0xabe006833500ea 0x1c64367896d0fcd 0x1ec43f8805707ba))) (q (q (w 0xd242ee88af116e 0x133c59842cf817e 0xa2c25789ab1002 0x178449586070b5e) (w 0x11a2168c5f90b2a 0x5c0ef85d70952 0x17842d7828b1356 0x2a3c3db40178bf2)) (q (w 0xabc16882ce83bf 0x2802157c5950a82 0xb4630c861506c6 0x17142fa8a010a71) (w 0x1c8c3ae8bd705a2 0x270c25b84b10c9a 0x230449e86fd0df2 0x150403a887907ba))))) (q (q (q (q (w 0x18bc26c83350bba 0x17740f5822685af 0xe2c0a28176844f 0x18c04486cb1002) (w 0x694098877500d2 0x128c3ea89db020a 0x304445480f107ba 0x77c2618227114e)) (q (w 0x1c3c3178541095e 0xb5c05f8349015e 0x15ac0068595055e 0x1f520a2c5750aee) (w 0x186452f835f13fe 0x270c02b875d1822 0x174c2f888c10dea 0x13642a081450c0e))) (q (q (w 0x165415782d70c5e 0x4145a54145801a 0x30440c8875d0faa 0x230459889db1386) (w 0x181425785d307ba 0x18bc26c81450c16 0x342ca82af05ae 0x12bc00b88e8828b)) (q (w 0x5141ad83fb108a 0x13ec2ca85410a46 0x181c25781d0802f 0x229c45788510bf2) (w 0x3419a800100ea 0x5de2a98226828b 0x154c0bb8283059d 0xa0e1c78c04844f)))) (q (q (q (w 0x1f8c2a682790faa 0x200445788510bbe 0x342b58577044e 0x154c1674227828a) (w 0x514113892b115e 0x14b45c88712828b 0x7ac2a984d90bba 0x12bc5984227879e)) (q (w 0x1364113856b0c16 0xabe1ee864a844f 0x340a2822710a2 0x2943708c32828b) (w 0xfec10484270972 0x20bc41e80010902 0x5c0a2883b0aa6 0x2b4c0b3879e802f))) (q (q (w 0x165414e88a4828b 0x2fc0a242278ffa 0x1d424788ae828b 0x3419a8227028a) (w 0x13a45f041458bc2 0x1b3c37a8be508f6 0x2fc1ee803f00ae 0xcd42a982a9079e)) (q (w 0x239a113c305001a 0x1a4c47582d7832a 0x10d2173c00d095e 0x174c400814301ba) (w 0x85c1e241438bfa 0x11040a185b5052a 0x116c2788593011a 0x15d445488b50716)))))))) (q (q (q (q (q (q (q (w 0x182c2fd85fd0aee 0x17c3ea82e70c0e 0x2b4c3ca8c110ea6 0x51411388011136) (w 0x178400683350bba 0x15ac2578176811b 0x50e2fc892b0c0e 0x262c4ad81d517bd)) (q (w 0x1efc24d84c9037e 0x213a0a2c79f114a 0x3140a1814502de 0xcd42a982a9017e) (w 0x12bc041416f801a 0x126c2f385cd0c0e 0x50c0a285dd045a 0x154c15480bf018a))) (q (q (w 0x20e0b7800d066a 0x5de25784c903bd 0x51c0df801b0f55 0x5dc30585b30a3e) (w 0x5bc041822d0936 0x2fc0468143028a 0xcd42a982a9018a 0x123a041c017001a)) (q (w 0x1a4c46241458bbe 0x1a844e189c708f6 0xf7453d82b90d66 0x1f5424d81b30a9a) (w 0x10941b4801b0f2a 0x226c1668145115e 0xcd4046808310a2 0x107a041c017001a)))) (q (q (q (w 0x145a046cbc501ca 0x187c07484e5183e 0xfec2908c2b143a 0x17c04683dd083e) (w 0x20cc1828ad30f0e 0x154c2ec883913e6 0x2c74293408d9076 0x3b425e88cb0c66)) (q (w 0x30cc4dd871f01ea 0x79c0f680a514c2 0xfec21385210412 0x154c046882f0902) (w 0x20cc41d89f30bb2 0x166400b8083107a 0xfc2908302802f 0x20942ca854107ba))) (q (q (w 0xfe18283cf1036 0x2b4c3c2854503a5 0x206c182803f1042 0x1bd44d9882c807f) (w 0x15141ee805704c2 0x110c267851c8107 0x1f141fa847b0366 0x15c48486cf0dea)) (q (w 0x20c410854507ba 0x205c166874b0f0a 0x205400683cf007e 0x5e00b88230092) (w 0x28d201fc949109d 0x5e4184408d8aca 0x3962e6894e814b 0x51630385f105a1))))) (q (q (q (q (w 0x51e1e0864f087d 0x2a42d384110ae5 0x5de0d1865a82df 0x2e7c133854b0471) (w 0x45c1d683af0c7e 0x13c363868f01d2 0x68c08a80b1017a 0x1364006862d0546)) (q (w 0x4945c8865e809f 0x246c4a788ea822f 0x17e446081798dea 0xc920e9c5dd117a) (w 0x2f5a0eac1a300be 0x12c437e85730c9a 0x20744608581096e 0x18c40ea834900ea))) (q (q (w 0x16b42d5800d08a6 0x114c31882a316c2 0x342d081d30aaa 0x1bd402b88aa83a7) (w 0x1dea02bc54d1182 0x20741ee88c108d6 0x15c2aa863108a6 0x22aa02bc00d03a6)) (q (w 0x23aa0e9c8bd0286 0x1b2448d83ad09fe 0xd7c054873d0e6a 0x7564d584370afa) (w 0x8e402988a713a9 0x13fc17689e908da 0x1a4448d83ad074e 0x2a439e87350d92)))) (q (q (q (w 0x168403a88ae80a7 0x177c0ea41df801a 0x133c2d085dd03be 0xa8c31884530aaa) (w 0xd7c02941d5801a 0x177c4d584370afa 0x2fc05b8349059e 0x114c31882a303aa)) (q (w 0x135c26881d30aaa 0x16842ee8057099e 0x20c4114053801a 0x6fc28f405380a6) (w 0x110c3cf87bf0936 0x1c2405f80c5095e 0x1ec40f580750ffe 0x71202bc555115e))) (q (q (w 0x3a4102866112b2 0x65421a89ef024a 0x20e1ab82a300be 0x22f402980571149) (w 0x5e202bc00d0b42 0x1d444d41798bba 0xf740bc847a838b 0x16845e981c482f3)) (q (w 0xf4414741c5801a 0x1e043918bd7138e 0x1bf437a86f90c9a 0xffc20380aa83a7) (w 0x74c23d84cf029a 0x22743da855507ba 0x17e400688a110ea 0x1f640fa879a8157)))))) (q (q (q (q (q (w 0x1bc44348ad30cd2 0x12bc0e888eb10ae 0x3445888810c0e 0x74603a85f90bba) (w 0x5e2046c2e30119 0x38410541798bf2 0xbd43be834f03d2 0x157c1e189c705e6)) (q (w 0x2f5c29c853f0b92 0x1bc4374864d12fa 0xf742ee88eb154a 0x1eac1ab83a483a7) (w 0x2b4c28e8a7b02fa 0x1bc436486b503a6 0x10ec48084af11d6 0x10dc0a6857d06be))) (q (q (w 0xa8c0bc84cf1356 0x71405581d10aaa 0x17e400685a10bba 0x275420640ab8bbe) (w 0x2f4c0a1889a82f3 0x262413f89aa8287 0x24243d081c589e6 0x2b4c1ee87ab059a)) (q (w 0x50c60787b50936 0x17e42ef80ab018a 0x14c00685a100ae 0x2ae0eb822a80af) (w 0x1d520a1cbd31041 0x209400684eb0156 0x7143e240ab9042 0x126c5698817100e)))) (q (q (q (w 0x1e9c1ab80ab0f0a 0x20842ee800d0286 0x20b42ef85f900a6 0x262c3d340ab80ae) (w 0x17e405580c50287 0x14c02b882d1042 0x15e2b58bf080a7 0x2ae50380ad1155)) (q (w 0x5120e2c55510ed 0x12c4326875d17ae 0x1bf44e184af096e 0x17741ee88c1127a) (w 0x19ac006814709b2 0x5ba0a2c60d001a 0x1bb4326873917ae 0x237a0a3c2a30de2))) (q (q (w 0x17c44ff835f125e 0x20c3c986070ba6 0x23ac1f284af06ae 0x138442787d3028e) (w 0x2b42e384e909ca 0x22742aa82a30afe 0x19ac0a288a110ea 0x1d4029860d0bba)) (q (w 0x182a041c00d0b42 0x198a0a2c8b50af2 0x271a0b7c05f032a 0x21441668369124e) (w 0x18b40b7879515a6 0x1edc45583570546 0x13840a383e482df 0x15fc31680ab09ca))))) (q (q (q (q (w 0x281c45388791156 0x55403a85dd001a 0x51e07484b48157 0x15742af8b5715b1) (w 0x2ae27d80aa83a3 0xb3410481510df9 0x271a0a8c85714aa 0x2ac0b741d3859a)) (q (w 0x342d080750106 0xf74287408380a6 0x2f9446989b28157 0x292c1fe86a507be) (w 0x2ac23584b70962 0x30340e28c068157 0x1b9c2ea8a3e82df 0x11ac337806900c6))) (q (q (w 0x246c36981310fce 0x1bd437c8105034e 0xf7446081510fb2 0x1eec26c80f10a9a) (w 0x177440588b11142 0xd2406280af0b42 0x1a6306866b017e 0x74405f83490155)) (q (w 0x2ae2aa800d0546 0xf40268b670a7d 0x41432b8c2517c2 0xa8c2aa80bf060a) (w 0x5e2078c57f07ba 0xb3415c817984de 0x13843e980f1109e 0xf7405684e909ca)))) (q (q (q (w 0x155415181d10156 0x1774335816f00d2 0x14c306800d0b42 0x2fc1a480b7018a) (w 0x308c51e40698106 0x2a4399897d0572 0x5c40d6851b0886 0x15fc05684cf09d2)) (q (w 0x155431684c907ba 0x2fc0068c0d181e 0x13240df88c48157 0x2b2078c7bb02a2) (w 0x13240df8519099e 0x1554006862d0936 0x1394270817882a3 0xf7405682cd0572))) (q (q (w 0x18b40e881510f56 0x2b4c07885550546 0x1a427d80ab0936 0x2fc06280b70692) (w 0x342d085dd0106 0x51c07b406980a6 0x171c40b8ad30f0a 0x35c41084e509c2)) (q (w 0xf742a48877015a 0x18b440d88250bba 0x3402980691052 0x126c26484aa8107) (w 0x21dc0568821099e 0x3143c287a70a92 0x20a43168083017e 0x14e006805300d2))))))) (q (q (q (q (q (q (w 0x111c21885850e6d 0x20e14d889e80d3 0x12bc39c805711d1 0x155423d881d0df2) (w 0x15e1ee863108a6 0x20bc399897d17cd 0x1f1c2be83950152 0x133c26d89ab086e)) (q (w 0x177c2aa83dd00ae 0x343188453108a 0x10d41828b2c80af 0x1e1a055c05f094e) (w 0x20e442280ab1602 0x210402b883915a2 0x2ae00b8053102a 0x59a02bc0571081))) (q (q (w 0x2ac02b88391602 0x5c0298815108a 0x21042aa83f880af 0x14742628bee8157) (w 0x35e0d9849b0a3e 0x17041fb86d514fd 0x3a407084b513aa 0x20cc41e805f086a)) (q (w 0x3861ee88410aaa 0x110c5f389410151 0x35e56980d7105e 0x146c2218b430151) (w 0x1da460781b70992 0x35c3c3817501c2 0x133c27484e10f8e 0x2b443d283dd015a)))) (q (q (q (w 0x18b403480ab1072 0x20542aa82a300ae 0x5c00680531082 0xda449382f2802f) (w 0x3d41b24053859a 0x1a61a480c880af 0x2a8a055c5530fe1 0x17645be40c98656)) (q (w 0x38631682d281af 0x1d3a078c6310855 0x17641a040f789be 0x54624b8b6e828f) (w 0x7620b3c1a50cf9 0x38c3f2416f8782 0x48607a812082e3 0x2b220a7c32b029d))) (q (q (w 0x17644b3407f80fe 0x5e6315842882eb 0x6620d6c5d9167d 0x15240564199890e) (w 0x6fe2488434815b 0x2920e2c62f0865 0xca402940a58a86 0x7460f5827a80a7)) (q (w 0x23920eac32f0acd 0xcac53d41d78a8a 0x24e0d4809283b3 0x11a0efc3cf0479) (w 0x32c60a40478362 0xe62ed803883db 0x1da0e8c32b03a1 0x17c47941f58352))))) (q (q (q (q (w 0x82e3188802840b 0x287437482231759 0x85e2ec8a930c4e 0x15341ee88af0f62) (w 0x5c07e8227905a 0x8b606989328457 0x8e602f80eb037d 0x197c53188d5146d)) (q (w 0x340bb8a99099e 0x15f41d5423d81d6 0xf542ff4267899e 0x208c12481ad15da) (w 0x232c46a88d106be 0x198432f8a631236 0x134451385350a62 0x68c11e8a99099e))) (q (q (w 0x20942fc800d02ee 0x2de20d6c0eb0092 0x77c428423d871e 0x9ee2fc8249929e) (w 0x3413d832f0471 0x1f541cb823c84ff 0x2a4a11ec5f91002 0x8f42ac428f8c7a)) (q (w 0xd7c47680f3126e 0x15341ee85df04f2 0x297213cc209051e 0x9e4084429586ce) (w 0x9ec13f8209051e 0x6540a14279844e 0x340d68a271042 0x50e02485f90bbe)))) (q (q (q (w 0x135c268844b163d 0x1c2c1cd808f04d2 0x2a4c29086270e5a 0x20842a088230bb2) (w 0x50c3c28b01126e 0x9e4412881707ba 0x50e1158001044e 0x2820d6c4c91519)) (q (w 0x2ddc06c82530022 0xb642f08a1705fa 0x68c08b4011835a 0x3424e803f09b2) (w 0x44c008403f8226 0x27d42ec8a1c8143 0xf742a680d990a2 0x3419d803f0142))) (q (q (w 0x246c549403f80be 0x45e16b8a928143 0x3419d8239007d 0x189c111828e807f) (w 0x1edc3178bb28447 0xf3c10b42279136 0x15045e583dd044e 0x344a48595093a)) (q (w 0x154c1118c2a842f 0x213c42889f509b2 0xf7450e4217842e 0x1e541e785d90446) (w 0xfc56985950a82 0x88c06c422b842e 0x17bc1ee854110a2 0x85c11587890936)))))) (q (q (q (q (q (w 0xabc3c940d9807e 0xa44157889a842f 0x34c11685e90a82 0xa3c1134223801a) (w 0x85c111820907ba 0x85e06c803f001a 0x8ae3ca8209051d 0x85c1158ba3154d)) (q (w 0x1c1a01fc03f01b2 0x2a4c41140a18142 0x230406cc6f51236 0x2b4c008421789b2) (w 0xfc40b82171042 0x85e01f82168023 0xf7400880d91069 0x98c0f940d9807e))) (q (q (w 0x23c35a826915da 0x148450e86f10042 0xf3c2ec8a930c4e 0x1504411812107ba) (w 0x3643c2849b0bde 0x441b482171042 0x50c01f80491036 0x46006801705ca)) (q (w 0x1ad42b0855f0dbd 0x17741d08a1b082e 0xc140008369059a 0x8619880eb0332) (w 0xda01fc10f006d 0x3662a0808f969e 0xda087c8a7006d 0x7ce45b81438a8a)))) (q (q (q (w 0x364008800d126e 0x176454986ed0e2e 0x366008800d079e 0x85e06c8937115d) (w 0x36410b8541021d 0x49206cc011001a 0x32087c19f00b6 0x13bc0f042178286)) (q (w 0x165442841e19286 0x16544294217842e 0x150401f4217842e 0x1ad42e18472807f) (w 0x24d40df86fd07e2 0x20f401a892301d6 0x85c198802106d2 0x22aa010c00d007e))) (q (q (w 0x203426c862f015a 0x340dfc8511136 0x126c07d42178a8a 0x3401f81e1042e) (w 0x25a444e40fb8042 0x203456981e19162 0x3ec01b879710a6 0x23a07dc021001a)) (q (w 0x2a4c37687170a8a 0x23e00683cf0bb2 0x127427785490f35 0x17744a7893c842f) (w 0xef433f883b0b9a 0x2724297861a8457 0x1bf44e186b50eba 0x210445084d912ae))))) (q (q (q (q (w 0x18341ee822b0cd6 0x23c00680fb06d2 0x4406c85490042 0x18bc3ab8b3c8457) (w 0x20f444e808b09b2 0x8ac01b85610abe 0x4406c80fb001a 0xdc2a287948117)) (q (w 0x8404582190f2e 0x34008803f01b2 0x22bc0f9800c8043 0x36619881768117) (w 0x89c455822d0779 0x36410b83dd0a92 0x229c26c8037037e 0x24dc045808f1136))) (q (q (w 0xf1a06cc00d007e 0x21443ca87b70662 0x8642e6898b011e 0x8406c85e90b2a) (w 0x460068011007e 0x864be864503a1 0xfe35086a7059a 0xbd435080210d4d)) (q (w 0x8616685d903d6 0x6a008c4890021 0x2c44374408f8652 0x152c11840d98de2) (w 0x5de0ca811e81f7 0x55a0e8c47d08e5 0x17cc4a24157852e 0x85e4dd819883e7)))) (q (q (q (w 0x2f4000872b17f2 0x17c414242278176 0x18bc2a38521000e 0x214c40b88510fd6) (w 0x44dd8b9510b6 0x2ec00681a3017a 0x12bc2358b4c800f 0x17642a38b890e32)) (q (w 0x214426c862f022a 0x2bc42d8853102e 0x1efa08ac00d0346 0x2f400087ab042e) (w 0x138423f42178176 0x1acc61089c302de 0x151c47683130d5e 0x215a0b7c5d90412))) (q (q (w 0x216c4298817009e 0x341cf8a2f0002 0x2acc59783fc809f 0xc1c60f422b8fd6) (w 0x7742e48a288473 0x121c3c941dd81d6 0x1c1425f42638916 0x11fc5c488d10962)) (q (w 0x135c268822a84d3 0x154411c822b84d2 0x3ac05881a3017a 0x82461942398546) (w 0x66441688af04d3 0x89c2118007022a 0x28bc10b895b0ff6 0x1e00682e5073e))))))))) (q (q (q (q (q (q (q (q (w 0x19a4235871110e5 0x17c22981230b72 0x66441688bd0aaa 0x68c003804f01d6) (w 0x1e006839f145e 0x1e143cf82af0f11 0x2524131800d000e 0x9a444d4007893a)) (q (w 0x1e4c410884f01d6 0x5c24e8949000e 0x5a003c01104c6 0x13e00880af1322) (w 0x15340ef80911831 0x122441687b1115e 0x77c0488a38822b 0x24642889f50a9a))) (q (q (w 0x85e244800d055e 0x3d41e785451481 0x85c41288171046 0x12240898349013e) (w 0x66210bc4d905ca 0x89e0068091065e 0x89c0248199102d 0x454244800d042e)) (q (w 0x4841f08bea822b 0x1ed4090c54d03be 0x44c1a482231136 0x12240068369113a) (w 0x5660ac83ac8333 0x20844528199109d 0x122400b804f022a 0x287a003c011000e)))) (q (q (q (w 0x253c0ef411591aa 0x12744a482488333 0x8a43e142178bf2 0x102c0078019002a) (w 0x177c4d5858f0b22 0x42c27a840a801f 0x177c0b4887d001e 0x564ad87fb16aa)) (q (w 0x3e26784db001d 0x7f4005c00b08d1 0xadc16583010bae 0x5427b835f001e) (w 0x121c2fc87fb12b6 0x8f2007cb550bbe 0x13dc25780f303be 0x1fec3038015001e))) (q (q (w 0x3419785df0bf2 0x1e5200ac523090e 0x1eda00cc94f03be 0x6405d80eb04d2) (w 0x17e40578217002a 0x6a45824015890e 0xb8c221876b0732 0xa8c2a88a0b02ce)) (q (w 0x215c5fc81a30c62 0x9dc07e878910a2 0x15ac129825504e2 0x24ac3a489f9095e) (w 0xe7c2fc87fb0c0e 0x3f453940198bbe 0x2c0c05140198032 0x9400f82a30aa2))))) (q (q (q (q (w 0x26ec3ca879b004e 0x4006832f01d6 0x1f7c3ba401f860a 0x48c02c804d012e) (w 0x9e19784870346 0x10ec01387df0f29 0x1c8c333857d0526 0x1ac435989ab029a)) (q (w 0xd7c15b830f099e 0xcbc2ef85f9011a 0xb2c00f8487001a 0x9d413882770602) (w 0x55449589f904a6 0x5400c82e5015e 0x2aca00fc487001a 0x15ac2668a0b093e))) (q (q (w 0x17e449587490c0e 0x18c415185510c82 0x1df43cd80c3033a 0x3d43cb894f0f2a) (w 0x342fc809f01d6 0x9e1828001090e 0x1edc3dd86310471 0x424380bb0f72)) (q (w 0x24c40ac4059860a 0x10dc103835f0626 0x2e2411584cf0c82 0x67431882a30aa2) (w 0x1df43cd80c3016a 0x17e43cb894f0f2a 0x4243800d065e 0x7c0138059060a)))) (q (q (q (w 0x121c00680150032 0x1c24380170022 0x7f400e89ba802b 0x2bc0aa8a47001e) (w 0x2d54089834905ca 0x94213400f8a46 0xd243dc87b71376 0x762438b8c8033)) (q (w 0x643ea84b903bd 0x66172848701e6 0x175c0fe84a90015 0x6415b82cb05fe) (w 0x1e3c31184cf06be 0x3c5bc887d0b22 0x2d540488523065e 0x121c006839f0bf2))) (q (q (w 0x177c2f485410226 0x9640578c0901fa 0x542ef85e90ab2 0x1c24380170022) (w 0x121c14888228017 0x177c00585e90a82 0x121c00b8011015e 0x2494078400b800e)) (q (w 0x1f4a007c1a508b2 0xf7443e8209052a 0x17a412c854116f2 0x342ef88210bf2) (w 0x104c3fe80fd109e 0x1c00b800b0bbe 0x1e00385df10be 0x54a005ca210f29)))))) (q (q (q (q (q (w 0x182c59d85fd04ea 0x56264898b0ff6 0x5c00a804f14e5 0x6600880af000e) (w 0x1e9a00fc6b70d81 0x1eda012c7850176 0x2c407587b902de 0x1df2013c0bd0176)) (q (w 0x9c3cb87950242 0x46208369004a 0x5435d8019060a 0x1c5688011015e) (w 0x77200cc017001a 0x146a013c20907ba 0x153456a404f88ba 0x99c23f40598412))) (q (q (w 0x1acc39189c30fbe 0x2a6c61a408d8d62 0x2341898a3106be 0x2ec07587b70412) (w 0x2362ef85f9001a 0x29cc04681990211 0x2bc35d802501fa 0x17e44c58ad109f6)) (q (w 0x1c00880170032 0x1c8c58740078912 0x5e37e86f90d6a 0xda42c581831125) (w 0x20f42a280348033 0x1e5c0a14025800e 0x446088025017e 0x97a012c00d000e)))) (q (q (q (w 0xb7c155408d913e 0x9624480248123 0x150401b8261114d 0x1c006808b126e) (w 0xdc2a281be812f 0x27e006859510a6 0x26c0df80611161 0x4404f85410aae)) (q (w 0x340898349043e 0x23437e4061800e 0x136431789b30032 0x9bc1b4889b114e) (w 0x1f5a00cc329059a 0xdc06787b9034e 0x3400380af0a8a 0x18fc00c8011018a))) (q (q (w 0x1c10f83dd04de 0x31c05b81130692 0x6c16685dd0022 0x9400680610652) (w 0x151441d4019812e 0x1c00c883d006a 0xdc5ed86068033 0x26fc2a085cd018a)) (q (w 0x13ec24d82190bd6 0x94008800d0032 0x17b200cc489000e 0x127400880af1266) (w 0x784045401b8032 0x19ac00d85410236 0xb9424e898709de 0x6e00680070032))))) (q (q (q (q (w 0x760ce84b90039 0x1ee43db85450025 0x4e31784d9003a 0x227444d85450005) (w 0xb942f4822d0026 0x24dc006801b0116 0x2d62001c0070032 0x114c1ee85d9079e)) (q (w 0x157c44e88b1114e 0x15042ab80370ab6 0xe00680070006 0x1d1401b80eb0f2d) (w 0x29cc0f1800b0a8a 0x17342e8898b05fe 0x2bc10c85e90b2a 0x64001800d0022))) (q (q (w 0x2c4c38f4003800e 0x229c0eb85d9079e 0xc2a080370aba 0xe2448007001a) (w 0x1e4ac88cb02c1 0x2e7c1d480830759 0xebc14f8b9e8017 0x93c44f400d8752)) (q (w 0x12a005c00b001a 0xa7c029400d80ca 0x13ec481401186aa 0xea41b18a148027) (w 0x3ac51d4019875e 0xdcc10189b88037 0x961668b6a803b 0xe2025c32b0091)))) (q (q (q (w 0x8245304061956e 0x1d8c32f89e480cb 0x9e24880268107 0x9a045c2c50495) (w 0x12ec28640278a9a 0xa641d6408d8896 0xacc45a409786d6 0x18e03181308137)) (q (w 0x75a04fc0ed1769 0xa042c640a38aba 0x28c0eb8a610d2a 0x2c61ee8a048147) (w 0x2cda05ac1b70a35 0x2fc2061c3dd0e52 0x1ccc11883f50a4a 0x1c944be869113be))) (q (q (w 0xf7410480650e4e 0x260409340658546 0x154c1e78174819f 0xa2c2b1410983d6) (w 0x27dc495874904ea 0xf444b0410b8b2a 0xc41b411b83d2 0x49e4658b328243)) (q (w 0x232c0a1c3cf1665 0x182c566856b0d9e 0x145402d85d9079e 0x25242a08895111e) (w 0x300c2f085e9101a 0xc3fc88270ee2 0x5360018791092e 0xed418f85151671))))))) (q (q (q (q (q (q (w 0x25520a9c37f13da 0x54c1d983b50a2a 0x1e003888e82b3 0x2b440038a8d106d) (w 0x177441b4007903e 0x1c28a8b1500fe 0x54c09286611236 0x17a42a0815906f2)) (q (w 0x1e4440f849700be 0x17844a4814d15a2 0x20da003c0030ff2 0xc05780bf1322) (w 0x1e0018791000e 0x64c3e883810025 0x1c4138771030e 0x2b4c00187f90f22))) (q (q (w 0x4e0018b5c800f 0x137431585850c35 0x494011846e80ff 0x246c3888669017a) (w 0x152455f40238e0e 0x95412b82c8817b 0x136431580ac829b 0xee1ab803a815b)) (q (w 0x54e545843d175d 0x2b20acc1f90489 0xc40740ad891a 0x31c07c41618ff2) (w 0x2d4205bc2cd016e 0x2fc54940f986de 0xb3409e416f892e 0x184c2e98320827b)))) (q (q (q (w 0x1b8a0bac5df0706 0x10042028b5d0006 0x2f20b0c1610812 0x60e244846d136a) (w 0x61e2e285bf0b35 0x33606680d50e05 0x40608081070e05 0x19e033806b0e05)) (q (w 0x94c136827504e5 0x3ee15180fa8327 0x66610483dd1451 0x6fe12d82df1169) (w 0x7b20eec05f16d9 0x2e44eb41e1834e 0x7b61668329032a 0x13a4568817b1055))) (q (q (w 0x2f9a079c3dd01e6 0x2c20bdc2370e2a 0x48442140b18922 0x25141e6846c8243) (w 0x23bc46f8b510b7e 0xa6c38387051236 0x15245d0850d053e 0x15fc0c684dd15c2)) (q (w 0x8720fcc4530c5e 0x1c8447141fd88c6 0x185c3af87590d6a 0x6ae0d58ab88407) (w 0x2aa2103c3690c2d 0x85e2bf897d11de 0x1a340a18c211485 0xf34512421d9196))))) (q (q (q (q (w 0x49e09387348447 0x169a0adc36902b5 0x49e2bf8543024e 0x89e3c880b90f65) (w 0x1e42045c06d0115 0x6e420742298006 0x2e605c83148373 0x25aa031c10300c5)) (q (w 0x8840c5422b86fe 0xe619580388317 0x22a013c333004d 0x132c0a2408b8aae) (w 0x76195801c828b 0x1a320a1c5d90285 0x76c36842218bb2 0x2c62a680b083b7))) (q (q (w 0x3a111c4930445 0xccc102400f8c62 0x463168010840b 0x56a0eec54d03b9) (w 0x18b4005415b865e 0x18619580608017 0xa208dc0c70235 0x6040394029877e)) (q (w 0x2de1a480b680e7 0x632067cb25019d 0x223a0c0c4df06ea 0x112c34b42398006) (w 0xb34567830e847b 0x125c05f86268493 0x93e2448a928497 0x3ac129c59510b1)))) (q (q (q (w 0x95644b82190f3a 0x7c437a871f0185 0x3ac074824b02a2 0xd429088850f3a) (w 0x93a061c82b1166 0x22fc057848310aa 0x21b40618b010292 0x22b441588b3006e)) (q (w 0x15042ab88bb095a 0x30e44b882b04aa 0x1be439181d71159 0x22fc074c57f126a) (w 0x20ac5508b011176 0x25fa0a4c0c3112e 0xd448d85dd017e 0x22cc49a85490dea))) (q (q (w 0x5243ce882b02a3 0x22b20ebc8970186 0x23e4124424b8a8a 0xd4436832d0296) (w 0x1bf435a824b006e 0xb7442c88bf126a 0x1e740eb88bb101a 0x20ac27d88b30292)) (q (w 0x30e25680c3112e 0x22ec45f84ad01d1 0x37444b8aa11602 0x922074c82b0186) (w 0xd443688f9065a 0x4341258169006e 0x1bf440686b510b2 0x22cc0a889351176)))))) (q (q (q (q (q (w 0x124406180dd09f6 0x225c41580e90f3a 0x17c24880828187 0x20c553879c8107) (w 0x10c2ef84f30fb6 0x1f6a074c4cf0186 0xda4061821f01e6 0x162079c0e9117e)) (q (w 0xbbc23940598912 0x16406e8135015e 0x30c45686290bb2 0x3a445f8369099e) (w 0x122407981b30936 0xf7400b8a5481d3 0x5e24482090a9a 0x1ef403d84c702c9))) (q (q (w 0x67c0ca8bfb0ef2 0x48c27684f1015e 0x20c32f87db040a 0x3ac02f84910ec6) (w 0x10c26780e90f3a 0x2b0c0b0407b8186 0x1f603e87db1732 0xa8445683dd1651)) (q (w 0x20e061804300ba 0x1f431684391175 0x20c3bc81c90cb2 0x126c4c388bf095a) (w 0x1ee03d80c30086 0xfda03ec0270185 0x1ac427086d308fa 0xf740ec801707c2)))) (q (q (q (w 0x2bc099804d0a9a 0x210c16680571166 0x20e07680dd0912 0xf8406c84e103a1) (w 0x8242a683dd002e 0x22cc07680830912 0x210c16680570bba 0x6cc06180430912)) (q (w 0x1f6c1b480c300b2 0x1e7403d8843011e 0x1e7202bc48900fa 0x30c02b849b004e) (w 0x27c410d8ac480af 0x17244b7407b820e 0x15c436407d8212 0x2a5411b408390b2))) (q (q (w 0x2164047c20914aa 0x155402e84cf15a6 0x22ec57587790a32 0x10c22f84610836) (w 0x12b40d9849b0186 0xf740bd40e9912e 0x2b4c42c82090afe 0x22ec575877900ba)) (q (w 0x15045fd845b08ba 0x30c02185ef01d2 0x225c58088bf0936 0x1740a388ac81d3) (w 0x1b4422180c30ef2 0x15c2f7886d0a82 0x225c58088bf101e 0x3a42768519095e))))) (q (q (q (q (w 0x2162074c1b30936 0x126c07480f39292 0x23ec41f8b8081d3 0x12b454b80dd026a) (w 0x87c42185dd018a 0x12bc26788970186 0x13c45fd84c70f7a 0x3a428f851d09da)) (q (w 0x2baa083c49b0366 0x15c047886d1572 0x10c407804d095a 0x133c58088bf0186) (w 0x150444b80e90a3a 0x6cc56988590bde 0x40c37140578936 0x2ab402b8a6f11f6))) (q (q (w 0x126c08385eb0ba2 0x1b4404140578366 0x22fc24d880f1292 0x15e02b88971602) (w 0x2164112837500b1 0x30c44b8ad30fb6 0x15e02b8b01117e 0x15c3ce8027112d)) (q (w 0x1b5c09040598186 0x1bb436980b08107 0x22b43148083049e 0x225c02b879d0186) (w 0x1f2041c05910b2 0x2fc456862903d6 0x30c02184850106 0x28aa021c0570f3a)))) (q (q (q (w 0x5bc08486f10b92 0x15e24b80bf03d6 0x10e021805901e5 0x4c202cc54d1055) (w 0x88c4ce407d834e 0x1a1c48d8b910107 0x2534436408f8d12 0x8c4058c2970546)) (q (w 0x3b41128639011e 0x66408d879d117e 0x22144598027015a 0x8242ee830500b2) (w 0xb34025826f1056 0x10c45184871086 0x2c605888be8187 0x5a074c1af0679))) (q (q (w 0x21b40b680d90106 0x8dc02e877901d2 0x27c31f808f0162 0x1e7445f80ed044a) (w 0x9c056819907ba 0xc1402c88851166 0x9bc41582090bba 0x228c24382cd0096)) (q (w 0x20ac0f481e50086 0x662041c8430186 0x23e02188a3090e 0x210c41581eb1159) (w 0x37403e8224813f 0x2bc3de804d011e 0xbd44e582350f3a 0x256448d86451222)))))))) (q (q (q (q (q (w 0xc1402c86af0d62 0x12c41582090bba 0x228c2438843059a 0x5b203ec09f0086) (w 0x22cc55c886d06aa 0xa1c353408f901e 0x18fc0d3808f135e 0x2bc06280c70f7a)) (q (w 0x2e42047c5dd110a 0x1a841e883cd0fde 0x1e74047896f05ea 0xc4406e80eb044a) (w 0x2214459807d03b2 0x22ec2ee830500b2 0x9bc41582090106 0x121c42182cd0096))) (q (q (w 0x1f604f80431146 0x121c03e80ed0331 0x12c41580431146 0x2f2203ec843059a) (w 0x20aa041c4af0972 0x121c324408f804e 0x27e41580431146 0xee2058c1e716e1)) (q (w 0x2c40b6886d0362 0x2c61af88b3052e 0x20e436808303bd 0x2c411881e702da) (w 0x16402188a31166 0x23c3ce882b0412 0x22b429085d900fa 0x18fc00b87130d0e)))) (q (q (q (w 0xc1444280ed044a 0x164415871301ae 0x5e04f88ad0a42 0x27e1f180f50929) (w 0x148404f8b91002d 0x1644158209115a 0x5e02188a3090e 0x22b400b832f0105)) (q (w 0x1e7441580431146 0x22b200bc07d011e 0x164229863100ca 0x228c243882b065e) (w 0x87438f40658086 0x22b42ec852114c2 0x164243888500ca 0x134426b882b0412))) (q (q (w 0x19602188a3002e 0x22fc032865110d9 0x5c26d84d90fb6 0x10c451808f0f3a) (w 0x12e45e587bc802f 0x2524456849d03be 0x48441580431146 0x872032c01710b2)) (q (w 0x176437a85890962 0x148446086dd03be 0x20ac2438885115a 0x228c26c859900b2) (w 0x5c12940598086 0x25f446180a2802f 0x1c4c25884b711a2 0x16445680ab03be))))) (q (q (q (q (w 0x121c442859900ca 0x156441580431146 0x12e40c14017802e 0x22fc5fb87bd0c52) (w 0xdc436880f015a 0x1e74459848708a6 0x177402188a3002e 0x11544e040598a92)) (q (w 0x5a032c4d9090e 0x24e4436407d85d6 0x121c45980370107 0x23e02188a3002e) (w 0x1c1c4ab83eb0a09 0x121c374891b11a2 0x24844ab409f89b2 0x27c23683e707da))) (q (q (w 0x20a04fc4d9090e 0x2344382850b0c5e 0x80407a80408107 0x11cc04580810d4a) (w 0xfb40608a4d07fa 0x20c221844507e6 0x12c424388851166 0x2164047809f096e)) (q (w 0x22ec00b84d900fa 0x228c2ee879d00b2 0x1bd448d86f90086 0xf641f382508083) (w 0x1bd448d804107be 0x12c424388851166 0x22ec047809f096e 0x10c45185dd00b2)))) (q (q (q (w 0x10c45184d91182 0x89426d86788083 0x25341af87bd0fb6 0xb0c1ce898d17ee) (w 0x22b42a2803710da 0x203c4598041117e 0x1e7402188a3090e 0x10602c88bb002e)) (q (w 0x16445d82dd002d 0x1ef4112891e8103 0x21b403e81bd0362 0x177424388b3006e) (w 0x10402c80170f3a 0x228c04088bf09b2 0x18bc03240598086 0x6f40dd886d0ef2))) (q (w 0x228c04f84b90f7a 0x22fc02c85dd0086 0x1063ce80410102 0x22ec31484530179) (w 0x10c45184870aae 0x59802e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,2072663),(2,6235715653377287422097),(3,139103321989303),(5,8194885799887981708993058002346016),(6,59848063818106017361830023),(7,279803768724218858952743911441),(8,314471832996512338944708681748),(9,139102852333772),(10,9335065910730269368468),(11,16912810071),(12,67132504475162457479010545106352939040),(13,819741999438700567),(14,11437553313092724973609),(15,176478395007064),(16,3726494534708589043732),(17,106691098178248142907187205),(18,93091014622876103441031209),(19,47832447131673),(20,51177306249534998695370255992581406726),(23,11275640973),(25,59243416400319521383055493),(26,761166618121920564),(27,6235476935654840655937),(28,486444288784637993),(29,4685909879623765975069),(31,1391667813886107689),(32,1134954938410205208),(33,2064609),(34,972865490711117959),(35,7121267464103099834516),(36,11274756136),(37,92362802389045),(39,8302034753246746378385),(41,2596462901098639416655118619508756),(42,6678158251129471049753),(43,454894352247103513),(44,180336820297815),(48,9335178456732904366121),(49,5903674260050381250695),(51,761192459464155222),(52,15717068780756244143063044),(55,9408978994411341062297),(57,386578382959305066761281567924922548912145),(58,3726638650446420713492),(59,8117288054694178070661),(60,626470203544961933733667250324),(61,5172623573767927471671738209869975),(63,14093884491595690663998),(66,1139531664957128864),(67,62870636662092569238446220),(70,106390194929467784553562141),(72,6752314572629116993681),(73,6383334645262242160775),(74,792320314347832162433349648413),(75,792320315454636803556515323936),(76,9408965512754818834591),(77,8892168410377017901201),(80,194070581018644),(82,316947713075285790618017988644),(83,106115154305177),(84,911162558709727164256689332265),(85,195719848173609),(89,92364748529701),(90,8302034753246813479057),(91,51509329277412895980921297327997755398),(92,693273020434118518765669982216),(100,4685927888524717457449),(102,815235655193903190),(103,34897321298166321334025067479954176222689969340447),(109,1013416030373167263),(111,11437260579666835742739),(112,111225861386506744799698991),(114,16980566109),(115,7261974186584418511328205823664160),(120,96718234970215894479208465),(123,106390158108042179712901137),(124,14093889002892771680311),(125,89464679908407982143356964),(126,1148557005482795176),(127,869287647687991453),(128,824242854582845526),(133,1148557005482795170),(135,84628054292745778893062161),(136,815249949449183366),(138,1022577162761848142376085151782),(139,250090486702007284477437575176),(140,1531279404817424409),(142,1139534413736198301),(144,1474612),(147,316951037731983706089388015664),(158,11437260579116945711126),(159,99135754568064470842941457),(160,3137893),(161,195720318353509),(162,9334975841486903722141),(165,11437553313092724842521),(166,1080966726785761424),(167,1400675013140848681),(169,9408965509455076114599),(171,761198506106298407),(172,6494033129601170997381),(173,792320315454780923692930375697),(175,8301723966385389895701),(179,279807093712985204193801805841),(181,106390194929469984315285521),(184,3246919721188786954265),(185,1044931881915957381),(186,1148539963723669654),(187,693273020766173422891324063764),(188,314470926191642827008533577776),(192,2596462899286431404968425864560671),(195,4538385488073689104472),(197,1139534413736353945),(198,2596462899286431431994423353262112),(201,1144046812073926821),(208,124826313813712613996740646),(213,1085473623941308573),(214,1139534412930941085),(220,9335065917328211591327),(223,74356059173766546995822742),(224,869283249304879120),(225,1400679964231901222),(226,2576145827361938038853908814110737),(231,9408979023553701093538),(233,11363487114170879877149),(234,2596462897471861935289383862403080),(236,1396149973036736553),(237,106113946345617),(238,10920724723454508826649),(240,990879339733262483),(246,2596435651003860257738106603806745),(249,2576170584952838601561957374214188),(250,8117283551094550700165),(252,21103786607843360295329378775459151904),(254,9335137996364336988305),(255,98967590576260),(257,2596462902913688551205928337596454),(259,115457138711704186097508407),(261,4169419077552943144989),(264,262460819745340580137078677510),(267,124826276857169121710186558),(268,15571099801),(272,1603338648727339044),(275,702645110525304853),(276,16979787800),(277,869295345141883030),(278,135801834021017),(279,38690312209625145355517990),(281,8892344074404334141599),(284,2072676),(286,12987084341976047919136),(293,2064489),(295,186923755429908),(300,12550840488),(306,869299743725289634),(309,3874197742752631265241191791509512),(318,7969754634501483577489),(321,1148522919883980959),(326,12580972223035576041501),(334,9408979020804385071266),(341,837766848812695697),(342,1085469776657326242),(344,1085473625552068770),(349,2150098843603716468584700197396484),(350,1531279405153484820),(369,1148557009710866622),(380,16576921686),(398,104465886920854),(412,92362802372633),(418,11437553318590417379350),(419,626470203544961933733465890961),(430,1148524020133937302),(445,38689352906871869996204112),(472,76472860102845698757951650),(478,16510754985),(484,2596462902913208890840510437507104),(503,13208377720715113586735),(513,1148524020133838998),(528,16108069005),(539,140204712902846),(563,1112508417120149657),(570,2109620692288900960889202582781972),(571,2596435660676373745414097042931732),(601,871548477969045275582340005917),(608,38386641647448567822131225),(617,122408425186410819356295234),(631,16175005865),(636,869296994543542434),(640,250090486812575158929010638865),(644,111225898279995991730692144),(651,15053034108739421585474),(714,1900727),(715,21270000971880375883730585089565392964),(720,92363339276341),(746,7785350250207089180806),(772,132506184917144),(776,106390158108042179981344793),(802,3481897),(806,3547445),(819,3514649),(820,3547417),(821,1144046261780881473),(824,89464347826474012186419205),(825,196820165476431),(826,3547421),(827,869287647687991449),(840,3547433),(847,14942340130748496445506),(858,3547447),(859,229254953140312),(865,9408979020801700782242),(868,3547457),(872,106113745019025),(873,3481929),(877,14093884491595690549279),(885,16980344955),(887,1391676062706466836),(889,15571091608),(891,711616023815725079),(897,80273342496854),(902,3514721),(907,3481957),(913,3481959),(924,3481969),(932,17114833101),(944,725166955476254736),(946,12953567281),(966,6235715655576512020613),(977,287232617000162919006211440648),(999,689133764974657566),(1030,16174735529),(1055,972865490711134341),(1061,106393626163482031922216992),(1081,12987016787981905698841),(1087,1499225),(1089,8117382636334472208532),(1097,11437274090465718059055),(1103,14905446628856040955950),(1114,102266259734690),(1116,3456759796463128548495021526298933375638061060),(1124,99517144998021),(1125,3416421),(1130,3383607),(1131,13023977846617617973310),(1132,1785005566613209239622736215719956),(1135,14093884496544566616126),(1143,3383679),(1152,17114833116),(1154,9408979023552627327135),(1157,3137889),(1160,1387138925356941337),(1162,98966516703367),(1165,3416405),(1166,194070581051480),(1173,17114833132),(1177,16577372308),(1179,2089192),(1180,132504104542368),(1183,2596462900193605457090606491222064),(1186,262470492037476332793191841836),(1187,9076622340864785694855),(1188,1769655),(1189,12147990675),(1193,1148524019999645844),(1196,3416373),(1202,2924885),(1206,3514709),(1207,26598877040946585889177620),(1209,725163659089330240),(1213,139648580722783),(1214,3383655),(1217,2596405950115430896287499463950344),(1219,2089176),(1221,139104999973021),(1224,12282405012),(1225,106114684526745),(1226,53198639728292136364343429),(1227,93696436785893249061896230),(1228,7969754636151019479173),(1244,11437260579666835972134),(1252,11437553318590417379366),(1253,1531277205525930013),(1254,1085473625350619296),(1256,106692426240241958979567648),(1260,1878056576125435972),(1263,3514697),(1268,186923755470936),(1275,12282405028),(1276,140204713050284),(1278,130870057148278909912268808),(1279,855784546461016217),(1280,38387490355314592152240172),(1285,21269940112270350741253668589885849632),(1286,2596405950115430896287499598463008),(1288,2596435660676226135426110861844500),(1297,1265575272871657492),(1306,1148557009711120574),(1311,63475357754257671850197139),(1314,864783493203697717),(1315,99516809453721),(1316,76773873955536453938405523),(1319,316941969902780275445450670109),(1324,139104798769333),(1335,972865490711109768),(1336,12953321521),(1340,1148524018724503697),(1342,139100369068205),(1350,139102986346664),(1353,186923755438100),(1360,132506252026009),(1363,16510623897),(1365,99517748977817),(1371,16980590701),(1373,12544925480341807497284),(1378,1148524020133937318),(1384,15100870713),(1385,15100993689),(1387,123708011577497),(1393,1612349146718314534),(1394,100066162565253),(1396,15089914069593136472110),(1399,12544308441011691651140),(1402,16979435613),(1403,17114833005),(1406,316947712484917913868308840468),(1409,15385733114473745154116),(1411,115457138711697588155244575),(1412,6235715655576511996049),(1414,125731864331660682236395552),(1418,1531345377126187028),(1420,65591346981557736028971157),(1423,33853944744784538091667500),(1436,16980345011),(1443,1139516820744831124),(1448,14093889002892771704891),(1449,229252738228249),(1453,15033884824),(1454,119860593524822),(1465,12953452607),(1468,9335178533707510562978),(1473,140200686051488),(1474,17114595480),(1477,5903665252851260727429),(1479,14093889002892771729467),(1486,14093889002892973293630),(1487,14905541226988472623148),(1488,21269940117222110898395189689482346528),(1489,139104798285992),(1490,139102717911208),(1492,139104060448925),(1496,1612356293946572838),(1509,100617461932185),(1511,1085473624411054233),(1513,140204712927389),(1528,911162558709718157057434591273),(1533,138553096519884),(1534,1148524019194282144),(1541,13134604255219358924836),(1549,9335065917328211648672),(1559,8892199938872273248409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb0402c81db0499 0x1f6c3bc86d300da 0x6140cd886d0dda 0x104243819d1396) (w 0x10c45180170f3a 0x5c160899280cb 0x5c407867680fb 0x63c03e87788103)) (q (w 0x10c45180810fb6 0x21b42a4803680fb 0x121c45988bb00fa 0x10c45180170f3a) (w 0x5c125803680fb 0x10c45184871166 0xdc5e7886c806f 0x10400b879d00fa))) (q (q (w 0x93a01bc0650f7a 0x16445686cf1236 0x44c02186f28083 0xde01b80bf0082) (w 0x5c01b824b0069 0x4b44c840179166 0xde4c88120806b 0x225a020c6b71619)) (q (w 0x174c0a94043802e 0xe0c0ba835d0806 0xee411f807a80b3 0x178c4c385e90252) (w 0x1961ae8ac50706 0x225a03dc11710c1 0x2b4402b8837035a 0x1f610f8113093a)))) (q (q (q (w 0x1f41d8807b0f65 0x20dc02f84850ff2 0x127410f8ad100ae 0x225a02fc8970226) (w 0x87c02a888d002a 0x1ecc05f8837015e 0x264442640158176 0x20dc05780150666)) (q (w 0xce402b4015817e 0x87c5d24055843e 0x5402f8055106e 0x13e40ac4015912e) (w 0x33a02ac37904ca 0x1c1c38288cb11de 0x260a02bc62b01ee 0x11541e7805d0aa6))) (q (q (w 0x17e24281a5111e 0xf2203dc2bf0135 0x1f61b6819109be 0x20622283db1419) (w 0x2bf2041c7f90da1 0x225431583c90b7e 0x29e4163889912f6 0x71c1af80af0776)) (q (w 0x1f440c284b90ff2 0x34c3d9888d0106 0x10a041c88d0926 0x71c1da80830316) (w 0x20e12c82b08087 0x22e0e58ad71836 0x223a041c2c30105 0x2e9424284550082))))) (q (q (q (q (w 0x25ec0be8a8d095e 0x1b0c045888d0362 0xeec0e387710766 0x13ba045c7f90106) (w 0xeec04583bd08ce 0x21ca041c7f90106 0x22e19881a313a2 0x17aa00bc003002d)) (q (w 0x227c00c408f94b2 0x134c0054019812e 0x2c5a986c08017 0x114c2ec8477096e) (w 0x142a005c1a3079e 0x68c229800b0142 0x176451181248017 0x26e00187b2812f))) (q (q (w 0x27e40f80031055 0x2232050c49306f5 0x5aa051c7910432 0xd1c04d40ad923a) (w 0x2da058c4af0972 0x7d43e7403d807a 0xc3205bc06d0262 0xf6166830f007a)) (q (w 0x48205ec00310c1 0xcbc02440c185fa 0x4e0098bfa8093 0x284203ac49300e9) (w 0x3ac37b40c3833a 0x5600a888e818f 0x4a067c8d70a0d 0x17e43a48607094a)))) (q (q (q (w 0x3661ab81ec81af 0x3a626184cb0025 0x52a075c32d11b1 0x1e82076c75f0d6a) (w 0x38c02d81c10ec2 0xe7c0be811f024a 0x3d65c7821081e7 0xa7c2b781ef0149)) (q (w 0x3de0e189c8814b 0x2e2a07dc20901f5 0x11d2081c1a9020a 0x2c1a083c3d503e2) (w 0x18ac0c040ed81da 0x34c09041098afe 0x4360fb812081a7 0x48208bcaab0241))) (q (q (w 0xbfc090411b85f6 0x48e4648120823f 0x48206ac0d50241 0xb64090412583f6) (w 0x4b616d81208253 0x482099c2e503fd 0x2aec090414793ee 0x54653e81208293)) (q (w 0x4820a9ca590241 0x2e8c09041118222 0x3f607e812082b3 0x4820b0c8830241) (w 0x24cc0904165968e 0x5ae172891482d3 0x4820b6cbcb0241 0x1e4090416f9836)))))) (q (q (q (q (q (w 0x5d64a9812080f3 0x4820bdca470241 0x8b409041818316 0x62e4a581208307) (w 0x4820c7c2590241 0x42c0904199974a 0x66e0dc81208217 0x48201ac0350241)) (q (w 0x33409040838106 0x10e0218120819b 0x4820d4ca8d0241 0x2c4090408f811e) (w 0x48608081308163 0x2e2022c16b0089 0x7415d40b980b6 0x26e41b782cd0622))) (q (q (w 0x760f481e5065a 0x5ae488821f0165 0x12bc0a189650231 0x46630286070ad6) (w 0x13043e841ad8a92 0x6b444741b981b6 0x7720e0c5cd035b 0x1a9c46a8645003a)) (q (w 0x2244104816b0d42 0x4ca00ec32d10e2 0x5ae12381730326 0x197c46a8b731371) (w 0xeec0da87710172 0x177c196816b0402 0x155c2f784850586 0x1ecc17c801d103e)))) (q (q (q (w 0xdd40bf80ea82d7 0x89c0b587d1018e 0x17bc24281130f66 0xbe400e881f0aae) (w 0x55407983ba81d7 0x12143598667017e 0xb0c3e885ef0296 0x3ac40f81ab0aae)) (q (w 0xcb43fc8895003a 0x4743d981c105f2 0x22e2075c8970ff2 0x6e440f40238046) (w 0x1fe408e87b3003a 0x17e40d68894803b 0x121400e8899039e 0x1fe408e85eb0f66))) (q (q (w 0x37c07c88b8803b 0x41c5a986af0eae 0x21c444880bf079e 0x834290832d059a) (w 0x176c052836901ee 0x11ca079c57f0a92 0x193448d80df0052 0x1d5c104820f0d6a)) (q (w 0x1bac46f82030ebe 0x125c06c87b30992 0xb3407985dd017e 0xda4196857f0a92) (w 0xa64468861112e 0xea42868ae90a2d 0x177417940d9831a 0x2244ca40f9815e))))) (q (q (q (q (w 0x2dc00280e90f9e 0xe8c3d987d101f2 0xa5c0be819d0322 0x137406c408980da) (w 0xa6c40f8089031a 0x142405485a50ee2 0x1a84382873301e2 0x114c43888910d7e)) (q (w 0xbd405780048153 0x81c58385bf0fa2 0xbd2002c329059a 0x142df888d02be) (w 0x9140f1857f11be 0x27241a2820101ba 0xca4166862d06d2 0x1603688ef11aa))) (q (q (w 0x2de4468007112d 0x47a06cc0030fa1 0x207a074c5eb0ba2 0x1fe4447802101b6) (w 0x3c627d80b7109a 0x33407880db0095 0x213409d8ae5015e 0x21844b980b7107e)) (q (w 0x2424d84fb0ff2 0x4dc0d9811081b7 0x354092811f0276 0x3c656880090936) (w 0xca407ccad31099 0x3da078c0db01e2 0x18b42bf805302ae 0x2b4c4c3884d1132)))) (q (q (q (w 0x1ecc1ab85dd111e 0x2bc0688031019a 0x152406d80090936 0x2b92018caa1112a) (w 0x4ec09b81b315a6 0xc624d803100a7 0x225a029c49b00a5 0x36e1ab87b31752)) (q (w 0xe401f856b004a 0x223c01080f8804b 0x207c02980af019a 0x2600480f10062) (w 0x2cc2ed83cf0f45 0x126c569884d01d2 0x207c016802b009a 0x24447806b15a2))) (q (q (w 0x207c01280f88013 0x3143774025911e 0x12bc26487b303a6 0xae2ed856b0c06) (w 0xa9c32680050ee1 0x49c38d8713052e 0xf3c316802b0286 0x225c2f585cd05f2)) (q (w 0x151444a8ad3109a 0x126c2ed80251542 0x2d440f94005911e 0x111c22688ef11be) (w 0x165c389829b053e 0xf3c2ec8143024e 0x18b42bf85450a42 0xae0478896804b))))))) (q (q (q (q (q (q (w 0x225a016caa10936 0x126c01685eb02b2 0xca40154005800a 0x2b445508ad3109a) (w 0x225a002c49b000a 0x29c4064402b8302 0x90c1dd402d903e 0x474022870314de)) (q (w 0x1fe4015802d112e 0x25cc44780090936 0x218405180b7109a 0x1608984fb000a) (w 0x126c00289871131 0x80c3918bb0800b 0x15fc31680098d62 0x11c2015c3691392))) (q (q (w 0x1f4357896d007a 0x50c0c389d90e32 0xca407286050ad6 0x18bc24285cd0226) (w 0xbe41b48005111a 0xf3c2a285d9077a 0x50a016c4ef111e 0x2bc2b582bd12ca)) (q (w 0x15142e681690c0a 0xb40c187b30972 0x1444683bd111e 0xc61b481f8805b) (w 0x18a01cc20b111d 0xc43b8897b02fa 0x223c44c80ad0142 0x48c381810d13f2)))) (q (q (q (w 0x1ecc0c5817b01a6 0x224424284530072 0xb444a863110e2 0x4d201fc005111a) (w 0x64406981230f9e 0xe401887b302fa 0x223443888910926 0x22640168895000a)) (q (w 0x15a01fc03f130e 0xda43e8897b0926 0x22640d385d90a86 0x78c4808079111e) (w 0x1ecc3b8817b01a6 0xfc25784b90162 0x2254002888d10e2 0x444a2403f805a))) (q (q (w 0x1b6c03f8b51007a 0x2a410688d511de 0x22441b4857f0056 0xca4318811310e2) (w 0x12c425b85dd059a 0x1524002888d0926 0x4448088988023 0x12bc01f802d112a)) (q (w 0x343c687028023 0x2c241a283d701ba 0x1dc446a82170fa2 0x3c05481910402) (w 0xda42bf80310056 0xca431888711122 0xe43d98549059a 0x2254008803f0926))))) (q (q (q (q (w 0x36002888d005a 0x193428680890b59 0x1c6c3b887070e6a 0x18c40a1816713b2) (w 0x1444684530926 0x2adc1e788950a92 0x3444c85f9111e 0xfc19482cd0022)) (q (w 0x3644b8861005a 0x9f40dd89990201 0x69c0338138801f 0x7144bd81e1020a) (w 0x12e43d9800f0ee2 0x30a008c899095e 0x1dc400787b3018a 0x124c1e78011015a))) (q (q (w 0x226433584530afe 0x176c4068987112a 0x14446888f0a8a 0x3e006884d10c2) (w 0x12e43188453149d 0xef444a4011833a 0x203442640118022 0x244122402b801a)) (q (w 0x32c38182150646 0x1b43fc81010242 0x64423b402d8376 0x40c1e587d10073) (w 0x1b401680d10066 0x1f441e78038805b 0x25ea019c103111e 0x28413a80931256)))) (q (q (q (w 0x32c381888f0266 0x177401680330242 0x1b400887b30376 0x21342f0800f090a) (w 0x114c4308631001a 0xac44a8005111a 0x27a4447402d912e 0x64428687071236)) (q (w 0x2bc09081030fa2 0x443d981bb005a 0x1784007848500da 0x2184318800d109a) (w 0x2254002888d08a6 0x34403b402b8056 0x2ce4191402d8376 0x32c3818033842a))) (q (q (w 0xb408081210073 0x6ec44b802b095e 0x223403680110f66 0x21342f08861000a) (w 0xae0078485001a 0xb608085e10071 0x632019c5e10065 0x240444c897b0afe)) (q (w 0x1c0c170832106be 0x178409081a70066 0x1dc422a81a5090a 0x203444a86310202) (w 0x223444b802d10c2 0x3c01584af000a 0x58a019c00d109a 0x84c12089371492)))))) (q (q (q (q (q (w 0x4bc17083230642 0x225c016803300ce 0x40400785e1095e 0x2262016c00d109a) (w 0x2e842b5857f1256 0x1524153803382ce 0x121440688950c62 0x115443081a5001e)) (q (w 0x14446802b0ee2 0x225c016800d109a 0x18c40d28032805b 0x4143c64033854e) (w 0x22642bf81c512f6 0x152401984af1202 0xb444b880d112a 0x3c242800d109a))) (q (q (w 0xac3b8845510c2 0x1eca015c005111a 0x3c242802b0022 0x17844308005111a) (w 0x251a007c00d109a 0x4a406a80cd0202 0x21342f0800f006e 0x1d94284400f801a)) (q (w 0x15fc31581a10e66 0xc6c032889912f6 0x1444682010632 0x3c40688950a92) (w 0xb7c27c83b28023 0x1ac0088055063e 0x3c02387f90202 0x12140be818c8023)))) (q (q (q (w 0xd7c03381370262 0xae191831d05c2 0xb615a83170765 0xc841af822f111d) (w 0x18ac0158201005a 0x6fc44c897b0afe 0x11c008822b00b2 0x1444684530ff2)) (q (w 0x46007880d112a 0x1fe40088b190bd5 0x6f40424011801e 0x1fe425784b90f66) (w 0x13541a989448057 0x141403981ef0ada 0x19cc1f782210286 0x19d44be87170e0e))) (q (q (w 0x1bc437486ed1236 0x22640ba80c508de 0x4ac08487b30ee2 0x22440be81bd038e) (w 0x1214008884d10e2 0x225422985e90a82 0x1fe433b87d1077a 0xac44783cf0a42)) (q (w 0x223400788970bd6 0x242c583402d800a 0x25ec2bf862b0a06 0xac0168bfd1132) (w 0x19dc44a84530fa2 0x225c2f583bd090a 0x22343fc8011109a 0x180a008c00f000a))))) (q (q (q (q (w 0x1ecc2b581851096 0x1ce438689930b4a 0x24fc3ad875d052e 0x15fc3158453173a) (w 0x177c4bd85cd0a92 0x1f441ba8005111a 0x21343fc800f0cee 0xb600882f90bc2)) (q (w 0x3c01689391129 0xac0204033912e 0x13bc22a8485111e 0x25ec44b802d112a) (w 0x5f40e381b10ee2 0x3c00885df0066 0x223a007c005111a 0x20c0ec8011829e))) (q (q (w 0x24fa015c00f103e 0x15fc3158459054a 0x45435f402d8a96 0x2184317815b0092) (w 0x223401688950056 0x3c40f8209000a 0x141c4ec8706805b 0x12bc4478493079e)) (q (w 0x1ecc317803b0352 0x1dc40e381bb10c2 0x5f40078375005a 0xb6002888d09be) (w 0x6ec430803b0f65 0x277c09f8771038e 0xf3c01b80ab0e32 0x12140958541111e)))) (q (q (q (w 0x1444689490bd2 0x21342f0800f103e 0xa8c0bc402d805a 0x152c26f886106da) (w 0x22342bf800f103e 0x156449b4033800a 0x225c0168899001e 0xc3416580c0806f)) (q (w 0x15ac0a1871b0d6a 0xd9c02480611256 0x15342fc884d0412 0xe64478861103e) (w 0x277c0dd813f0ee1 0x2ac06287190f66 0xe40858a4500ea 0x1214095888f079e))) (q (q (w 0x1444687f90bd6 0xb444c854d05f2 0x73c007881f112e 0xb444c82f9006e) (w 0x1b3a016c7f9112e 0x12141e7813f1606 0x17a44c38541111e 0x2234317889905f2)) (q (w 0x2184007881f000a 0x1f440d787710362 0x17a01bc897005a 0x178442640398972) (w 0x261c44c85eb03aa 0x5f4002888d0072 0x218415081a70f66 0x1742a680370362)))))))) (q (q (q (q (q (q (q (w 0xb43e881af0ee2 0x7e2016c00f103e 0xde1af84b90926 0x39c577823d0d3d) (w 0x25f44b6870d0032 0x1c6c38987190d92 0x14842ed83cf0156 0x22442f5888f090a)) (q (w 0x207c002888d10e2 0x662f0800f0b42 0x18c2ea8a3f0e05 0x414016800f0ff2) (w 0x1d4447403b8206 0x1dc43e8803b015e 0x6740d281910f66 0x207c002888d0032))) (q (q (w 0xa7200cc00f0b42 0x156401dc9370ff2 0x3c00c8899126e 0x17e4030888e8033) (w 0x2134007881f1132 0x444e4403d8032 0x644268209007a 0x2132008c00f103e)) (q (w 0x17e444780610076 0x18c431788951132 0x207c002888d0022 0x207c2a68897001e) (w 0x3c0cc4011801e 0x25200cc011112e 0x124c0248369003e 0x1ada00fc4b90c5e)))) (q (q (q (w 0xbc0a3403b8926 0x1c1c2868443013a 0x7c42680350076 0x12e401c877100f6) (w 0x124c01687f9033a 0x3c0c7888f103e 0x2264002888d0c5e 0x1abc4cb401f8022)) (q (w 0x12425786b70596 0x21340b080c10412 0x44016816d01a6 0x207c002888d0926) (w 0x185a017c88f001e 0x280458f8b9f030e 0x1d5c04684b30d3e 0xd641a889d90e0e))) (q (q (w 0x67425c801f0102 0x18bc00c802f0f66 0x124c43888911132 0x207c2a68005111a) (w 0x2254007888f079e 0x12e433880688033 0xb5407789e91526 0x1a444b6830d0626)) (q (w 0x50c38d87190d6a 0x1f441af892b0ad6 0x2641048049146a 0x3f45bc884d0b22) (w 0x63c00c85df0bf2 0x225c249854d111e 0x1444681130ff2 0x2254008800f103e))))) (q (q (q (q (w 0x1f4401b89fe8033 0x22643d9819d0066 0x2244085816d0252 0x1444688710ff2) (w 0x225c00c8011073e 0xbe57b8898803f 0x21c444880311416 0x207c15186310a96)) (q (w 0x225c00c8453001e 0x2234249801f109a 0x22340ce84b9000a 0xbc5f84031800a) (w 0x1a4446a873d132e 0x78c16580fb0d0e 0x152c008817b022e 0x223400c84530c62))) (q (q (w 0x207c1048897000a 0x3c00f884d0092 0x4401887b28023 0xa240a688b48023) (w 0x20c02183bb02a2 0x3c3fc8165076a 0x225c0088861005a 0x82400481d88033)) (q (w 0x218401683b48013 0x84447401f8022 0x207c00c80c50096 0x21fc0674021801e) (w 0x22640c2862b0afe 0xe041c187d112f6 0x84426801f06be 0x223400888610972)))) (q (q (q (w 0xd7c015401f800a 0x225c4e683b5109a 0xb43fc801f112a 0xeea00fc01110c2) (w 0x8608b812d0562 0x1dc402e826b0769 0x8242a68297058e 0x2134010804b1326)) (q (w 0x207c3fc8895185e 0x44430802d001e 0x2182010c01f0f66 0x7c3d980111326) (w 0x1cf402e89fc8057 0x1f4436885090ee2 0x18ac2bf800906ea 0x2184002888d0ff2))) (q (q (w 0x824010854b0022 0xa5c007804b103e 0x1bc44b40098056 0x21843fc80091132) (w 0x2600f87b30022 0xa5c4bd835f02f1 0x15fc4c980a7076a 0x144468b831132)) (q (w 0x1ecc0088861005a 0x207c010854b003e 0x2400c400f801e 0x2132004c00f109a) (w 0x2d2007c01b018e 0x2fc087401188ca 0x46c0f18c0a8033 0x2fc005401b9196)))))) (q (q (q (q (q (w 0xc002400b8926 0x7200fc229000b 0x7600f800301d6 0x1dc200fc4f1009d) (w 0x27c0b781cd0a02 0x26c11c8015079e 0x66c08e80d9001e 0xc11487f9092e)) (q (w 0x76182801d000a 0x5dc2e9801b0cc1 0xf3c2a280bb0232 0x9444a401b8bb2) (w 0x173444c856b077a 0x13243038bd30c16 0xc448801b0f66 0x38c19883050002))) (q (q (w 0x6e00e80bd06ce 0xda444c82f91209 0x46404d402186be 0x15142fc8bd3004b) (w 0x15144c580248057 0x237c0a08220804b 0xef408d889503c6 0x942e685d30be2)) (q (w 0xc010802b1132 0x7405e801b01b2 0x2a9a00dc5210a8a 0x6c1148aa102a6) (w 0xf3c0a4401b8472 0x18b4079402d9236 0xbc0158898805f 0x7400688950f22)))) (q (q (q (w 0x13b45ae402b8006 0x6dc00881fd0466 0x6419f8771055a 0x198444980df1172) (w 0xc140008b530d5e 0x148408387f91122 0x25bc0f781710fa2 0x151419482cd079e)) (q (w 0xa343d94001817e 0x425784c908de 0x2fc0b887d10042 0x155c1148003079e) (w 0xca411c802b1542 0x6c166801d017a 0x125c00687908003 0x600e80010006))) (q (q (w 0x27c11480270029 0x27a001c0050002 0x21344068005802a 0x182400487910006) (w 0x243c880050012 0x2400a8790800b 0x1c426400d813e 0x35c21b4007803a)) (q (w 0x562ef801185c6 0x6600480071709 0x462ef835f0021 0x223426481d30f65) (w 0x1c3448084af10e6 0x4f435786b312b2 0x1444a884d001e 0x243c883370022))))) (q (q (q (q (w 0x132408c87b2801f 0x243c888950a92 0x17e40028607111e 0x860048b5a803b) (w 0x2132007c00f003a 0x3c00a83950006 0x37c44980228007 0x22c388834f0d6a)) (q (w 0x126431881a310e6 0xb342578003111a 0xa0c426860704ba 0xcdc0078015072a) (w 0x1e443fc88711122 0x17e400288950012 0x6443040038022 0x424e40038006))) (q (q (w 0xc2f5810b109a 0x3400487f90bbe 0x1424e808e8003 0x46444740038012) (w 0xc26485490f66 0x1444a80090f22 0xb43ab40038c0e 0x1764003886111be)) (q (w 0x17ac4478485093a 0xd7c00185cd0be2 0x226400288950012 0x8ec0a340038002) (w 0x16542f08129063e 0x121400d849c801f 0x3c42680090bd6 0x140a9800d0006)))) (q (q (q (w 0x2184003888c8007 0x1444a862d0c56 0x1842007c0011132 0x1ce438885a515ea) (w 0x4622986650cd2 0x2e200ac0070041 0x1ecc3b881970022 0x3b43e880ff0da2)) (q (w 0x126400a884d065a 0x243c887f90a92 0x444c857f001a 0x3c0018005112a) (w 0x223a003c007111a 0x243c883370016 0x444c889110e2 0x21840078005112a))) (q (q (w 0x572005c003000e 0x27406d867500e2 0x145430087b30de2 0x12bc2648b150a26) (w 0x1dc4155804d0bb6 0x121405f809700b6 0x17f41e78861066e 0x22344478949004a)) (q (w 0x22640058029109a 0x243c880030002 0x1444a8007001e 0x2b8a008c00d0ff2) (w 0x1cd43ab80e101ea 0x182c5a9856b0e3e 0x224404b80510022 0x12142a48337043e))))))) (q (q (w 0x15fc43085db014a 0x223c4a483cf017e 0x2c014884d001a 0x1e4400180011132) (w 0x2254003800f0012 0x10740434001800a 0x182c0098421028a 0x1f4415584c9003e)) (q (w 0x6540c487710f66 0x17f4000817d033e 0x223444780250bf6 0x3400388610016) (w 0x1fe40048791000a 0x17112e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h41 h42 h51 h59 h62 h92 h94 h100 h107 h114 h122 h124 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,Z936,(R u101 Z1890 101),Z3192⟩,⟨⟨Z300,Z4095,Z300,Z300⟩,(R u21 Z1142 21),(R (R Z2194 u41 41) u59 59),Z3495⟩,⟨Z541,(R (R Z1339 u94 94) u122 122),Z2443,Z3746⟩,⟨Z779,Z1585,(R u51 Z2812 51),Z3920⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,Z991,(R u101 Z1941 101),(R Z3258 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4137,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R u37 Z2278 37),Z3563⟩,⟨Z589,(R Z1390 u92 92),(R u57 (R u51 Z2490 51) 57),Z3787⟩,⟨Z795,Z1609,Z2869,Z3940⟩⟩,⟨⟨⟨Z113,Z4046,Z113,Z113⟩,Z1025,Z2009,Z3327⟩,⟨Z476,Z1225,Z2358,Z3615⟩,⟨Z622,(R u21 Z1449 21),Z2647,Z3835⟩,⟨Z817,(R u37 (R u1 Z1672 1) 37),(R u57 Z2916 57),Z3961⟩⟩,⟨⟨⟨Z162,(R Z4069 u107 107),Z162,Z162⟩,(R u21 Z1078 21),Z2052,Z3433⟩,⟨Z516,(R u121 Z1277 121),Z2394,Z3668⟩,⟨Z710,Z1554,(R u37 (R u21 Z2720 21) 37),Z3896⟩,⟨(R u85 (R u65 Z875 65) 85),(R u51 Z1782 51),(R u124 (R u121 Z3029 121) 124),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u51 Z945 51),(R u101 Z1898 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z335,Z4101,Z335,Z335⟩,(R u85 Z1157 85),(R u42 (R u36 Z2225 36) 42),Z3509⟩,⟨Z555,Z1349,Z2459,Z3760⟩,⟨Z783,Z1589,(R u51 Z2823 51),Z3924⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1000,(R u37 Z1961 37),(R Z3262 u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4143 u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1213,(R u101 Z2313 101),Z3569⟩,⟨Z598,Z1395,Z2563,Z3810⟩,⟨Z805,Z1629,Z2882,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1039 u92 92),Z2019,Z3335⟩,⟨Z480,Z1231,Z2371,Z3619⟩,⟨Z650,(R u85 Z1490 85),(R u51 (R u36 Z2653 36) 51),Z3854⟩,⟨Z821,(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),Z3965⟩⟩,⟨⟨⟨Z178,Z4074,Z178,Z178⟩,(R u21 Z1083 21),(R (R Z2112 u106 106) u107 107),Z3439⟩,⟨Z521,Z1296,Z2401,Z3707⟩,⟨Z724,Z1560,(R u101 (R u85 Z2746 85) 101),Z3901⟩,⟨Z897,(R u36 Z1822 36),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,(R u37 Z1908 37),Z3225⟩,⟨⟨Z360,(R Z4127 u107 107),Z360,Z360⟩,(R u85 Z1170 85),(R u36 Z2232 36),Z3515⟩,⟨(R Z564 u107 107),(R Z1365 u59 59),Z2468,Z3764⟩,⟨Z787,Z1596,Z2841,(R Z3930 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1011,(R u37 Z1971 37),Z3284⟩,⟨⟨(R u42 Z463 42),Z4154,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1217,(R u42 Z2330 42),Z3577⟩,⟨(R Z612 u92 92),Z1400,(R u51 Z2604 51),Z3823⟩,⟨Z809,(R (R Z1653 u92 92) u94 94),Z2889,Z3948⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4057 u114 114),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,Z3345⟩,⟨Z496,(R u57 Z1245 57),Z2383,Z3654⟩,⟨(R Z669 u69 69),Z1503,Z2660,Z3875⟩,⟨Z830,(R u42 (R u36 Z1727 36) 42),(R u121 Z2938 121),(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z4083 u107 107),Z247,Z247⟩,(R u85 Z1106 85),(R u42 (R Z2140 u41 41) 42),Z3449⟩,⟨Z530,Z1310,Z2417,Z3715⟩,⟨Z751,Z1569,(R Z2777 u62 62),(R Z3908 u107 107)⟩,⟨Z903,(R u36 Z1834 36),Z3105,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z984 u115 115),Z1931,(R Z3234 u59 59)⟩,⟨⟨Z403,(R Z4132 u107 107),Z403,Z403⟩,Z1187,(R u36 Z2241 36),Z3522⟩,⟨Z568,Z1381,(R Z2484 u128 128),Z3782⟩,⟨Z791,Z1600,Z2859,Z3935⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1015,(R u101 Z1986 101),Z3321⟩,⟨⟨Z471,Z4161,Z471,Z471⟩,Z1221,(R u42 Z2342 42),Z3598⟩,⟨(R Z616 u92 92),Z1408,(R (R u51 Z2615 51) u59 59),Z3829⟩,⟨Z813,(R (R Z1657 u92 92) u128 128),(R Z2907 u128 128),Z3955⟩⟩,⟨⟨⟨Z158,(R Z4063 u62 62),Z158,Z158⟩,(R u85 Z1069 85),Z2031,Z3412⟩,⟨(R Z507 u106 106),(R u121 Z1265 121),Z2388,Z3661⟩,⟨Z683,Z1514,(R (R (R Z2696 u100 100) u114 114) u115 115),Z3883⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R u57 (R u42 Z2954 42) 57),Z3977⟩⟩,⟨⟨⟨Z287,(R Z4087 u114 114),Z287,Z287⟩,(R u21 Z1130 21),Z2188,Z3463⟩,⟨Z534,Z1314,(R Z2434 u107 107),Z3721⟩,⟨Z772,Z1580,Z2799,(R Z3916 u62 62)⟩,⟨Z921,(R u36 Z1843 36),(R u121 Z3132 121),(R Z3998 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,Z941,(R u101 Z1891 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4096,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1144 21),(R (R Z2196 u41 41) u59 59),Z3501⟩,⟨Z543,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2456,Z3756⟩,⟨Z780,Z1586,(R u51 Z2813 51),Z3921⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4026 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,Z1958,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4139 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,(R u37 Z2285 37),Z3564⟩,⟨Z590,(R Z1391 u92 92),(R (R Z2537 u114 114) u115 115),Z3789⟩,⟨Z796,Z1620,Z2873,Z3941⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4048 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1034,Z2011,Z3328⟩,⟨(R u42 Z477 42),Z1226,Z2365,Z3616⟩,⟨(R Z643 u5 5),(R u21 Z1458 21),(R u51 Z2648 51),Z3837⟩,⟨Z818,(R u37 (R u1 Z1678 1) 37),(R u57 Z2918 57),Z3962⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,(R u21 Z1079 21),Z2053,Z3434⟩,⟨Z518,Z1282,Z2395,Z3670⟩,⟨(R Z720 u94 94),Z1557,(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨Z883,(R u51 Z1785 51),(R u121 Z3038 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u51 Z946 51),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z344,Z4102,Z344,Z344⟩,(R u85 Z1159 85),(R u42 Z2227 42),Z3510⟩,⟨(R Z560 u107 107),Z1358,Z2460,Z3761⟩,⟨Z784,Z1591,(R u51 Z2824 51),Z3925⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4032 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1003,(R u37 Z1962 37),Z3272⟩,⟨⟨(R u65 Z450 65),(R Z4144 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1214,(R u101 Z2322 101),Z3570⟩,⟨Z604,Z1396,Z2565,Z3813⟩,⟨Z806,Z1630,Z2884,Z3945⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,(R Z1040 u92 92),(R u36 Z2022 36),Z3337⟩,⟨Z486,Z1235,Z2375,Z3620⟩,⟨Z656,(R u85 Z1493 85),(R u51 Z2654 51),Z3861⟩,⟨Z822,Z1712,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z3966⟩⟩,⟨⟨⟨Z181,Z4075,Z181,Z181⟩,(R u21 Z1085 21),(R u42 Z2135 42),Z3445⟩,⟨Z522,Z1302,Z2411,Z3708⟩,⟨Z747,Z1562,Z2753,Z3902⟩,⟨Z898,(R u36 Z1824 36),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u37 Z1910 37),Z3231⟩,⟨⟨Z400,(R Z4128 u107 107),Z400,Z400⟩,(R u85 Z1171 85),(R u42 (R u36 Z2234 36) 42),Z3517⟩,⟨Z565,(R Z1366 u59 59),Z2472,Z3775⟩,⟨Z788,Z1597,Z2842,Z3931⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,Z1012,(R u37 Z1972 37),Z3317⟩,⟨⟨Z465,(R Z4158 u62 62),Z465,Z465⟩,Z1218,Z2333,Z3578⟩,⟨Z613,Z1402,(R u51 Z2607 51),Z3826⟩,⟨Z810,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2897,(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4059,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1060 85),(R u36 Z2028 36),Z3351⟩,⟨Z497,(R u57 Z1248 57),Z2385,Z3656⟩,⟨(R Z670 u69 69),Z1506,(R u36 Z2663 36),Z3880⟩,⟨(R u21 (R u1 Z836 1) 21),(R u42 Z1729 42),(R u121 Z2941 121),Z3972⟩⟩,⟨⟨⟨Z261,(R Z4084 u107 107),Z261,Z261⟩,(R u85 Z1108 85),(R u42 (R Z2141 u41 41) 42),Z3454⟩,⟨Z531,Z1311,Z2418,Z3716⟩,⟨Z754,Z1571,(R Z2778 u62 62),Z3909⟩,⟨Z904,(R u36 Z1837 36),(R u57 Z3117 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z985 u115 115),(R u101 Z1933 101),(R Z3236 u59 59)⟩,⟨⟨Z404,(R Z4133 u114 114),Z404,Z404⟩,Z1191,(R u124 Z2268 124),Z3524⟩,⟨Z573,Z1384,(R Z2485 u128 128),Z3783⟩,⟨Z792,Z1603,Z2861,Z3936⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4042 u114 114),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1019,(R u101 Z1987 101),Z3322⟩,⟨⟨(R u42 Z472 42),(R Z4163 u62 62),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1222,Z2344,Z3610⟩,⟨(R Z617 u92 92),Z1411,(R (R u51 Z2616 51) u59 59),Z3830⟩,⟨Z814,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2910 u128 128),Z3957⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4064,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 (R Z1075 u69 69) 85),Z2045,Z3424⟩,⟨(R Z510 u106 106),(R u121 Z1268 121),Z2389,Z3663⟩,⟨Z694,Z1517,(R u37 (R u21 Z2710 21) 37),Z3884⟩,⟨(R u85 (R u65 Z862 65) 85),(R u51 (R u36 Z1771 36) 51),(R u57 Z2955 57),(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z288,(R Z4088 u114 114),Z288,Z288⟩,(R u21 Z1131 21),(R (R Z2191 u41 41) u59 59),Z3467⟩,⟨Z536,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2435,Z3722⟩,⟨Z775,Z1582,(R Z2802 u114 114),Z3917⟩,⟨Z923,(R u36 Z1844 36),(R u121 Z3137 121),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4007,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u51 Z943 51),(R u101 Z1894 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z331,(R Z4099 u62 62),Z331,Z331⟩,(R u21 Z1145 21),Z2223,Z3505⟩,⟨Z544,Z1341,Z2457,Z3758⟩,⟨Z781,Z1587,Z2814,Z3922⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,Z994,(R u37 Z1959 37),(R Z3260 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1201,(R u101 Z2304 101),Z3566⟩,⟨Z591,(R Z1392 u92 92),Z2560,Z3791⟩,⟨Z797,Z1627,Z2880,Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4049,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1036 u92 92),(R u36 Z2016 36),Z3331⟩,⟨(R u42 Z478 42),Z1227,Z2369,Z3617⟩,⟨Z645,(R u85 Z1487 85),(R u51 (R u36 Z2650 36) 51),Z3840⟩,⟨Z819,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z3963⟩⟩,⟨⟨⟨Z173,(R Z4071 u114 114),Z173,Z173⟩,(R u21 Z1080 21),Z2057,Z3436⟩,⟨Z519,Z1288,Z2399,Z3672⟩,⟨(R Z722 u94 94),Z1558,(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨Z894,(R (R (R Z1815 u100 100) u107 107) u115 115),(R u124 Z3086 124),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4013 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 Z954 51),Z1905,Z3211⟩,⟨⟨Z346,(R Z4124 u107 107),Z346,Z346⟩,(R u85 Z1166 85),(R u36 Z2228 36),Z3512⟩,⟨(R Z561 u107 107),(R Z1363 u59 59),Z2461,Z3762⟩,⟨Z785,Z1592,Z2830,Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1006,(R u37 Z1969 37),Z3273⟩,⟨⟨Z455,(R (R Z4146 u62 62) u114 114),Z455,Z455⟩,Z1215,Z2325,Z3572⟩,⟨Z606,Z1397,Z2567,Z3816⟩,⟨Z807,Z1631,Z2885,Z3946⟩⟩,⟨⟨⟨Z141,(R Z4055 u107 107),Z141,Z141⟩,(R Z1041 u92 92),(R u36 Z2023 36),Z3339⟩,⟨Z488,(R u57 Z1239 57),(R Z2377 u106 106),Z3652⟩,⟨(R Z666 u69 69),(R Z1496 u94 94),(R u51 (R u36 Z2657 36) 51),Z3866⟩,⟨Z823,(R u42 (R u36 Z1723 36) 42),(R u121 Z2935 121),Z3967⟩⟩,⟨⟨⟨Z184,(R Z4077 u62 62),Z184,Z184⟩,(R u85 Z1103 85),(R u42 (R Z2138 u41 41) 42),Z3446⟩,⟨Z528,Z1305,Z2412,Z3712⟩,⟨Z748,Z1563,Z2765,Z3903⟩,⟨Z899,(R u36 Z1830 36),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R u37 Z1911 37),(R Z3232 u59 59)⟩,⟨⟨Z401,(R Z4129 u107 107),Z401,Z401⟩,Z1180,(R u42 Z2236 42),Z3519⟩,⟨Z566,(R Z1367 u59 59),Z2474,Z3776⟩,⟨Z789,Z1598,(R Z2855 u115 115),(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z1013,(R u37 Z1974 37),Z3318⟩,⟨⟨(R u42 Z466 42),(R Z4159 u62 62),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1219,(R u42 Z2336 42),Z3579⟩,⟨(R Z614 u92 92),Z1405,(R u51 Z2610 51),Z3827⟩,⟨Z811,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2898,Z3952⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,(R u85 Z1062 85),(R u36 Z2029 36),Z3353⟩,⟨Z499,(R u57 Z1251 57),Z2386,Z3658⟩,⟨Z671,Z1511,(R u36 Z2666 36),Z3881⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1732 42),(R u121 Z2944 121),(R Z3973 u114 114)⟩⟩,⟨⟨⟨Z262,Z4085,Z262,Z262⟩,(R u85 Z1109 85),(R u42 (R Z2142 u41 41) 42),Z3458⟩,⟨Z532,Z1312,Z2428,Z3718⟩,⟨Z757,Z1572,Z2793,(R Z3910 u114 114)⟩,⟨Z906,(R u36 Z1839 36),(R u57 Z3118 57),Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,(R Z988 u115 115),(R u101 Z1934 101),(R Z3237 u59 59)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,Z1193,(R (R (R Z2271 u100 100) u106 106) u107 107),Z3525⟩,⟨Z587,(R Z1388 u92 92),(R Z2486 u128 128),Z3784⟩,⟨Z793,Z1605,Z2862,(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u101 Z1998 101),Z3323⟩,⟨⟨(R u42 Z474 42),Z4164,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1223,(R u42 Z2347 42),Z3613⟩,⟨Z618,(R Z1419 u60 60),(R (R u51 Z2618 51) u59 59),Z3832⟩,⟨Z815,Z1659,(R Z2911 u128 128),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4065,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1076,Z2046,Z3427⟩,⟨Z512,(R u121 Z1271 121),Z2390,Z3665⟩,⟨Z697,(R Z1524 u62 62),(R u37 (R u21 Z2716 21) 37),Z3885⟩,⟨(R u85 (R u65 Z868 65) 85),(R u51 (R u36 Z1773 36) 51),(R u57 (R u42 Z2956 42) 57),Z3980⟩⟩,⟨⟨⟨Z290,Z4091,Z290,Z290⟩,(R u21 Z1133 21),(R Z2192 u41 41),Z3488⟩,⟨Z538,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2437,Z3724⟩,⟨Z777,Z1583,Z2806,Z3918⟩,⟨(R Z932 u114 114),(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u101 Z1895 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z334,(R Z4100 u62 62),Z334,Z334⟩,(R u85 Z1156 85),(R u42 Z2224 42),Z3508⟩,⟨Z546,Z1346,Z2458,Z3759⟩,⟨Z782,Z1588,Z2815,Z3923⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,Z997,(R u37 Z1960 37),(R Z3261 u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4142 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R u101 Z2311 101),Z3568⟩,⟨Z595,Z1393,Z2562,Z3792⟩,⟨Z804,Z1628,Z2881,Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u92 92),(R u36 Z2017 36),Z3333⟩,⟨(R u42 Z479 42),Z1228,Z2370,Z3618⟩,⟨Z647,(R u85 Z1488 85),(R u51 Z2651 51),Z3841⟩,⟨Z820,(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),Z3964⟩⟩,⟨⟨⟨Z175,Z4073,Z175,Z175⟩,(R u21 Z1081 21),(R Z2058 u100 100),Z3437⟩,⟨Z520,Z1291,Z2400,Z3680⟩,⟨(R Z723 u94 94),Z1559,(R u101 (R u85 Z2745 85) 101),Z3900⟩,⟨Z896,(R u36 Z1821 36),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u51 Z956 51),(R u37 Z1907 37),Z3220⟩,⟨⟨(R Z352 u69 69),(R (R Z4125 u107 107) u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),Z2230,Z3514⟩,⟨(R Z563 u107 107),(R Z1364 u59 59),Z2462,Z3763⟩,⟨Z786,Z1595,Z2840,Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1007,(R u37 Z1970 37),Z3274⟩,⟨⟨Z459,(R Z4147 u114 114),Z459,Z459⟩,Z1216,Z2329,Z3574⟩,⟨Z609,Z1399,(R u51 Z2601 51),Z3820⟩,⟨Z808,Z1632,Z2886,Z3947⟩⟩,⟨⟨⟨Z149,Z4056,Z149,Z149⟩,(R u21 Z1044 21),(R u36 Z2024 36),Z3341⟩,⟨Z491,(R u57 Z1242 57),Z2382,Z3653⟩,⟨(R Z668 u69 69),Z1501,(R u36 Z2659 36),Z3868⟩,⟨Z825,(R u42 (R u36 Z1726 36) 42),(R u121 Z2937 121),Z3968⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4078,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1105 85),(R u42 (R Z2139 u41 41) 42),Z3447⟩,⟨Z529,Z1309,Z2416,Z3713⟩,⟨Z749,Z1566,Z2766,Z3904⟩,⟨Z901,(R u36 Z1831 36),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,(R u37 Z1913 37),(R Z3233 u59 59)⟩,⟨⟨Z402,(R (R Z4131 u62 62) u107 107),Z402,Z402⟩,Z1182,(R u42 (R u36 Z2238 36) 42),Z3521⟩,⟨Z567,Z1378,(R Z2482 u128 128),Z3780⟩,⟨Z790,Z1599,(R Z2858 u115 115),Z3934⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4040 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1014,Z1983,Z3319⟩,⟨⟨(R u42 Z469 42),Z4160,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1220,(R u42 Z2340 42),Z3582⟩,⟨(R Z615 u92 92),Z1406,(R u51 Z2613 51),Z3828⟩,⟨Z812,(R (R Z1656 u94 94) u128 128),(R Z2906 u128 128),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4061,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1066 85),(R u36 Z2030 36),Z3390⟩,⟨Z502,Z1256,Z2387,Z3660⟩,⟨Z678,Z1512,(R u124 Z2691 124),Z3882⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R (R u121 Z2945 121) u122 122),Z3975⟩⟩,⟨⟨⟨Z284,Z4086,Z284,Z284⟩,(R u85 Z1112 85),(R u42 Z2143 42),Z3460⟩,⟨Z533,Z1313,(R Z2430 u107 107),Z3719⟩,⟨Z771,Z1577,Z2794,Z3914⟩,⟨Z920,(R u36 Z1842 36),(R u57 Z3124 57),(R Z3997 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4024 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u101 Z1939 101),Z3255⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,Z2276,Z3559⟩,⟨Z588,(R Z1389 u92 92),(R Z2487 u128 128),Z3786⟩,⟨Z794,Z1606,Z2863,Z3939⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1022,(R u101 Z2000 101),Z3325⟩,⟨⟨(R u42 Z475 42),(R Z4167 u62 62),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1224,(R Z2353 u62 62),Z3614⟩,⟨Z621,Z1447,(R (R u51 Z2619 51) u59 59),Z3833⟩,⟨Z816,(R u37 (R u1 Z1666 1) 37),(R u57 Z2915 57),Z3960⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4066,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1077 21),Z2051,Z3432⟩,⟨Z515,(R u121 Z1274 121),Z2392,Z3666⟩,⟨Z701,Z1553,(R u37 (R u21 Z2719 21) 37),Z3886⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1774 36),(R u124 (R u121 Z3026 121) 124),Z3981⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R (R Z2193 u41 41) u59 59),Z3491⟩,⟨Z539,(R (R Z1338 u92 92) u122 122),Z2439,Z3742⟩,⟨Z778,Z1584,(R u51 Z2811 51),Z3919⟩,⟨(R Z934 u114 114),(R u101 Z1889 101),(R u121 Z3144 121),(R Z4001 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
