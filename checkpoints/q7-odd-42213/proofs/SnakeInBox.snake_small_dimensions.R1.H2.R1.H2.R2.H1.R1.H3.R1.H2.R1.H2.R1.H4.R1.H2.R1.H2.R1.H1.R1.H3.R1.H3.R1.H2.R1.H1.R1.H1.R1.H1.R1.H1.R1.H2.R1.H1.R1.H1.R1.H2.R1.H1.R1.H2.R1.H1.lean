import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2610751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (lf 1417261) (lf 16040845519) (lf 62129856716849)) (node (node (lf 110510650499205) (lf 1597475) (lf 110510650499205) (lf 110510650499205)) (lf 169328347856932) (lf 117112082825364) (lf 141304224653501)) (node (node (lf 47830433718291) (lf 16107724912) (lf 47830433718291) (lf 47830433718291)) (lf 17114325167) (lf 1135030266232520916) (lf 3293463)) (node (lf 1351717) (lf 12101532530700077023300) (lf 13208364209916567371814) (lf 3195211))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 101553901283135817486237712) (lf 1153054011731837104)) (node (node (lf 112709673787525) (lf 16107044899) (lf 112709673787525) (lf 112709673787525)) (lf 12819308695) (lf 999917328870719638) (lf 141304358985967)) (node (node (lf 1237127) (lf 139651399532616) (lf 1237127) (lf 1237127)) (lf 1613893) (lf 140202833862875) (lf 3309861)) (node (lf 1368103) (lf 876621) (lf 893035) (lf 3424599))) (node (node (node (lf 2617319431) (lf 116558433779736) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 132505178546321) (lf 1859763)) (node (node (lf 79724190736521) (lf 11275165736) (lf 79724190736521) (lf 79724190736521)) (lf 136901614280857) (lf 14698569883) (lf 141304358904033)) (node (node (lf 828750302635262088) (lf 138552827412566) (lf 828750302635262088) (lf 828750302635262088)) (lf 14295801989) (lf 1843297) (lf 3309867)) (node (lf 22542605918217) (lf 7315529805) (lf 139104396091597) (lf 3228003))) (node (node (node (lf 40133852209159) (lf 13422362652) (lf 40133852209159) (lf 40133852209159)) (lf 797232803100295312) (lf 14430134419) (lf 16980598971)) (node (node (lf 12013723795) (lf 16644472884) (lf 12013723795) (lf 12013723795)) (lf 139100906021045) (lf 68725718556749) (lf 3293443)) (node (node (lf 999903581619536014) (lf 2031723) (lf 999903581619536014) (lf 999903581619536014)) (lf 127008023060679) (lf 1153045214564843680) (lf 3506497)) (node (lf 828759099802173604) (lf 1695823) (lf 110620845065368920025317422) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 92919001391241) (lf 13423108168) (lf 92919001391241) (lf 92919001391241)) (lf 103916265447589) (lf 52232641470487) (lf 1153060609606910140)) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (lf 21475344432) (lf 1826911) (lf 3473689)) (node (lf 29140078338053) (lf 12101532530700077006856) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 114912858284177) (lf 1153054011597390000)) (node (node (lf 112161729912964) (lf 16912449571) (lf 112161729912964) (lf 112161729912964)) (lf 104465954128038) (lf 6241869851) (lf 141304358887615)) (node (node (lf 1253401) (lf 14227955796) (lf 1253401) (lf 1253401)) (lf 46734412128261) (lf 15101321431) (lf 3309863)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 1941739) (lf 3359067))) (node (node (node (lf 4765048839) (lf 10201423896) (lf 4765048839) (lf 4765048839)) (lf 62125695672361) (lf 8855378520966094717072) (lf 17181909176)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228341787) (lf 53332555817045) (lf 141303956250849)) (node (node (lf 14698111123) (lf 15772418144) (lf 14698111123) (lf 14698111123)) (lf 56630151028807) (lf 193520556818524) (lf 3391797)) (node (lf 57727112224777) (lf 5167947789) (lf 16980484269) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 15435874332) (lf 22541666230281) (lf 22541666230281)) (lf 3959857203) (lf 1531274456545771588) (lf 9372081034554964132026)) (node (node (lf 99516071190675) (lf 13423370312) (lf 99516071190675) (lf 99516071190675)) (lf 138551150198956) (lf 105181121531399715726983244) (lf 3416479)) (node (node (lf 15100813457) (lf 17046683755) (lf 15100813457) (lf 15100813457)) (lf 118211393151111) (lf 1892579) (lf 3227973)) (node (lf 828759099802157192) (lf 6375989319) (lf 140203907735759) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 53331750395977) (lf 13577312604388730732592)) (node (node (lf 6198790635083801870468) (lf 14362632278) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 846777897163571348) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 1253527) (lf 117661166649416) (lf 1253527) (lf 1253527)) (lf 565315) (lf 69825498701911) (lf 3277083)) (node (lf 11611218085) (lf 114362699792580) (lf 127008761233574) (lf 3375445))) (node (node (node (lf 11074117765) (lf 10200776728) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 123709085556937) (lf 811091)) (node (node (lf 11745239183) (lf 98967321215016) (lf 11745239183) (lf 11745239183)) (lf 104465551376534) (lf 104576584825608357357961242) (lf 1153061709118423230)) (node (node (lf 153933305790472) (lf 138552693194836) (lf 153933305790472) (lf 153933305790472)) (lf 13758963909) (lf 140202699612375) (lf 3424553)) (node (lf 11342766215) (lf 1695939) (lf 1941613) (lf 3318163))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 6107603027) (lf 2056315)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 12685107355) (lf 51133398294557) (lf 1157564758855909600)) (node (node (lf 156136825397274) (lf 139653010145376) (lf 156136825397274) (lf 156136825397274)) (lf 56630687948871) (lf 141302345490653) (lf 3522869)) (node (lf 10920940892388331929608) (lf 14832771277) (lf 1957999) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 2031644) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12148170899) (lf 1531274456545771588) (lf 208915598884956)) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (lf 8523341871) (lf 123709890978005) (lf 3547567)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (lf 8486430125394151096454) (lf 15839543460) (lf 3227975)) (node (lf 1433773) (lf 100949364644900102929432590) (lf 140203773452463) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 92368640737296) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 62128917192777) (lf 141303419363505)) (node (node (lf 1155085) (lf 15436374118) (lf 1155085) (lf 1155085)) (lf 12819308723) (lf 122060220809414) (lf 1720444884832075838)) (node (node (lf 14429659287) (lf 15772221512) (lf 14429659287) (lf 14429659287)) (lf 1614019) (lf 12913153249393756520526) (lf 3440925)) (node (lf 12148121765) (lf 114362699792520) (lf 62129454243881) (lf 3490133))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 123709085556881) (lf 2056419)) (node (node (lf 13892968591) (lf 116559507521576) (lf 13892968591) (lf 13892968591)) (lf 12416524441) (lf 14832853147) (lf 141304359002353)) (node (node (lf 720660063086346376) (lf 14362173526) (lf 720660063086346376) (lf 720660063086346376)) (lf 13490495621) (lf 14967038159) (lf 3162411)) (node (lf 15503515783) (lf 1053962173398220994) (lf 13429788191944845393964) (lf 3473761))) (node (node (node (lf 13356032135) (lf 11274616860) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 14430150867) (lf 8523833435)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 16845889723) (lf 53332555767837) (lf 3195139)) (node (node (lf 14966595727) (lf 138553901154406) (lf 14966595727) (lf 14966595727)) (lf 98531217785703672605851654) (lf 1153045214564942032) (lf 3375425)) (node (lf 101716168335497) (lf 13758931085) (lf 69826572574799) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 11275624488) (lf 110511187370119) (lf 110511187370119)) (lf 169328347856932) (lf 117112149942421) (lf 141304224768221)) (node (node (lf 954846693886673028) (lf 15436636262) (lf 954846693886673028) (lf 954846693886673028)) (lf 17114325179) (lf 139103322218709) (lf 3293453)) (node (lf 1351843) (lf 44535120453701) (lf 1892455) (lf 3457353)) (node (lf 1433763) (lf 14027448463) (lf 8855513644349823500462) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (lf 3288703013) (lf 14966972559) (lf 62129722695729)) (node (node (lf 92919001325701) (lf 1335363) (lf 92919001325701) (lf 92919001325701)) (lf 20669964324) (lf 990909030104334484) (lf 141304224522429)) (node (node (lf 47830433718279) (lf 2031683) (lf 47830433718279) (lf 47830433718279)) (lf 21475344432) (lf 1135030266232520908) (lf 3375385)) (node (lf 29140078370853) (lf 12101424440460528091144) (lf 13208337187768711561254) (lf 3244363))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (lf 3288719399) (lf 101553901350691461298487312) (lf 1085498367919390896)) (node (node (lf 112711552868493) (lf 16107462768) (lf 112711552868493) (lf 112711552868493)) (lf 12416508055) (lf 1794139) (lf 141304358985951)) (node (node (lf 14429642887) (lf 117661971955796) (lf 14429642887) (lf 14429642887)) (lf 46734412161093) (lf 15101321435) (lf 3326245)) (node (lf 56628003282983) (lf 745551) (lf 909419) (lf 3473751))) (node (node (node (lf 4764803079) (lf 117657945423896) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 132506252353681) (lf 1728691)) (node (node (lf 114909770817679) (lf 15771959336) (lf 114909770817679) (lf 114909770817679)) (lf 136901614182553) (lf 16846119067) (lf 141304224751857)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 7822338331541218279556) (lf 53332690051153) (lf 3326251)) (node (lf 57727649128487) (lf 5436448781) (lf 139104396091565) (lf 3309923))) (node (node (node (lf 40134925950983) (lf 14227767324) (lf 40134925950983) (lf 40134925950983)) (lf 1080961229026328744) (lf 14698569875) (lf 17114816731)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 139100905971885) (lf 51132995575837) (lf 3318163)) (node (node (lf 999903581216882830) (lf 2031851) (lf 999903581216882830) (lf 999903581216882830)) (lf 118210990497927) (lf 1153045214430625952) (lf 3522881)) (node (lf 792726454291169416) (lf 5436465223) (lf 140203907735783) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 53331750412361) (lf 13577312605488510992432)) (node (node (lf 110511187435657) (lf 14227767331) (lf 110511187435657) (lf 110511187435657)) (lf 101716973625493) (lf 52232641372183) (lf 1153060609606779068)) (node (node (lf 10268893331) (lf 17046683715) (lf 10268893331) (lf 10268893331)) (lf 21475344432) (lf 53332690034775) (lf 3490073)) (node (lf 10773096719422698307588) (lf 114912455614661) (lf 131407143297191) (lf 3359055))) (node (node (node (lf 10000343173) (lf 16644177936) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 132506252353743) (lf 1007715)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 104465954128022) (lf 6376087635) (lf 140204578824383)) (node (node (lf 153933305790472) (lf 15772319828) (lf 153933305790472) (lf 153933305790472)) (lf 11953832472922519257092) (lf 140202833862863) (lf 3326247)) (node (lf 11745435815) (lf 1695949) (lf 1958123) (lf 3178845))) (node (node (node (lf 10134560903) (lf 15771828248) (lf 10134560903) (lf 10134560903)) (lf 7583703085) (lf 8855446076609906966672) (lf 17181909176)) (node (node (lf 7674638256168252850316) (lf 139649252048936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8254873627) (lf 68725987057755) (lf 1157564759124410608)) (node (node (lf 14698373275) (lf 131956428636256) (lf 14698373275) (lf 14698373275)) (lf 56630687899719) (lf 1585320401457348688) (lf 3424565)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 15906480301) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 876572) (lf 40133852274697) (lf 40133852274697)) (lf 3557187603) (lf 1531274456545771588) (lf 2072701)) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (lf 138551150149804) (lf 105180088500219139439820828) (lf 3449251)) (node (node (lf 123705863905425) (lf 17047576702) (lf 123705863905425) (lf 123705863905425)) (lf 127007486173319) (lf 15906660517) (lf 3293509)) (node (lf 368675) (lf 5302181903) (lf 140203907735727) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 83572547584016) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 7379382255801213173892) (lf 15033172003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828761849185206420) (lf 1540282755446259734) (lf 69827243532351)) (node (node (lf 14429659287) (lf 123158724870216) (lf 14429659287) (lf 14429659287)) (lf 581699) (lf 69825498701903) (lf 3293467)) (node (lf 99517145063557) (lf 936859236700815496) (lf 130857387475110) (lf 3391829))) (node (node (node (lf 13221601413) (lf 10200834072) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 132505178579145) (lf 811059)) (node (node (lf 13892722831) (lf 11274838056) (lf 13892722831) (lf 13892722831)) (lf 12416622761) (lf 14967087323) (lf 1153061708313116862)) (node (node (lf 18790686728) (lf 139652204838996) (lf 18790686728) (lf 18790686728)) (lf 112713432342661) (lf 14967070935) (lf 3457321)) (node (lf 15503532199) (lf 1794255) (lf 68727060930637) (lf 3375457))) (node (node (node (lf 13355835527) (lf 139648178307096) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 5704933395) (lf 8523849851)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 16845873339) (lf 68725718605853) (lf 1157563659344281824)) (node (node (lf 156136825397260) (lf 15435915366) (lf 156136825397260) (lf 156136825397260)) (lf 47834057990151) (lf 141302345490641) (lf 3522875)) (node (lf 10920940892388331913224) (lf 15906513101) (lf 69826572574823) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 16912449564) (lf 84122371432583) (lf 84122371432583)) (lf 1532083) (lf 186923151433796) (lf 1711436586065690716)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 1432213954964701230) (lf 139103322218715) (lf 3383707)) (node (node (lf 319523) (lf 16913465468) (lf 319523) (lf 319523)) (lf 8486466154191170060422) (lf 15168209060) (lf 3375433)) (node (lf 1417379) (lf 14027448519) (lf 131407143362735) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 53331750363153) (lf 141303419347153)) (node (node (lf 42333143932933) (lf 876579) (lf 42333143932933) (lf 42333143932933)) (lf 12416606375) (lf 122060220809366) (lf 1720444884831944766)) (node (node (lf 1237139) (lf 131954818023496) (lf 1237139) (lf 1237139)) (lf 1630403) (lf 12913288357932669026382) (lf 3490077)) (node (lf 11611185285) (lf 114362699776136) (lf 57731273269289) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 132505178579089) (lf 2056403)) (node (node (lf 927837190414786694) (lf 117659019165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711622825) (lf 14967070931) (lf 141304359002337)) (node (node (lf 828750302635278484) (lf 15772336214) (lf 828750302635278484) (lf 828750302635278484)) (lf 14295867589) (lf 17114587351) (lf 3195179)) (node (lf 8486285992611741450374) (lf 1679437) (lf 16980517101) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 12080021532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 14698586323) (lf 8523833403)) (node (node (lf 10403094675) (lf 12080472116) (lf 10403094675) (lf 10403094675)) (lf 12550824091) (lf 68725987057741) (lf 3227907)) (node (node (lf 855771900466610318) (lf 139653412798566) (lf 855771900466610318) (lf 855771900466610318)) (lf 118211393167559) (lf 1013431976714698912) (lf 3408193)) (node (lf 97318121808009) (lf 15906611405) (lf 69826572574767) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 12080021539) (lf 110512261111943) (lf 110512261111943)) (lf 169328347856932) (lf 121510330671253) (lf 139105067180221)) (node (node (lf 954862087250813074) (lf 876611) (lf 954862087250813074) (lf 954862087250813074)) (lf 1564847) (lf 139103322218701) (lf 3326221)) (node (lf 1368227) (lf 40136939708425) (lf 61029808365607) (lf 3490121)) (node (lf 1532079) (lf 14966972615) (lf 9372026984762365821102) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288702989) (lf 16040714383) (lf 62129722499121)) (node (node (lf 110511187370117) (lf 1597603) (lf 110511187370117) (lf 110511187370117)) (lf 101716973740197) (lf 120960574849172) (lf 139104127525053)) (node (node (lf 1252013892092182534) (lf 2031811) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 21475344432) (lf 1135028616763703500) (lf 3408153)) (node (lf 24741763391493) (lf 12101532526851584983048) (lf 13208364209916567142438) (lf 3260747))) (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 123709085573321) (lf 9445818464107209818288)) (node (node (lf 112711552835717) (lf 2031651) (lf 112711552835717) (lf 112711552835717)) (lf 12819259559) (lf 6376104027) (lf 141304358985919)) (node (node (lf 1761431) (lf 123159530176596) (lf 1761431) (lf 1761431)) (lf 42336097181701) (lf 123710025162959) (lf 3211559)) (node (lf 56627600613383) (lf 876623) (lf 876643) (lf 3490135))) (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 7583703087) (lf 8855446076609906966728) (lf 137454121795762)) (node (node (lf 97317584773257) (lf 131952670539816) (lf 97317584773257) (lf 97317584773257)) (lf 1116994424494424216) (lf 9224371956933029675162) (lf 141304224751841)) (node (node (lf 1270064576834265106) (lf 126458870415456) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1630279) (lf 1585320401457348688) (lf 3359023)) (node (lf 26940786647049) (lf 6241755205) (lf 132507057627309) (lf 3342691))) (node (node (node (lf 22541666164741) (lf 14362001436) (lf 22541666164741) (lf 22541666164741)) (lf 1080961229026328720) (lf 8043744303020015894674) (lf 17114816699)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 103916332548268) (lf 68725718556701) (lf 3326211)) (node (node (lf 10805780625) (lf 16912449643) (lf 10805780625) (lf 10805780625)) (lf 127007083520135) (lf 1859683) (lf 3547567)) (node (lf 828755251310133384) (lf 6376005711) (lf 132507192058063) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 7315234829) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 110512261177481) (lf 14228414548) (lf 110512261177481) (lf 110512261177481)) (lf 103915996881045) (lf 1540282755446358086) (lf 1139548160517701820)) (node (node (lf 118207768879251) (lf 17047249022) (lf 118207768879251) (lf 118207768879251)) (lf 2621488) (lf 69825498701915) (lf 3522841)) (node (lf 99517413531813) (lf 110514274869385) (lf 130857387704518) (lf 3178833))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 1007699)) (node (node (lf 9731956871) (lf 17046683683) (lf 9731956871) (lf 9731956871)) (lf 101167016493206) (lf 6376087579) (lf 1153061709118554334)) (node (node (lf 18790686742) (lf 131955623329876) (lf 18790686742) (lf 18790686742)) (lf 11953868503918561476612) (lf 15101321423) (lf 3375401)) (node (lf 96218610196615) (lf 1679555) (lf 1925347) (lf 3277149))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 3288670225) (lf 1728595) (lf 2039992)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11585104751532957909018) (lf 53332555816989) (lf 1157564759124410592)) (node (node (lf 119859250946194) (lf 16644833376) (lf 119859250946194) (lf 119859250946194)) (lf 47833655336967) (lf 193520556818512) (lf 3473717)) (node (lf 10920940892388331929636) (lf 7315496973) (lf 139104127393965) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 1925148) (lf 40134926016521) (lf 40134926016521)) (lf 1482931) (lf 186923151433810) (lf 1711436586065690716)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (lf 1564735) (lf 105181121531399715726917660) (lf 3482023)) (node (node (lf 123156108083344) (lf 16644964464) (lf 123156108083344) (lf 123156108083344)) (lf 127008023044231) (lf 15235326117) (lf 3342661)) (node (lf 483373) (lf 7449862223) (lf 132507191861423) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 9663963152) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 7379454313395251101828) (lf 15033720928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 846776247694688404) (lf 122609976631495) (lf 69826438225983)) (node (node (lf 10268893319) (lf 126457259802696) (lf 10268893319) (lf 10268893319)) (lf 680003) (lf 69825364451415) (lf 3326235)) (node (lf 12148088997) (lf 936859236700815496) (lf 1071983720075411622) (lf 3424597))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 114912724066449) (lf 679987)) (node (node (lf 11745222791) (lf 13087604776) (lf 11745222791) (lf 11745222791)) (lf 12416622745) (lf 14832853203) (lf 1148555359906676926)) (node (node (lf 101715631349909) (lf 123159664394326) (lf 101715631349909) (lf 101715631349909)) (lf 14295834821) (lf 17114587355) (lf 3506473)) (node (lf 11745419399) (lf 1925327) (lf 68727060930605) (lf 3408225))) (node (node (node (lf 11208417415) (lf 286748) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 6107619411) (lf 8389615707)) (node (node (lf 5570224147) (lf 117659824472116) (lf 5570224147) (lf 5570224147)) (lf 12819325107) (lf 53332555767885) (lf 3162371)) (node (node (lf 10805797015) (lf 131956831289446) (lf 10805797015) (lf 10805797015)) (lf 56630687883271) (lf 141302345474257) (lf 3277119)) (node (lf 101716168335525) (lf 14832738501) (lf 62129856897103) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 17046683676) (lf 110510650499207) (lf 110510650499207)) (lf 1466515) (lf 121510330785989) (lf 208915598770268)) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (lf 1564859) (lf 139103053766869) (lf 3178761)) (node (node (lf 417827) (lf 17047683198) (lf 417827) (lf 417827)) (lf 8486466157489704943750) (lf 129757540286628) (lf 3408201)) (node (lf 1532077) (lf 14966989007) (lf 140203773255855) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (lf 12684992653) (lf 62127843385361) (lf 141303419347121)) (node (node (lf 9887797121270329483268) (lf 1335403) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12416606359) (lf 118211594469526) (lf 1720444884026638398)) (node (node (lf 14429642899) (lf 16644636744) (lf 14429642899) (lf 14429642899)) (lf 1728707) (lf 12913288357382577635406) (lf 3522845)) (node (lf 12148056197) (lf 647245) (lf 62129453998121) (lf 3359063))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 132506252353737) (lf 2056371)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 16711622809) (lf 16846151899) (lf 141304358969585)) (node (node (lf 828746454143238280) (lf 131955757547606) (lf 828746454143238280) (lf 828746454143238280)) (lf 117111747289221) (lf 17114587343) (lf 3244331)) (node (lf 1384489) (lf 5436448837) (lf 16175177933) (lf 3514795))) (node (node (node (lf 1122313) (lf 548892) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 14295916691) (lf 17114833147)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 16845856923) (lf 53332555702301) (lf 3252619)) (node (node (lf 999887088542466190) (lf 16107044971) (lf 999887088542466190) (lf 999887088542466190)) (lf 127007486189767) (lf 1153045214564941984) (lf 3440961)) (node (lf 101716168319113) (lf 15906480269) (lf 69826438291535) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 12080930868) (lf 84122371432581) (lf 84122371432581)) (lf 20669964338) (lf 120960574963908) (lf 139105067049149)) (node (node (lf 954862087250813060) (lf 1597547) (lf 954862087250813060) (lf 954862087250813060)) (lf 17114325167) (lf 139103053717709) (lf 3211543)) (node (lf 1466531) (lf 57729796874309) (lf 61029808136231) (lf 3539273)) (node (lf 1532067) (lf 16040714439) (lf 9372022478413690945710) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 8781650092566125265038) (lf 62129454063665)) (node (node (lf 110512261111941) (lf 13422362659) (lf 110512261111941) (lf 110512261111941)) (lf 103915996995749) (lf 1761367) (lf 1153060609606910172)) (node (node (lf 1252047976952643590) (lf 16912449603) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 2621502) (lf 1135030266232471756) (lf 3424537)) (node (lf 29139809902597) (lf 12101532530700077023240) (lf 13208364209366475784230) (lf 3293515))) (node (node (node (lf 4630814725) (lf 9664552976) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 132505178595529) (lf 1153054011731607728)) (node (node (lf 112161729937549) (lf 2031779) (lf 112161729937549) (lf 112161729937549)) (lf 12819161239) (lf 6241869907) (lf 141304358887647)) (node (node (lf 14429642887) (lf 126458065109076) (lf 14429642887) (lf 14429642887)) (lf 46734143692805) (lf 140202833862871) (lf 3227943)) (node (lf 10846892702916925472774) (lf 876635) (lf 1007723) (lf 3539287))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 3288703017) (lf 8265082710607389065360) (lf 2097401)) (node (node (lf 7674566190327676371080) (lf 16644374568) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1531963) (lf 1810525) (lf 141304224686305)) (node (node (lf 12550627475) (lf 15033262176) (lf 12550627475) (lf 12550627475)) (lf 47834058006599) (lf 1585320401457348688) (lf 3375413)) (node (lf 57727649128485) (lf 7315497029) (lf 16980484301) (lf 3359079))) (node (node (node (lf 40133852209157) (lf 15033171996) (lf 40133852209157) (lf 40133852209157)) (lf 1466419) (lf 1744981) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 138551150198964) (lf 68725718491165) (lf 3350935)) (node (node (lf 15100813465) (lf 16913358972) (lf 15100813465) (lf 15100813465)) (lf 127008023109831) (lf 13060772241828601151522) (lf 3178821)) (node (lf 828759099802173576) (lf 7449747535) (lf 132507192058031) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 62128917192783) (lf 13577312605488242360368)) (node (node (lf 110512261243017) (lf 14362001443) (lf 110512261243017) (lf 110512261243017)) (lf 846777897163571364) (lf 1540282755446358038) (lf 1153060608667254972)) (node (node (lf 10268893319) (lf 116561655005256) (lf 10268893319) (lf 10268893319)) (lf 1597507) (lf 53332690001999) (lf 3244315)) (node (lf 95119098552453) (lf 114912455614601) (lf 130857387704486) (lf 3342673))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 132505178595473) (lf 1007667)) (node (node (lf 113809185431687) (lf 17046986878) (lf 113809185431687) (lf 113809185431687)) (lf 104465954029718) (lf 8255135771) (lf 1153061709118554302)) (node (node (lf 153933305790472) (lf 16644735060) (lf 153933305790472) (lf 153933305790472)) (lf 117111747322053) (lf 17114603743) (lf 3408169)) (node (lf 127005338443943) (lf 1794253) (lf 2056427) (lf 3211615))) (node (node (node (lf 13355786375) (lf 16644243480) (lf 13355786375) (lf 13355786375)) (lf 7583703081) (lf 5839167571) (lf 17181909176)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819341499) (lf 68725718605909) (lf 1157564759124345056)) (node (node (lf 156132597514252) (lf 138553498501216) (lf 156132597514252) (lf 156132597514252)) (lf 56629748359175) (lf 193520556802128) (lf 3506485)) (node (lf 10920940888539839889416) (lf 14027432133) (lf 9298240007368015970476) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 16107044892) (lf 40134926082057) (lf 40134926082057)) (lf 12550840499) (lf 186922681647172) (lf 208915598884972)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 8523341883) (lf 105181121517887267174711324) (lf 3514795)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 7896134315035445444742) (lf 15839543492) (lf 3211591)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 140203773452495) (lf 3359091)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 53331750395921) (lf 141303419363537)) (node (node (lf 7379454317793297612932) (lf 15435874339) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 846777897163456660) (lf 118211661586583) (lf 1720444884832075870)) (node (node (lf 118207768879239) (lf 13422649416) (lf 118207768879239) (lf 118207768879239)) (lf 811075) (lf 69825364418639) (lf 3391773)) (node (lf 11342749829) (lf 110514207752328) (lf 62129454243913) (lf 3473749))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 132506252353741) (lf 1666398938913718322)) (node (node (lf 13892706439) (lf 109962437656616) (lf 13892706439) (lf 13892706439)) (lf 16711622837) (lf 16846135515) (lf 141304359002361)) (node (node (lf 6789122479188201341064) (lf 126458199326806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 117111478853765) (lf 140202699579599) (lf 3522857)) (node (lf 15503581351) (lf 1794243) (lf 13429734148749316948012) (lf 3440993))) (node (node (node (lf 13355901063) (lf 1335324) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 5839151123) (lf 8389615675)) (node (node (lf 3422773267) (lf 123157382692916) (lf 3422773267) (lf 3422773267)) (lf 12819325083) (lf 68725987057749) (lf 3187075)) (node (node (lf 12819112087) (lf 16644882534) (lf 12819112087) (lf 12819112087)) (lf 98530627489893313900199942) (lf 141302345474209) (lf 3350935)) (node (lf 92919941079177) (lf 15906480325) (lf 62129856897071) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 11274616867) (lf 92919001325703) (lf 92919001325703)) (lf 1482805) (lf 121510330785941) (lf 141304224768237)) (node (node (lf 810731505810817156) (lf 15435874371) (lf 810731505810817156) (lf 810731505810817156)) (lf 17114325179) (lf 123709890928845) (lf 3178765)) (node (node (lf 811043) (lf 139654889193596) (lf 811043) (lf 811043)) (lf 1646665) (lf 15839297700) (lf 3424585)) (node (lf 1925293) (lf 16040730831) (lf 9372026984762366017742) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 109960827043856) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 62128917192721) (lf 1153054011731837136)) (node (node (lf 95117487743109) (lf 1925283) (lf 95117487743109) (lf 95117487743109)) (lf 12819308711) (lf 122060220711062) (lf 14093884496544365527102)) (node (node (lf 14429642899) (lf 138551887888456) (lf 14429642899) (lf 14429642899)) (lf 1859779) (lf 123710025195735) (lf 3227941)) (node (lf 6641602578041397330052) (lf 745549) (lf 1621357445551800392) (lf 3408215))) (node (node (node (lf 1543577607) (lf 109961363914776) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 123709085524113) (lf 1859795)) (node (node (lf 26939175837705) (lf 126455112319016) (lf 26939175837705) (lf 26939175837705)) (lf 101716973658265) (lf 14967070875) (lf 141304358969569)) (node (node (lf 828750302635278472) (lf 16644751446) (lf 828750302635278472) (lf 828750302635278472)) (lf 13758931077) (lf 9371954918371161194702) (lf 3260715)) (node (lf 26940786663461) (lf 6241787981) (lf 16175177901) (lf 3539297))) (node (node (node (lf 22541666164743) (lf 1597468) (lf 22541666164743) (lf 22541666164743)) (lf 132503030800529) (lf 14698602707) (lf 16980599003)) (node (node (lf 14161191059) (lf 131953475846196) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029082) (lf 68725987057693) (lf 3260675)) (node (node (lf 999903581619568790) (lf 16108052592) (lf 999903581619568790) (lf 999903581619568790)) (lf 113812943986823) (lf 9445746397716005126304) (lf 3473729)) (node (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 69826438291503) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 548899) (lf 92918464454789) (lf 92918464454789)) (lf 169328347856932) (lf 120960574963860) (lf 141304224653533)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 2089151) (lf 1008927827197329612) (lf 3277079)) (node (lf 1859747) (lf 44535120437257) (lf 13208364209916567371846) (lf 3162443)) (node (lf 1053944579064430754) (lf 13893165199) (lf 1974385) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12324bcc34b0919 0x1eda4bdc3510a1e 0x25fe383897d8fe6 0x9b415549818a92) (w 0x2616329869a9307 0x1a6a4c3c44f091d 0x1e7424949898c5a 0x262e09887030de6)) (q (w 0x1e724c6c5370931 0x26463b9898f9012 0x1ed44c9c7fd0ff5 0x265e2a4866d132b) (w 0x266602f80650009 0x163a4cdc23f0175 0x174c34c499d8c82 0x2a405780c8933f))) (q (q (w 0x18ec35640af8772 0x268e2dd86869343 0x263c38149a58cbe 0x123a4d4c48f134f) (w 0x197434349ab8c6a 0x26be227846c935b 0x201a4d8c1130935 0x26d63fc89b39012)) (q (w 0x26de292835b093d 0x26e607a83370901 0x5324ddc63504f9 0x26b24dec27504e6) (w 0x16ec47149bf8d6e 0x59c09f49c191be 0x1c5e3fe87169387 0x3cc23f49c58f6a)))) (q (q (q (w 0x1e744048790938f 0x113c246846b1393 0x1d2c3f987189397 0x9e613c8153139b) (w 0x1e024e7c7fd0eb5 0x197434549d18fee 0x275640487b293a7 0x27662a689d7900e)) (q (w 0x18de37987ef0c6d 0xafe15f82c1118d 0x1d2a3f7c6b70c8d 0x14ec24d49db8fe6) (w 0x1fa43d149dd88b2 0xbfc15749df8f9a 0x278e17f82aa93c3 0x1ed44f2c7fd0f25))) (q (q (w 0x113c2a3846b13cf 0x27a62dd856e88d7 0x151c4eac9d50f39 0x27ae1b085908a8f) (w 0x1d844f6c7bd0f75 0x1d224f8c54d13df 0xc0e18189f3939e 0x5124fac9ed0a95)) (q (w 0x1272165c4af0596 0x1fcc3ca44af86c2 0x54c238871913ef 0x27ee294849a93f3) (w 0x12344fec62d0d2d 0x2806197847c93ff 0xafc45882c311c1 0x280e32e8688857f))))) (q (q (q (q (w 0x149c502c363093d 0x28264048758940f 0x412505c8090ff1 0x1a5c1794a0d8dfa) (w 0x22c2507c62f04d2 0x1f82508c8b901e6 0x28563e38a139012 0x1c0250bc5bb0d1d)) (q (w 0x1bbc38d46e38dc6 0x28663d9854c8e03 0xea43a087b10f0d 0x6c41564a1b83de) (w 0xfac1f789fe943b 0xfbe1b1801887d7 0x1d0e0f786e70e85 0xc2a4ffc45908fd))) (q (q (w 0x14ec4d84a1f85da 0x288e13682909443 0x28961cb83cf0731 0x1d22513c20f03fd) (w 0x241400c4a298ffa 0x17043474905914e 0x28b63de874e9457 0x28c613f8a2f8f32)) (q (w 0x279c2a74a3388de 0x28de1b1849c946b 0x7fa51cc1ab055d 0x282440342f785ee) (w 0xc3251dc30b1413 0x28d42394a3d93e6 0x29063de8798947f 0xfba521c6b70c91)))) (q (q (q (w 0x190c24e43ef8636 0x5e40bd81e4948b 0x2926294849e948f 0x1a6a525c8090f8d) (w 0x16ec30f4a4d8cb2 0x294632182ac949f 0x53a262c65f0989 0x1562529c74f0e02)) (q (w 0x294c1414a5589f6 0x295e31a846e94a7 0x15823a0c74103dd 0x201a52cc1670a5e) (w 0xff42fe4a139426 0x170c12d862894b7 0x297e504899e94bb 0xab2530c4df02a5))) (q (q (w 0x2442531c17b02fa 0x62532c36706ba 0x19140708a678682 0x12041ea83b9096e) (w 0x29a648c817b08fe 0xdc535c0350ae5 0x29a406c801914db 0x29a622c817b0936)) (q (w 0x9f4537c9db0ffd 0x29ce26f8a718ce2 0xa0c53aca6f0ce1 0xf6c1ea856e94ef) (w 0x29e648c84b30772 0x191425e833b0771 0x11f401b801901ba 0x11645348a7908fe)))))) (q (q (q (q (q (w 0xc6c48c836f121e 0x29a62c4805902f6 0xee253cc4df0ce1 0x1204242845b07b6) (w 0x75410d819f006a 0x5ec19a856f0ae6 0xadc53dc64d1276 0xcd42404a7d8c9a)) (q (w 0x2a064f9827c94ff 0x604541c5b10ae1 0x102402e839a950b 0x2a261a08480950f) (w 0xf3c545c3d30add 0xadc41c4a8d888a 0x16f43114a8f857a 0xc342a582410812))) (q (q (w 0x1fec374875b0f6a 0x194433886cf0772 0x137c28486a3097a 0xa6c418849b0c8a) (w 0xaf442588510546 0x1912548c54108b2 0x2a143084a938cf2 0xcec23e4a85839a)) (q (w 0x2a5e33c83b9152b 0x1fea54cc759060d 0x2a761838a9b939e 0x2a7e3a487fd0e5d) (w 0x2a8639887f30eb9 0x28f413d4aa3861a 0xfec25f853e954b 0x11fa553c16102b6)))) (q (q (q (w 0xc32554c6450cf2 0x15ca555c2531502 0x2abe0c08aad866a 0x2ab2558c45b0771) (w 0x13f4559c485006a 0x199c3224ab5865e 0xa0c53a8850956f 0x2ae623e84c709fa)) (q (w 0x10cc4098aab1099 0x2aae197839b086a 0x137c53aca7504f5 0x2af60168aac9577) (w 0x1ad44294aab9556 0x1e7424685090a22 0x18bc33887f90de6 0x2ad442884df1556))) (q (q (w 0x2ad63268839053e 0x2ad255fc2b70c99 0x18bc31a8ab90c76 0x20e4557832f1556) (w 0x19143288ab89557 0x2abc555801908ba 0xd1418d832f0536 0x20e4326805902f6)) (q (w 0x2abe4dd848c9557 0x1bcc375879d0e96 0x144433887f90ffe 0x21444298ab589be) (w 0x2ae6328865f0cc6 0x2ae4560c29b0c89 0x20e455583b908b6 0x210c3268831157e))))) (q (q (q (q (w 0xd1418d836106ba 0x2aae42585890b16 0x137c42686c310a1 0x1ecc1868549049e) (w 0x12343ce86f30eb2 0x20dc35a88530a22 0x2b0422682bb053e 0x2ae6323864d068a)) (q (w 0x1ba40c087490505 0x15343da85711587 0x214c42685110832 0x20fc35b86c30cee) (w 0xa7c0b14ac58c8e 0xdc00c80d901b6 0x2b14281847d08fe 0xffc1fd8ab90c76))) (q (q (w 0xc6c243836f0766 0x193402c817b0a82 0xdc06c80189573 0x12f423e847f0936) (w 0x2b04562c459096e 0x210c1b384590772 0x1640bd831b1572 0x2aac42585890b16)) (q (w 0x2a5255cc8390c9a 0x191c3268a9109fa 0xeac1b784590756 0x162c02c831b1572) (w 0x2a12548caab0b12 0x2aae20c824f0b3a 0x17841d489d10fb5 0x2a444184ab985e2)))) (q (q (q (w 0x1cc43f38aaa9523 0x15c2555c6eb0dda 0x1fcc3d04ac78302 0x1234565c80d1593) (w 0x2a4413b8a8e959b 0x1f9c5424a918c9a 0x1d7c37586ed0e62 0x1fcc3bb4a858eba)) (q (w 0xe1c568c7b7159f 0xc3256ac54d15a7 0x2a16127859d150a 0x204a56bc65d0d59) (w 0x1fc436d4ad980da 0x2b76002873d15b7 0x2b7e2d883210add 0x15bc2b9821b0b9d))) (q (q (w 0x85410d81e895c3 0x137c4184ae38b9e 0x2b9e17181fe95cb 0x1f94574c7f30e61) (w 0x2b9e1708ae695d7 0x1456dcadb0f05 0x27b42a64aed8752 0x2bc616e866895df)) (q (w 0x19c2579c63d0d69 0x19c257ac6e90ff6 0x2be62a78af7932a 0x2b8257dc14d02c5) (w 0x1fc43c14afd8682 0x2b6e56d83a895ff 0x1232580c26d0525 0x16c42b74b038a22))))))) (q (q (q (q (q (q (w 0x11a456f866c960b 0x1e7437987910ff2 0x113c2888653091a 0x28d42344b0789ae) (w 0x135c4258ae10642 0x1dd2584c84110a2 0x2c22585c7930ffa 0x214c35e884d0832)) (q (w 0x21042278851160e 0x2a1441b4b07868a 0x1b0c42684190576 0xdbc1d5864d160e) (w 0x1640d0831b090e 0x2a161bb8a910b12 0xb5616d82d502c5 0x1842583c4d91061))) (q (q (w 0x1674127838115be 0x1ddc3f381b3106e 0x1edc3dc86eb0dda 0x1064376c589068a) (w 0x171c2b74adf909a 0x2c362e385709613 0x106426c8adf0a9d 0x2a444208831109a)) (q (w 0x1b9c3724adf8d86 0x1b9e13880e68dcb 0x7fa587c6630c89 0xa4c14882f5042e) (w 0x126a588c26d1306 0x11a42268b13824a 0x9cc3224b1589ae 0x7fc22f8667162f)))) (q (q (q (w 0x15bc2de85bf0772 0x2c5258cc84b0642 0x19c43ff86eb0f2a 0x135c35e88530ca6) (w 0x16240bd831b1632 0x2a44420884306ce 0x6dc56f8851150a 0x1edc55587b8950b)) (q (w 0x68442684190a9e 0x210442884d70b12 0x6cc41b8a851522 0x1ef43d24a8595be) (w 0x1b5c3b3832a9557 0x2c561d4877f15bf 0x2c66375879508d9 0x135c2278b1b8ffe))) (q (q (w 0x210c548884110a2 0x2b0258ec83f06c2 0x641dc84630cc6 0x2c1401c83310c9a) (w 0x135c58e86751506 0x150418d88510d9e 0x212c2c4805902f6 0x2104542883f06ba)) (q (w 0x14442a44a839522 0x7fa58ec84310a6 0x2c1c58e4b1f84e6 0x12343ce86f30f66) (w 0x2a0c35b88530a22 0x20fc1b08843089e 0xd145488841150a 0x1bcc3d985489507))))) (q (q (q (q (w 0x2c862468b1d8f3a 0x214c428851109ae 0x113c54186bd0d86 0x2a1441f83611086) (w 0x2a0e5488841068a 0x2a1626b844f1641 0x2bdc591c4d70a91 0x214426b86530a12)) (q (w 0x210435e86c310a6 0x1512592ca831522 0x2c9442684190dda 0x2c82376ca830a12) (w 0x210c2278a830a12 0x2104376883f06c2 0x15ca376c3451522 0x2c9613d8a838302))) (q (q (w 0x2a444208b070dd9 0x2a4632f86448ddb 0x19b2583c4d908d9 0xc842b94b27960a) (w 0x2cae2e383b89653 0x19c2376c6ed0c8d 0x26542a74b2d8ca6 0x2cc64f78306965f)) (q (w 0x279c2a44b338a92 0x1bac3ff866c966b 0x2cde23687958f2a 0xc1a59cca9d0ce1) (w 0x153a59dc27d13e6 0x2bdc2a44b3d8832 0x189c10a861e95ef 0x2d0626f8862967f)))) (q (q (q (w 0x1ba43fd8b050cdd 0x19940ff4b058eb6 0xc3454d866e9687 0x2a8e55181d0968b) (w 0x19ba5a3c59d15a9 0x2bc43224b498b6a 0x19d44c9870495e3 0x1ef43bd4b4b8266)) (q (w 0x7441c38735169b 0x2d3e127859d0832 0x1ba43a48ac704f5 0x2d1418685b10eb6) (w 0x1c36378870c96a3 0x107c2a64b538266 0x2d5e4fb87fe96ab 0x16c4190866d08e6))) (q (q (w 0x11b25acc5710ae6 0x1e645adc6710c5a 0x1d3c37586ef0ffe 0x1b6c002474b8e96) (w 0x6045ac47998dba 0x1d2c13e82830c5e 0x18d458c4b5d89ae 0x1d2c338827d0ffe)) (q (w 0x2d7e38281329633 0x16245ae4b618dd2 0x2d8e4e48b0296bb 0x15ba5b2c44f08da) (w 0x18d42364b6787b6 0x2da63a4879304fe 0x4ca4c0c9810265 0xf3c1a14b6b80de)))))) (q (q (q (q (q (w 0x2db62b886230072 0xee455bc45f156d 0x16a42df85bd03fe 0x2db65b6856e96df) (w 0x5ec0db829b16de 0xe40cf4b7188ce 0x15c42b782b7041e 0x1b3c0bd8b710c3a)) (q (w 0x2dc62a086910cd6 0x188a5b9c7430fbd 0x2dc25bac4090b62 0xd842c4858b0636) (w 0x2dc60d9864706ce 0x1dfc36b87d50b6d 0x10243114b778752 0x6dc58f82aa96f3))) (q (q (w 0xa945b74b7b82f6 0x16fc0bd81b716f6 0x9b414742a58b52 0x25f64be873096fb) (w 0x7fa39bc6f10e6d 0x2dc432641af835e 0x10642ce838696e3 0x1d425c0c06f16ff)) (q (w 0x2b740f74b838de2 0x2e1615b8b0095bb 0x237a5c3cad10a9d 0x2ca25c4c06f169e) (w 0x1e4c5b484730302 0x2e363a5827c9717 0x22c458ccb190c5e 0x2e4626b8b18971f)))) (q (q (q (w 0x11b4190862d164d 0x1ba43fd8793147e 0x106426b854f0f6a 0x234447286bd11be) (w 0x16245b88abf1722 0x7ba593c64706c2 0x1bc1c24b718e7a 0x2e563c183a89727)) (q (w 0x19c25cbca9b0ce9 0x1fec2348b998c5a 0x1f9a5cdc6e90f26 0x2e763dc87e78fd2) (w 0x1ad25cfc54f0c22 0x2b441c04ba18a12 0x1adc35e896e9747 0x25dc3618970974b))) (q (q (w 0x1bc5a74ba7974a 0x1d243fe8704969f 0x1e4c52b827e9753 0x2eb63748bab8e92) (w 0x1bc5c481330e0a 0x15345d687b4975f 0x2ebc46288b10832 0x1ba43ad830c975b)) (q (w 0x246c468824f1756 0x15bc1908bad116e 0xadc151849b0a12 0xd840c081d50b12) (w 0x1b0c37683450342 0xe42b74bad8c8e 0xc6c5d684610032 0x2eb62c4805902f6))))) (q (q (q (q (w 0x1d8c30886f10fd9 0x191422f8b2a8de3 0xa6c5d685a90cee 0x191c1b385890636) (w 0x2eb610b82909657 0x1de2595cb2b0c99 0x2ebe38487798fd2 0xb5633082d50c89)) (q (w 0x2ec632286770ae1 0xee25d9cbaf0265 0x2c2c2374bb5961a 0x13645948a3e976f) (w 0x2ca620c8b4f10b2 0x2ca25dcc2b716f9 0x1bb42c483450342 0x2062594c1b31656))) (q (q (w 0x2dfa5ddc06f00d6 0x153a5bfc06f1766 0x2ef60998bb392fe 0x15c25dfc2b71305) (w 0x2f0e0ff8bc18b92 0xc343ad87fd1715 0x234443084d91717 0x22dc1278589177e)) (q (w 0x2f160d983611652 0x5ec11a82f51785 0x16240928bc51232 0x24661b08b291656) (w 0x15cc594c32108dd 0x2f1636186469787 0x191c361895f1769 0x2ec25dac31b08be)))) (q (q (q (w 0x2ed4323864d0536 0x1a6a5d8c3670b12 0x24645d84bb58c5e 0x279438249199656) (w 0x11a25d8c46f1657 0x1b540024bc789aa 0x136443946d78dae 0x6045b785709793)) (q (w 0x15ba5e5c31b1756 0x1ba45e5832116de 0xa6c47181330e0a 0x1bc0bd831b056e) (w 0x6cc0db88c90c9a 0xd8448f83670b12 0x2d3c4644bcb92de 0x246448f8bcb0366))) (q (q (w 0x6841a28361164e 0x263c3a349198dda 0x1cce3f48732964f 0x4cc0e58bcb8e12) (w 0x1b7436d8999179b 0xee41dd83a90f06 0x2d3c127891f06ba 0x1ad43598663174e)) (q (w 0x1424287850b12ee 0x12442468b030202 0x162c0d083450636 0x241c454896712ca) (w 0x1456f86d48f07 0x19408084d50dab 0x4cc096806f00be 0x1ba43818b691756)))))))) (q (q (q (q (q (q (q (w 0x1e0c3ce879f0de6 0x22a40d9829f1192 0x12423c1c44f120e 0x7141864adf934e) (w 0x1ba4382875b0266 0x15cc190846f0f26 0x113c2c481b31192 0x2afc47187830302)) (q (w 0x193437689191282 0x2da626c85488f07 0x9fa542c5111509 0xbb45df4bab9706) (w 0x1d6c096830701fe 0x11b43c986e90e0a 0x9b415b89e2979f 0x2d0e2d78b4297a3))) (q (q (w 0x19c42a486511741 0x1ba437787fb0f76 0x1bbe186875b0ec2 0x237c458824f05fe) (w 0x162c35e81b3179e 0x23925d0c4d7089e 0x113c26b8ba1179e 0x11b4595812c9743)) (q (w 0xd145428ba0979f 0x5c40ba827e950b 0x198c29a86b49743 0x2a165c88a8497a7) (w 0x2a145ae8abf11a9 0x1bb448c87830c8e 0x22ec1278b8a8f07 0x1b0c49e85890366)))) (q (q (q (w 0xc32542c34516ca 0x232c3ad8b5d849e 0x11b43c981b30dd2 0x2a144a18ba7089e) (w 0x21d2542c6b70cd6 0x2a1426c8b658d6e 0x1d1c5d086d49717 0xc4409681010206)) (q (w 0x1c0c099802109aa 0xdfc227879108de 0x1ecc099846f0a9a 0x1e7437987030f22) (w 0x113c5c585111606 0x1c1a5c5ca85068a 0x2f5e3ae8bd58fe6 0x2e2c4324bd9825a))) (q (q (w 0x216a542ca8509b2 0x1ecc2a48b8b89b2 0x1444581879d0de6 0xd1446a88e5089e) (w 0x144458e8b0297b7 0x2a1455f8bda963b 0x1e0c48c86b70dda 0x246632e86ae8f07)) (q (w 0x2a1626c8b35160d 0x1e4a59ac44f1605 0x2c1c4e7c30d139e 0x1e0e3c1864697b7) (w 0x2dca5eec21f05c9 0x1a6c11585e105de 0x1c0c0994b738d2e 0xd745ae88b697bf))))) (q (q (q (q (w 0x2f8e033813297c3 0x26ea5a3c419168d 0x2f961a28b03147a 0x1e7437987590619) (w 0x243c1b0892317ca 0x6cc45c8b4f049e 0x24cc0d0834511a6 0x191c361892d0d6e)) (q (w 0x193415b86ed0f06 0x299453e891097cb 0xc6c49e88bb169e 0x29962c481a1068a) (w 0x299453ec4590935 0x2f9e0d9864d0546 0x24f445d8b4f1221 0x14242888be697d3))) (q (q (w 0x26ec5814beb8d86 0x1ba43ce874917db 0x1ecc3da8bef8de6 0x1d645f04bf18a9a) (w 0x2c0c3168b7297c3 0x2f7c379879d100e 0x2f7e450895d0402 0x11345818b530f4d)) (q (w 0x2f7c0ff82d517e7 0x2f7e462891b00de 0xb5455480db0299 0x1e74581844d02c6) (w 0xd145a78be10de6 0xb561fd83ff0766 0x22c445b841917e1 0x121c1b7834505aa)))) (q (q (q (w 0xffc1fd8bdf0636 0x121c1b783b507c2 0xb562bc83450636 0x19142d7865f152d) (w 0x2f9c5f483fb092a 0x5ec1a2831b05aa 0x1b0c2c480590342 0x1bb43238be517d6)) (q (w 0xa7c15181b70366 0xee216ac64d0536 0x191432f86791402 0x4cc543854c876b) (w 0xed2543c7b30e06 0xcd45434a979562 0x19142d783b4950f 0x1bcc3ce8b03089a))) (q (q (w 0xd841ae8a65150e 0x6cc326829b05aa 0x1b0c2c483450636 0x1bb43238be517d6) (w 0xcbc559801885ab 0xed454b845d09fa 0x24841ae864d0536 0x25ac0d988cb169e)) (q (w 0xd1418d82d5174e 0x162402c81a102f6 0x191c35b866b0dda 0x15ca16acabf17ca) (w 0x118c58743b58682 0x243c1ae83310772 0xd1418d8933169e 0x24ac37685890342)))))) (q (q (q (q (q (w 0x1a443674a658f06 0xe400c827514ca 0xc6c2d8856f0ae2 0x22e402c817b0a82) (w 0x162416a86470366 0x2d12532c5ff0f06 0x6cc45c8a87849e 0x29943c182d51262)) (q (w 0x2a5e17f86b494cb 0x1bcc3ce848d0a12 0x24cc127830d0eb2 0x299431686510ca6) (w 0x24c40d988b90b16 0x29963c1834505aa 0x2664383c7070265 0x1b743db86db0dd6))) (q (q (w 0x7bc1f3873d0a9a 0xbc45a8824716e6 0x15e44c2869705de 0x194c49488eb1116) (w 0x1b6e49686bd1266 0x1534337824116e9 0x1d643d987f9061a 0x18d422b86da8dbb)) (q (w 0x1bcc3ce8807091a 0x24cc32985110dba 0x22e4532892d0d7a 0x16242c583450366) (w 0x191c55f88d30dda 0x1b6e16a87831262 0x1b764878345169d 0x2dba379c31b16d9)))) (q (q (q (w 0x4c407f82a50536 0x19bc3fd86e90e0a 0x194c037817b0b62 0xa960db86bd1266) (w 0x1bac3988ac70395 0x1bcc120830d0eba 0x1bc36e892d054a 0x16242c581a10636)) (q (w 0xb5449886470dda 0x248c1b0890f06ce 0x22e2152c7830db6 0xa963c182a50366) (w 0x1b6e13e862f0ce1 0x1b7637487490ff6 0x1bae26f854f0f6a 0x1ad413382ed1675))) (q (q (w 0x1bce22d86630c8a 0x1cc63858a2d04f9 0x1cf624989d50a99 0x2ad2403cbaf0261) (w 0x3240b64a2d8ca6 0x2aa61a0848294cb 0x2fca558c3410909 0x58c578806f068a)) (q (w 0x3fc326829f0536 0x2e945d385111316 0xfec48f8b4f00de 0xd141d983ff06ba) (w 0x259c37685890342 0xb544a081b31192 0x1c0c5f78704956b 0x2c3e19a839a95e3))))) (q (q (q (q (w 0x174034882d0882 0x25bc5d38af10266 0x1d6c5618aac95e3 0xdbc578824f061a) (w 0xd1418d8941156a 0x1bb4152858900b2 0x2ad616a81b31192 0x1d24141833b1505)) (q (w 0x2b1438283b90dd2 0x1bc14d86450266 0xd9c22c891f0c9a 0x259c4648ab506c2) (w 0x162402c817b0636 0x1bb40d982a505aa 0x2bdc2638a948dd3 0x16bc3288ac50772))) (q (q (w 0xa6c24d86450a12 0xd9c22c864d0546 0x162402c817b0636 0x14fa3a4c6e9054a) (w 0x259e1fd86a3097a 0xe6c3fd805d16c1 0x11f426383d10ce2 0x2a56328863b065e)) (q (w 0x12dc55ac33508f9 0xc6c1b78a950772 0x2a5631d85af00b2 0xdc00c80db02c5) (w 0x1640bd831b08fe 0x2b162a085029587 0xa7c5628ac308f9 0x259c31d864d0546)))) (q (q (q (w 0xffc1d983ab0a82 0xa943748749152a 0x19324b3c6ed05aa 0x150436786b5053e) (w 0x19bc3178b24952b 0xc3412086230b62 0x2b0e3a387590ff2 0x1c1e3ae87f30e0d)) (q (w 0x137c5a54ac580de 0x90431185b110ea 0x24840378ac5061a 0x1bc4884ac59196) (w 0x2fb2578ca2d0266 0x1d4640287650ea2 0xd9c1a28af110c9 0x1ff438286ed06ba))) (q (q (w 0x188c2d8866f0ff6 0x150416a86cf0482 0x1ba4329858b07e6 0x16c433787511176) (w 0x1e7418682410c46 0x2b143298ac31012 0xd742a082d50d9e 0x162c37683f306ce)) (q (w 0x2c1437483450b12 0x16243678ac50ca6 0xfcc16a85410b16 0x1d4637486ed06ba) (w 0x1d4435e89671529 0x1d461fd82d50b16 0x1e7645d85111195 0x1fee22e82750c89))))))) (q (q (q (q (q (q (w 0x5ec3a8896714ce 0xa942c480590636 0x14443298af68ea3 0x2a5626f885a94cf) (w 0x2e2435e88e514ce 0x235447188d11162 0x1bb41a281a10ea2 0xd741b38abf05aa)) (q (w 0x2b0e17c86b48ea3 0x1d4632381b30ea1 0x2602562cb530f7d 0x22c424d806f0a12) (w 0xdbc22c82bb0546 0x216c26f80590636 0x1934534874911c6 0xb54376831b06de))) (q (q (w 0x1d443238783157e 0x11f23a4c059054a 0x198c1dc832f16ce 0x144447286b50c76) (w 0x19ca3c1c8dd0a12 0x188c47285b10ca6 0x206c46f84410d7a 0xc34120824d049e)) (q (w 0x1eec3de87611006 0x216c26f87830a92 0x162418d88d51162 0x1d443238abf0b16) (w 0x193414f82bb06c2 0x1b6a339c2a50e92 0x26623c1c8030e9e 0x25a4456890b15b6)))) (q (q (q (w 0xcbc1dc86f30f3a 0x1024284850f0736 0x17408084ad0786 0x5440a9854f0a92) (w 0x1c6c3dd8133025a 0x28b43c187bd0e16 0xc6c1a284df14f6 0xd8455f858b0b12)) (q (w 0x19343a886ed0576 0x1bb633982a50e92 0x1af4377824f10dd 0x2aca379cb1d10ea) (w 0x113419b86f3098e 0x21943fd86450032 0x5ec376896710b2 0x162c2c4831b068a))) (q (q (w 0xa7c14d82bb06c2 0x1d2432680590c8e 0x257a152c673054a 0x25ac35e86ef049e) (w 0x137c4364673963a 0x230c322844d0ce6 0xd1415285af1276 0xd84323858b0b12)) (q (w 0x193414f829b0576 0x1ba447142a58e92 0xb5455f8647054a 0x4a4547864c854b) (w 0x19ce4f7854e85ab 0x1932374c4190e79 0xa9615286ed857a 0x2c1a377c2c30c99))))) (q (q (q (q (w 0x1bce22784d9146a 0x2bda38dc0db02b9 0xb6c322474989be 0x27443d742db85ba) (w 0x147628e82dd8752 0x2ea3a8c6651585 0x1d84186486d846e 0x153c3dd87bd1187)) (q (w 0x2376126830c8f77 0xba24b3c2c10c99 0x6741494999842e 0x7c40fd82e893a3) (w 0xb9c0fa82ea945b 0xbae161864885cf 0x28d634b8a130c15 0x1922534c2bd0c91))) (q (q (w 0x2d843c94a7b856e 0x2ace294855a951f 0x2a8e037859d1545 0x25c4465824f1242) (w 0x172c0cf4ac38342 0xe6c2b78573005a 0x11ba56dc4310662 0xcd4499844f139e)) (q (w 0x250c56d8ae10642 0x232c1278ac306c2 0x25c44b5858902f6 0x254436282770d92) (w 0x25ae0d98647054a 0x273e2b983d70ae1 0x25ac561c6ed10a5 0x2b6e1f9855a92d7)))) (q (q (q (w 0x25ac578cabf11c9 0x25242c48ae092d7 0xe1419083ab0d6e 0x74439a87bd0ef6) (w 0x252c2ce824f00de 0x21141ae89130d7a 0xa940d083450dda 0x1cd6323896b0d7e)) (q (w 0x126c2b7833106dd 0x18ec33183b90b96 0x5ec3a886b503fe 0x162c2c480590636) (w 0x191c4b586bf1292 0x1d460db8735054a 0x67c3bdc02d0735 0x15cc2b783d30b96))) (q (q (w 0xdbc29a83b90662 0x162402c831b02f6 0x1d4439a81bd1292 0xa94323896b0d7e) (w 0x2b04326473581fe 0x1d443518735092a 0x191c4b580ff0b12 0x3fc5e8896b05fe)) (q (w 0x2f64186449592d6 0x1af44a5824f0b13 0x25ac35f86ed108a 0x125624a82a50c8e) (w 0x2e32351c4590901 0x6cc45e473589ca 0x191c4b586bf092a 0x51c0b14495854a)))))) (q (q (q (q (q (w 0xaaa0a3c2f50236 0x19c23a8c2bd0222 0x13944d7896b96ae 0x2c1603781d09583) (w 0x18ac34f4b1d8b3a 0x18c42bf469f8afe 0x26ba5a5c491164b 0x10741c34b4f89ca)) (q (w 0x25ae4b5846c96a3 0x3325a9c65309ca 0x174c34b4b618162 0x2db6272846c96cf) (w 0x1642509ca130c1d 0x2c2c1c44b6f8ad2 0x2dd629284989617 0x2e2622f851f0931))) (q (q (w 0x47c5c6c4610939 0x1fcc406898497b3 0x272423647a18f42 0x1a440f4bdf930e) (w 0x1ef43e7481f80de 0x1ac23d2c7a50b0a 0x282c3e34be18a5e 0x16144ef84908f8f)) (q (w 0x1ff63fe87c89417 0xab23e3c7c70afd 0x17ea5f2c05700b2 0x177c50d4be787fa) (w 0x18c42c14be98bba 0x182c50a857e97d7 0x2fbe4c8838497db 0x1f925f8c5690b1d)))) (q (q (q (w 0x8d40dd4bf38fe6 0x2fd63218a510556 0x12425fbc7e10c1d 0x113c1a589af1392) (w 0x174c3d2848c9393 0x2fe6315857e8f4b 0x158a5fdc4e50ce1 0x1f325fec4fb0862)) (q (w 0x1ff43c947cd8fd2 0x10ac29285608f27 0x1ff61a285948fd3 0xac09d4bff8ba2) (w 0xb3c4cc4c01827e 0x1dda4ccc2930522 0x3fc155477797e6 0x6dc1544bf385da))) (q (q (w 0x301621e86269807 0x249a603c5bb0d11 0x246a604c92d0ba6 0x289a605c93d0696) (w 0x13c2c84a278462 0x303e0798480981b 0xa3a608c6390d5d 0x10741c44c138c82)) (q (w 0x305e22c8c0e982b 0x1260cc3dd0151 0x149c24f46e58dca 0x30761a585849837) (w 0xbda60fc43d0c51 0x8e415442f785fa 0x308632e82fd0d5e 0x9b44c182350559))))) (q (q (q (q (w 0xc24504869c9847 0x7fa613c5d3184b 0xe1a614c6611846 0x10742e9860f0eee) (w 0x30b61b283989857 0x126a5d6cbad0525 0x2edc1c24c2f8a4e 0x68417682ae9863)) (q (w 0x30d62e9860a9867 0x30de127824d1051 0x1d8a61cc2d30c89 0x8dc0b047638eca) (w 0x260a61dc2fb055e 0x308c5884c3d85ee 0x174c1a58a0a9623 0x9b46108ae69417))) (q (q (w 0x30fe2278b529843 0x3106007800701f1 0x1f2a621c0550551 0x13e423f47cb8fe6) (w 0x16f4198856e8fe7 0x311e2b4858c988b 0x12025efc44f17bd 0x194c34c4c49805e)) (q (w 0x1ac42f58b429897 0x2bfc3b44c4d8d66 0x1d8c1854aff8752 0x9b408889e2989f) (w 0x314e31c857498a3 0xbe43584c558d0e 0x266a62bcb4303fe 0x144436499b880a)))) (q (q (q (w 0x16be2d7866890db 0x17da2fec5ab0bf9 0xc6c1ba45f78b56 0x17e62d585f886eb) (w 0xdba1b8c31b06e1 0xc74232436f8636 0xd0e18c834288cb 0xdca0ddc17b0375)) (q (w 0x16ac2fd43738636 0x173e2d485ce8bf7 0x296a0cfc179033d 0xad462846698b56) (w 0x289e0bc8a2694b7 0x16e22d5c5ab17cd 0x16842db45b98b42 0x69e0b981a68b6f))) (q (q (w 0xcb20d4c1730351 0xc44195432d8622 0xd5e18983568657 0x17821acc31306b1) (w 0x16942b345e18b46 0x62e0b8818a8acf 0x2b8a5f3c2bb0c99 0x145c1f54ae38b52)) (q (w 0x282e2cb8a0a87d7 0x30aa5f4c5a317d1 0x4c0574c2b8b2e 0x1b863708004815f) (w 0x1236cc6d90009 0x1ce40f740058dbe 0x1ce639d81ee8dbf 0x8b20f7c73f03dd))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c166422d8e8a 0x1cee3bf83a8859b 0xea239fc7810751 0x1e1c1d447458f0a) (w 0xea63c483a88ea7 0x12c21f8c78b07e1 0x1f042b344b18f52 0x1e063e285668eff)) (q (w 0x8b22b3c7c30acd 0x20241f8422d9012 0x12c640484b087e3 0x1c72385c7bd0e15) (w 0x1d94166471d8eca 0x1b7e3fa86de859b 0x1b6239dc7f50e75 0x1fdc39c46d98fee))) (q (q (w 0x1cfe3fb873e8e73 0x1c9a38fc7f10e3d 0x1fc43b447278fe2 0x1da63f887708ecb) (w 0x123b8c7f10efd 0x1f740f740058fba 0x1d163ee874483df 0x1c4a37cc7b10df1)) (q (w 0x1ec43b547138f62 0x1b863d886e08ed7 0x1c8a3a9c7b10ea5 0x1d5c38a47238eae) (w 0x1cae3ab872a8e2b 0x6237dc7570df5 0xc7400c43b18762 0xc6618c8018863b)))) (q (q (q (w 0x623abc8810031 0xc3c00c477f91fa 0xc6e18d8018861f 0x6218fc31f0031) (w 0xedc00c43ad875a 0x1e1645a8018876f 0x623c3c8e90031 0x242400c478991da)) (q (w 0x1ea648680188f17 0x623d8c9010031 0x23e400c47bd91e2 0x1f0e41e80188f83) (w 0x623e2c8f50031 0x207400c47dd919e 0x6642f80188fe3 0xee200bc0170771))) (q (q (w 0x341dc47f5910a 0x4e00983b8801b 0x1d5a1dcc89f0fe9 0x22743bf416f82de) (w 0xc3e441830e8eaf 0x1e0218fc17f063d 0x5dc2b3477f82ee 0x1dc60bb87708acf)) (q (w 0x1e1a3c0c8790f09 0x22343c447859112 0x1e26455878a8f0f 0x1ec23c5c8af0f51) (w 0x22443de47a99146 0x1ef644c87c08f63 0x1f123e0c8350f85 0x21f43ee47c3912a))))) (q (q (q (q (w 0x1f7640b87f08f8b 0xaba00cc8570031 0x1c05747f196f6 0x117419b831c815f) (w 0x1fd627c847f090a 0x1fde135826915b9 0x2026141827d030e 0x241240bc43d161d)) (q (w 0x258c0068013002e 0x10f419c839a903b 0x217e36e875a907b 0x2412440c4e5061a) (w 0x1642442c1150216 0x96c172488d8366 0x1a3c34386290cc2 0x10dc30f489f8b76))) (q (q (w 0xba414848b58b7a 0x233e31e8665175a 0x1e02474c2f70555 0x2362476c0eb01e2) (w 0x2362478c8d10696 0x156247ac8df0ba6 0x117418c48f98856 0x1e0247ec485138e)) (q (w 0x163a480c1150216 0x24362f189098366 0x107c0e98aeb0c21 0x1272575c25100d2) (w 0xd41474b7b81fe 0x114c2288aec98a3 0x4cc595847295db 0x2e1e5c383889657)))) (q (q (q (w 0x28a44f28a5704f9 0x68c0d28adc94af 0x316632e86b095bb 0x316e2d885d10c15) (w 0x293262ec1a10399 0x10541d44a4d8a1a 0x18ec24e4c5f881e 0x183c34a854c98c3)) (q (w 0x16842d1860a98c7 0x5cc0b881cc98cb 0x31a638687ec98cf 0x318e3df87ed18c5) (w 0x41e08380050dfd 0x1bfe3a987d70b71 0x143452689d70a91 0x14342a447d78992))) (q (q (w 0x2072636c4c918d7 0x19843454c6f8a62 0x31ae2668c6a98e3 0xe4a639c3d90151) (w 0xd6c4c64c7586be 0x280627e8a0098ef 0x31e629c85331039 0x28040928c7b8936)) (q (w 0x131c2364c7d88b2 0x32062e9857e98ff 0x4c2641c4150a9d 0x48c5024c8580de) (w 0x321e26b854e940b 0x16842d3866f12c9 0x322e2d3866c9913 0x28da646c6050a9d)))))) (q (q (q (q (q (w 0x14e424f4a378246 0x324632b8670991f 0x324e08e81231209 0x89e11282270d31) (w 0x10843c6c73b0f19 0x325e1b08498992b 0x316264cc6b915ad 0x1ae462c4c9b85fe)) (q (w 0x322e2d08c8a993b 0x4ca64fc0470b05 0xfb42bf4ca180ca 0x11464f4ca387d2) (w 0xbfc29d86b0808b 0x178c3134c9f8cba 0x329e03781ce994b 0x1a5a654c40b1729))) (q (q (w 0x1a6a655c5a70b46 0x1632656c2ef0cb6 0x11642414caf86c2 0x32ce03783869963) (w 0x153465ac3e70d2d 0xbbc1834cb78a26 0x32ee01c83189973 0x19d206ac0d508d9)) (q (w 0x11642574cbd840e 0x1c2439981d0997f 0x4cc5e581d29983 0x33163158cb69987) (w 0x32ea663c2ed0d35 0x4941584cbb82f2 0xd14284849e9993 0x108437d878e9997)))) (q (q (q (w 0x1a62210c3c3013a 0xf5428146fb8cb6 0x17a456b478f8902 0x333e2e18a02999b) (w 0x5c18d4cd185c6 0x1f7e3ef85e099a7 0x1d0266ac7691729 0x163a66bc243048e)) (q (w 0x334266cc5e7036e 0x4c3d84cdb8d72 0x24ee49d8017001a 0x126a179c75505e5) (w 0x11642504cdd9926 0x2b4e569854e99bf 0x1cdc15881a1039d 0x32b66568a1a99c3))) (q (q (w 0x338e5ea875d060d 0x3282672c9b30d39 0x26cc34d4ce78e1a 0x33ae32f881c99d3) (w 0x127a64bc459192d 0xd841cc4ced868a 0x109c219881c99df 0x33ce1d9850299e3)) (q (w 0x1a2254eca9d1659 0x8f462b4cf58cc2 0x33466688c5915ae 0x7fc57385c30d11) (w 0x33e6190838499ef 0x163a67dc0131975 0x1af42f186ad0c72 0x1ab431c858c99fb))))) (q (q (q (q (w 0x1af467e85e3054a 0x31361808c4c99fb 0x1d4a59cc4df1671 0x2e5267fc5130a1a) (w 0x1eca680c5130a1a 0x131c4c04ce599ca 0x2dee1a28b7a9a07 0x1522682c6bd0c8d)) (q (w 0x4944f14d0793de 0x7445e581309a13 0x342e35b8c589797 0x152220bc4170a9d) (w 0x5e41474d0d89be 0x25fc2a64d0f82fa 0x334a689c1331a23 0x1ea2669c35b06c6))) (q (q (w 0x34564af80170026 0x26e268bc0ed0635 0xccc1cd4d1988b2 0x2e5c1864d1b886a) (w 0x2a6c1864b978b6a 0x347e1b0849e9a3b 0x346a690c26f0529 0xbc1c84d1b8102)) (q (w 0x3b4240402f8732 0x125c5318bf49a47 0x34964f3846c97eb 0x31441484d278a92) (w 0x34a611e85f898a3 0xc2a695cc5915ae 0x16ba52fc65314be 0x118418e4d2d896e)))) (q (q (q (w 0x15244eb86969a5f 0x34c6329869693af 0x26b2699c26d1a11 0x1aba4d6c5c109fa) (w 0x300a69ac5eb0602 0x1f2c3ae4c0385f6 0x34e61fb85fa9a6f 0x153269dc3450931)) (q (w 0x1241ab4ca39946 0xf9c1f1857e9a7b 0x2072651cca307cf 0x14c424c4d3f879e) (w 0x1ad42e885809a83 0x350e33886510c56 0x1a442c684950b1d 0x351e1fe83709a8b))) (q (q (w 0x1a9635282d90b5d 0x140628383af0a01 0x2a2283c41b0a99 0xa606580cd0052) (w 0x21626a4c0ff055d 0x10942b04d4b89ca 0x2ea6a7c52d1a9b 0x8ee0af815d0476)) (q (w 0x28d62e986531469 0x192a6a8c5f90d5d 0x1afc3254d538d8a 0x35561fd83748c97) (w 0x12126abc36117b1 0xd2c6154d5989f2 0x356e08989fa9857 0x15da606c04d1819))))))) (q (q (q (q (q (q (w 0x26542a54d5d8b7a 0x15244ea848e9abf 0x35862e4868893ab 0x358e3298af51015) (w 0x6ea6b2c4df130a 0x359e02c82390b16 0x24026b4c07d0281 0x13c3c0490180fa)) (q (w 0x35b603c831c9ad7 0x35be129841f173d 0x35c624d83fb06e1 0x4fa6b9c461093a) (w 0x35d60398165021e 0x153a6bbc5d30d39 0x28126bcc60f173a 0x12c0a04d7b8a12))) (q (q (w 0x18b44ea4d7d8276 0x10241ca49d595ee 0x2cbe59786749aff 0x25e26c0c9e5160d) (w 0x6642b84beb97d6 0xa942c74d838b7e 0x15a42b842a58b1a 0x361e35e86489b0b)) (q (w 0x1514315837d0b05 0x2e6c3e687b30ce2 0x1e7c3d1898f1326 0xd2c26b844f12f2) (w 0x362e2b4856e9b13 0x12726c6c0f513a1 0xcd42424d8f88b2 0x3d407687809b23)))) (q (q (q (w 0x36560dc8b6e9b27 0x310e1368c43177d 0x124a6cbc6c30c91 0x1540dd4d998696) (w 0x36760d082ae9b37 0xfc26cfc5690549 0x263c2ec834707d6 0x277c2bf43eb9366)) (q (w 0x2e526d0c49307e3 0x277c2c14da38e3e 0x369622c847c93bf 0x2d2a6d3c06b1855) (w 0x5825a5c98f1496 0x282a6d4c2af00a2 0x49c6c74a0b889e 0x2cf44ca86749b57))) (q (q (w 0xc324cac4db0b66 0x12ac2364cbd997a 0x15a432244ab894a 0x11f401b847e9b5b) (w 0x36c619c85729b5f 0xa5c14882711975 0x36d626c84729b67 0x2da26dbc5d11b3d)) (q (w 0x28bc13e4b698a22 0x36ee2f586b29b73 0x15626dec23f02c1 0x5a42ad4dbf887a) (w 0x370e221855e9b83 0x139454e4dc58d8e 0x1bde37b809c9b8f 0x17bc6e4c35d0b19))))) (q (q (q (q (w 0x37362f186ac9b97 0x156a6e7c4591441 0x149456d4dd18812 0x374e32e89a295b7) (w 0x37562f4852b0d65 0x58252cc6c114b1 0x375e2b083f987f2 0x11ba6ecc21b033d)) (q (w 0xe5a6edc311062a 0x14f43594ddd86c2 0x1c7c0c54ddf8bd2 0x378e5c1827c9bc3) (w 0x15826f2c7630619 0x269c0964de7885a 0x126c1fd849c9bd3 0x9f44e681509bd7))) (q (q (w 0x37b63a3827c939b 0xf542404def8c6e 0x1e3c23f4df188fe 0x37ce35f86468f1f) (w 0x12126fac6c90c8d 0x5a42b04df789ee 0x126402b849a9bf3 0xda61b4849e9bf7)) (q (w 0x15c26fec4591bf5 0xd0c2b94dff8b76 0x380e02a849c9c03 0x242a160c2c10c91) (w 0xa242b84e058ba6 0x1ab469486b09c0f 0x382e22c8a009c13 0x383633084c30299)))) (q (q (q (w 0x383e26084b908fd 0x37ea708c365072d 0x14a45024e138c76 0x33d62dd8cf49c2b) (w 0x173a1b4c11706d1 0x117453f4e178442 0x386e2b485729c33 0x131270ec52d0ab5)) (q (w 0x36e423744c58a3e 0x3886514827c9c3f 0x1a1a711c3350721 0xf3c1e9847d0c76) (w 0x389e04283929c4b 0x37e2714c1670ab5 0x10743074df98a5e 0x87c2e74e2b84a6))) (q (q (w 0x38be22f8dfa9c5b 0x191a2aac5550c8d 0x2b3c3ae4e318d8a 0x38d6127860e9c67) (w 0x1a7271bc461095d 0x1ae46684e3993b2 0x38ee2c188f699a3 0x38f61ad84271c45)) (q (w 0x126271fc3f50725 0x3cc4ff4e4186e2 0x391619a8da49c87 0x391e22f85330935) (w 0x15ba724c45f0935 0x37642b74e4b8c7e 0x393e31f8e4d8ae6 0x240a728c43d0735)))))) (q (q (q (q (q (w 0x6cc0f24e53857a 0x38660758e189cab 0x395e08a8079027d 0x394e729864d1205) (w 0xac272cc24f1bc9 0x287c1584e5b85fe 0x39763638a16943f 0x19742dd86b90d0d)) (q (w 0x174432e8a969cbf 0x398e27c847c9cc3 0x4ea732c1b30559 0xbb46274e6782ce) (w 0x39a6133827c989f 0x3332735c08f027d 0xc4c6404ccd8a56 0x8640cf4c81862e))) (q (q (w 0xacc0ca8b008433 0x17445798e5a9cdb 0x2bce2c1857f0342 0x1e1a737c0810725) (w 0x24ac009800d002e 0x126c1b68d2e9257 0x9bc1474d2f893e 0x13c1ba426f832a)) (q (w 0x39c61c8839b07fa 0x39ce1e584a50751 0x39d626b8653132d 0x85c73bc039033d) (w 0x18e42b88e798ade 0x1b0c2dd8a170d0e 0x160c11481a69cf7 0x15a44464e7d8afe)))) (q (q (q (w 0x3a0632989d69cff 0x135c5cd4e8389ae 0x4c00b87c09737 0x1c6a425c84b001a) (w 0x117c262471b81b2 0xb5c0a644c589e6 0x109421880129d0b 0x3a2617b89189d0f)) (q (w 0x1a1c10f82cf03fd 0x3468a4e8b8d16 0x444157495f92be 0x1fde3fb827c9a2b) (w 0x5726a0c45f1a81 0x194c53c4e859d0a 0x63c12c81e294f3 0x46424f407f80fe))) (q (q (w 0x8fc20285f884b3 0x2aee55d88549d1b 0x4b2747c2530619 0x2afc4524ce399c6) (w 0x5c40b98ca69d23 0x3a4e2938258994f 0x64e0c9802b03c9 0x2fc274ac4410735)) (q (w 0x1b1c5274bf1836e 0x3a5e09284a0949f 0x3a66221816b0199 0x222a4fec9fd091d) (w 0x4ca74dc44f161e 0x16ec6c24e9d80d2 0x3a8632182929d3f 0x2f02751c6471149))))) (q (q (q (q (w 0x116453f4ea58332 0x3aa631f8aac9d4f 0x32ba755c5e31231 0x16c46c24ead8ad2) (w 0x3ac61eb83429d5f 0x3ace35a863b0941 0x2d9a75ac50916cd 0x1a5a75bc6530a22)) (q (w 0x35fa75cc6530a22 0x137c2a74d7f80ba 0x3af626b89ae9d77 0xdba75fc41b0a9d) (w 0x9ea760c58f07fa 0x3a4443d8a2902e2 0x34144504ec382ea 0x110474d4ec596ba))) (q (q (w 0x221c02e88151142 0x329c0e7824d049e 0x1cbc0b8817318ce 0x1d1c0bb81750c6e) (w 0x3a4443d8ba10ca6 0x145c65a8382902b 0x362c39d8321068e 0x16742db88970faa)) (q (w 0x2ad4443806f0b36 0x16c444d887f03d6 0x129c1e5844d102a 0x2cb431b866f098e) (w 0x5d476288ad0ca6 0x202c3ba875b02ee 0x2e845c188050e8e 0x3a4443d8ec3114a)))) (q (q (q (w 0x229415d88771116 0x20cc15e88a482ef 0xf4c1cd417782ee 0x22940bb864c83d7) (w 0x129e2f18d4482ef 0x21ec0ba873510a9 0x21ea0bbc1771d22 0x268a31bce911742)) (q (w 0x135464148158d8e 0x215635c8c069067 0xe5243fc2bb0c91 0x2dbc0db8d391652) (w 0x17444b88871b3e 0x72c1a285990b3a 0x1ccc5208b3518ce 0x1d1c3a6874f131e))) (q (q (w 0x5c40b9824f0c6e 0x226e45088ad089e 0x226c43bcbe710ed 0x1adc36186c51126) (w 0x229475181771152 0x5dc71888a89137 0x5d45d587be9743 0x2eae748887b02e2)) (q (w 0xe6c5f3802b1c9d 0x221c19a848508fa 0x15242048419098e 0x222c7488bab0a9a) (w 0x144436188a11136 0x22a432386b7115a 0x5de5d0889302ee 0x158a445cb830fa1)))))))) (q (q (q (q (q (q (q (w 0xefc277489b87ea 0x5de0bb88a49743 0x32dc1f1862d1605 0x124c5ff89fc9757) (w 0x320e517846c97ff 0x224c45686531575 0x1b0c36486bd1152 0x3a4443d817102ea)) (q (w 0xce40b741758c8e 0xd846ca8bd9072e 0x166402e8887112e 0x93c63381cb0b3a) (w 0x5dc447817102e6 0x1d3439981751142 0x38da0b7c63710ee 0xe41a14171821a))) (q (q (w 0x170421b862882e7 0x5ac221856082eb 0x72e22c87f282ef 0x229231bc5d116f1) (w 0x394c41d416f82de 0x159e18b85669077 0x1dfa3b8c3170ee1 0xf7470b477f862e)) (q (w 0x21ee15b8c4290ef 0x3892443c6b91d55 0x1684739488f87a2 0x225e27a89a49127) (w 0x35ca450c65d119d 0x3cc47e48a5801e 0x1bfe2d086fe9153 0x2e5a456c3ab19e5)))) (q (q (q (w 0x145c1f548cf8496 0x3ec00480fc87d7 0x3f620683ea81f7 0xfae463808d1055) (w 0x23f6463807b1209 0xea24d2c0d91719 0x33ea55dc4c909aa 0x2b6441f4b79802e)) (q (w 0x5bc36a481f903e 0x2b6635d8ad68dab 0xa0a5c6c6c11b85 0x131c2368b97945e) (w 0xf5c3474bd98d0e 0x319e1ea81729887 0xd2c22b81010921 0x32d617f86b0994f))) (q (q (w 0x33ce09689a7130d 0x18d43388b5716d9 0xd2c2bf4b578c5e 0x35ce32e864499f7) (w 0x370e2e182e30d1d 0x123a020c041034d 0x6c40f24e178202 0x1ebc28d4e2580ee)) (q (w 0xd2c248451b8e7e 0x345e07a8d169c6f 0x117c2504e5388fe 0x35a60778d689ce7) (w 0x1ad2748c6a10c89 0x226c2ae4e9b8be2 0x3a8e35b8ad69137 0x88e11182290c1d))))) (q (q (q (q (w 0x182430782070dfd 0x3aae4ec8b668453 0x3b0e02a8059093d 0x3b16025804f093d) (w 0x2e22509ca130d39 0xcdc7374ec786c2 0x196428a86969cdf 0x3b2e0b4815c9d93)) (q (w 0x5bc28a85171435 0x3b3e134827c9d9b 0x120a768c6bb1935 0xefc2a44ed38c7e) (w 0x5bc5b94ed58a9a 0x2fa60b78be896e7 0x2b72404c16f1011 0x5bc36b4add82de))) (q (q (w 0x160b780048daf 0x2bb236cc16f0db1 0x5bc3724aed82de 0x1e660b787988dcb) (w 0x1d02370c16f0dc1 0x5bc3a1474182de 0x2dc60b78b708e87 0x1ce236fc16f0dbd)) (q (w 0x5bc0f7473982de 0x41e0b7810683df 0x286a656c16f1959 0x5bc66b4a1b82de) (w 0x5be0b787f699af 0x286a3fbc4c71cf5 0x6c40f34ed78816 0x1b0c43f4ed980ee)))) (q (q (q (w 0x3b763b2832a9db7 0x2e8476fc7450f59 0x3b861a785829743 0x188a484c5691211) (w 0x6ac0ff4ee38bfa 0x3b9631e8661055a 0x3b9e10d820f0c45 0x3ba603886d70de9)) (q (w 0x1c860c586e10e41 0x3bae5b88727034d 0x349a776c4190c1d 0x1a72777c50b0992) (w 0x4c3e14ef18a22 0x25264a48017001a 0x3bce2e084330c3d 0x126a77ac6e50751))) (q (q (w 0x18a277bc461023e 0xf546214ef98b76 0x1a3c32f84fe9887 0xf441c94efb8d12) (w 0x37c46d7802b1dfb 0xb40f04eff865e 0x18f43434f0183ce 0x2b0431787349e07)) (q (w 0x6be0bd81ae9e0b 0x532783c2b51845 0x29f2784c0e50982 0x1eac2754f0b8232) (w 0xdc424f44eb8e76 0x66c2bb47ab9a5e 0x283636c8a0c9e1b 0x3c3e0f881fb05c9)))))) (q (q (q (q (q (w 0x2df2179c1ef05e5 0x142c5ca4f118566 0x6ac58f4f138a1e 0xaec15782ab163f) (w 0xabc58f88e89e2b 0x28a427286da963f 0xad44e846db9326 0xbdc35a4f1781de)) (q (w 0x29e11080a69e33 0xd6278dc3231de9 0xab21accb950ed2 0x194c4cf4f1d8232) (w 0x37f422c8e409e3f 0x33b667685849c83 0xaaa790c5b51435 0xe026cdc2a91b36))) (q (q (w 0x2a7c0e94f238696 0x3c9e54f827a9e4b 0xd0a794c06903a1 0x39dc2b74f2b806e) (w 0x16a40fb8e778ae2 0x11646ad41f78b5a 0x16b627f868c8b53 0x36ba796c4591cc5)) (q (w 0x126a797c4f908b2 0x4444e14f3194a2 0x345279ac08f1e67 0x3cde1768d158572) (w 0x263c4d9898912f1 0x9a41358adc9e73 0x3cf6092849e9e77 0x3cfe17680ff0561)))) (q (q (q (w 0x2f825f5c34b17d5 0x1bc0e94f4185fe 0x35261768d489e87 0x2faa701c0591c05) (w 0xdc25f5c98f1496 0x175c50d4f4580b2 0x7de15d81f69e8f 0x1ecc3158a4b19f5)) (q (w 0x10642cb854d1d56 0x7da755c5110ba6 0x1ca20fbc64d056e 0x33ea7a4ce7d0dc2) (w 0x1f2c7a5c9790c62 0x144475c880d1592 0x106428885449e9b 0x285650a8cfa9e9f))) (q (q (w 0xc32683cd070619 0x2b345b34f518e0e 0x44c6008d2e9ea7 0x1f2c67d4f5582ce) (w 0x3d4c40686311eaf 0x3d661a585d316ce 0x2a861868aa103a5 0xdc2562cac51679)) (q (w 0x6042ba4f5b80a6 0x3d7e0928a7c9ebb 0x1a5a7b0c26904f5 0x1f527b1c5130bba) (w 0x2b742c146df8dbe 0x3d963708cd68fab 0x153a211c78d0845 0x1e362088389078a))))) (q (q (q (q (w 0xe227b3c2ef0df5 0x115c3cc4f6980de 0x15342658c5e9ed7 0x40c3724f6d8a92) (w 0x195c3374f6f8202 0x3dce3298b669ee3 0x153a7bacc5f0a99 0xbb41834f7789aa)) (q (w 0xbc417787409ef3 0x3df65fc899e9ef7 0x16121c6c38d0aed 0x18ac2c04f7f8342) (w 0x3e0e2e98b671f03 0x105a7c2c3c10ce9 0x18d4583441789b6 0x14c0ae4b0784fa))) (q (q (w 0x2e0c4f28b069f0f 0x7de0fb89629f13 0x258e02f8103025d 0x3e2e1f683e50c1d) (w 0x3162768c52f1da1 0xd542484f8d8d76 0x13b27c7cf6f0dca 0x2e32276c7450f5a)) (q (w 0x1b0435947458a5e 0x1eb62f1852f05fe 0x1b525c6c06903a5 0x2c527c8c02106f6) (w 0x4bc1f4802106f6 0x84099437b8922 0x261c255837a9f27 0x113c236846f078a)))) (q (q (q (w 0x16842d3866e86f7 0x1b541a383a88957 0xc4c08181011ede 0x17c418089189f2b) (w 0x3e6621e83909f2f 0x3bd27cdc2b50559 0xac27cec327068e 0x30cc6bb4f9f8c82)) (q (w 0x7dc6144c339f06 0x3e860dc85909853 0x331e3288cc70555 0xa0a7cdc26d1f35) (w 0x81c0e94fa38306 0x283641d8a0c9f4b 0x1dfa7d3c5db0d39 0x2b402d477f8dca))) (q (q (w 0x3eae2f18c469f53 0x3eb627084cf1729 0x6a27d7c5bb0aed 0xd1c1a583a90e56) (w 0x11bc1e286d48353 0x1a142ba472b88da 0xc8c1a68f9c9f63 0x58420286b49f3b)) (q (w 0x86601882189f67 0x9ac1348add0b01 0x5ec1544fb58c66 0x178c2c74fb782fa) (w 0x2740a74fb98ad2 0x3ef631c856e9f77 0x18427dfc5c9033d 0x27046c54fc1849e))))))) (q (q (q (q (q (q (w 0x7dc0ff4fc391b2 0x2be0fb80ae83ff 0x1fc257ec1f715f9 0x7dc58847f183ee) (w 0x2b860fb8ae09623 0xbda513c1f7144d 0x7dc57342f783ee 0x315e0fb8c5695cf)) (q (w 0x30f2610c1f71841 0x7dc4744c3d83ee 0x360fb800c91d3 0x5a009c1f70025) (w 0x7dc668401783ee 0x33de0fb8cf699a3 0x3a2a669c1f719a5 0x7dc7444e8b83ee))) (q (q (w 0x3a1e0fb8e869d13 0x3c525bcc1f716f1 0x7dc78c4f1583ee 0x6be0fb81ae9e33) (w 0x3b9258fc1f7163d 0xef42a741f783ee 0x3f166ce81ce9dcb 0x146a7e3c00d0f89)) (q (w 0x1e2228dc49107d2 0x3a1c0068fc9802e 0x30127e5c431084a 0x4c7e34c058bd6) (w 0x16fc2bb4fc7802e 0xbfc58f4fcd8322 0x1ac27e7c111163f 0x44417f89e30c7a)))) (q (q (q (w 0x3f4e3f3860a9fa3 0x3f5600680170f01 0x315a7ebc3c70c11 0xc046dd4d359a6a) (w 0x3f6666d8d349b77 0x2dc7edce8502c1 0x11473e40b7821e 0x39f60218490821f)) (q (w 0x3f227eec62f04f5 0x19c27e4c00d0026 0x5e41494fdd9fba 0xc0474d4fdf82fa) (w 0x3f860ca8f109d37 0x235a7f1c0ff13c5 0x96c0ff4b8b9716 0x92c0c54fe584aa))) (q (q (w 0x17e41d98afa9fcf 0xbd40ff4afb9d1a 0x136443a42f585f6 0x4cc6bf854c9fd3) (w 0x3fae013872a9aff 0x1a24314823315cd 0x3fb62e084331de6 0x3400b80130031)) (q (w 0x6cc29e8d509fdf 0x278c4f08fd10c7a 0x85c3474d5185fe 0x11bc7f5827e9fe3) (w 0x178c12d86209fe7 0x3fae7f582829feb 0x22327eac0131fa9 0x1f127fbce650c82))))) (q (q (q (q (w 0xb7c0ff4ff981b2 0x2b9c17a8a389ff7 0xc9c78d4ffd85c6 0x3ffe1888b149e37) (w 0x28e2800c5db0d31 0xbd468a500385f6 0x33ec315899e9a2b 0x401e04789c2a00b)) (q (w 0xd445b3865909d9 0x39fc2d58908a013 0x1b1c215855ea017 0x89e1138304a01b) (w 0x36f2807c5db0c15 0x22342c785ab05f6 0xd2c5f7848c9b7b 0x268c2dd8fbc97df))) (q (q (w 0x40461df83809f7b 0x1e565b684e50f29 0x2c42733c1111ccd 0x46c48250138222) (w 0x3b042c850158242 0x405e362887e9d83 0x16aa5cecb9d0c1d 0x39944ce82af047a)) (q (w 0x40660d98ff79fee 0x13b280dc8851879 0x136469244ed878a 0x2412692c44f16d2) (w 0x44407780e9143a 0x6ac0c94a1d84da 0x9b480a8c5115ce 0x113c5a98973114e)))) (q (q (q (w 0x30a451c8ffaa03b 0x3e40c680db05ea 0x40747fe8c511e22 0x2874453826d08ce) (w 0x113c4388b5312e6 0x200c6a14a1d9cda 0x1e4452085091496 0x25cc2728b6d17be)) (q (w 0x3f84453844f15ce 0x6840d581b312ae 0x9b407f82ff0552 0x28744ba89e310e2) (w 0x274a50ec64d04da 0x193447049d38d6e 0x3641574a1d943a 0x7840f2823111fa))) (q (q (w 0x65473681bd0326 0x24747f08ae70356 0x2f020c9c8a712e6 0xacc4704a398322) (w 0x287650e8d438576 0x20722f3c5e70b1d 0x2072736c42d0872 0x14b48064f118a5a)) (q (w 0x9542f686249ffb 0x213a806cae70d0a 0x14d440e501d979e 0x40862728870a03f) (w 0x21c2811c5d317f1 0x2f040ff502589b2 0x40a61ea8342a04f 0x2b9c1378c13204d)))))) (q (q (q (q (q (w 0x9be0f281e9045e 0x1fb2609c7991e25 0x279c7a750278ec6 0x654523826e93cf) (w 0x38dc565899e84df 0x15c401b8eb0948f 0xbc44c24acb8ae6 0x103c1a8873c9d63)) (q (w 0x135c5e7473d8a1e 0x3c862d98f209e9f 0xc2a815c7b30a9d 0x2da442d502da04e) (w 0x15c7c34b6993da 0x40be401866c9f0f 0x2b822fac5f50d69 0x38c447150318686))) (q (q (w 0x40d63bc8386a067 0x1a7a626cc4d18ad 0x1e8c55587cd101e 0xd4428b85dd091a) (w 0x315e215900c8d3f 0x15da806c0e91209 0x207281bc5bd0662 0x407a81cc5210a56)) (q (w 0x3c04482501f8a7a 0x399412d82751db2 0x6cc45381111a2a 0x89e17882269a2b) (w 0x123276cc245201d 0x5bc7668a1b06a6 0xd4e13e82691db2 0xe5c1cd83f306e9)))) (q (q (q (w 0x3c067b783a89db3 0x403e3298ac110e1 0x1ad281dc5ef06dd 0x15da81ec1611d1a) (w 0x2c6281fc1970672 0x28744b99041a042 0x4116218881ca087 0x3c6a4d5c9ab04f9)) (q (w 0x276c3f250478a2e 0x1c2c520837aa093 0xdee3a3874f131e 0x3b02825c73510e1) (w 0x39fc02b85690366 0x295c382812ea09b 0x3bd4827c027003e 0x3d5e7ab880ca0a3))) (q (q (w 0x410a829c2f51e29 0x18ac523504397ce 0x1f341578cfb05da 0x38dc50587a30342) (w 0x3b62505c5d3089e 0x4540cb83391caa 0x291e04782b9110a 0x2cb272ac111109d)) (q (w 0x2c6e26b844f1636 0xc6a82acba90259 0xdec13e505797ca 0x7a402e8beea0b3) (w 0x96c7e681910642 0x46c090878897df 0x9f453786749f9b 0x133c50d505b89ca))))) (q (q (q (q (w 0x39fc4ab505d89c2 0x1b7e36f85b6a0bf 0x151e20c854712f1 0xd2c4bc862b07e1) (w 0x174c28883f19eb2 0x418e20f854ea0c3 0x2aac3e6880f1865 0x1f9c71547cd8f46)) (q (w 0x39946158956a0cb 0x2414415827504a6 0x30ae02e80770112 0x2db2833c52f1fa1) (w 0x7c46a84db99b72 0x21c26a8c2b9163e 0x25b420c90698de6 0x1ac1298f50a0d7))) (q (q (w 0x25b4837c82b20db 0x148c40e84370872 0x41c62b1855d1136 0x402c839c2fb0561) (w 0x10dc2b150758366 0x41e62198628a0ef 0xc1a83dc5211039 0xbfc3a847078e0e)) (q (w 0x5e40bd81e0a0fb 0xd541a88ef4a0ff 0x420e6928870a103 0x36063cf8d8110e1) (w 0x18ac0d08f37133d 0x292c4d98cfb0b0a 0x30aa79bc5d30696 0x4440b389c31802)))) (q (q (q (w 0x1b1c4b686bb12ea 0xd2c3e6848c9387 0x1f3480c89568f9b 0x25323e6c96d12ea) (w 0x213c4e18c2ba106 0x1ae48355085923a 0x270c4a6908512ea 0x270e821891d109e)) (q (w 0x291e8038487148d 0x3fce51489e51fe5 0x278a523ca471855 0x17240c885710c82) (w 0x401e4538b1f1857 0x11b400184d51629 0x42164f28ff308de 0x291c4ba8111200d))) (q (q (w 0x270e42789c32086 0x1822378c6f10609 0xae442747778eee 0x39f409749c39386) (w 0x291e08187050f3e 0x124471b834520bd 0x9ac27190509cfb 0x240c13e901d0506)) (q (w 0x13b423650078252 0x401c43844ed88de 0x270c481844f06f6 0x25d428a8517143a) (w 0x401e821894d0d76 0x240c2278f1b1c3d 0x1b847bd5051943a 0x3e4e7c9872aa0bf)))))))))) (q (q (q (q (q (q (w 0x387c13e874f1482 0x113c8288ff30e0a 0x145428b8a1d1206 0x410c4a686bb12ea) (w 0x3fce4e190070202 0xe1420980671e01 0x11bc3cb87790702 0x4146080844f1e36)) (q (w 0x3fae4f28feb08dd 0x15fc3e887c91706 0x414483a89570ba6 0x122c7f982670c66) (w 0x113c80380ff0202 0x25b450e89c31206 0x25d428a85170d8e 0x3fce821894d0d76))) (q (q (w 0x1c8c1418fe70b11 0x11bc23683c50752 0x40c523837b13ca 0x145c28a8ff30002) (w 0x1aec363897512da 0x240c0de844f129a 0x650e89c32086 0x2a5a391c8331825)) (q (w 0x150c3f382290ba2 0x4b45e7870909aa 0x1424481866b089e 0x19744e1850b0a1e) (w 0x14444ba86b912da 0x28c2523d0430002 0x150c3cc846d003e 0x4cc41982291e26)))) (q (q (q (w 0x421438287b50fc6 0x2874821866b089e 0xe62518c50b0a1e 0x6cc2fc83f707fa) (w 0x278c72d81d90356 0x24742e88a3104ce 0x40c2459051152e 0x25b452380ff0202)) (q (w 0x142c4ba865d0d72 0x142400085110a1e 0x64e189032086 0x4ca0ecc27d1439) (w 0x11bc23683c51f22 0x263c3858a41091a 0x240c22787470e9e 0x27947c9846e9463))) (q (q (w 0x2d9c408880b0e1a 0x18bc83a89571eb2 0x40c51881d904ce 0x113c67980ff0202) (w 0x1aec4ba86c712da 0x270c0009043129a 0x2a1443841d99206 0x113c00081d91387)) (q (w 0x13cc27d881c8003 0x291e1fb881c83b3 0x15746a784f31039 0x1652542c91d17fa) (w 0x2ff448e4c1386de 0x148c40e4bfd929a 0x3bcc80f4d4f9a9e 0x3bce32e8dcd0bc6))))) (q (q (q (q (w 0x25b48058a0b12ad 0x11b419084c71f7a 0x1e7c4f28c3b08de 0x142422789751cfa) (w 0x20742f789569417 0x131c27984fb1392 0x2b6462c81f11d16 0x2474505865d163e)) (q (w 0xae428488a71cd6 0x410c427800102ce 0x282e4a6884f0222 0x3ff440a843719d5) (w 0xe0419182289f27 0x3cdc2e987730fc2 0x3f9c80589569fcf 0x157c2048f9312da))) (q (q (w 0x3e4e4ba89030cd6 0x187c17a840502c1 0x3f9e2dd842b14ba 0x25b48058f3712ad) (w 0x11b440e87911fce 0x3e4c26384f309f6 0x25d428b85151876 0x247428488a7089e)) (q (w 0xae483381671cd6 0x2a12735c48b01fe 0x2a164a6884f02ce 0x213c0008e6b1415) (w 0x37fa505c94d2086 0x1f32735c8150c72 0x11bc26383211f7a 0x261c3cf89e517be)))) (q (q (q (w 0x113c7688f35123a 0x213c72a82b9129a 0x1a1c4f28c7e9cab 0x2fbc24681f70f3e) (w 0x16ec68a89570696 0x3b4479a891d0f9a 0x395407f88a7089e 0x1f364a6884f0572)) (q (w 0x24745428bfd1a9d 0x2a164a6884f02ce 0x2fbe2638c8304f9 0x410c0008a0b0f99) (w 0x19046ff47cda106 0x3f3c6a889e30322 0xae43e689750222 0x213c00088a72086))) (q (q (w 0x9cc2f381fe8f9b 0x282e17a82b10c82 0xcaa641cde50fd9 0x263c82787651cfa) (w 0x1c0c1418b9514ae 0x4b41bd84e30e0a 0x4a4481844f203a 0x10dc5bc437b90e2)) (q (w 0x227c7de865f0856 0x3faa44fc8151cd6 0x34563ad8b799452 0x20ac1298d4f861a) (w 0x25b4828855d02d2 0x240c13b844f113e 0x40c08085090002 0x145c28a837b0916)))))) (q (q (q (w 0x25348218ed112ea 0x1c3a6a8ca1d0f9a 0x54400e81450f32 0x1c3438e813302a6) (w 0x2fbc23682690f36 0x4040818d51098e 0x113c28b851506f6 0x1f344388a1d1206)) (q (w 0x25348218ed112ea 0x41b40b4882a8e1f 0x7c1414d51a0e2 0xbc41258a3102de) (w 0x1c14183830d0266 0x25b46a88b790eb6 0x240c13b844f113e 0x33cc081810112ea))) (w 0x6a8c94d1da2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,77682634256467102534393941),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(20,62871669684270893737582734),(23,114362699792517),(32,1324083581899038729),(34,13208337187768711176199),(63,779215655408902277),(83,130305819279501),(87,539804728798110070748749037703),(91,67103426701361150625464455),(106,1531274456545288211),(125,116560313385109),(126,15237582624165011775561),(131,3173137230899041058820),(135,886453928013460644046087454743),(163,122058341245070),(183,762603103169222970812621963268),(184,1040449724912705683),(185,954875284611965093),(186,9445872508951267483824),(187,9445818456959444263057),(197,1315075283132653572),(201,9150413822408518500424),(207,810742502202318980),(211,1324083581899038726),(212,17614096576439003086086871210206224390),(215,1040433780048076967),(221,1035923583082487942),(229,1139534415213011092),(236,1139547060267884750),(245,1067465825119142024),(247,1806001728584532012),(251,76473819184907198273962134),(255,102266259734690),(268,98967322140813),(273,13577312602188096593959),(275,1720550988039798831),(276,61147003104704681136571173945312116802),(278,124825649438156246720233486),(285,67102983767830900373586054),(300,122060220711065),(311,1139511872942579848),(316,3394439627833014984716),(338,1121527164602957921),(351,101715093651496),(352,140754199945369),(357,155039394127890),(358,15975429841075831193626),(362,16711360564),(365,124258908332187),(366,12950091770787864870978),(371,16912982196),(373,140754199847065),(377,4649056922773817245740),(378,12819202210),(379,140200551743650),(385,20737146928),(391,80273342496835),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(405,1459208065542299652),(406,1459212463857246212),(417,954875284611965060),(425,18481884193362856834610302225488627197758760915734347718688772),(427,12027664488512367419398),(428,2150187984958800258232302042628102),(436,999917328669024391),(439,963883583378350214),(440,1035941177416278150),(441,1035945575462789254),(442,1035945575865442438),(445,41209495859025901561877931067502174230),(454,1062960026334036105),(468,15053020595190753755202),(470,923326993851793540),(472,932334193106534532),(474,124259109470341),(475,986377388634980484),(476,119860593524899),(499,13208337187768711651407),(501,1117003217700716560),(503,7933005284632488460420),(504,2576145827361938065875506511364169),(508,8191295734861366821014),(523,1585335794821341201),(528,277323052425788736680382013444),(529,2271892347914856037619194541916176),(562,981902380739747986),(565,29319919527919615061131332),(586,1121523314164293758),(595,1148554810352263394),(597,25502392427),(599,1040449725517078678),(600,124826092304153396034289690),(610,1139534415481462938),(629,2150173130585465956269840052797468),(630,56494705102122083274512523221138948124),(640,138553499295956),(643,1585320401457192977),(653,465527215438950561632823577518010874216470),(654,311992929939422362203222278210),(675,279805582297442758076450619465),(682,136904298963153),(691,27112816739),(708,3221430294),(724,123709488275609),(725,1144046262788087982),(726,626473226450000462390811525308),(727,1144052860663316666),(731,1639371844329504812),(732,1639378441399271468),(743,1135039063399170220),(752,13503521126143398363182),(755,1085494518957334694),(762,9408965499558397722799),(763,1144046262788341966),(764,1080995317645164718),(765,1144046262788145326),(766,1144045712428351662),(795,1085497264380436561),(805,140204444491960),(820,1144045712428294318),(825,176478126571600),(847,38387232159450403762200638),(849,118211795779732),(850,1157563659545428159),(874,22972247214609227875139588),(875,1751936540138848260),(876,1769950938648330244),(877,1878069769794920477),(878,229256563753013),(879,33853944816841031409844268),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,7748447747163028619411),(884,34155733495849772466618390),(885,563003285104402461),(886,2039961),(887,16711491737),(888,4169450606598088540208),(889,436896998315655197),(891,14315015698960621871108),(892,3318029),(893,1720444884026376251),(895,37480722203628425615786028),(896,3514653),(899,4160954376),(901,3514649),(902,3547417),(903,614069340512605505203202613333),(905,3318043),(906,3350811),(907,3416349),(909,999887088206897294),(910,3547421),(911,3252517),(912,19948899517284195091136516),(913,479136350120297425563032974408916947484676),(915,3252519),(917,841824919413315721347995844612),(920,18858025010),(921,3481897),(922,562996686222671901),(923,3547433),(924,1769972931565568044),(925,14352044320389790793794),(926,4169428084752130891798),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(930,9408924968811890999441),(932,563017030140936221),(933,169882935853141),(936,136901949800601),(937,14942340130748496445506),(939,80273342496875),(945,3547457),(946,3252549),(948,3252551),(949,3318085),(952,26643054691),(955,12138466567739165966416),(956,3481929),(957,936859236566343813),(959,3763581683684949934084),(960,756685010740740136),(961,235303877705781),(962,900800198816596040),(963,954843394345042004),(964,1134987379439861884),(965,1143994578694602878),(966,106397573658627413568462856),(967,9298167939327208341652),(969,2941269),(970,4612235516961259929629),(972,1787965337157812228),(974,9371909852130196578344),(976,1544804499565822014),(978,2576145825548512402429170057527334),(980,1080944183911415920),(981,549710364806472495737670254724),(982,140203907670241),(984,963850593599782998),(989,53332488618032),(990,1035908187637710950),(992,684627416702812184),(993,1008886589873487968),(994,810728206269186100),(995,14056914437307206746182),(997,3449191),(998,74959636293042663605313560),(1002,3991977687542609296293890848450006720660520964),(1003,572010485097603134),(1006,657604719426961424),(1007,15053047628335000698926),(1011,3481969),(1012,9445818456958974943392),(1015,17114833145),(1016,1040435979876663446),(1017,1139534415078768788),(1018,76472860084835697019748486),(1019,9335174030107480490077),(1021,137454121820307),(1022,1071983720075149383),(1027,180871340670984),(1028,762603103169222970812622249990),(1034,1139548160853287132),(1035,1085491219550249096),(1038,136354073264332),(1039,900803498021822473),(1049,1585329197751640141),(1053,548888),(1054,1085491218744410245),(1061,981897982155882520),(1066,1148557009979580604),(1071,176480005619765),(1078,113260906021007),(1083,138554573168781),(1085,136901949825159),(1087,17181909161),(1088,562996686222655517),(1090,136349710737540),(1091,1148557009375518910),(1093,2941237),(1094,127008761233577),(1095,1153060607123661005),(1097,15053034108739421585474),(1099,1153060609002791125),(1101,1153045214430617760),(1103,77380587593328784234152105),(1104,1148555906038276244),(1106,1035946125218201747),(1108,66498779207020608142491780),(1110,138553499295951),(1114,1153054011731747021),(1121,3506224),(1127,68727060791341),(1134,21475172369),(1140,9408668237791386419350),(1142,7859069664260307075112),(1144,8486403092793753395252),(1146,8855473082259450224692),(1148,9445818456959444811983),(1150,9150490364358582894632),(1152,6198795142532256833576),(1154,136349240836228),(1156,15973802153),(1158,1148550411634622633),(1164,1153061709319880894),(1173,981901280825409620),(1181,981902380337037398),(1188,1008926177124515936),(1199,1080983771162443888),(1201,1261055727171215367),(1203,16711590041),(1205,563017029805318226),(1212,12618036868861838114889),(1213,12618036870511105556559),(1214,2892073),(1215,2892057),(1216,436900847075663880),(1217,104465954152598),(1218,1720444885033271358),(1219,1540282755446382614),(1220,1720444882952806462),(1221,3468379737509561810952),(1222,1148536116574019782),(1223,3383639),(1224,2810185),(1225,3416445),(1226,563012082338472009),(1227,4612235516962065334364),(1228,9298019301845659697300),(1229,131401304367238),(1230,130857387319462),(1231,14093884496544566927422),(1232,1153061708313116883),(1233,1153060609606951132),(1234,118210788761747),(1235,2810137),(1236,1265563178176757782),(1237,12618960106785448828950),(1238,9445881522748665798861),(1239,186923151450197),(1240,122060220809369),(1241,3383679),(1242,3137917),(1243,1013428127551529110),(1244,959382182841196677),(1245,20670210101),(1246,14631198875),(1247,1148557009912430812),(1248,1067452076055724084),(1249,1116946040210759762),(1250,2892061),(1251,990909030104211609),(1252,3800443658184346378262),(1253,3468402264857574424644),(1254,414360306131902490),(1255,15168282788),(1256,828761849185075333),(1257,1148557009912299708),(1258,4612122919274464075798),(1259,4686022494356415168604),(1260,210562987049040),(1261,3449141),(1262,140202162692246),(1263,12654934865557425012774),(1264,140200081932438),(1265,140200082030742),(1266,3416405),(1267,103065612104101949751353417),(1268,139104396001476),(1269,1040455773166575782),(1270,3514721),(1271,2892097),(1272,176478126587984),(1273,2629941),(1274,1932097572764876880),(1275,3449173),(1276,3394583760615424368652),(1277,123709488251030),(1278,115465033918161135642271766),(1279,120960709206164),(1280,1139527817807634633),(1281,1153061709319864508),(1282,122060220735623),(1283,9408852905719019782279),(1284,3137857),(1285,8892371069611067850902),(1286,108099036648620036),(1287,945882303675396962261567692846),(1288,6198795141428650868776),(1289,314470926191642825358326612016),(1290,111527465611576750140743753),(1291,1153060609002799292),(1292,226505905651792),(1293,262470492037476332793191841836),(1294,761165517469425716),(1295,1441249748434731056),(1296,140202162667673),(1297,103366442524820),(1298,112713432350856),(1299,105015844151461),(1300,3416373),(1301,9445872508950931939516),(1302,16912982191),(1303,2793781),(1304,765121901147560862652389539846),(1305,3136315825087020679204),(1306,314474553079800153585719427120),(1307,118211594494087),(1308,139103388934313),(1309,25703202864),(1310,2531376),(1311,436899747094724676),(1312,3514709),(1313,140204713124024),(1314,118210789007510),(1315,1117024113858846924),(1316,123709488152726),(1317,3383655),(1318,1720444883154198590),(1319,1139543212849635536),(1320,116010826121366),(1321,238710573406306316),(1322,9445872500154973159629),(1323,229253879201845),(1324,1148550411231821977),(1325,17114243225),(1326,9445872508950126370985),(1327,4686036006804967112752),(1328,1279091020159754252),(1329,12349366422),(1330,554660008236449400930075508872),(1331,572025878663102551),(1332,17181909145),(1333,124257968496773),(1334,15167824005),(1335,3121461),(1336,563017029805056050),(1337,4612235510911798231069),(1338,4612235508163019161636),(1339,563017029805056036),(1340,1711437685778554909),(1341,17181909173),(1342,122060220833942),(1343,117112082866324),(1344,21542379570),(1345,15168208933),(1346,9445872512790900047896),(1347,563017031214792745),(1348,117112082432133),(1349,124258841370820),(1350,8855455092055700259016),(1351,22884327432),(1352,1139534965237235890),(1353,9482765988852080984242),(1354,810716658913746996),(1355,140204511707358),(1356,3375166),(1357,3121473),(1358,69827377725502),(1359,2531625),(1360,468400752277356552),(1361,4169292949822187552793),(1362,29140413972516),(1363,628941247698974383220416757902),(1364,990909030103941253),(1365,3514711),(1366,124259109773476),(1367,12618960106785448968245),(1368,120960574455941),(1369,1013430876867526816),(1370,120960574963913),(1371,1017933926738911410),(1372,21103766337815877488550785764095967295),(1373,123314344747336099095494722),(1374,1017930627264094341),(1375,2039989),(1376,563017029469773853),(1377,139654687866904),(1378,4169401060404647632904),(1379,15839543333),(1380,3449175),(1381,1017930077441392789),(1382,1724930340168548422),(1383,3449161),(1384,2892105),(1385,31435650392705809278091272),(1386,31435650401713008532832264),(1387,1153061709319880926),(1388,1148557009174143198),(1389,8302025743298712887456),(1390,2150190453584585897409895756611588),(1391,1265559329550417942),(1392,1135039062660972740),(1393,76171182140342292813521032),(1394,684615869347373080),(1395,1139514621721690274),(1396,3449129),(1397,279807093712985176152765308945),(1398,262468981064678267941168398340),(1399,235851754487888),(1400,139654687866932),(1401,7261734054629726982670368962789446),(1402,229256563998812),(1403,563017030140936284),(1404,563017030140919888),(1405,4868370109736605151514842136494226),(1406,9298240001319292731525),(1407,11990861078954968186946),(1408,101167217803412),(1409,12618144956902162448454),(1410,89464347903039054343880729),(1411,12545173132139743846429),(1412,139103389196484),(1413,12581147876616525348872),(1414,139103389196452),(1415,117111948648584),(1416,828761848111349908),(1417,14899929298),(1418,262470492037476336092465086468),(1419,137454121795771),(1420,68725651447861),(1421,572025878663061589),(1422,89464679944432381115809817),(1423,9408668234492650209430),(1424,3579091739247999860806),(1425,1585335794821480533),(1426,13208364209916567248966),(1427,2810165),(1428,186930197864530),(1429,414377899525873672),(1430,208915733127260),(1431,563009333559525456),(1432,2891838),(1433,53332622934078),(1434,12618144956902162473030),(1435,4612235516961729716306),(1436,563017030140674077),(1437,4161183794),(1438,1585329197751697481),(1439,1153054011731607725),(1440,954831846989602900),(1441,1148555905367113890),(1442,68727664902192),(1443,34155733495842075683659784),(1444,1711436586065731629),(1445,124825649627337670324174870),(1446,3514697),(1447,1531292598621872157),(1448,99136086640974748803276808),(1449,572025877857714205),(1450,1585329197751713809),(1451,563000536660860957),(1452,8338666980383270862933),(1453,1711554783766872149),(1454,21475762217),(1455,27917492232),(1456,7674638264415596716168),(1457,12581251468754743345222),(1458,1157564209166270492),(1459,14093884496544566927454),(1460,129663935553545999254986804),(1461,153936527171609),(1462,1531292598487629853),(1463,15503769766),(1464,1783483730447679532),(1465,7748194942241286634894017040072748),(1466,1013428127752904902),(1467,277331515939624790701357154348),(1468,1032467685463264283684809883654),(1469,118211593429015),(1470,103366442524836),(1471,4169401049959085973529),(1472,99136086609449551411879961),(1473,3547445),(1474,136901345706132),(1475,31435650392705809278074888),(1476,123709756727494),(1477,1008905278819311668),(1478,89464347790445215033270289),(1479,6641584539998488272936),(1480,68725986992181),(1481,99135754459968184181399577),(1482,14610298737421724516418),(1483,22884556836),(1484,208915598639187),(1485,1878069770600489028),(1486,13023910283276955811888),(1487,34156139369260889183748144),(1488,20605184100368234344513846969725632540),(1489,13023869734385554604100),(1490,1157565308677881968),(1491,1157562001888608368),(1492,2531609),(1493,945892588104301574292467490895),(1494,828761849185280148),(1495,2695449),(1496,154487088627780),(1497,154487894016080),(1498,1720444882952634419),(1499,180875367694404),(1500,136901815607460),(1501,756683907134595081),(1502,436899746758729736),(1503,136901949825174),(1504,139103388934308),(1505,1531348129126457426),(1506,16980582641),(1507,12544222866021097775172),(1508,1134975282328608853),(1509,31433842382079911780335624),(1510,1771072099553976197128),(1511,414377900465397782),(1512,140204444131478),(1513,140203706245310),(1514,3449113),(1515,2629913),(1516,633901773896640259145234554916),(1517,436895898602438685),(1518,130304812990644),(1519,423388948346871830),(1520,1153061709118447806),(1521,153936527040517),(1522,109413756452999),(1523,2039977),(1524,314470321470415540720478142508),(1525,124825428261900238379884582),(1526,279807698323500495343442247728),(1527,995342252396421170),(1528,15973802159),(1529,101167015649303),(1530,69521167678161807784345734),(1531,15200626083974682902576),(1532,13208422760010325221446),(1533,1711436586065502237),(1534,77380587624842982482247752),(1535,7748727289405614060789395989651478),(1536,828750302635278469),(1537,127005942497455),(1538,77380661380305077797257391),(1539,1153060609606951100),(1540,8855473099851636269140),(1541,8855401035659521876039),(1542,127008760733831),(1543,959382182505652377),(1544,1153061708313157822),(1545,589329282504815960586917822598),(1546,99136086640974748669059080),(1547,968391031027835033),(1548,130303671771268),(1549,1148541614467629206),(1550,108202919607636519171989542),(1551,9445818463006959935664),(1552,77380661434328480975593634),(1553,101167217893526),(1554,572017632124321840),(1555,4685981958111276548144),(1556,76473819184912146277613718),(1557,9408978989464277033110),(1558,1040445876621869191),(1559,1148541614467727510),(1560,31435207625808195483107336),(1561,7748766889279188731739014729359454),(1562,111225861386506744800010288),(1563,131951059410985),(1564,1017928977191755954),(1565,999900284091367574),(1566,9408668239440653861014),(1567,572025877991956509),(1568,116558434312327),(1569,1153060606586691772),(1570,132506319429833),(1571,15973802182),(1572,959382179284066437),(1573,1720444885033402430),(1574,9445881516150320627874),(1575,29059702832),(1576,846777897163571333),(1577,138004548583588),(1578,9445872506202152796324),(1579,42540427911502140972838929594485907618),(1580,1153061709319749822),(1581,13577880128860883583024),(1582,10921224649951651635236),(1583,123314603042287727034376258),(1584,138003139313814),(1585,1069618581506773910340428619824),(1586,1657386792460812336),(1587,995412079304810661),(1588,3023129),(1589,1585336894333083677),(1590,1585336894333083733),(1591,9408956492909435797708),(1592,1153060607593251003),(1593,108313439215748),(1594,7674777890300112208007),(1595,1148536116574019785),(1596,136354408882380),(1597,1117010919182401686),(1598,1139547059596730569),(1599,186931808477266),(1600,13208440776058102145091),(1601,3022896),(1602,1261048030589820950),(1603,1585335794821406800),(1604,25503432811),(1605,208915598762076),(1606,12987016794579311231025),(1607,118211393142934),(1608,208915598639163),(1609,136353871487108),(1610,2271892346101135253292025345753104),(1611,1040453574143418569),(1612,1148557009375576286),(1613,140754603188446),(1614,1148557009375445182),(1615,140754603188439),(1616,153934379556869),(1617,108211847831768195333365839),(1618,9445881516150924902576),(1619,12618036865012607426579),(1620,980480551227314684194674253890),(1621,210015244607582),(1622,63473212927221098099327446318045315116),(1623,1071983720075550921),(1624,990910129817288852),(1625,99135754491495030974652441),(1626,140754603163870),(1627,14094897809210108289103),(1628,21475876923),(1629,108312969494662),(1630,1711543788650594349),(1631,1040449725718405270),(1632,10367538570177045381128),(1633,3837138962656105013256),(1634,14094897809208564785231),(1635,115461676867482286417764446),(1636,118210252128422),(1637,118207567093831),(1638,9445881522748665897167),(1639,9445881522748665594029),(1640,9408979020803646857378),(1641,65894390187793823386845316),(1642,12064648055249806393410),(1643,1819512527466668073),(1644,132506655146159),(1645,1148557009375109293),(1646,1117014767808692356),(1647,999917329072046230),(1648,1072113504565287500310502473736),(1649,4160954390),(1650,1589840494832894014),(1651,238047019081733),(1652,1860056473280430142),(1653,1139548711078707404),(1654,886432171444096440866301599782),(1655,1040449725382860936),(1656,1117025213370474697),(1657,423386199433093142),(1658,1153060609002537147),(1659,633901773896662832675353378978),(1660,12101951378659562012680),(1661,108202919607636519910301769),(1662,9408961006405741690977),(1663,122408425186410819356295234),(1664,119688342092277903713206338),(1665,995348850271264776),(1666,17114800369),(1667,53332622934064),(1668,140202162454706),(1669,1148557009912316094),(1670,1585335794821480477),(1671,103366442524835),(1672,154487894032464),(1673,436900846270357512),(1674,794783197920471270904178032646),(1675,7859209291242790887558),(1676,968391031363379333),(1677,112713431916677),(1678,3121200),(1679,1040453574143320214),(1680,846779546430898324),(1681,959382182505652371),(1682,572010484829167645),(1683,436900847076155474),(1684,1080995317645164735),(1685,77380661434356521609445582),(1686,1144052860663341242),(1687,8523395679379461947524),(1688,1720444885033402462),(1689,140202162454709),(1690,77380661420846271945867426),(1691,2941249),(1692,1144046262788169902),(1693,122060220809287),(1694,12027664488512367419431),(1695,1117012568382750917),(1696,140202431144134),(1697,12416524340),(1698,1148554810150936802),(1699,1076486768202145926),(1700,101166210342935),(1701,756673463116800040),(1702,9445746397715132653728),(1703,210474592314445159960793989126),(1704,2854839792377774169742565656389567426870026265),(1705,139104932864184),(1706,1035950524204638342),(1707,127008023060627),(1708,1139534415078654100),(1709,123709488251033),(1710,132504910069924),(1711,1715924790651093072),(1712,1153060609606516909),(1713,210565000568924),(1714,4686035998008270110749),(1715,131404995559591),(1716,6789217058628868120709),(1717,7342560826347343609896),(1718,63778253305456582278062212),(1719,4169450606599229636625),(1720,69521167673658758919274630),(1721,1148557008368713906),(1722,101165338599559),(1723,14093884491596093440062),(1724,34156213156237184021954608),(1725,118210989973599),(1726,828750302635262087),(1727,871594419880763675687321845785),(1728,1544871018140180562),(1729,132506319233197),(1730,15839584420),(1731,140204444623032),(1732,309516143240291881925116239910),(1733,15839584452),(1734,959367887847833733),(1735,118211795796118),(1736,120960574890132),(1737,7859128219301800099880),(1738,15503769735),(1739,139104932995256),(1740,12618036868861838041110),(1741,8486358059002610696360),(1742,104465953898535),(1743,136905171460193),(1744,272378244514564324466885181462),(1745,10810269458237556883522),(1746,120960709206212),(1747,314470925933311835585707712529),(1748,8191210153822049714311),(1749,118211795796103),(1750,137454457340082),(1751,120960574963845),(1752,124258304163973),(1753,7268863942938726662278),(1754,1531277205324726301),(1755,136904700715105),(1756,4612068869479248314397),(1757,1153061708514443439),(1758,5152326320370186281172742113067158),(1759,9445818456959444811977),(1760,1013431976714698897),(1761,9445872508950931742893),(1762,76473450434700800018350225),(1763,572025877857550365),(1764,1071983720075485385),(1765,1148544913740783817),(1766,9445881521099398504670),(1767,140202162692249),(1768,1013431976714305617),(1769,1153061709319905500),(1770,9445881516150522241214),(1771,77379554490082365961142422),(1772,1067452079008948356),(1773,22817710147),(1774,1040449724913057928),(1775,1153061708514320574),(1776,1787953244006555652),(1777,29058572338),(1778,3547184),(1779,9445746397715132317841),(1780,23018545174),(1781,118211594543254),(1782,27649286194),(1783,549493036112322610),(1784,117112082899092),(1785,17114800353),(1786,16712081633),(1787,1013427027905642644),(1788,1153061707440586897),(1789,122060220809351),(1790,122060220833927),(1791,139104396001444),(1792,8338883196601329025156),(1793,118211594215559),(1794,1143976435209003075),(1795,1062973769558466741),(1796,77380661420845722727334094),(1797,1139528917520589001),(1798,139105066508434),(1799,120410818699412),(1800,1040442027995627655),(1801,138003609215111),(1802,123709488177287),(1803,12617996332616565071891),(1804,117111478493331),(1805,15503753380),(1806,1013430876397756576),(1807,382851052867067954),(1808,27984830514),(1809,117111948648646),(1810,828755251175825543),(1811,7674750867053080682629),(1812,1013431976714698905),(1813,13577312605488242302993),(1814,1135039063399170237),(1815,122060489285767),(1816,16980582625),(1817,2695489),(1818,13577312605488242360361),(1819,12618036865013211799574),(1820,4685968444013859700798),(1821,108207346826211459544408102),(1822,1085485721992159433),(1823,8228180212511533465736),(1824,8486502191235465855176),(1825,990910129817165977),(1826,120960709206217),(1827,14698602646),(1828,122060489285782),(1829,15839420612),(1830,1017921280006226052),(1831,950367285595668612),(1832,1085491218744901768),(1833,66498779337645340180627590),(1835,905324690909896839),(1836,29059063849),(1837,140199679279254),(1838,1139543211977179324),(1839,140204713058524),(1840,140204712902767),(1841,1139534415078768836),(1842,1040432680939102358),(1843,123707407409300),(1844,20670996533),(1845,1139543211977179300),(1846,1117016417277452433),(1847,7859249834636969386117),(1848,8818579612809165349060),(1849,999919528229519510),(1850,4686036004055785652309),(1851,1062973768954380456),(1852,8707881120222623891621),(1853,9335174030110164943016),(1855,15503769769),(1856,4686036005155297280092),(1857,4686036005155297280085),(1858,67103426629303556386209934),(1859,1013429776953188487),(1860,9445881522748464136354),(1861,77380587633858430155210914),(1862,131957436235919),(1863,21475762193),(1864,9482775003198496850098),(1865,1148541614467629209),(1866,1085478024269406344),(1867,122060220809414),(1868,72846082459332233862955144),(1869,1148555359436914863),(1870,153934379556881),(1871,139104396042404),(1872,950360688592978068),(1873,1148557009912447198),(1874,139103388999853),(1875,118211795820692),(1876,117112149975204),(1877,4685981958111478079561),(1878,130857387614409),(1879,15503491181),(1880,1720444885033271343),(1881,77077802650529023699435670),(1882,14094316844858177626215),(1883,115457101809203891151839319),(1884,14093884498193632993367),(1885,1585335794821365789),(1886,1531292599292977237),(1887,1585320401322975249),(1888,8523413693230765883526),(1889,122060220457095),(1890,122060220211335),(1891,1040455223679312073),(1892,1720444884026613847),(1893,8302034716959037333646),(1894,2576128491667288936085707345477676),(1895,20670013493),(1896,17114833121),(1897,1022438075987951764),(1898,193520556818509),(1899,17614238560735380151456110419145769004),(1900,8486466154740724072582),(1901,139104932995241),(1902,1787970838340345860),(1903,12876304794493026664514),(1904,108202698242201285311119367),(1905,628946386445504106124769886382),(1906,1585320401323008069),(1907,1085498366040055973),(1908,178283314408939000453610389508),(1909,32038674249289998237229062),(1910,111225344864159682557190192),(1911,436899197473169490),(1912,14093884489946423287870),(1913,77380661434360920394227913),(1914,262470492037476332790507159556),(1915,14899929235),(1916,1153060609002700976),(1917,77380587570810235804811452),(1918,8154384229017440518280),(1919,7859258844035449143429),(1920,2150158273491163044391430960373764),(1921,1153060608667254963),(1922,562997787881807901),(1923,99517547618454),(1924,14161494171),(1925,122060220833945),(1926,129755526832261),(1927,12685050031),(1928,1117016417613070540),(1929,119687567288493311217205314),(1930,9187334327205899813014),(1931,99517748945029),(1932,9408965508355497230498),(1933,2150158272886700121074969509773318),(1934,968375086901149849),(1935,14093884498193834369086),(1936,2535581007852476998544656895000622),(1937,99135754595085519656919108),(1938,11400556238304780255240),(1939,163281033904164),(1940,89464347790445215167488017),(1941,954875284611965077),(1942,1139534415213011140),(1943,1139534415213011077),(1944,999917327125627030),(1945,123707407409288),(1946,1013420429426368665),(1948,124826276812127629019258942),(1949,2150190453584401461496005454520324),(1950,14899929286),(1951,97867675459607),(1952,140754603163873),(1953,89464347903039054343864345),(1954,1035941177416278183),(1955,18777597050402363529304283675741339692),(1956,59485062437019034444379781391863300100),(1957,886468435344661454830715985993),(1958,314474552969101674194794111049),(1959,4612122914325990154262),(1960,3221430280),(1961,314473646385412919117069566022),(1962,69823768117495331263103129),(1963,115758705980227952252215369),(1964,314473646385417427664969064521),(1965,1035941177416278159),(1966,129757540286501),(1967,14899929301),(1968,169328750534692),(1969,14093884496543895789647),(1970,262463237744567271133242507268),(1971,210015244632123),(1972,99135754491495030840434713),(1973,14647106653327127003140),(1974,1010265462141191375150966882370),(1975,15089828501747556081668),(1976,208915598770235),(1977,14093884498193834369118),(1978,1010265461698437987236542365762),(1979,1585320400853270605),(1980,2621631),(1981,1819524075560099884),(1982,7748766872050630666602952947974206),(1983,13208620918393929523270),(1984,13208422760010325221414),(1985,945894393560867997995703713830),(1986,1711436584052203597),(1987,999908529421893767),(1988,15976758422209103831069),(1989,13577312602189103489072),(1990,1148557008301703358),(1991,8296352310013454361379438493581316),(1992,22972210321121080456060934),(1994,2150158273491089234898787252756484),(1995,1153061709319823535),(1996,1085491218744918212),(1997,99516943638678),(1998,2150158273491421285300415744196626),(1999,124807321796758),(2000,127008761233543),(2001,169328347815977),(2002,89464532510089730620424200),(2003,14093884491595489198127),(2004,7305658333200229924999),(2005,140203907670214),(2006,119688268305299409180672066),(2007,139104395755684),(2008,9335070436322008604836),(2009,77078245372382394145046678),(2010,487302628465918862920328353238210247467012),(2011,12752191651),(2012,140203907670182),(2013,703230943148113449829527584772),(2015,9335119953376042066052),(2016,13577312604388730732585),(2017,7231934393004308873268),(2018,732917934022454233872657055752),(2019,981897982156111924),(2020,1135026966690889852),(2021,9298172442926567202940),(2022,138548599619708),(2023,9408668234492650209433),(2024,1153061707239063705),(2025,15680241429891399876656),(2026,981897982156013608),(2027,111225344864159681416372293),(2028,633902378470293667068165660834),(2029,8191336241416805433486),(2030,14020912673430140526628),(2031,101167217795220),(2032,12617949353),(2033,140200082030615),(2034,1085469776657326242),(2035,42540427911502141009732406745513590934),(2036,1143983581094977621),(2038,633901773896662843122056077474),(2039,119860593524764),(2040,9445872506202152607909),(2042,77380661380311127124451497),(2043,76775645023117013513715862),(2044,6641507992001781465140),(2045,619027450555899340452879679642),(2047,32039854985043498058162180),(2048,14093884496544566591535),(2049,101166815191190),(2050,63477898215838766420811390550945636414),(2052,285857938287773657948969905083253330908931347651772444),(2053,1144046262251012265),(2054,9150400296215131504772),(2055,1116962534965567573),(2056,99135754550044025355288644),(2057,828761848111374484),(2058,16644235396),(2059,139104932864169),(2060,9372026980360963563670),(2061,631424380225577112433927069828),(2062,9150269658286537719830),(2063,140204377366732),(2064,136347831214165),(2065,108203546882508916916019270),(2066,136345952165973),(2067,3023169),(2068,995412079304810628),(2069,226505905635408),(2070,24763678768),(2071,1927609368179474524),(2072,76171182090807096301387908),(2073,1121520014353989684),(2074,15680200880999730036744),(2075,132504910110884),(2076,1148554259522642124),(2077,77077839584549018143350918),(2078,631424986754742959875395158166),(2079,129755862343813),(2080,136347831148597),(2081,1135000021809946709),(2082,9150598490336890831049),(2083,172881056593832657425963186654783232688134),(2084,3023157),(2085,1116961432769306674),(2086,1040449175089914007),(2089,1121490876557967510),(2090,20736843798),(2091,7342632901535245418628),(2092,262469585601320995709608206358),(2093,4612172453919945277469),(2094,2535563671855448907461402672087084),(2095,314468808947960346194156240900),(2096,314470925970277394523921989705),(2097,1585329197751697425),(2098,15680241429891131187217),(2099,1153061707440390297),(2100,1116946039740997712),(2101,9150665977802659635273),(2102,62127306121233),(2103,1116971880008982553),(2105,97868280283286),(2106,9372026980360560910486),(2107,9445818456959310471328),(2108,9445818463005617758384),(2109,9408956494009484296396),(2110,140204444106905),(2111,101166882300067),(2112,2150190460839210870385628521054212),(2113,1116962533086519381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610751,get4 s2610751 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610751 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c00f82090e41 0x2e0c38e81330506 0x131c236879b0e1a 0x33cc08081031aa2) (w 0x410c0de844f0e1e 0x21c450e80011206 0x326c4ba470f8f9a 0x270c390c5090a22)) (q (w 0x4821844f0e1e 0x106437988748003 0x1f36692886e8e1f 0x107c1298b9d16a9) (w 0x287669288309387 0xfc2379c41f0de5 0x37a471b43f18ba6 0xc9c3bf4d51889e))) (q (q (w 0x32023bfce1f1bde 0x4b23c9cddb0f26 0x40c1aa8b4b0e06 0x5e46ff88a29bd3) (w 0x2f0e0c08bc29cab 0x305273ec05306dd 0x279c2364c1580da 0x18cc2bf49e7889e)) (q (w 0x1abc2008c589e6f 0x418446f4c598cba 0x2dba7c9c8d911ae 0x1f9c7764fbd8472) (w 0x2d544bf8e9c9fd7 0xd140d08b6e96ab 0x1ccc24681cf1fe7 0x73e3a3874d131e)))) (q (q (q (w 0xaba7fec3111e35 0x3e8c40450078472 0x413e10b819ea087 0x2412828c4b31039) (w 0x3efc2b950718372 0x6742b94fbf8ade 0x17c42c750858672 0xce40cb8e1aa10f)) (q (w 0x292c4d98f82a113 0x3bec1e886289f07 0x2fc277dc5bb142e 0x10f477c508b8466) (w 0x3400987849df3 0x2ea4141508d802e 0x375e2968dd6a11f 0x3fd2848c59712ad))) (q (q (w 0x6bc8434ff58b86 0xcc458441af83fe 0x18e451c81f69613 0x1a3c2e181fe83ef) (w 0x1a2c31c866119b2 0x424e17c81fea10f 0x42562e182110c41 0x37225b0c25716c1)) (q (w 0x2ed413f4dc98bca 0x8e41178626a12f 0x42660ff82f50562 0x1a1c227868517b1) (w 0x2ed65048bb4a137 0xbdc2f490510d61 0x1a2c2e185c11d12 0x1ae432e88a71406))))) (q (q (q (q (w 0x3a2680f8c9a9407 0x128c13583c32101 0x387c4fc89cb08d6 0x15dc81b832109fe) (w 0x21c40c0818712ae 0x374c5ec84c71de6 0x16ec22784670cba 0x1c842a0890312c2)) (q (w 0x272e841897488d7 0x762235c8e108d6 0x15c26e9cdd3199a 0xb12828ce77041e) (w 0x9841678d9b02ee 0x17f4108840105ca 0x18e43208569180e 0x187c1198dd320a2))) (q (q (w 0x16ec4a68ef9087a 0x2f1448e846b123a 0x1ae44e5894c84c3 0x9865e282610d8e) (w 0x9861308bc5118d 0x11ae13582690fa9 0x1a6c34b82ef17d1 0x198466c81fe97d3)) (q (w 0x40c8234dd38c72 0x3e742278491091a 0x15c462181728923 0x1b0c60386390ade) (w 0x85c77d4c438b76 0x15a473b857120a2 0x36044bc4efb8b76 0x255c4a6844f0e42)))) (q (q (q (w 0x9845e284671df6 0x360435c89ca9b03 0xa0a6c0cbc5129a 0x11b43cd8b83158e) (w 0x285c31c84c7158f 0x1b1c2dd844f180e 0x166c1a587d49df7 0x61c5258d8512ae)) (q (w 0x2f643c881810306 0x11b4319826b04d2 0x113c2638bef0cfa 0x1b1c2dd890312c2) (w 0x85c2b8467d9df6 0x268c31c866105ca 0x3bec36385bb0cfa 0x2f144638d8111c2))) (q (q (w 0x17e448c426184c2 0x1f562848c9a8cfb 0x2f66212852d0ab1 0x4fa3f8c2f50fe1) (w 0x3bee15e8d818222 0x1d6a7cec75b0609 0x353c186831114ae 0x1ed465087229a9f)) (q (w 0x279408181010e1a 0x113c2368bcf0f36 0x40c0808d4e8e47 0x4b2823c44f0b12) (w 0x93c823509d9ede 0x2b0c3358ba7213f 0x4232850c6470d6e 0x191a851c5350a7a)))))) (q (q (q (q (q (w 0x1fbc4654b6596ca 0x1d4c7bd50a1a142 0xc4c5b18ddaa14b 0x367c4234b63889e) (w 0x2872853c5d10ba6 0x4046794a1d8dda 0x9ac0809058a153 0x42ae1788808a0b3)) (q (w 0x1e92856c3051f46 0x1e962cc81a506aa 0x28763e6909f1439 0x21627bac7431ee9) (w 0x211250ecd25143a 0x22f412786ed208e 0x182c1e086fea13f 0x427c4a550af9c6a))) (q (q (w 0x428432386c5143a 0x2e2c6934a1d84c2 0x1b1446b8511089e 0x287432386b711ca) (w 0x2e2e0378d12943b 0x286a84fcb831f45 0x316433e50a184d2 0x316616782e48cfb)) (q (w 0x286a858c4191715 0x2e0c07e90b39f46 0x1f9c7d190aea16b 0x93c3cd87971706) (w 0x42de0db9072a15f 0x3d4285cc3431f7d 0x3fc45e050bb80de 0x42bc2764ff18b92)))) (q (q (q (w 0xc1285ec5170a2a 0x1e6c85787630d2a 0x28544a950bf849e 0x28562d185a518ca) (w 0x30c408181011ff9 0xd2c227806f1aa2 0x354610b85749863 0x19ac5d3870f12a1)) (q (w 0x252a387c6b70d8a 0x191c38786c50f9a 0xbbc17890b48f9b 0x3bb450987ed0fc2) (w 0x167442490a7216b 0x144420c8b8b049e 0x93c2ce90b4a14f 0x1bc285ac4190a22))) (q (q (w 0x32aa378c6ff1ef6 0x3bb485a87e11366 0x42d6288824f0b3a 0x279c26a84c91b6e) (w 0x1d4c37850c196c6 0xabc3998c5c8de3 0x60c7d182f50e9a 0xaf408886f10402)) (q (w 0x168c2ec90c11132 0x135426490a7216a 0x2d8c20c906113ce 0x113c127859d0cd6) (w 0xc8c7648a1a93cf 0x295c4d980fd1f46 0x1f8417782f11706 0x183c50987ed0fc6))))) (q (q (q (q (w 0xa0a509c24f0b3a 0xdfc2b98181039e 0x3b220e7c5690642 0x11bc52b90af1016) (w 0x19ac509840d039e 0xa0a0e7c44f0b3a 0x16c40c0860b2092 0x11bc1908d8b0ae6)) (q (w 0x73c28b8515215e 0x23cc127859d0cd6 0x113c4f38569128e 0x27945e181cc839f) (w 0x284e3d3879f0e6e 0xc9c7d186ff06a5 0x11bc51487e709c6 0x42fc3ad875f135e))) (q (q (w 0x145434a8867060a 0xd140d08a13091a 0x17442ec858d0b1e 0x16743358569039e) (w 0x279c4a388f3049e 0x73e22786c50e1e 0x183c378909f0fd9 0x9cc3a84327849e)) (q (w 0x182a1a9c2f503fe 0x80437f8f7b205a 0x20940b28c3b06a6 0x138c3a98327083a) (w 0x26bc27682bd0222 0x145461890af108a 0x174c1f885090a2e 0x22544a381cf128a)))) (q (q (q (w 0x19ac22789e711e6 0x93c2ce870f0d8a 0x3f42ec8bf6839f 0x80473b4353881a) (w 0x191c0e787cc881b 0x22f46928858839f 0x191c35b88cb0d8a 0x1fbc47241cf839e)) (q (w 0x13b61308a1d039e 0x17447768b690fd5 0x15047c9824f1b3e 0x1bc622788df0b3a) (w 0x1bc4387ce3111ad 0x287427681cf1162 0x17c45f841cf84c2 0x93c5ed887089db))) (q (q (w 0x113c463826112da 0x17547a346f1839e 0xbfc088903c8f9b 0x284e768894c93cf) (w 0x284a50ed07b0ab9 0x1bc60e789750de2 0x9ea4f8c9f10619 0xc0c1414b638306)) (q (w 0x34e470e85fa8607 0x2da62c68591036e 0x25b41279047109d 0x73c13088e1118e) (w 0x131c33f8ac69787 0xce45358138958f 0x148c2ad4a6b810a 0x2414198838b002e))))))) (q (q (q (q (q (q (w 0xd941ae8a6b1f7e 0x59c2b4811116d2 0x2f0c0948a85158e 0x420c4a68691089e) (w 0x15a413088e10de2 0x2cea535c1cf123a 0x113c85e4a85976a 0xd448574ac78cd6)) (q (w 0x263c4d9848d1d92 0x2da62e985990f22 0x263c4d990090919 0x1d643a390ac976b) (w 0x11bc23683c5176a 0x113c56387a516d2 0x174c2cc824f0cd6 0xc0c0c38b14958f))) (q (q (w 0x28f4821469f8d3e 0xf14268869f05e2 0x1e945b4846f08da 0x240c4b0866b089e) (w 0xc9a34fc599049e 0x11b41e284c71ba2 0x1454857816708de 0x2b1c34f85090a2e)) (q (w 0x255c2cc85d31786 0x113c841894d14d6 0x231c48189610cd6 0x73c4b686f111c2) (w 0x1304232469f84c2 0x2a1418240e581ca 0x1e960e788708983 0x191429680e502bd)))) (q (q (q (w 0x13cc27d8267103a 0x113c243846717de 0x2c5c07282de94d7 0xde47e04ac784e6) (w 0x1d344c787e7091a 0x99c13e8e1f0e8e 0x172456381ff216e 0x121c233868d0b62)) (q (w 0x1d362b4859d089e 0xf7c397832114ad 0x4e402e80c103a2 0x11942e3843901be) (w 0x14b429180bb103a 0x6840dc815f02b6 0x119c32282b101ca 0x3060b381110ad2))) (q (q (w 0xb9419085c91aa1 0x30413382731c3e 0x121c535874d1e1e 0x113c2b4859d114e) (w 0x13040b3811105da 0x25b412790bb109e 0x1a7c3789083129a 0x73c13088e1118e)) (q (w 0x1cdc03181d08183 0x26bc5ef879b020a 0x134427187528e5f 0x1dc46f7826b0e5e) (w 0x8047bd8b710dc6 0x42dc15881ff0342 0x30431e86510cc2 0xbb417782f10222))))) (q (q (q (q (w 0x229c48189610982 0x15e42ce8353089e 0x93c3d290bb109e 0x231c130896d0de2) (w 0x3060e7869f11c2 0xbd418185c91eb9 0x1a4c7ce472f85da 0x1d3613e8def1452)) (q (w 0x3b3439685db0459 0x18c10081d11ef6 0xac478d81ff0342 0x99c1358269216e) (w 0x2ac072874d05b6 0x159c397816102be 0x11bc19083230ea6 0x145485f811102ce))) (q (q (w 0x42ec42780c10a12 0x2584335848708ce 0x16741a988a71206 0x15a42bc896d049e) (w 0x1bc4841894d089e 0x98447088c70d3e 0x1bfc7e94063839e 0xc0c18281830ebe)) (q (w 0x3c947d140ab849e 0xdfc0558f7b0306 0x11bc1918753064e 0x174c1f88515217e) (w 0x1bc41a9806312ae 0x240c4b0866b089e 0x1a7c2ce824f11c2 0x9840e7896d118e)))) (q (q (q (w 0x2d411f8c1280c7 0xcc63940ab8172 0x29e1ee80a6816b 0x3c5a05cc5311ce5) (w 0xae471240c184da 0x98635d8ccc845b 0x1d120bac6c702e9 0xae479a430382d2)) (q (w 0xdfe0bf8e54864f 0x2bb22b3c6c71df1 0x14ec66845db862a 0x1b5618886d48d3f) (w 0x3e42378c66b1f85 0xae47e7472f8626 0x1d362ce8c148e8b 0x2d5a3d2cfdf1621))) (q (q (w 0x14a47aa4a6b89ca 0xd66189835895db 0x64a05bc00f016d 0x168479041938566) (w 0x2c5618990809623 0x2aa3e6c5a30f99 0x115477740ab846e 0x2da631e8cc696af)) (q (w 0xfc25dac5971eb1 0x1b1c62b43f18b2e 0x6a61a681a89787 0x1cba5b9ccab16e5) (w 0xecc05b40438086 0x6a618981a8816f 0x330a391c7231a4d 0x2afc0e7472f80de)))))) (q (q (q (q (q (w 0x1c8e2278722839f 0x33da5edc44f1a4d 0x38c445e42f985f2 0x1f9c62d858e97df) (w 0x60438481a10ae2 0x15a439781331546 0x93c397c59d00de 0x304e136875097ef)) (q (w 0x30562ce859b12a9 0x4ca0e7cbe7039d 0xf543434c3180d6 0x246421985c11ce2) (w 0x1ae477982ff1d12 0x315e0e784870cba 0x315c4ba81cf2105 0x422480a4c57839e))) (q (q (w 0x411c303906898b7 0xddc0008c5712da 0x213c4a681cf12c2 0xb440b14c57839e) (w 0x4054202840119ea 0x40fc30f8fe5103a 0x16ec2b384f309f6 0x297445382f5113e)) (q (w 0x18c62b86c7087a 0x36f2168c1cf11c2 0x9d418d4c5d8366 0x402c1b29015216e) (w 0x18c4538e7f2112 0x150450982d1039e 0x73c470806318ae 0x331e31e82b098e7)))) (q (q (q (w 0x9f2666c5231e21 0x202c5b3862f1462 0x33cc854810316f2 0x28c60e78903089e) (w 0x138c194809b13f1 0xbbc7bd8ecd0dc2 0x353c183824b048a 0x40c5bc875b10e2)) (q (w 0xddc4b08903089e 0x145c82c837b039e 0x240c4ba8a310a2a 0x73c4b6896106ee) (w 0x150463989571426 0x2384427806318ae 0x41aa04dc1cf05a2 0x3eba168c2ff110e))) (q (q (w 0x426c744818107aa 0x16ec72f86b91406 0xb444ab859712da 0x447089750cba) (w 0x2534841894d12c2 0x73c04d891d00c6 0x1964593849085a3 0x99c3bf8e1f04fa)) (q (w 0xf409082b120b2 0xff451c836f05ea 0x6cc73f89090ad2 0x240c22784870af2) (w 0x25d448e8961114e 0x20aa194c1cf1da2 0x3f9c38681691862 0x333440e80ff0f36))))) (q (q (q (q (w 0x13cc27d901d135e 0x25b4363889f098e 0xb4419489570b2e 0x447088a7089e) (w 0x24744b0884f00c6 0x1d1204dc1cf0136 0x21c469289751856 0xae40e788a7129a)) (q (w 0xb4604d811100c6 0xca62b48a390fe1 0x13ec6668fe71039 0x25b440a86c709e6) (w 0x7dc19489570b2e 0xb440b38327123a 0x26c45382b90222 0x73c4b080630002))) (q (q (w 0xbd456381fe80c7 0x42dc7528ae71ba6 0x255c04dc26d0ad2 0x25340e789ca83ef) (w 0x18e475242d1839e 0x2b9c67a8c0703fe 0x159c2dd861f0466 0x18c0e788a7087a)) (q (w 0x231a193c2d10d8e 0xdee427832996d6 0xab462880e920e1 0x255c7838ae70f4a) (w 0x229c247897901fe 0x7da3a2c2b504da 0x121c247897901fe 0x7de453844f08ce)))) (q (q (q (w 0x166c65384910709 0x26a248c06f0696 0x255c6c2819d202a 0x1de40fb85150922) (w 0xdec3818709131e 0x25842338487118e 0x25d403188a71206 0x213c2dd8327123a)) (q (w 0x2f0c0ec409b839e 0x229c0ca8fe11cd6 0xa3c0cc8c2883ef 0x2b9a193c26d180e) (w 0x30444283271e0e 0x1b1c0fb809b056a 0xb440e78063114e 0x7fc3308ac68137))) (q (q (w 0x42dc7528ae705ea 0x330a0fbc26d0ad2 0x11bc39580270042 0x93c2cc8e590f36) (w 0x174c6f4844f0202 0xc9e12785890b32 0x15a40fb90852029 0x64c463832712ae)) (q (w 0x119c335848706ee 0x25d403188a71206 0x73c427809b12da 0xc9e0d08a1e83ef) (w 0x93c1bdc70b1185 0x231c194c3290923 0x2b9c60189568e57 0x41598fe10b2e)))))))) (q (q (q (q (q (q (q (w 0x9b445389610e56 0x213c04d896d00c6 0x7de0e781f7123a 0x399c6008e572019) (w 0x18c15a811102ce 0xace0fb82d1039e 0x191407481b90639 0x22145b487a5055a)) (q (w 0x255c40780c10ad2 0x113c3a283f11556 0x26c4b6826d114e 0x18c0fb82b512ea) (w 0x26e0e782b3123a 0x24140cc82f51b51 0xa3c1488c5101d2 0x4440b38c3b15ce))) (q (q (w 0x7dc15a809b0a12 0x18c453826d05a2 0x1094006409b839e 0x407c69a41f78862) (w 0x19744538fed19b6 0x18c04d896d0d72 0x221a147c1cf123a 0x1ae432e8f9705f2)) (q (w 0x11b42638e5e8567 0x255c4bc879f13ca 0x26c453844f0566 0x3f62159c1cf00c6) (w 0x229c14782b30a12 0x26c4b686b90cba 0x2532147c1cf00c6 0x25843918ed1204a)))) (q (q (q (w 0x18c52d884f1206 0x73c04d8ed1129a 0xace0e788c7051e 0x73c031866b0325) (w 0xb8469041938566 0x15a45e08acb035e 0x42cb8957032a 0xa3c0c983770566)) (q (w 0x73c453896108ce 0x425a000c09b00c6 0x1d643ad89b31452 0x26e44d8a1c80c7) (w 0x26c0ec852b1a99 0x253435d891d17fa 0x64e54283068137 0xe5a0e7c04d0729))) (q (q (w 0xc042fa428f8672 0x2eb480d42b38a7a 0x229c15a826d0182 0x15a42f78d4485a3) (w 0xc06216855e85f3 0x1d0a2facf81133d 0x1a22391c24b048a 0x178c17b85c3212a)) (q (w 0x1cae32e86b9110e 0xe2e1c583cf0685 0x36123a2c6410555 0xc6a3bfc5691cf2) (w 0x3fd417b47f186ca 0x2432443c6b9110e 0x2c7a443c88702fe 0xbb434e48c38572))))) (q (q (q (q (w 0x164c32085d10562 0x123c1a280ff0b22 0x14444c789b31606 0x272e090878a921b) (w 0x280e5738c7103fd 0x4c00b800d063d 0x287631c868a9427 0x2ae250fc23d2015)) (q (w 0x32ac4c48697196e 0x18b43df88111daa 0x191c48e4a31862a 0x26a64d4812c9473) (w 0x317c5774ab981fe 0x18e031830a95df 0x9ac080905504fd 0x3dec51e8fa284ff))) (q (q (w 0x144413f80630dc2 0x26a2031c06500be 0x130213fc4570202 0x18c0c186e11ef6) (w 0x9fc127805f00ca 0x38c449240638a22 0x252a51ec92f1353 0x28e258fc96d1c62)) (q (w 0x231a51cc9130d8a 0xd46c84b2797de 0x191c2b78fbf0cfe 0x326a5b4c335155a) (w 0xbe435b892b0a6a 0x2f0e2b48b090002 0x1efc7d18ec91ee9 0x1c0c3868a291366)))) (q (q (q (w 0x4cc17782f10e0a 0x18e2888063184a 0x24b41278bc31266 0x2f145b488eb1252) (w 0x367c2e885690002 0x3b5420590a49787 0x14447648b8b0d3a 0x1c343df87031366)) (q (w 0x286a5f7c06f0266 0x133485d82c70486 0x131c7f8886f03fe 0x2e2c2a48ed50816) (w 0x2e9c4b884ed0faa 0x28a43df8fa317de 0x1bc09987050e1a 0x246c47f895d1146))) (q (q (w 0x367c2e885690cd6 0x2dfc7f98aa2858f 0x93c03147d5849e 0x428c0c08b0c80c7) (w 0x1d6c5148c9b0506 0x18c49086b7061a 0x93c3ea88e7122e 0x17445e18bc5058e)) (q (w 0x28f2163c5691b3e 0x33e251ec56916d2 0x2fdc58f4b0d868a 0xb1c51e8a39178a) (w 0x116c40e42c78002 0xd743308a3d962e 0x229c5f8858d03fe 0x15bc556821b1612)))))) (q (q (q (q (q (w 0x2c5a58fc569066a 0x28f40ff4bc388b6 0x25d432e84ed1b96 0x25b458f85d100c6) (w 0x2ab42b7821b0b76 0x25842b48b09066a 0x449788a71206 0x2fbc31b8b8a947b)) (q (w 0x1cac82889750a22 0x240c4b085690b76 0x12940d44637914e 0x2cf43c68b8b0446) (w 0x16745bf84191546 0x3e8c31b896d049e 0x28a43bc87e70f7e 0x4cc38287090e1a))) (q (q (w 0x258451e891d00de 0x3efc01a8d588353 0x18de2b48335155a 0x1cae2dd877f1cb9) (w 0x2474395832912d9 0x6a44a684f90c6e 0x24720d4c001125e 0xb1c0d443298c6e)) (q (w 0x1a5c317827c8353 0x1efc3d98b831366 0x121c465879d0a9a 0x13d427e8fd4858f) (w 0x7fc5e18fd48c6f 0x18dc3438ff10b8e 0x197427682f90d6e 0x17444628419058e)))) (q (q (q (w 0x2da415288b7178a 0x231c43c88b9164e 0x6a62b480010352 0x2f1446b87d511bd) (w 0x22c45b48e3111a2 0x40d488e111a6 0x342c42941a98ad2 0x153417685090a22)) (q (w 0x1fac3b189ed0616 0x10642e8860f0fda 0x21346cf824f0b3a 0x38c441f8bc5108a) (w 0x213c41b884116d2 0x6a600085690352 0x1fea163cb9d0a99 0x1d47d4472b8cbe))) (q (q (w 0x1f564bf812c8eff 0x12123f5c6f90e81 0x28f61a083b5006a 0x1ad258fc6e518bd) (w 0x2e7617f8b278bde 0x2c0a5d5cbab0a99 0x1dfa5e1c313062a 0xac23bfc1b906ca)) (q (w 0x2cc0b04bef84ce 0x2ab25fec52d17ef 0x26f40ad4c038ad2 0x5841fa80cc9853) (w 0xcec2ba4c2b8166 0x2f9c4974c518b8e 0xbb45f74c578002 0x1c84599827d17df))))) (q (q (q (q (w 0xc1a638c1b310fe 0x6cc3b1827d17de 0x20745ce897497df 0x1524284851117ce) (w 0x31c433c8bef0f7e 0x13f427a84c701fe 0x1c8643f8720973b 0x2c9e4ba8f79164d)) (q (w 0x1c8433c8be7103a 0x1efc2a485090a22 0x4b4385870d0ec2 0x131c27a84fd173a) (w 0x2fbe0c98974973b 0x331c73282ed0576 0x197431e81b301fe 0x263c4d98bfe98e3))) (q (q (w 0x21fc4ba812d0e06 0x1a2c390865d18e2 0xac250ec1b3143a 0x14440c94bff9cd2) (w 0x2ffc17682ff12ea 0x28c25ffc1b301fe 0x123c2ff8a3188aa 0x31c64ba86d10a22)) (q (w 0x9a4101824505e5 0x9f4141858919c6 0x221c4b6869112c2 0x1c0c386898f18e2) (w 0x28745f38bff025a 0x6a462b8579173a 0x13d427e881c973b 0x396c1768bee97ff)))) (q (q (q (w 0x99c31a8ab90562 0x1c8443f8ab984fa 0x8c40ff4bef8366 0x2fbc3408d848463) (w 0x6a45ce82830302 0x9cc5ee8f028d03 0x287418382ed0562 0x4b42a480ff098e)) (q (w 0x2c9a390c1b30e42 0x2ffc2a485090a22 0x243233cc4c70cf2 0x25d436885ff1462) (w 0x2412486c1b30af2 0x24743bf81af00fe 0x9d420f84191056 0x396c4b6864104e6))) (q (q (w 0x6cc2a6890d110e 0x8540f1407f914e 0x78a3bfc1b30436 0x1dfc3468211042e) (w 0x396c74d827303fe 0x142428889750cba 0x17407f867900fe 0x2f9c4538133025a)) (q (w 0x1c2c4f6875b0e42 0x1d1c3a78a291706 0x6a462b81b30d02 0x85e5f3894c80ff) (w 0x238203fc1a900fe 0x1fe0d4807f17ce 0x18ec32f8a011039 0xac413982e48cf3))))))) (q (q (q (q (q (q (w 0x1a2c343821f05ea 0x229c0d98bd90cf2 0x33aa172c4f9202e 0x297434381750856) (w 0x421c505821f04b6 0x19e680b88a70366 0x15a46288ccd18b9 0x3fc49782830302)) (q (w 0x1a0600090171da2 0xc1c033824b20bd 0x1c2c3ad8133061a 0x3172390c74f1452) (w 0x1dfe0b48ed10ad2 0x240c4b087210d01 0x3b444ba81030202 0x25b4836882b02d2))) (q (q (w 0x247433c8681a02e 0x238449784f905ca 0x19e6000901701fe 0x405c49784f9113d) (w 0x316c17247218002 0x28a455c42e5a02e 0x1424443c12d0e0a 0x6cc836882b0efe)) (q (w 0x2474826901712da 0x2384243872105ca 0x19e40009017125e 0x22346d787f085cb) (w 0x41d4320864304ea 0x19e680b88a709f2 0xe6c22d835d2089 0xcdc0438daf072e)))) (q (q (q (w 0x24bc27c8679202a 0x247233cc001202e 0x1aec36386790d02 0x3172340d01711c2) (w 0xbb428482b10c82 0x1aec0d98ce3110e 0x25b4836882b02d2 0x413480b891d0d8e)) (q (w 0x238424386790d02 0x19e680b86c70d76 0x1074340d0350e11 0xb92390cc3100d6) (w 0x1fe0d4807f0cf2 0xb9627a84fd1fdd 0x19e60968f3f060d 0x19e23bfc24b1ef5))) (q (q (w 0x287c48446799cd2 0xc1c3bf830c8fe3 0xbdc13982b08eff 0x165432082a8910f) (w 0x26241a285d105da 0x26cc247849313fa 0x1ff4246488d931e 0x1ff634e89890ba2)) (q (w 0x6a403f8be7109d 0xa0c101830c80ff 0x227e3f789328353 0x3712486c6430561) (w 0x9340e9498982d2 0x4c00b8318943b 0x287e1a0833b0772 0xc5618983150919))))) (q (q (q (q (w 0x40c030834d1315 0x93c1bd81309463 0x29762ce8f6886f7 0xc3418382ef19ad) (w 0x2c9e5e288de9573 0xdea5cec45b143d 0x122c2a6437b80de 0x37943be87bf1702)) (q (w 0xdee20c824f06f6 0x3a8a245cd110261 0x13f47e34bd98a7a 0x11542474bdd89ea) (w 0x32a262bc51517df 0x316e76a854d18d6 0x317620c824f13e1 0x13067d190ab0981))) (q (q (w 0x6cc15c88851fed 0x31ce22d8dac98e3 0x5847368e0d0532 0x2b427c855b1d96) (w 0x156c2248d75120a 0x13e42848167016e 0x3c40758905110a 0xa0c0c08c510982)) (q (w 0xc343ad8a290ad2 0x2414463803d049e 0x4a441d896112ea 0x3ac0788c7106ee) (w 0x31c4194403d92da 0x1fc078894d007a 0xa6615c8e66807b 0x102450f84010ab5)))) (q (q (q (w 0x17402783890b2a 0xc8408a81b90272 0x94c40c4329890a 0x5ac4154389849e) (w 0x1d74567874d0652 0x6e415882ed060a 0x12141908885120a 0x25b4463824f0b3a)) (q (w 0x117422d82990682 0x11fc24286430c7e 0xf403f894d09f2 0x4c202805a8533) (w 0x1e408a81b90b2a 0x24743fa8365065e 0x356431f845b114e 0x1fc14c803d0fe6))) (q (q (w 0x31a01ec8e1129a 0xfdc009405b815a 0xc647314299879e 0x3400b83b9063a) (w 0x226c44b84370026 0xca636384f90ac6 0xf603f803d02ce 0x2532260c7430fbd)) (q (w 0x2a7c141403d807a 0x1bb401e459583a6 0x4497803d80fe 0x401e89251c62) (w 0xcd47258a7e807b 0x116c23e474d8b76 0x62a3fac4f50fbf 0x1cc40964a9f8046)))))) (q (q (q (q (q (w 0x28a44c789aa8e63 0x26ae09687050e06 0x1232638c6430551 0x1ac48e4ca98c62) (w 0x17a45ec406b9056 0x32de31a8b0297b3 0x4ca340c6810265 0x201c1c34cd1a11e)) (q (w 0x336e2008624900f 0x36ea675c5211b99 0x109c1cc4cf98a7a 0x344606c80f69a17) (w 0x285c73d86391c0d 0x34862dd89a31b2e 0x245269ac3b90639 0x305660a891b0b32))) (q (q (w 0x231445b8597117d 0x370c5014d4d982a 0x377c67c90929407 0x353e26e854e99f3) (w 0x90c1854d518822 0x28760368a1c9b53 0xa26d4c2f11b51 0x120a014c0cb043a)) (q (w 0x7fa065cc55051a 0xc7c7d8428d84ae 0x4c0068a1f002e 0xfc262ac4fd09ea) (w 0x21f21f8cbb50c5a 0xd7c1cb4bb59a1e 0x3cc15a90129a1f 0x353e20a8d4e9b77)))) (q (q (q (w 0x3dba277cedf09dd 0x263c5d54dbd80ca 0x91c1864bab9366 0x1a5c11585e09b87) (w 0x123c02383588457 0x1b5c3b34047891a 0x123e31f857486b3 0x1e922f0c44d1551)) (q (w 0x133462f4aa9856a 0x3b226e2c54d0a92 0x841964dcb8ba6 0x13ba6e8c3870702) (w 0xcd41ca4de988aa 0x272e08d89ca9c0f 0x2ab2706c00d0639 0x2e4a70ec17902fe))) (q (q (w 0x5a42af4b938696 0xe6c02783908abf 0x389609082b09c3f 0x392e08183550925) (w 0x3d2270bc4571c2d 0x2d2a72ac34b194e 0x401272bc10306aa 0x39962e98a4b1366)) (q (w 0xe6a734cea91569 0x2f8c36c4e7383ba 0x9445c646d98e4a 0x2e365f186e08e4b) (w 0x39525f1c1b91c49 0x19c3d9898f1496 0xd2c56a854d00c2 0x17c1aa898a9c4b))))) (q (q (q (q (w 0xbbc50d4e558206 0x36ee4538dba9cf3 0x1ccc3b083271639 0xc9e12787090e16) (w 0x8e42c583fd0bf1 0x1acc31d8cc70942 0x4642574b1d8d62 0x3bbe29384989d97)) (q (w 0x267415786a90c91 0x2594543895c933b 0x169c2d086b70d7a 0x2a2622c8a88950f) (w 0x2582543ca870c8d 0x5c3ab4ef38c9a 0x230277cc013001a 0x21aa543c2bb150e))) (q (q (w 0x2a1c4b04f0389be 0x1262543c9691de6 0x142434e4ef388b2 0x3c461578f3105da) (w 0x26da78bc6ed12c1 0x38c44b04f1b824a 0x3bdc01787569e43 0x311a792ca0506b6)) (q (w 0x10947924c478bca 0x1f8c4c9866e9e4b 0x23041278f358c16 0x2f9c2d185a70b42) (w 0x3cf279fc59712ca 0x245c79f895306ce 0x1412792c9611e4a 0x1b242ac812514fa)))) (q (q (q (w 0xeac792895d0856 0x24e479089610766 0x1a644da866e9e4b 0x37ec32182b105da) (w 0x16843ab81271d86 0x26d677b85a30b4e 0xadc46d8a830505 0x193433788051706)) (q (w 0x392431f8ef9067e 0x16844da812513f6 0x2a1c4b089650b4e 0x26d67908f251272) (w 0x26d24fdca1f08f9 0x1d5a4dac9390a52 0xaaa541c11f024e 0x3be61768ec3824a))) (q (q (w 0x1272790cabf12c1 0x3cfe22c8f25824a 0x279473d84c708e5 0x2594382895d06f2) (w 0x39d409990b11a26 0x2584460806f0b42 0x279463f8e7a9e8f 0xc9c4b2870512ba)) (q (w 0x190c2268b910266 0x3d1c28481250942 0x23040378f3f1252 0x25845f3896111b6) (w 0x15243fb8964864f 0x25923fbc5a11cea 0x11b426384d71cf6 0x142409284a1089a))))))))) (q (q (q (q (q (q (q (q (w 0x1efc5c0895d0fee 0x1c2438689e50ef2 0x3cfc49481330e0a 0xc9c5f388c100de) (w 0x26ec236432792c2 0x28a44f284c70fef 0x1bc09987051cf6 0x24a448b8edb1182)) (q (w 0x402c4a94c7f91b6 0x23042cb82bb2006 0x2b3c3f38b810452 0xe9459e87b70f72) (w 0x23ec2d183a70742 0x8a64ae84190d22 0x31fc11484d910d5 0x29f44948b9112ca))) (q (q (w 0x245c46d8509024a 0x2d1c4ae4229868a 0xe864608e7b00de 0x2f9c1d084c713ad) (w 0xe861a285a30b4e 0xe844b28f03132d 0x245c11485a70b42 0x8a64b08917064e)) (q (w 0xc9e127859917d9 0x93441380811d29 0x25743618965168a 0x230419c83270c8e) (w 0x169c2d0864d0576 0x254c1a285a50b46 0x70c61243a186c2 0xac415d82ed1182)))) (q (q (q (w 0x161c2bf81a1055a 0x1424655880d0f96 0x2a0c3ab82751dee 0xd841b189530742) (w 0x70e2d285a3068a 0x35fa1d0c5091e79 0x113422c89291652 0x202c4f288110e1a)) (q (w 0x4b21d2c80f13da 0x1c341d2849d01fe 0x70c1d08cab1022 0x251c79089610452) (w 0x2a1c78b8849136a 0x3bdc1ba41c39272 0xac1d984b3076e 0xe441cd8503009e))) (q (q (w 0x18fc30d8a7f08fa 0x2ab481b857702fe 0x140a114c3351806 0x18fc22d856f0b7a) (w 0xe8619a8a7f090a 0xeac21985fd1dcd 0x5b411d43a583e2 0x12cc2fe8ee70882)) (q (w 0x362c1d285030766 0x36c23e81f10b7e 0x393c0cf800f01b2 0x1af4114803501ee) (w 0xdd2114c3a1066a 0x12cc25b8a7d1b5a 0x37423e85030766 0x13c18d845d01b2))))) (q (q (q (q (w 0x16f41c8839b010e 0x1b241d083350c36 0x12cc24d423b9c3a 0xfcc219801706ea) (w 0x3c06c83970736 0x1bbc23e80f703ba 0x15dc31f81950c9a 0x8ec81f8d8b0ade)) (q (w 0x8ee36483a1066a 0x193414582bd0451 0x1b241d083350aee 0x317c2a542298476) (w 0xe862d8866e8477 0xe9e4a786c912dd 0x156a47dcdf31179 0x156a4cbc52309e2))) (q (q (w 0x3bb21fcc52d07f2 0xf3404e49b58b3a 0xf9c1f28ca8879b 0xb5c12e81fe87cf) (w 0x2ff4059815d1d32 0xb5e0b5842b16c2 0xdc2541c26d0559 0x34aa543c49d0a72)) (q (w 0x225c2244b298d76 0x13cc55a83af0766 0x13140aa8e48968f 0x2d1a0aac4f30aba) (w 0x24fa262c92f08b6 0x1564262800102aa 0x556279855d02d2 0x552262d0270c19)))) (q (q (q (w 0x1fac04e41558c8e 0x2d1e0b4855c8fd7 0x31fe0be817f0c89 0x2352654c0590561) (w 0x12626bfc8d30002 0xff43124e7586b6 0x39d62928e749cf7 0x3bdc74ac02f0639)) (q (w 0x10941ad8e75140a 0x207c45b4e758a4a 0x334c7cc481f9776 0x5c006895f0632) (w 0x4495495f8026 0x449f492b9276 0x15cc31f84989d33 0x4c1b84edb805a))) (q (q (w 0x14946f34f0387e6 0x3c5e28f81549bcf 0x3c8628985d90d39 0x3c8a79ec3350aed) (w 0xd9c2c64f238b2e 0x47c18c45ef8bde 0x91c5504f3f824e 0x3d1e2938f8c9543)) (q (w 0x3d267d580591f71 0x3d5650f84f708f9 0x176a7acc6431be1 0x11cc236803f0042) (w 0x39a2edc12d0266 0x3dd62308275023e 0x3e3618d831d0931 0x16e63a187d90b71)))))) (q (q (q (q (q (w 0x2c42674cce90eb1 0x137c64886710caa 0x1ba61a586e89f23 0x34c27c9c24f14bd) (w 0x14544bc4f978a12 0xe842bb4f9d88aa 0xa0c13e81810c5e 0xeac1e78ee28743)) (q (w 0x263c4dd8e369dc7 0x4b438287031452 0x3d767ae82829f63 0x164267eccfd12ed) (w 0xd847dcc17b02fe 0x1bb44534fc39122 0x3f4e35b867c9f9f 0x20d27ecc24f0f01))) (q (q (w 0x116463f48359f9e 0x5ec0088ec098ff 0xf148084ec182fe 0x13ae1e584ea9f9f) (w 0x146263fc65d18fd 0x149c56c42dd85ba 0x3f7e21c855a95b3 0x3f9e0bf81790ae1)) (q (w 0x116408c8a871e15 0x215632e8854950f 0x5fc0bc85bb0ae9 0xffc2028eb29fdb) (w 0x114c2364eb382c2 0x3fd65378a789fe7 0xdc269dc5091a75 0x35245a54ff787e6)))) (q (q (q (w 0x2d2e4d985d31e3e 0x273e0bf8179139d 0x173a6a4d02d1dd9 0x3dea801c571139e) (w 0x2c482500599fe 0x3522804c011002a 0x49453182bb1fb2 0x4400580150b2e)) (q (w 0x22bc35b8c9a94c7 0x15ca64dc5090a22 0xeac1a1817f02f2 0x22bc35b8c7f1a56) (w 0x1ec428483770bfe 0x2c00a88a71936 0x174c5314c7f8022 0x326c3d887bd18fe))) (q (q (w 0x4400a800b114e 0x5fc0bd858e94c7 0x3ee43f785aa98ff 0x7e42ff8a6318fe) (w 0x1d8c1834a63914e 0x298c598854c98ff 0x137c42b4a638832 0x298c4558b31167a)) (q (w 0x5ec0be8cc890af 0xba45da417d85da 0x7cc43e82b705d3 0xaec7db4a6383fa) (w 0xbb441a837b10f2 0x1ec25dac8572012 0x540058bb502fa 0x400a42bc8570022))))) (q (q (q (q (w 0x5fe0bf817903e6 0x33541ab4bb58bfe 0x15fa1abc89d1106 0x99264dc5811a7a) (w 0x9960f2907f011a 0x99266acabf2011 0x7e40bd817903e6 0x34f61278cc284cb)) (q (w 0x1f727e1c07f1f85 0x90412981e3011a 0x5e4008800b002a 0x2224127887902f6) (w 0x33547e1408d90ae 0x1f7609488571112 0xd5a66ac7ef2011 0x15fc2c084150092))) (q (q (w 0x174c3158ef10c1e 0x22bc5268f21133e 0x1f743de885719aa 0x1d644d98a4b176a) (w 0x234185875f0fce 0x126008800b002a 0x5f42e980631121 0xaec45787c50f02)) (q (w 0xbb47db8fd3056e 0x2ed43ee87bd0092 0x4400580150bfe 0x402444e888303f2) (w 0xaec1324049906a 0x17fc42b88892012 0x22643ee817e811b 0x5404687810b32)))) (q (q (q (w 0x17fc41a80110016 0x149c53e40498092 0x163c6f985aa811b 0x7cc174417d96de) (w 0x198c704417f83fa 0x22547188bb483e7 0x13c42ae40498092 0x2c024890483f3)) (q (w 0x396a024c011002a 0x44c52441fd824a 0xba6267867084cb 0x17fc1d6831f15c1) (w 0x3c921abc0490632 0x1243eec31d0636 0x163411c85fa90af 0x17fc57048838b22))) (q (q (w 0x2b82444c319063e 0xeb418f85ff0cd6 0x1e2244cc0490632 0xc7c44ec8991f7e) (w 0x1240de82770632 0x29360808ee89493 0x120407b808f072d 0x423418e831b0632)) (q (w 0xec4524878104ee 0x292602483b7075a 0x215c524892b1111 0x1241d883ad076e) (w 0x9b45498a7a9113 0x1e24495881d08fa 0xc7418c831f1132 0xeb41d883b710ae))))))) (q (q (q (q (q (q (w 0x222644487c50092 0x2afc3e28f051fdd 0x215c49d80010f12 0x1241db83ad0762) (w 0x2926377807e9257 0x290c4a490610f15 0x29243de85971aa6 0xec442b893b157e)) (q (w 0x222402483b7075a 0x226644c87890576 0x3892549ce631291 0x142437486310912) (w 0x1adc1758e090f82 0x1064755878b0cba 0x22640de830f0bfe 0xd5c52487bd0b2e))) (q (q (w 0xec442b893b157e 0x222402483b7075a 0xc641db83571526 0x12418e83ad0762) (w 0x2afc44e892b0f0e 0xbae0248319063e 0x24121abc5d319f5 0x59c05b42eb85d6)) (q (w 0x14946fd40b78a5a 0x1ba628f8dfa8913 0x2b823c5c4350729 0x19ba3e0c3911516) (w 0x3c424048999622 0x42c08a87b0913b 0x24ae0798290822b 0x2d72524cd3716b9)))) (q (q (q (w 0x25aa545c6751536 0x1d2c140862f0c6a 0x28a44c98fdc8e97 0x2a4e2738a1a92d7) (w 0x272e45789cb20a5 0x122a54dc4db0a9d 0xd9c623448b80de 0x2bc65788974976b)) (q (w 0x2ad266ac06f19a1 0x364401a83351c9e 0x354e5ae8ba69a6f 0x19ac2d8822912e1) (w 0x191c6a9867516ba 0x2014514875b1196 0x131c0c082831706 0x354c66a89209aa7))) (q (q (w 0x25d442988cb0302 0x398e19a8e4e9aa7 0x24840378cd110a5 0x9dc0c08d531a6e) (w 0x1ed26a9c8531196 0x15ba778cb3d12d6 0x398c53f4f218b7a 0x106c33988dc9cc7)) (q (w 0x25d43768d529e4b 0xe401a84809aa7 0x6444e54fb788b2 0x24cc5788d53032e) (w 0x38fc24f49cb92ea 0x12cc1fd8a1e95e3 0x354e22c8d2f093a 0x38fe2c684010931))))) (q (q (q (q (w 0x3f0e1fe8401093d 0x33a5bac36716e9 0x41da0acc0c902b2 0x11746914fd389ee) (w 0x3f662da86749a47 0x3922196c3bd0659 0x1b242ac4fdd8a3e 0x264c1d04fef8856)) (q (w 0x400e2998a1e8743 0x22727ccc3611f31 0x18fc2b94337866e 0x4ea44ec33514fe) (w 0x18d43ca5009857a 0x1ed23cad05b0c5e 0x1b527c4c7bf1f12 0x35402f806f0792))) (q (q (w 0x3284099815308e6 0x1c2c3808a41025a 0x80e1018282a017 0x403601a80dd0635) (w 0x39423d5c5290f55 0x1b046524e518116 0x36a467f8740994b 0x404e2e29078a023)) (q (w 0x3280bcbe71161 0x3a52669ccd306b6 0x38fc1fb805501c6 0x15a45b788831f86) (w 0x21f474ac3611b3e 0x309280dc8e10bfe 0x405a303ce390c0e 0x235c80d88d90b32)))) (q (q (q (w 0x238432387ef0d8a 0xf447e3501b9afe 0x3a9a80ec4b307ea 0x93c163502781b2) (w 0x37de19d8df6a05b 0x1f120f9c3b303e5 0x2e1a81ac117021a 0x1fbc4714b8780da)) (q (w 0x41161278d78a07f 0x1582823c23d03fd 0xd145fc415782ae 0x292c4d9849f133e) (w 0xc2c61287590a12 0x340432c8b6697f3 0x1da63b787690e7e 0x326c2b2840d0b71))) (q (q (w 0x105420785b10ed2 0x26cc3f38e350c16 0x23343ac875f1496 0x6f480d800111b6) (w 0x119c5e288df049e 0x40fc47288e311a2 0xd1452282b0881b 0x1da62c0857f0342)) (q (w 0xbbc178840d0619 0x239446c88f517f2 0x49446f824f2036 0x35fc4688bc5207e) (w 0x21f474a88e308ce 0x119c6bf8bc5207e 0x1c3c80b88e311a2 0x39bc40d440d91c6)))))) (q (q (q (q (q (w 0x40b44e183450812 0x235444485111b42 0x3fc09281210236 0x1272387c59911a2) (w 0x382c53e853319a6 0x3c76c476f88b2 0xd466180f700ba 0x19fc3b785770302)) (q (w 0x235c53f847d0e1e 0x191c718863f0aca 0x93c2cc833516d2 0x238c43e88df11ea) (w 0x234c468903f11ca 0x236441c88b1081a 0x2354092876e8e1f 0x2f1443e870f00fe))) (q (q (w 0x238c468840d11a6 0x10365f3864d057a 0x40fc4728eab164d 0x1fa387c40d11c6) (w 0x238c38788d9057a 0xc8c234470f8c9a 0x267c37d862d1436 0x1ed43d989e51366)) (q (w 0x35e42a7824b048a 0x38e428987d70b2e 0x17f23b7c4190ba6 0x4747c647d79e1e) (w 0x1bc2091cd2f0246 0x238c5478db50642 0x2f9c458840d00de 0x22c40378a8e8de3)))) (q (q (q (w 0x1f5a444c40d17ce 0x904310862907ee 0x310c2bb81811986 0x27044448db50642) (w 0x1b0c37885790b36 0xddc81f88e30bfe 0x2f9c458840d00de 0x237a378c85b08ce)) (q (w 0x1bc26c86f1158a 0x216c5f388b1081a 0x3fc1a288068de3 0x1f5e22c8a7d0932) (w 0x14242458b7b15a9 0x237c2ce84190fae 0x22c422c840d00de 0x222638788d517ce))) (q (q (w 0x22224e0c00701ed 0x238c37888d3178a 0x22260788a888de3 0x23543788839206a) (w 0x400c23e46f18e1e 0x1bc453e8deb17ba 0x1c3c46a88e308b2 0x1c3e5e288e28de3)) (q (w 0x237c47a84192089 0x22c446c859b0e1e 0x103481f88e517ce 0x216c37888d309b2) (w 0x93c6db8d788e1f 0x2f1446f859d0832 0x1bc446984d90e1e 0x22c420688e310b6))))) (q (q (q (q (w 0x94c6d3440d97ce 0x103481988d68de3 0x1c3e2728a8a881b 0xd842b48e751105) (w 0x270e46885ff10fa 0x10347b98de51021 0x2916458824f11b2 0x16cc16e84d31659)) (q (w 0x264c3f3860b1f16 0x216c186875b0ebe 0x10342a088db119a 0x16642ff88f5090e) (w 0x2914458824f11b2 0x189c10f904685bb 0x2f6a522c2cf0c52 0x30441524a8989ae))) (q (q (w 0x2b1607282da951f 0x1efc3eb8c8711a5 0x3214245870d0a12 0x1f5e206859d00de) (w 0x400a593c2511e51 0x2a542064b7b8a72 0x1f5e20c87d697b7 0x9262ce82490c21)) (q (w 0x19125eecf551f8d 0x36406e849b097a 0x354c070864497f3 0x2fe423f8481096e) (w 0x362a5fcc56908b2 0x310e50f8c118b7a 0x325c1b0901d0721 0x326e3ea854e992f)))) (q (q (q (w 0x1ba423f8daf1ff1 0x2dd45ee84f11fba 0x245fc4b7588b2 0x3504717837097bb) (w 0x19c030879897f3 0x3eac7a4836e9987 0x354e1e885029a03 0x3922222c8ad0889)) (q (w 0xd247fe4db78226 0x26844c64349869e 0x23842aa88d6869f 0xfdc1f9834e8aab) (w 0x38be6f988e4869f 0x10242638b310a9d 0x155425b86b105da 0x4947244b31a03a))) (q (q (w 0x2cb2737d01d1c73 0x152c3da8993098e 0x102473788d50a22 0x2cc44728555098e) (w 0xf4428188e1081a 0x10342aa85410cd6 0x16fc6c54b3191c2 0x3a564bd8a1a9cdf)) (q (w 0x1d8c22088dd1035 0x1024263854f0f7e 0x2d7446f4f298aaa 0x1d8c5f388b11e52) (w 0x1024263854f0f7e 0x1112794c8e10aaa 0x30c0af444587a2 0x3f1c22384b902c6)))))))) (q (q (q (q (q (q (w 0x14444c282ed115a 0x3fc22286bd11ca 0x19ac1e8901d190a 0x1efc3868b310a82) (w 0x131c2a787b31366 0x238420685550812 0x2384794901711a2 0x111637688388187)) (q (w 0x2b82061c8e10186 0x111e53f83350c7e 0x15542a08f5f0a01 0x238480e840d0cd6) (w 0x3742061c0c311aa 0x26cc7be45558eca 0x1a2a3b2c5d31496 0x3f1a598c68d0c26))) (q (q (w 0x3f1a794c5330a72 0x342e43e8cd31a16 0x3d26335840d11c1 0x382c19a8cd30721) (w 0x3df6669849e9eab 0x18c424c83450afd 0xd847de4f8b889a 0xe4a2fbc5f70bf6)) (q (w 0x149c5944f8d80f2 0x35b60428d6c9653 0x17a62f485371931 0x1a6a191c323178d) (w 0x1cc02d422b8456 0x144c205854480b7 0x2f1e1b6849c8d37 0x326613a811f0559)))) (q (q (q (w 0x17744bc8f6b1729 0x3c46244f6b8a22 0xd142848ad49893 0x191a7d5c49d0936) (w 0xb544704fbd8d9e 0x191c5ba86ce9ff3 0x2dd6348840d0cd6 0x1b3c46f8be705b9)) (q (w 0x1a44206866b0c8e 0x12cc7244b7596ea 0xf6c01585031a22 0xcd406182290736) (w 0x19ac7fc8ea71c8a 0xc6a114c6c9081a 0x3bcc6fe8a7d01b2 0x4cc0379016a007))) (q (q (w 0x406e2a487bf0e1a 0x406c28488ad1c81 0x10343358ff91072 0x8a446886c911ae) (w 0x8a6263864716ea 0x37f453e811d0635 0xd04794887d1de6 0x400a08ecdf10902)) (q (w 0x36bc4ff847d16f6 0x8a622c887d0452 0x137c65f901b11a1 0x11646d7885b1a22) (w 0x235c2068ff91072 0x2dd411486470d92 0x325c4684f298a12 0x3ca4263847b2036))))) (q (q (q (q (w 0x235c7fc88390a12 0x2dd411486470d92 0x47622c811d1ebe 0x2382114c4f71f8d) (w 0x3c4e0411d823a 0xe1c196838488f7 0x216c26f88e2865b 0x239429388d71e92)) (q (w 0x1ae44d64385823a 0x3a2c11e8ad6870f 0x27fa4d6c65d0d62 0x270622c8daf2006) (w 0x27025bac6b91359 0xe1643e84c7070a 0x405a114c4f10451 0x20e468288df0fae))) (q (q (w 0x3fc08e88e51ff2 0x238453e8df311ae 0x476468811d11ca 0x17ea3ebc6530e91) (w 0xf641a1423d847a 0xf2c3a940338066 0x19bc33885171ef6 0x20147648d310d32)) (q (w 0x194c3a38b831366 0x1ab43328fe4992f 0xf8c1f34f298c4e 0x2eae2888baa87cf) (w 0x84616782110461 0x3322097c81f025d 0x127c32183451efe 0x43a118c1250936)))) (q (q (q (w 0x263c249848d0c62 0xf1436a410f9496 0x3e82318c46f08da 0x2ee44b9481f86ca) (w 0x15a40cc8571043e 0xbdc11e858e9eff 0x9b45638291053e 0xa4415186e69fcb)) (q (w 0x31147f246e784da 0xff4167801706de 0x9b42b485910562 0x18ec0fa8015001e) (w 0x38c06f846108ba 0xa7c1484fe588c6 0x5a7fcc26d059e 0xd0c80dc5cf1b92))) (q (q (w 0xa242b9857107ae 0x15a4563898305c2 0x117431d81f50012 0x2b1e23180e308c2) (w 0x2b1c7fc8fe50b1d 0xdba563c56901be 0x16ac08f8017188a 0x16442c782b107fa)) (q (w 0x2d0c16c8667001e 0x15a41368ac70c8a 0x3f960fa81fb002a 0x15cc2b883d72035) (w 0x3644c1828b1596 0xb647f286e701da 0xb6c33082d30cce 0x15a40fa8ac70c8a)))))) (q (q (q (q (q (w 0x1c3c4b642db84da 0x3dfc4978871118e 0x16fc14a8bb901da 0x3a942b885b1043e) (w 0x6cc0db81ff0332 0xb6c00a826d0ad2 0x15c42df823c8cc3 0x19140ff828b0d56)) (q (w 0x37c85b82b1055a 0xb6c00a826d01b2 0x19842c7859107fa 0x87c14a40d98ad2) (w 0x42da06fc1990ae2 0x36406f81ff0236 0x9b42b4801505b6 0x421456589d081b3))) (q (q (w 0x119461c421f833a 0x16fc1d9829503fe 0x42142b8836f1596 0x15ba11ec007033a) (w 0x16ec6e98b312052 0xdac85b85fb15ce 0x6e42c8858f00ae 0x15a4752826d103e)) (q (w 0x1e1c00087b085b7 0x228a16dc0d905b6 0xdae0bc80491d3e 0x24bc4a685111d05) (w 0x22aa330c975127e 0xdbc2c846e786d6 0x2b9c0db8bf10be6 0x6748428acb052a)))) (q (q (q (w 0x9b42b482db000e 0x1984373897305b7 0x173c17081fe8cc3 0x2b2c19f80df052a) (w 0x421411e85730ae2 0x5ec0dc831b033a 0x15a42c7858d17e2 0x3fea11ec0d904da)) (q (w 0x17c417b80e515ce 0x3a9416d8d730cba 0xb6e11e826d0ad2 0x67465d881f0685) (w 0xebc2e78ae10ae2 0x15a45a1864508ca 0x178c16d80d904da 0x207c18c45f1847a))) (q (q (w 0x37c2b980371596 0x36413685690332 0x184c30a85588e1f 0x12d41d783430ade) (w 0xb6432284650976 0x16ac15b82b10cc2 0x6e42c88be500ae 0x3641368569103e)) (q (w 0x24123d8c23d0ba2 0x15bc4e8c61314f6 0xec418c8883158f 0x3642b487b10636) (w 0x1c3c2f881ff047a 0x12ec25a85588f63 0x184c30a8645001a 0x19842e782d30bca))))) (q (q (q (q (w 0x2b2c15b833f052a 0x421410f85730ae2 0x7fc2f887b1033a 0x8f42e8826d0ad2) (w 0xdba10fc70f05b6 0x164402b831b210a 0x87c0db85f3216e 0x8f406c826d0ad2)) (q (w 0x184c53d88a6843f 0x124451857105b7 0x15a411e821f02f2 0x8f670e8ec0843f) (w 0x116c50f8f210025 0x15c15882d90c8a 0x7fc136858b06de 0x8f42b48cd91b06))) (q (q (w 0x241216cc5e5043e 0xc6225dc1b9033a 0x12ea1dac573076a 0x6e41da861314f6) (w 0x15a406c82d90b22 0x32ec2b7821f047a 0xb642c881b9076a 0x87c11e80d90ad2)) (q (w 0xc6c0ce83b485b3 0x15a42c7858d0372 0x12ee10f823d01b2 0x6742c5c2eb0f51) (w 0x11e42b945f1876a 0xbdc322819901be 0x42dc15885ab0d56 0x17c40dc859100ae)))) (q (q (q (w 0x8f406c826d0ad2 0x2b1a06fc4bb043e 0xb6440f9085066a 0x15a410f84bb01be) (w 0x27442c640df81b2 0x67465d831b0ade 0x15a406c83b50be2 0x3f9c16d858e843f)) (q (w 0x87c0bd80491146 0xdb47d0421f8ad2 0xb842f285ce847b 0xcfc14a8571001a) (w 0x15a418c80371976 0x215c4e887a885b3 0xb642b9856f033a 0x6dc38781ff156e))) (w 0x9b42c8858d1f72 0x37c11e821f01b2 0x2d98ad2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(20,62871669742819887916654734),(23,114362699792517),(25,116561655931021),(30,9372085527155850346583),(32,1324083581899038729),(33,342312608973602825),(34,13208337187768711176199),(35,56826647007791321735487001621160362056),(36,1335409),(45,7674566194725924208775),(49,21103786617749600877169491026957901849),(53,1117002668414541833),(63,1139537711398584407),(70,1148541614467752086),(77,9408979024647776108616),(83,15905980557),(85,8523413693230765957263),(87,539804728798110070748749037703),(90,13221855373),(91,123708950913159),(92,1148538315932745878),(96,12147957893),(97,121510062096436),(101,5192923327529446914987331302170805),(106,1531274456545288211),(108,15503630483),(111,15503900853),(114,117661972979867),(125,116560313385109),(126,15237582624165011775561),(131,3173137230899041058820),(135,1022627332334852472087108960296),(138,963854443031330902),(142,8191322759758337179700),(145,1040453574143000708),(151,84632186827341835995914262),(163,122058341245070),(170,1153060607929073883),(171,9445746397715199680663),(172,8228184702363708260488),(183,762603103169222970812621963268),(184,1040449724912705683),(185,954875284611965093),(186,1139543211977056432),(187,9445818456959444263057),(190,75264487748621820547678374),(191,138550814466100),(197,1315075283132653572),(201,69825297104949),(207,810742502202318980),(211,1324083581899038726),(212,175942530408493),(215,77077544414110445611589794),(221,1035923583082487942),(225,876630),(229,1139534415213011092),(231,7674750867053080797319),(236,1139547060267884750),(245,1067465825119142024),(247,1806001728584532012),(249,9445881515601102094555),(251,1013429776953188485),(252,9445746397715938058400),(254,140202162405542),(255,102266259734690),(257,169328347848749),(264,105016045478050),(267,15033770080),(268,98967322140813),(271,127007888679046),(273,13577312602188096593959),(275,1720550988039798831),(276,8302030245798761365556),(277,945896811412547764048678862926),(278,92919739654279),(280,108207052178256419049242727),(285,8276094662233603991441755194736706),(286,127008761372807),(292,111225344855139287552073769),(300,122060220711065),(304,1148557009375469775),(306,123709488152729),(311,1139511872942579848),(316,3394439627833014984716),(319,51682885181459),(326,8892168410377017901201),(327,110514207260805),(332,1076480171736342663),(338,1121527164602957921),(345,140204511453359),(351,101715093651496),(352,140754199945369),(355,34156213156237184156172336),(357,155039394127890),(358,15975429841075831193626),(360,1148554256569278612),(362,16711360564),(363,4888617854600751663620689457455240),(364,15503769781),(366,5050889511737347474504205778952244),(370,1139532216055480348),(371,16912982196),(372,1711436586065551445),(373,80273342496881),(377,4649056922773817245740),(378,12819202210),(379,140200551743650),(380,140204444541135),(384,77379554490089513927573649),(385,1148550411231920273),(391,80273342496835),(394,188022797295683),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(401,12544222866021097775177),(403,34156213174254881468891177),(404,1139543211977121952),(405,1459208065542299652),(406,812186592599899355134134648836),(411,959382182840967301),(417,954875284611965060),(420,262474421489152474352848510994),(423,9445881505704490705103),(425,38387564205347329960124464),(427,886403455692537632955101274185),(428,1463706163987136516),(436,999917328669024391),(437,16980435107),(439,963883583378350214),(440,1035941177416278150),(441,1035945575462789254),(442,1035945575865442438),(445,4169401057655868694553),(447,16979878000),(450,968391029953372212),(451,1148557009375371469),(452,92368641335345),(453,954878033323925636),(454,1062960026334036105),(464,1878170382558535733),(466,76775681912113108325081253),(467,9482761497890326970464),(468,15053020595190753755202),(470,923326993851793540),(472,932334193106534532),(475,986377388634980484),(476,119860593524899),(486,9887945740058032709636),(499,108211478896886720404004943),(501,1117003217700716560),(503,7933005284632488460420),(504,4685981958111276752969),(508,8302025738899525206166),(518,136901278269492),(523,1585335794821341201),(528,277323052425788736680382013444),(529,2271892347914856037619194541916176),(546,136901277679640),(547,9298239994171863146644),(562,981902380739747986),(565,3991977687542609296293890848427492571015880708),(573,98966248267911),(580,1013428127752904839),(581,29319919473868719998050326),(583,129756533653668),(584,18858516521),(586,1121523314164293758),(595,1148554810352263394),(597,25502392427),(599,1040449725517078678),(600,124826092304153396034289690),(608,277332120402588641210264829996),(610,11843318662559812943920),(629,2211045119104011747347490360803356),(630,17114652847),(631,2515281262251981731506388558430236),(640,138553499295956),(643,1585320401457192977),(653,465527215438950561632823577518010874216470),(654,311992929939422362203222278210),(675,279805582297442758076450619465),(682,983023526947101451548082380870),(687,9445746397716005126289),(691,1139543211977023664),(708,3221430294),(709,131951194325124),(714,3837161484502868197384),(724,123709488275609),(725,1144046262788087982),(726,626473226450000462390811525308),(727,1144052860663316666),(731,1639371844329504812),(732,37480722275684918933962796),(743,1135039063399170220),(749,841883855432555732500256227353),(752,990909025943068755),(755,1085494518957334694),(756,1148557009375387855),(759,1148544913740849359),(760,72543888064565304504762502),(762,7748766872050630666602952947908646),(763,9372026984761090752713),(764,1080995317645164718),(765,1144046262788145326),(766,1144045712428351662),(771,38387564232378824537129022),(792,102761830983070763544788996),(795,9335047913926496157736),(805,140204444491960),(820,1144045712428294318),(825,176478126571600),(828,11807303469802111541273),(830,77380661434356521609183406),(832,3837283095438648614920),(845,12987079838376689000521),(847,9408979020803177095330),(849,118211795779732),(850,1157563659545428159),(874,2804229396311381688324),(875,1751936540138848260),(876,89168609702059237343117318),(877,1878069769794920477),(878,229256563753013),(879,33853944816841031409844268),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,15503483004),(884,1013430327111729287),(885,563003285104402461),(886,2039961),(887,16711491737),(888,38387564200843729929707537),(889,4169401057656673902609),(891,14315015698960621871108),(892,3318029),(893,1720444884026376251),(895,37480722203628425615786028),(896,3514653),(899,4160954376),(901,3514649),(902,3547417),(903,1040448074303250594),(905,3318043),(906,3350811),(907,3416349),(909,999887088206897294),(910,3547421),(911,3252517),(912,4169432575156477435921),(913,1842034377115516977),(914,89464680084040120937947153),(915,3252519),(917,1139534965237260435),(919,8522904708947101687833),(920,29140413784086),(921,3481897),(922,562996686222671901),(923,3547433),(924,1769972931565568044),(925,14352044320389790793794),(926,4169428084752130891798),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(930,124807321944214),(932,563017030140936221),(933,563000536660877348),(934,1139543211171717268),(936,136901949800601),(937,14942340130748496445506),(939,80273342496875),(945,3547457),(946,124826276857169123924820030),(948,886430054901574911579768283234),(949,3318085),(951,21103786607845173868544266300723576894),(952,26643054691),(955,12138466567739165966416),(956,3481929),(957,936859236566343813),(959,1819630179841876074),(960,756685010740740136),(961,235303877705781),(962,900800198816596040),(963,954843394345042004),(964,1134987379439861884),(965,7564070402610823307400),(966,106397573658627413568462856),(967,9298167939327208341652),(969,4685981958661636530243),(970,563009332753899549),(972,1787965337157812228),(974,9371909852130196578344),(976,1544804499565822014),(978,101167217688724),(981,557138005042184777387065000068),(982,140203907670241),(989,53332488618032),(990,1035908187637710950),(992,9298240001318487376068),(993,1008886589873487968),(994,810728206269186100),(995,14056914437307206746182),(997,3449191),(998,279808000370424893023302664236),(1002,23689633814),(1003,572025878663118877),(1006,968362990125498500),(1007,120960977641668),(1011,3481969),(1012,9445818456958974943392),(1013,262466260059102798556430442500),(1015,17114833145),(1016,1144046262251151529),(1017,1139534415078768788),(1018,139102919499972),(1019,1531393204271358005),(1021,137454121820307),(1022,7748727289405614060789395989651518),(1027,31435023117833409453539336),(1028,762603103169222970812622249990),(1034,1139548160853287132),(1035,1085491219550249096),(1038,136354073264332),(1039,127008761258119),(1049,1585329197751640141),(1050,1335320),(1053,548888),(1054,1085491218744410245),(1061,981897982155882520),(1066,140204713058492),(1067,968354193227153521),(1071,176480005619765),(1078,113260906021007),(1083,138554573168781),(1085,136901949825159),(1087,17181909161),(1088,562996686222655517),(1089,9372026980363782439110),(1090,136349710737540),(1091,9408681745291330994326),(1092,118211795427461),(1093,2941237),(1094,1022608294704956338390071697430),(1095,1153060607123661005),(1097,15053034108739421585474),(1099,1153060609002791125),(1100,7707625171273862973942380303433774),(1101,1153045214430617760),(1102,117111478583444),(1103,1139547609150505044),(1104,1148555906038276244),(1106,1035946125218201747),(1108,66498779207020608142491780),(1110,138553499295951),(1114,1153054011731747021),(1121,9408614189647384486038),(1127,68727060791341),(1134,21475172369),(1140,9408668237791386419350),(1142,7859069664260307075112),(1144,8486403092793753395252),(1146,8855473082259450224692),(1148,9445818456959444811983),(1149,1148554805452210216),(1150,9150490364358582894632),(1152,6198795142532256833576),(1154,136349240836228),(1156,15973802153),(1158,116011228774550),(1164,1153061709319880894),(1173,7859159753297432559769),(1181,981902380337037398),(1188,1008926177124515936),(1199,557138912068617926376649146480),(1201,1261055727171215367),(1203,16711590041),(1205,1878069770264682532),(1212,12618036868861838114889),(1213,12618036870511105556559),(1214,2892073),(1215,2892057),(1216,436900847075663880),(1217,104465954152598),(1218,1720444885033271358),(1219,1540282755446382614),(1220,9335137992517187502225),(1221,3468379737509561810952),(1222,1148536116574019782),(1223,3383639),(1224,2810185),(1225,3416445),(1226,563012082338472009),(1227,1013430326977495200),(1228,9298019301845659697300),(1229,131401304367238),(1230,77078208519413998250410134),(1231,14093884496544566927422),(1232,1153061708313116883),(1233,1153060609606951132),(1234,118210788761747),(1235,2810137),(1236,1139547609150259284),(1237,423386197285609494),(1238,9445881522747390787746),(1239,186923151450197),(1240,122060220809369),(1241,3383679),(1242,111225344864155832655675433),(1243,1013428127551529110),(1244,959382182841196677),(1245,20670210101),(1246,14631198875),(1247,1148557009912430812),(1248,999920077985456290),(1249,628943363725059130536407662644),(1250,2892061),(1251,990909030104211609),(1252,3800443658184346378262),(1253,139649050722388),(1254,414360306131902490),(1255,1679523),(1257,1148557009912299708),(1258,4612122919274464075798),(1259,4686022494356415168604),(1260,210562987049040),(1261,3449141),(1262,140202162692246),(1263,12654934865557425012774),(1264,140200081932438),(1265,140200082030742),(1266,3416405),(1267,77078245453459833968918681),(1268,139104396001476),(1269,1040455773166575782),(1270,3514721),(1271,2892097),(1272,53332622835760),(1273,2629941),(1274,1932097572764876880),(1275,3449173),(1276,3394583760615424368652),(1277,990911779084845262),(1278,115465033918161135642271766),(1279,120960709206164),(1280,1139527817807634633),(1281,77380587593326032837787810),(1282,122060220735623),(1283,9408852905719019782279),(1284,3137857),(1285,8892371069611067850902),(1286,108099036648620036),(1287,945882303675396962261567692846),(1288,6198795141428650868776),(1289,124809201172684),(1290,69517404073944176476626992),(1291,1153060609002799292),(1292,226505905651792),(1293,262470492037476332793191841836),(1294,10920940906132227260433),(1295,119861063303365),(1296,140202162667673),(1297,103366442524820),(1298,112713432350856),(1299,105015844151461),(1300,3416373),(1301,9445872508950931939516),(1302,16912982191),(1303,2793781),(1304,423386198627786759),(1305,3136315825087020679204),(1306,314474553079800153585719427120),(1307,118211594494087),(1308,1139547608344952904),(1309,25703202864),(1310,124259579633797),(1311,436899747094724676),(1312,3514709),(1313,140204713124024),(1314,77380144722833533723607202),(1315,1117024113858846924),(1316,24093007913),(1317,3383655),(1318,14456814951072598404406563834676953092),(1319,1139543212849635536),(1320,116010826121366),(1321,238710573406306316),(1322,9445872500154973159629),(1323,229253879201845),(1324,1148550411231821977),(1325,17114243225),(1326,99136086532888357612363801),(1327,4686036006804967112752),(1328,1279091020159754252),(1329,138555176542260),(1330,554660008236449400930075508872),(1331,572025878663102551),(1332,17181909145),(1333,68725181407261),(1334,15167824005),(1335,3121461),(1336,563017029805056050),(1337,4612235510911798231069),(1338,4612235508163019161636),(1339,563017029805056036),(1340,1711437685778554909),(1341,17181909173),(1342,122060220833942),(1343,117112082866324),(1344,21542379570),(1345,101167217819798),(1346,1445725305683034165),(1347,8486470664937689784454),(1348,563003286044205141),(1349,563012083076792361),(1350,8855455092055700259016),(1351,77380661416341023655182433),(1352,1139534965237235890),(1353,20771337599841348607198328976205774877),(1354,810716658913746996),(1355,140204511707358),(1356,3375166),(1357,1585335794821365837),(1358,69827377725502),(1359,1315075283132653581),(1360,468399103009914888),(1361,4169292949822187552793),(1362,29140413972516),(1363,628941247698974383220416757902),(1364,99516071198868),(1365,3514711),(1366,124259109773476),(1367,12618960106785448968245),(1368,120960574455941),(1369,1013430876867526816),(1370,120960574963913),(1371,1017933926738911410),(1372,1819630179841818665),(1373,123314344747336099095494722),(1374,1017930627264094341),(1375,2039989),(1376,563017029469773853),(1377,139654687866904),(1378,1017931177758515355),(1380,3449175),(1381,1017930077441392789),(1382,1724930340168548422),(1383,3449161),(1384,2892105),(1385,31435650392705809278091272),(1386,31435650401713008532832264),(1387,1153061709319880926),(1388,1148557009174143191),(1389,8302025743298712887456),(1390,2150190453584585897409895756611588),(1391,1265559329550417942),(1392,1135039062660972740),(1393,76171182140342292813521032),(1394,684615869347373080),(1395,1139514621721690274),(1396,3449129),(1397,279807093712985176152765308945),(1398,8523409190179820552345),(1399,1062275868309898563590751469634),(1400,64987400661665223802011784),(1401,7261734054629726982670368962789446),(1402,229256563998812),(1403,563017030140936284),(1404,563017030140919888),(1405,4868370109736605151514842136494226),(1406,9298240001319292731525),(1407,11990861078954968186946),(1408,101167217803412),(1409,12618144956902162448454),(1410,89464347903039054343880729),(1411,12545173132139743846429),(1412,139103389196489),(1413,12581147876616525348872),(1414,12101960436988187844616),(1415,117111948648584),(1416,309519165997544756919495245870),(1417,14899929298),(1418,262474421489161483201370275844),(1419,137454121795771),(1420,68725651447861),(1421,572025878663061589),(1422,77380661375799829842083990),(1423,2292174757820739162940198124306436),(1424,3579091739247999860806),(1425,1585335794821480533),(1426,13208364209916567248966),(1427,89464680084040121072164881),(1428,77078356133924276428005582),(1429,414377899525873672),(1430,208915733127260),(1431,563009333559525456),(1433,53332622934078),(1434,12618144956902162473030),(1435,4612235516961729716306),(1436,563017030140674077),(1437,4161183794),(1438,1585329197751697481),(1439,1153054011731607725),(1440,954831846989602900),(1441,1148555905367113890),(1442,68727664902192),(1443,1153045214564941969),(1444,1711436586065731629),(1445,68625127656797834895731043890813919302),(1446,3514697),(1447,1531292598621872157),(1448,99136086640974748803276808),(1449,572025877857714205),(1450,4169401061502011777041),(1451,53332421566549),(1452,8338666980383270862933),(1453,1711554783766872149),(1454,21475762217),(1455,27917492232),(1456,8892267488468502978696),(1457,1387137825644060713),(1458,139104932053020),(1459,14093884496544566927454),(1460,76473745587104629921317032),(1461,153936527171609),(1462,1531292598487629853),(1463,15503769766),(1464,1783483730447679532),(1465,945824577910313307724025806892),(1466,9408979020803647176866),(1467,277331515939624790701357154348),(1468,1032467685463264283684809883654),(1469,122609976647877),(1470,103366442524836),(1471,4169401049959085973529),(1472,99136086609449551411879961),(1473,3547445),(1474,136901345706132),(1475,257520848017045989605989752849),(1476,123709756727494),(1477,3579091732649990234137),(1478,122414069741461539647537158),(1479,6641584539998488272936),(1480,68725986992181),(1481,812120101642940573180854870041),(1482,14610298737421724516418),(1483,22884556836),(1484,208915598639187),(1485,1878069770600489028),(1486,117112150016197),(1487,34156139369260889183748144),(1488,20605184100368234344513846969725632540),(1489,13023869734385554604100),(1490,1157565308677881968),(1491,1157562001888608368),(1492,2531609),(1493,15238595941778422685775),(1494,828761849185280148),(1495,2695449),(1496,154487088627780),(1497,154487894016080),(1498,132506655056079),(1499,180875367694404),(1500,136901815607460),(1501,756683907134595081),(1502,436899746758729736),(1503,136901949825174),(1504,139103388934308),(1505,1540300898059345987),(1506,16980582641),(1507,1040449725516660871),(1508,1134975282328608853),(1509,31433842382079911780335624),(1510,1771072099553976197128),(1511,414377900465397782),(1512,140204444131478),(1513,140203706245310),(1514,3449113),(1515,2629913),(1516,1148557009912471759),(1517,1121495269772075060),(1518,8523382168584002486419),(1519,423388948346871830),(1520,1153061709118447806),(1521,127006345150599),(1522,109413756452999),(1523,2039977),(1524,7748194942240954539450896461873196),(1525,124825428261900238379884582),(1526,279807698323500495343442247728),(1527,1540282755714834454),(1528,15973802159),(1529,101167015649303),(1530,69521167678161807784345734),(1531,8191286718314249896081),(1532,77077507502626044510847176),(1533,1711436586065502237),(1534,8301967182756507205777),(1535,1139547059999383758),(1536,828750302635278469),(1537,127007888842916),(1538,77380661380305077797257391),(1539,1153060609606951100),(1540,8855473099851636269140),(1541,8855401035659521876039),(1542,127008760733831),(1543,959382182505652377),(1544,132506654974148),(1545,136901949825177),(1546,1080990367828746281),(1547,968391031027835033),(1548,130303671771268),(1549,1148541614467629206),(1550,108202919607636519171989542),(1551,9445818463006959935664),(1552,77380661434328480975593634),(1553,101167217893526),(1554,572017632124321840),(1555,4685981958111276548144),(1556,8043636198483594231950),(1557,62568921720526574835605640),(1558,1040445876621869191),(1559,1148541614467727510),(1560,153936527040529),(1561,7748766889279188731739014729359454),(1562,111225861386506744800010288),(1563,131951059410985),(1565,999900284091367574),(1566,9408668239440653861014),(1567,572025877991956509),(1568,116558434312327),(1569,8892371094902989766861),(1570,132506319429833),(1571,132506654990534),(1572,959382179619610757),(1573,1720444885033402430),(1574,9445881516150320627874),(1575,29059702832),(1576,1139534964834541732),(1577,138004548583588),(1578,9335047913926496329892),(1579,1540300897656692758),(1580,105016045502636),(1581,8032705751221024315005589015511069),(1582,508960090515644457),(1583,123314603042287727034376258),(1584,138003139313814),(1585,1069618581506773910340428619824),(1586,1657386792460812336),(1587,995412079304810661),(1588,3023129),(1589,1585336894333083677),(1590,1585336894333083733),(1591,9408956492909435797708),(1592,116011228922022),(1593,1126026915134218418),(1594,7674777890300112208007),(1595,1148536116574019785),(1596,136354408882380),(1597,1117010919182401686),(1598,1139547059596730569),(1599,3547198),(1600,13208440776058102145091),(1601,3022896),(1602,1261048030589820950),(1603,1585335794821406800),(1604,25503432811),(1605,208915598762076),(1606,12987016794579311231025),(1607,118211393142934),(1608,208915598639163),(1609,136353871487108),(1610,2271892346101135253292025345753104),(1611,765085332285319247030309634092),(1612,118209849376915),(1613,436899746758729750),(1614,1148557009375445182),(1615,140754603188439),(1616,153934379556869),(1617,108211847831768195333365839),(1618,9408924972110761820336),(1619,12618036865012607426579),(1620,896320791397974151),(1621,210015244607582),(1622,63473212927221098099327446318045315116),(1623,1071983720075550921),(1624,990910129817288852),(1625,99135754491495030974652441),(1626,140754603163870),(1627,12618144956902162350131),(1628,21475876923),(1629,108312969494662),(1630,1711543788650594349),(1631,1040449725718405270),(1632,10367538570177045381128),(1633,14647043593583743614985),(1634,14094897809208564785231),(1635,138001461330070),(1636,118210252128422),(1637,118207567093831),(1638,136354543165644),(1639,9445881522748665594029),(1640,29139474259976),(1641,8043748802220925706402),(1642,328791912607940633),(1643,1819512527466668073),(1644,132506655146159),(1645,77380144848951916751347888),(1646,1117014767808692356),(1647,999917329072046230),(1648,1072113504565287500310502473736),(1649,4160954390),(1650,1589840494832894014),(1651,238047019081733),(1652,1445725307562344510),(1653,77380661420846272550281435),(1654,886432171444096440866301599782),(1655,1040449725382860936),(1656,1117025213370474697),(1657,423386199433093142),(1658,1153060609002537147),(1659,633901773896662832675353378978),(1660,9445881516149313994914),(1661,108202919607636519910301769),(1662,623997044324473766311457947745),(1663,122408425186410819356295234),(1664,9408924972110023606472),(1665,995348850271264776),(1666,17114800369),(1667,53332622934064),(1668,140202162454706),(1669,596752993325741086323489439796),(1670,1585335794821480477),(1671,932355636938735751),(1672,810731505945059460),(1673,436900846270357512),(1674,794783197920471270904178032646),(1675,7859209291242790887558),(1676,968391031363379333),(1677,112713431916677),(1678,3121200),(1679,1040453574143320214),(1680,9445872513350387859624),(1681,117111143178387),(1682,572010484829167645),(1683,436900847076155474),(1684,1080995317645164735),(1685,77380661434356521609445582),(1686,1144052860663341242),(1687,8523395679379461947524),(1688,1720444885033402462),(1689,140202162454709),(1690,65894242622850078675615876),(1691,8117526769665832190117),(1692,1144046262788169902),(1693,118211593625671),(1694,4169432557562009690120),(1695,1117012568382750917),(1696,140202431144134),(1697,12416524340),(1698,1148554810150936802),(1699,1076486768202145926),(1700,34156213156237182746738736),(1701,756673463116800040),(1702,1080990367829262441),(1703,1585329197751574557),(1704,1585320400316342301),(1705,1135030266232520913),(1706,1035950524204638342),(1707,127008023060627),(1708,1139534415078654100),(1709,123709488251033),(1710,132504910069924),(1711,1715924790651093072),(1712,1153060609606516909),(1713,210565000568924),(1714,4686035998008270110749),(1715,131404995559591),(1716,6789217058628868120709),(1717,7342560826347343609896),(1718,7785431311701242953865),(1719,4169450606599229636625),(1720,69521167673658758919274630),(1722,101165338599559),(1723,14093884491596093440062),(1724,34156213156237184021954608),(1725,118210989973599),(1726,828750302635262087),(1727,1139528367697461300),(1728,101165808427144),(1729,132506319233197),(1730,15839584420),(1731,140204444623032),(1732,309516143240291881925116239910),(1733,15839584452),(1734,959367887847833733),(1735,118211795796118),(1736,120960574890132),(1737,7859128219301800099880),(1738,15503769735),(1739,139104932995256),(1740,12618036868861838041110),(1741,8486358059002610696360),(1742,104465953898535),(1743,136905171460193),(1744,272378244514564324466885181462),(1745,10810269458237556883522),(1746,120960709206212),(1747,314470925933311835585707712529),(1748,175930383654953),(1749,118211795796103),(1750,137454457340082),(1751,120960574963845),(1752,124258304163973),(1753,7268863942938726662278),(1754,1531277205324726301),(1755,122060489285785),(1756,4612068869479248314397),(1757,136353737515161),(1758,123615875086324775648419849),(1759,9445818456959444811977),(1760,1013431976714698897),(1761,21475205161),(1762,1010265461698437987236542169117),(1763,572025877857550365),(1764,1085494518957596873),(1765,14093884491596093415511),(1766,9445881521099398504670),(1767,140202162692249),(1768,812186592599899358982828531782),(1770,9445881516150522241214),(1771,9445746389467654258838),(1772,1067452079008948356),(1773,22817710147),(1774,1040449724913057928),(1775,1153061708514320574),(1776,1787953244006555652),(1777,29058572338),(1778,3547184),(1779,9445746393866841620625),(1780,20605184100367327650158143197099343900),(1781,118211594543254),(1782,27649286194),(1783,549493036112322610),(1784,117112082899092),(1785,17114800353),(1786,16712081633),(1787,123709353992340),(1788,1153061707440586897),(1789,122060220809351),(1790,122060220833927),(1791,139104396001444),(1792,8338883196601329025156),(1793,118211594215559),(1794,1143976435209003075),(1795,959381083329708168),(1796,77380661420845722727334094),(1797,1139528917520589001),(1798,65894242622850079749456006),(1799,120410818699412),(1800,1040442027995627655),(1801,138003609215111),(1802,123709488177287),(1803,1540282755445891091),(1804,117111478493331),(1805,15503753380),(1806,14295834787),(1807,114362699776135),(1808,27984830514),(1809,117111948648646),(1810,141574580437472461531079393268395602673689),(1811,7674750867053080682629),(1812,1013431976714698905),(1813,13577312605488242302993),(1814,1135039063399170237),(1815,1121520014354006068),(1816,16980582625),(1817,2695489),(1818,13577312605488242360361),(1819,12618036865013211799574),(1820,14899962071),(1821,108207346826211459544408102),(1822,1085485721992159433),(1823,8523413693781193121990),(1824,8486502191235465855176),(1825,990910129817165977),(1826,120960709206217),(1827,14698602646),(1828,122060489285782),(1829,12618036868861837647879),(1830,1017921280006226052),(1831,950367285595668612),(1832,8892344063958235422865),(1833,66498779337645340180627590),(1834,3800452665380647936007),(1835,124825649627337670323806215),(1836,29059063849),(1837,140199679279254),(1838,1139543211977179324),(1839,140204713058524),(1840,140204712902767),(1841,7859218297892692459652),(1842,1022576860013929463193266626622),(1843,123707407409300),(1844,120960574890148),(1845,1139543211977179300),(1846,1117016417277452433),(1847,132506654900397),(1848,8818579612809165349060),(1849,7674750865952830988453),(1850,1013428127551529122),(1851,1062973768954380456),(1852,2576128490155799620174094440710188),(1853,77380144848943670346965168),(1854,963883583378350223),(1855,15503769769),(1856,4686036005155297280092),(1858,67103426629303556386209934),(1859,1013429776953188487),(1860,1153061709319962828),(1861,77380587633858430155210914),(1862,131957436235919),(1863,21475762193),(1864,9482775003198496850098),(1865,1148541614467629209),(1866,3813571725788089097428966604677465285943738412),(1867,122060220809414),(1868,139104865665109),(1869,1148555359436914863),(1870,153934379556881),(1871,139104396042404),(1872,950360688592978068),(1873,1148557009912447198),(1875,118211795820692),(1876,117112149975204),(1877,4685981958111478079561),(1878,130857387614409),(1879,15503491181),(1880,1720444885033271343),(1881,77077212323189069018562710),(1882,14094316844858177626215),(1883,115457101809203891151839319),(1884,14093884498193632993367),(1885,1585335794821365789),(1886,1531292599292977237),(1887,1585320401322975249),(1889,118210252177586),(1890,122060220211335),(1891,1040455223679312073),(1892,1720444884026613847),(1893,1040449725517078681),(1894,2576128491667288936085707345477676),(1895,20670013493),(1896,17114833121),(1897,1022438075987951764),(1898,193520556818509),(1899,17614238560735380151456110419145769004),(1900,8486466154740724072582),(1901,8191322751511731183749),(1902,1787970838340345860),(1903,12876304794493026664514),(1904,108202698242201285311119367),(1905,628946386445504104474898464942),(1906,1585320401323008069),(1907,1085498366040055973),(1908,178283314408939000453610389508),(1909,32038674249289998237229062),(1910,111225344864159682557190192),(1911,1148541614467727558),(1912,37783101264017566357430308),(1913,122060220833990),(1914,262470492037476332790507159556),(1915,14899929235),(1916,118209849475135),(1917,136899936329864),(1918,8154384229017440518280),(1919,7859258844035449143429),(1920,2150158273491163044391430960373764),(1921,8486484173537817460935),(1922,562997787881807901),(1923,99517547618454),(1924,14161494171),(1925,122060220833945),(1926,129755526832261),(1927,12685050031),(1928,115460348701902382260281454),(1929,119687567288493311217205314),(1930,9187334327205899813014),(1931,1153060607929049303),(1932,9408965508355497230498),(1933,123709488226505),(1934,968375086901149849),(1935,14093884498193834369086),(1936,132506319429828),(1937,99136086636478846428848196),(1938,436899746289098769),(1939,163281033904164),(1940,633902378027517755657307889826),(1941,954875284611965077),(1942,1139534415213011140),(1943,1139534415213011077),(1944,999917327125627030),(1945,123707407409288),(1946,37783433377478385121165360),(1947,13208364209916567142451),(1948,124826276812127629019258942),(1949,2150190453584401461496005454520324),(1950,129756667912356),(1951,968382232652865668),(1952,140754603163873),(1953,89464347903039054343864345),(1954,1035941177416278183),(1955,1148557008301646014),(1956,16980017204),(1957,886468435344661454830715985993),(1958,314474552969101674194794111049),(1959,4612122914325990154262),(1960,3221430280),(1961,314473646385412919117069566022),(1962,76472601839432464497975458),(1963,115758705980227952252215369),(1964,117111747141780),(1965,1035941177416278159),(1966,1387238442770399285),(1967,14899929301),(1968,169328750534692),(1969,14093884496543895789647),(1970,262463237744567271133242507268),(1971,210015244632123),(1972,99135754491495030840434713),(1973,31241013746371141844342455478259598410942477549572),(1974,1010265462141191375150966882370),(1975,15089828501747556081668),(1976,208915598770235),(1977,14093884498193834369118),(1978,118207835963539),(1979,1585320400853270605),(1980,2621631),(1981,1819524075560099884),(1982,67103426737414140121596054),(1984,13208422760010325221414),(1985,124826276857169123925016614),(1986,1711436584052203597),(1987,999908529421893767),(1988,1589824000480419869),(1989,108207052178212438181470291),(1990,7674750867053080682631),(1991,8296352310013454361379438493581316),(1992,7707625168553632337382072375427101),(1993,4686036006804967112745),(1994,2150158273491089234898787252756484),(1995,1720497661725876334),(1996,8892371098751414640836),(1997,99516943638678),(1998,12618144960200965808201),(1999,124807321796758),(2001,169328347815977),(2002,89464532510089730620424200),(2003,14093884491595489198127),(2004,7305658333200229924999),(2005,532377691032734936044090761224),(2006,119688268305299409180672066),(2007,139104395755684),(2008,3800421132487480254486),(2009,77078245372382394145046678),(2010,487302628465918862920328353238210247467012),(2011,118211795525765),(2013,703230943148113449829527584772),(2014,1144052860529279200),(2015,9335070422577039343748),(2016,13577312604388730732585),(2017,131406069620886),(2018,732917934022454233872657055752),(2019,981897982156111924),(2020,1135026966690889852),(2021,9298172442926567202940),(2022,138548599619708),(2023,12101532537847171063878),(2024,1153061707239063705),(2025,9445818456958840709280),(2026,981897982156013608),(2027,111225344864159681416372293),(2028,1711436585461579821),(2029,8191336241416805433486),(2030,123709756727446),(2031,8302034753246612160657),(2032,12617949353),(2033,140200082030615),(2036,1143983581094977621),(2037,128452537793668148296753200),(2038,139104395755683),(2039,9187564039927511089359),(2040,1153060607996166317),(2041,186923151433747),(2042,1391682112235249693),(2043,1035942826683719814),(2046,262470492295739760873408970758),(2047,32039854985043498058162180),(2048,14093884496544566591535),(2049,8191322759755786788996),(2050,314468810091802611547632033836),(2051,1076464776895651990),(2052,1121484278414360724),(2053,15827720793140509253657),(2054,7342610376390283010182),(2055,1116962534965567573),(2056,53171695959888906963146080612499423273),(2057,9445818445962918887597),(2058,16644235396),(2059,136901277679656),(2060,9372026980360963563670),(2063,140204377366732),(2064,136347831214165),(2065,108203546882508916916019270),(2066,136345952165973),(2067,968391031363133587),(2069,226505905635408),(2071,1927609368179474524),(2072,76171182090807096301387908),(2075,132504910110884),(2076,1148554259522642124),(2077,77077839584549018143350918),(2078,631424986754742959875395158166),(2080,136347831148597),(2081,93091199117336788429250566),(2085,1116961432769306674),(2087,851279296895164548),(2088,1062973768954421416),(2091,7342632901535245418628),(2094,2535563671855448907461402672087084),(2097,1585329197751697425),(2098,15680241429891131187217),(2099,1153061707440390297),(2102,62127306121233),(2103,1116971880008982553),(2105,97868280283286),(2110,140204444106905),(2114,124258304303237),(2116,127007083274373),(2117,15503597743),(2120,1117019159009239113),(2124,633898145569429784218070958230),(2126,15090697708023262158852),(2128,2150158270771006118239079124811820),(2137,51177427995990032112914813648831365161),(2139,127005539819670),(2140,626465972009548977187404972164),(2141,40135395975193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610751 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc2f3867b0b9d 0x2adc22f81ff0c8a 0x2b2c19f8295001a 0xc6c0ce85730ae2) (w 0x87c06c826d0e1e 0xd9c1b08569047a 0x380206cc0df05b2 0x3640058179139e)) (q (w 0x8f410f82d906c2 0x228a06cc56901be 0x117c54840df8092 0x67419f8574836f) (w 0xb6612790ba843f 0xb6e0cc82e30529 0xed62d783b30bf5 0x91423cc24b05e5))) (q (q (w 0x210400088428977 0x22e400088ba8bcb 0x191435582b08bcf 0x198653587348be7) (w 0x7fa33dca1f0add 0x13b40c886ab910e 0x113c6dc470f9c36 0x386c6ec8d8a8e6b)) (q (w 0xaf44ce8be48f53 0x25ca3d8c0570372 0x99c49788e12096 0x230c0c8822c910f) (w 0x6e44438e5a845b 0x19ec02b80d90f62 0x162c00985cb0ad2 0x3efc1ea868c8f63)))) (q (q (q (w 0x15a482787b10cba 0x15c06f822d01b2 0x15c42c580130b96 0x15a42c580130b96) (w 0x6e406f84ed0d56 0x24ba116c58b00ae 0x3643d446ab9d32 0x24941bd892c8f53)) (q (w 0x1ec645c890f1082 0x167426b8419170d 0x234445888d71036 0x113c51988e311be) (w 0x2e4449a47b18f62 0x1ec449188d51282 0x414413381810192 0x37cc35b8e910ae2))) (q (q (w 0x15a416286471a8a 0xf3c19080d908ca 0x1ea44f083d907ae 0xd941b680130372) (w 0x162c0298057009e 0x11ec7ac4365845a 0xbdc2e58d8a879f 0xd9450f83cf0562)) (q (w 0x4c0dc80df01b2 0x8b6116858b00ae 0x6ba1b2ca1f0e1d 0xf5c13985710322) (w 0x24242b4870f0be6 0x15c116836508ca 0x4c0dc80df06da 0x11ec24041af8b16))))) (q (q (q (q (w 0x9cc513422d88b6 0xdb619a8e6e86cb 0xcbc2f9c4330735 0x8941e08a1a8e1f) (w 0x324418683070cea 0xebc29f47a9997a 0x258c3cc453f8756 0x319c74f47b19942)) (q (w 0xdfa443c5bb1b16 0x132c76b40498092 0xdfe76a85490a9a 0x992451c6bb1359) (w 0x59c77d48c386ce 0x26765cb846e9213 0x273e27884f71039 0xf324e8cfed01bd))) (q (q (w 0x46408a420d841a 0xf362948f5e822b 0x36da513c1792019 0x5a45fe4a6b8a66) (w 0x2b1e35c8cce9523 0xd3a374c45f0dd1 0x14f4759434f8a6e 0x16e62d085b89663)) (q (w 0x2e4a5c3c3671c7d 0x165c1ab4b938b36 0x29161088a4486af 0x3992260c5a30981) (w 0x15a40be4b978b2e 0xee61dc895e82fb 0x1a3a4afc3d71dc5 0xefc5d040cb8196)))) (q (q (q (w 0xb5e29682d68d1f 0x1ea2097c129025d 0x38415447a99916 0x6cc3f8881f0636) (w 0x37c2b48e7f2032 0x1fc62df8c1e81c3 0x33aa5d0c3311821 0x163a5f2c6c10cc6)) (q (w 0x2ff631c8b43045e 0xee2608c00d0b15 0x3e645da8ec70662 0x129433843b98bfe) (w 0x149c4514c1f8caa 0x30e62088f769147 0x1eaa4f5c56913d5 0x59c600813f009e))) (q (q (w 0x2dc23d5c11304ca 0x14942ad4c679986 0x10c41b84c8b885a 0xeac2ac8e130932) (w 0x29b409b4ccf8c76 0x2a5c3c4899b00fa 0x278c028863d04ea 0xbfc0b0874513c2)) (q (w 0x20b24cdc11112ee 0x253c0b288730de6 0xaf435f8ba71336 0x25ca379c97312ee) (w 0x25dc3798fd1057a 0x7e629181f88de7 0x1412291c34f0ac1 0x1582416ca7d1fba)))))) (q (q (q (q (q (w 0x12724cdc55d07a2 0x2f9c4644a6d9e7e 0x35ce1ed8d8a99d7 0x191a6dbcdf512dd) (w 0x31043d243a7874e 0x3fc61182ad0376 0x32126e9c0d904da 0x269e2278e37134e)) (q (w 0x3d046ecc63d13c5 0x113c5db8b929c03 0x145428b8ffc976f 0x247c16c8cea9c7f) (w 0xcb2732c6ed10a2 0xadc3d2435986b2 0x39fe1b788829cdf 0xe9e2a08e65074d))) (q (q (w 0x25642d885991869 0xa0c0c08c030aee 0x1d6c3af8a290fce 0x33ac19a824f16ba) (w 0xe9c6f989771b6e 0x241d78464986b 0x399631f8e4f15c2 0xc3408081031a29)) (q (w 0x30d4498844f0b12 0x21446758907049e 0x36dc1d383770dda 0x2afc2064c359282) (w 0xc9a61acc351a2b 0x15dc1a285650b62 0x3f2419883910ae6 0xe9c6db8ceb1f96)))) (q (q (q (w 0x1e24198877a864f 0x3bdc7e58fc9064e 0xd8c09285291fba 0x36dc6f989770ba6) (w 0xc9e1d388ab1cea 0x3f2c7e483310721 0x22ac73a83271712 0xe42193cc35074e)) (q (w 0x3f2c31f802f14da 0xd847638e751106 0x36dc2ff83a71156 0xc9c4ac4a6d9be6) (w 0x2ad2193cc3514da 0x1d42536c45b09e2 0x41f44bb475184ea 0x30d6193894f1d56))) (q (q (w 0x1c0c38687bf1755 0x11bc010863099d7 0x15345d5840b0f22 0x11ba6dbc511089e) (w 0x27944c78b350086 0x113c6db87b50f66 0x36de19389728087 0x258c65081010da9)) (q (w 0x27945ea846f025a 0x2d74227875b0eba 0x3a0e2278d2709aa 0x20cc37f85430c19) (w 0x1f9c3df8fa308da 0x1c243868a2913ca 0x20ca748c24f0e0a 0x18c41d489e50f6a))))) (q (q (q (q (w 0x258c65081011ede 0x3a0c2878e91025a 0x1bb4471885116ae 0x113c483896501b2) (w 0x178c4b785d11192 0x36dc4a789731b3e 0x178c4b7859d1d07 0x23246db894f1b3e)) (q (w 0x34144b74e9192e6 0x25cc74889590b32 0x2c5459a4e919192 0x2de4382879f1942) (w 0x33cc13f84d50206 0x14442278d2716ae 0x241c4b288e3166b 0x2de64288db7129e))) (q (q (w 0x2de415b8dd319e5 0x119c2cd86ed10a2 0x3a444bb85111192 0x2de64b98db7129e) (w 0x374e7b78ce70f35 0x1f4c4288cf308de 0x113c483859f0dda 0x19344b9459f92e6)) (q (w 0x4cc1be8bb08fa7 0x39321bec06f1716 0x167c19086d50036 0x9fc26a810306fa) (w 0x21440318d2719e6 0x174447187d3057a 0x25946cf856901b2 0x23244b9844f120e)))) (q (q (q (w 0x25dc5bc89590a22 0x18e6db894f1d22 0x9fc67580430265 0x253c2888cf30206) (w 0x339c3d340439b6e 0x10c1d480471ede 0x349c5ab8cf309aa 0x1444227890712ca)) (q (w 0x21421becdb7129e 0x25cc1be859f8dda 0x14242888cfc86fb 0x1b564b98db7129e) (w 0x25ca3c5c3310f15 0x178c5474b799a2a 0x2cfc84c4a8f8d7a 0x18f43328fc90866))) (q (q (w 0x22ac35986af0a6a 0x1ac25d8c2ff1bbe 0x6ea29ac6630a6a 0x15bc7cf8d67039e) (w 0x3f2421985bd0662 0x2a3c5d885eb0a6a 0x73e35e82ff1bbe 0x73c4bb8b3506f9)) (q (w 0x25944288cf301fe 0x2de46db894f120e 0x1bb44b983771192 0x131c1ef437d92e6) (w 0x3f341098bcf0666 0x10cc80985c501fe 0x21446ef8fc9039e 0x1bcc17f8c4d0a6a))))))) (q (q (q (q (q (q (w 0x14242888977174e 0x253c22788ab06fa 0x73e2ff89731b6e 0x269c67986d512b1) (w 0x73c48f88c910a2 0xf7e6c3897686fb 0x36dc4a78d2510e5 0x25cc15e83df0dab)) (q (w 0x10c2648ffc87bf 0xc8c23789af12ee 0x40c38289e51a0a 0xdf403781330202) (w 0x113c4b283df10a2 0x23244b98db7129e 0x1bca021c1cf123e 0x30d442841cf8a12))) (q (q (w 0x25cc3d187791702 0x253c021896f1192 0x38da191c34b1b6e 0xc8e22783231fc6) (w 0xd2c0d08b6f12b1 0x93c5bf8aa3068a 0x36dc4a7804312de 0x1bca1bec8511192)) (q (w 0x25dc3248d9f0d4e 0x25cc15e8db7129e 0x1e9a1efc6d506fa 0x238c0e789791bc6) (w 0x113c191826704da 0xdf415e86d512ee 0xf7c4ac41cf92e6 0x1bb44b941cf839e)))) (q (q (q (w 0x40c02f8bca8647 0x20cc7ff437d834a 0x263c3df846f12f6 0x1c14381870d13ca) (w 0x113c69e8133030e 0x20cc78043df96ae 0x263c3da812d12f6 0x1e6c3c889e50e1a)) (q (w 0x1cf47ff46f3889e 0x11b431884d50202 0xf7c03286f308de 0xc8c4288b5706fa) (w 0x113c483896512b2 0x93c6db894f00c6 0x2de40e7804312de 0x3a0c4bb40439192))) (q (q (w 0x10e02181cf0daa 0x10e0218be712e5 0x3f24139866718e5 0x22ac66c8dc903fe) (w 0x18e5d0836d0ad2 0x1f4a0e7cf131b89 0x3a482b4323856a 0x24c21b6c26d01de)) (q (w 0x1184617437d9792 0x1bc4c043df821a 0x11b46e98f4e8c63 0x142c287844f0752) (w 0x1bce3288cb48dab 0x2384472866d0d7a 0x142428883c111be 0x200c5918c871066))))) (q (q (q (q (w 0x1e8e4f28a410f6a 0x11a41e383bd165d 0x35fc021844f0f46 0x2352234c8d311aa) (w 0x2c8a3d1c8d3135e 0x1e8c4f287b50daa 0x234c6bf804308d2 0x11a646a88cd11b6)) (q (w 0x1b560968dbd0265 0x2a6a3d1cd0511c9 0x143c28583a918be 0x10f452c47d39eda) (w 0x29662888eb09157 0x2a3e2d987cd19f5 0x2d2444c8f7b2001 0x1d643ad89b31326))) (q (q (w 0x139c32987530efe 0x34dc734489989a6 0x1c6c07b4a9b97ce 0x388c22383ff006a) (w 0x2a2c2d883350aee 0x8a427b85510aae 0x237c54d84c70186 0x3d2447186470d92)) (q (w 0x23845f388b105aa 0x119c26b84688453 0x175c0d1858088d3 0x135c1c288d28baf) (w 0x238e19e8484870b 0x2f545b5822911a1 0x22c4127830b0eba 0x2d4c42d4a9b97ce)))) (q (q (q (w 0x2c3470d4b35881a 0x3d0c0d0818116de 0x1bc5678ae903a2 0x37cc59a88e4961b) (w 0x20e454d88d3089e 0x42ec41c4a9b85aa 0x14545888f3496f3 0x14545888b44974f)) (q (w 0x93c466835307e2 0x194c5f388b10b32 0x2a6c17782f1081a 0x194c28b8ba69763) (w 0x2f264f2846c974f 0x16d4405835120ba 0x2e9c51a8b671ea6 0x234411488d3089e))) (q (q (w 0xbc417788f51762 0x17fc46688db0ca6 0x16641278a9b081a 0x23d65f388b111b2) (w 0x38ba51ac3211725 0x1cbc41c48f591ea 0x2a6e458824f05aa 0x8a4469844f1669)) (q (w 0x37cc4728a9b11a2 0x237a114cbe711ea 0xa32114c2291bea 0xb7446a428d84ba) (w 0x191c35f88e50452 0x2de216ecdf511be 0x37d446f88b1049e 0x23d65f382d511a2)))))) (q (q (q (q (q (w 0xddc4e18be705b9 0x8a446a8df511be 0x8a647a86470d7e 0xb7624c863f0f81) (w 0x8a446b83850819 0x235c3a4885a870b 0x239432985090452 0x1f1247ac53b081a)) (q (w 0xd8c47a8ef70672 0x127c19c8f3e9387 0x270e47a887d1386 0xb7443e8e3919a5) (w 0x103433588f51386 0x25f64be872490fb 0x15dc4698181190e 0x103406183d31c8a))) (q (q (w 0x2a6e11488d7083e 0xb41c685b11add 0x346c40d8a9b0736 0x1f1446c859910fa) (w 0xb741b183611dee 0x235c206866b11be 0x23d445883850452 0x270c5f382d51072)) (q (w 0x10cc3bd903685ab 0x1dee31f8b12871b 0x342a41cc8f50ae6 0xe3441c802d1c72) (w 0x23d477b8a050f8a 0x1e8a16ac2d51386 0x324465e88df2022 0x200c5c08b231872)))) (q (q (q (w 0x29043b187790f6a 0xe143cd879713ca 0x234c092849f068a 0x235c46688db023a) (w 0x2344222840d0452 0x23d45f388b105aa 0x49424d844d08da 0x23d416a811d11a6)) (q (w 0x1e8c46f411d870a 0x23543188b7f0a22 0xb5611488d7023a 0x153c3df870d16d5) (w 0x235c16a8379070b 0x235c2068a950452 0x2f6c46b42d58452 0x1f7c7e3438d8452))) (q (q (w 0x206c06183f3086a 0x174034839b072e 0x103408e846911a6 0x3aa221ac22911ae) (w 0x393a3cbc47d1a6e 0x3d423d1c63f157a 0x26023e2c435049e 0x237c68288e50a22)) (q (w 0x23441c684350f8a 0x235411488d705aa 0xb5680b8321023a 0x16747b48de50ef9) (w 0xb545f388b1049e 0x237c11488d70832 0x1f1419a88d285ab 0x8a446b840d08d2))))) (q (q (q (q (w 0xb5446888df023a 0x282452c42d5a02e 0x27b45d5438d9b52 0x2a823e2c7590ec2) (w 0x104450d8f6b030a 0x1444725859b15aa 0x1e5a0c2cb0308aa 0x61446883351a06)) (q (w 0x263c1c688cd11b6 0x23647b1898505de 0x144469885d11b3e 0x23944d9865311aa) (w 0x11a446982d51a0a 0x103408e8be71162 0x1e5a0c2c22911ae 0x23c471183350186))) (q (q (w 0x17446cf8185068a 0x239428889b31a62 0x11a446982d51a0a 0x235c2068be71162) (w 0x30e08e88d50452 0x30c3d98d0d10b5 0xb5468288e50a22 0x235411488d7081a)) (q (w 0xcd421a40c3823a 0x234c061806f11a2 0x10345f388b108d2 0x111408e822911ae) (w 0x47672c87be8187 0x137c3dd41858a9e 0x1ed43168af48453 0x38d458687e485ab)))) (q (q (q (w 0x93c20c8d9f0ba2 0xd1c56a438d8b3a 0x1154590440d8816 0x2d0c58b44358a16) (w 0xf6c570444583fe 0x49458e44698ade 0x206e205854c8f77 0x153a41cc12513b9)) (q (w 0x2bca42dc4df0f52 0xf04336487d85fe 0x922336c4db0a8a 0x136c39f42498b6a) (w 0x8861108c189163 0x3d6a061c0c311c1 0xfcc49d48cd87fe 0xe5a469c3d311a3))) (q (q (w 0x174c16348d580b2 0x236619a891e91af 0x122637484890025 0x2dda46dc6c714a9) (w 0x1a641f68a1b2002 0x14dc63748df930a 0x239606c80c291c3 0x238a478d02316cd)) (q (w 0x45c5e348e389ee 0x426084858a91eb 0x24ee4a080431261 0x11b24c0c53103e5) (w 0x2ea409949c389ae 0x3fd414149dd84fa 0xd847c6858a94ab 0x14c47244a5982e2)))))))) (q (q (q (q (q (q (q (w 0x2a6e1af8390952b 0x24b2351cdb30d45 0x100c0ad4aa18cc2 0x47c2c5440382be) (w 0x149c6264abd824e 0x2c76330886495eb 0x2cd6026804b055d 0x47c79f831b0721)) (q (w 0xc641c84b79824e 0x3f746698013002e 0x36fa5bcce7516f2 0x33dc0614b818a3e) (w 0x2d0626b8b40974f 0xec25d4ccd30941 0x29bc1414bab8056 0x402c3b04a6f8cde))) (q (q (w 0xc325e3cb5d1763 0x32dc13d44c5898a 0x20444068b831592 0x102c5c54bcb9d72) (w 0x3b3c6d490111436 0x1efc7d18c3918da 0x1c2c3868a290ec2 0x2e2e03781330e0a)) (q (w 0x207c49d8d570631 0x18e373856900c6 0x18c48f818119a9 0x184c2b785710072) (w 0x30c2b482a50c8e 0x21445f388c901b2 0x1bb442040638dda 0x2f3e33088308dcf)))) (q (q (q (w 0x3ae44218f970245 0x214c572896b1016 0x6040bc80d90186 0x48e2b485710072) (w 0x19bc2a683e316ed 0x136c4c989ed1912 0x202c40783130996 0x3ae42888bcb14ce)) (q (w 0x335448843e38ca6 0x60449188bb066a 0x12f42d7496b8ae2 0x11846d6849b097b) (w 0x8f479f8cbb04ea 0x2e444e583e312d6 0xe40fa82010246 0x15c473b81790302))) (q (q (w 0x1bb432386130ade 0x17fc253806317ce 0xa942e880d90186 0x1fec49140638ad2) (w 0xe3445d41239dee 0x8f4488893d07c7 0x35ca4b5c569103e 0x15a451e8afd0682)) (q (w 0xd8419c82dc95cb 0x1d7c3f389b5121e 0x24b4491824f16ba 0x25ac2c58ae51172) (w 0x1a9c5f385d10246 0x1b3c2b482a50d42 0x2e442a080630c8e 0x1112091c0d90186))))) (q (q (q (q (w 0x36c47328d8b0436 0x24b41c6890f0672 0x37c2b48ae51172 0x191c36784ed17ce) (w 0x30c5c8854100c6 0xb76091848701b2 0x2f544f686d50fa5 0x1f4e5ae875d0ec2)) (q (w 0x23ac49488b9125a 0x2bf606c80c31722 0x6bc0b1847b1c1d 0x162c6ca805300ae) (w 0x48c16e8afd0ff6 0x1a9c06c8be70dda 0x15a415286a10d52 0x18c32386cf05f2))) (q (q (w 0xdec48f41238a82 0x25bc2b4881f12d6 0x162a16ec8c900c6 0x1aa62b487fb15ca) (w 0x215c1b083390f81 0x247c354893b1dee 0x25bc46482dd071a 0x1a843538be70246)) (q (w 0x191c3678569054a 0x2102091c54100c6 0x30c35482dd9722 0x15a415286a101b2) (w 0x18c2a086470d9e 0x1f06376812310a2 0x1f941908acf0701 0x10642ce89b5045a)))) (q (q (q (w 0x20fc16e8345035e 0x3c003881f1b2a 0x214441b824f0f82 0x1b3c17c8123109a) (w 0x30c5f386ed0c8e 0xa942e8854101b2 0x36b2031c0630ad2 0x3c52091c66308c6)) (q (w 0xbdc222819f01c6 0xcc46c58e1b0b96 0xbe42768123002e 0x38e13a80d90ad2) (w 0x24b2091c5cf1ced 0x11120d7c96f1722 0x102426242dd89da 0x15a415285d10736))) (q (q (w 0x183217ccd8b0b62 0x93c20f8e9d18d2 0x179c12782f88703 0xce46d8802d1bba) (w 0x334217cc56900c6 0x1bfa306c0c900ba 0xe042868a3f0796 0x18344118b55083e)) (q (w 0x2f040c08219041e 0x10140a381ff0402 0x17ec69c83e10802 0x23bc4a1811b216e) (w 0x15a42f385e51246 0x1fc1b5866b0ba2 0x355c13a80d90186 0x3efc2c5832101c6)))))) (q (q (q (q (q (w 0xdac15280d905f2 0x83e2b4881f00c6 0xaec8448a4301c1 0x3f0a070c063041e) (w 0x1644441820f8546 0xbe62b4864d054a 0x340db829d1c8d 0x7c473b85c72172)) (q (w 0xa9417c83670b56 0x3645f380630ad2 0xe34488429d8c9a 0xa7217cc5e70bca) (w 0x3845f382f90fde 0x38606c806300fe 0x2f9c48d8b8b1189 0xa7606c80c311fe))) (q (q (w 0x19344f5820f0bed 0x24b43f78971053a 0x70c070893d109a 0x15a415280d900fe) (w 0x2442070c6ed00c6 0x2da214ecbe707c6 0x28f42c542f997ce 0x39dc33b867f0ff6)) (q (w 0x11645c385fb03e2 0x3645f38647047a 0xa7449e436b8ad2 0x364031807f1086) (w 0xa743f7836a853b 0x36407086ed05f2 0x2f140318569054a 0x11846d6406380c6)))) (q (q (q (w 0x15a411e8cbb04ea 0x1aa435086ce81c3 0xa762b4881f0c8e 0x67c1d580071cfd) (w 0x362c70d8ae10436 0x2c343ff42a58ad2 0xbe6127866f0b3a 0xbe47a1862f1e4d)) (q (w 0xbe6061859d049e 0x25c41b5c65314dd 0xdac49043818186 0xbe606183a705f2) (w 0x93c1c6c6531689 0xe9c1c082f910a6 0x86c0cf802d1bba 0x362c2d88e1b0302))) (q (q (w 0x232a17cc0d90dda 0x1b3c1d382f906d6 0x6042d880c30c8e 0x86c0cf802d1bba) (w 0xbe670d80d91b16 0x20921b5c6c51e2d 0x167406483818e42 0x252c4228913151a)) (q (w 0x2fc411f836b117a 0x117c58b81ff2116 0x15a42e3800d0cbe 0x377410c86ed01be) (w 0x362c10d819f005a 0xd9c1a28e1b01b2 0x190c24b82b08433 0x13b422282f7092a))))) (q (q (q (q (w 0x15a410c82f90d22 0x362c70d821b01be 0x1a9c151849e8433 0x16342c886470c9a) (w 0x83c326423f8ad2 0x16442c6823f1106 0x48a107c5690432 0x3f74367421983e2)) (q (w 0xcfc006423f836e 0x16740ac838085f3 0x22f44a588451226 0x39dc0fa85af0d8a) (w 0x11841eb864520a2 0xd0c04b838b1a5e 0x287c01982f90b16 0x191c326829b047e))) (q (q (w 0x364376823d01be 0x163c6578125041e 0x16341b383451a8a 0x1a842d540338ad2) (w 0x39dc07081f118c2 0x191c06c85690ae2 0x8fe723894882b3 0x48c44181f10b55)) (q (w 0xf5c11f86c51be6 0xcc3238fc302b2 0x3642b4820f024a 0x18bc710403380c6) (w 0x83e5a2875b02b3 0x1aa432280e502c5 0xa6c14f8401080a 0x5f42fd83b51b2a)))) (q (q (q (w 0x3960f881f50b56 0x19342b486c50246 0x1b3a0bec64701b2 0x5f211fc93500fe) (w 0x39473b417d87ae 0x15a411f86c502fa 0x364376864d0c8e 0x5f6317866e81cb)) (q (w 0x200c2b8827d0b62 0x1e6c52081811706 0xa7e227846f133a 0x249414e872f1225) (w 0x211449a824f053e 0x1afc4a788bd1296 0x1bb42b480e50fde 0x39632380d90186))) (q (q (w 0x8fc2d586c50431 0xcc419c831b01c6 0x2dbc1fe805706de 0x3642b480e50546) (w 0x193432386ed01be 0xe6c16e82a481c7 0x2b941d783d308ca 0x2406f856915c2)) (q (w 0x362c10d819f005a 0x24d2072ce1b01b2 0x39a10cc07f0d8a 0x118c6d684c301f6) (w 0xce41ae831b002e 0x8fe06f83350662 0x1aa423280092061 0x48c0fa85af0c8a))))))) (q (q (q (q (q (q (w 0x8fc1b783ab0766 0x35140dc82a30536 0xc84071858f0b1a 0x191c326821901ca) (w 0x38e06c85690dda 0x38a072c327129d 0x36b2019c0630066 0x34ba071c667096a)) (q (w 0xe40708f3f097a 0x7d42df856f0ae2 0x2522070c569094e 0x7fc2de8273156e) (w 0x3645da80e11cee 0x22545e2856919b2 0xb9c16f40e19bea 0x9cc17a814b0cce))) (q (q (w 0x1f0c51e8ac48247 0xfec1ff814702c6 0x2f8c15181231292 0x184c139858f0b1a) (w 0x39dc0ff82f50b7a 0x36444a856919b2 0xcd466a89128247 0xc840c0829f124a)) (q (w 0x48c2df856f0ae2 0x24d445e86470c9a 0x3942b4884501c2 0x36406186ed178a) (w 0x11d432241239bea 0xa7c13d892504ce 0x15bc2b883210302 0x2e0c0fa85bf1a5a)))) (q (q (q (w 0x25442638b2d100a 0x38c281414781ca 0x39dc0ff85bd04e6 0x38449a8123028e) (w 0x33645e28df5112a 0x30c2b48033094e 0xce5f3806301b2 0x1ec2031ccff0efd)) (q (w 0x24040a040d99c2e 0x9f2070c2bd2012 0x10e47ea40e382fa 0x122c69d88068247) (w 0x51e0378fab01fe 0x35f4085807d05d5 0x33fa0a0c13b0282 0x2efa0bec37f0f1a))) (q (q (w 0x86654e82ed024a 0x8fe1838a091309 0xa6e0008b910085 0xa760008ebd0085) (w 0x216a14fcdf512a1 0x3b414a42a5983e 0xb2450d42dd84e2 0x35447898d0c85bf)) (q (w 0xd9e2858bee85cf 0x1c2c4c987611979 0x42409d437f8e0a 0x4ee12989f08213) (w 0xe621c0c5b3165d 0xa661cb85930532 0x1d7a1c5c1170b15 0x30a1ccc81320ca))))) (q (q (q (q (w 0xe2c69742c18582 0xe9e35180c28717 0xe2e1c5810d1a5d 0x16a1dac113191d) (w 0x1864067405b82ca 0xf8e6068c2c87af 0x5946ba8d690211 0x36b4143868c8213)) (q (w 0xa1e32f84f508b6 0xba200c6b71359 0x3a1c70641f783ee 0x34d2202c431084a) (w 0x15414c4445801a 0x84c05440558096 0x3042054c0cd018e 0x1112063c0170026))) (q (q (w 0x1d8c7bc42138026 0x11165d8830c8533 0x31a231cce50a91 0x29f2232c4f509fa) (w 0x10c4063446f8a12 0x3a744bf906288eb 0xd3c0ab8fc28917 0x55e2938b2915b2)) (q (w 0x29c224ac6c502a9 0x155c323449789ca 0xe6c22e8404894f 0x12d619a8a6d156a) (w 0x10cc1988e73206d 0x22f46f988ca897b 0x45a780428987 0x163610a8f0c89db)))) (q (q (q (w 0xdd22c9c2d30b5d 0x14840f945ab9f0e 0xfc445b45218066 0x17ee2d98dd08bcb) (w 0x3692306cb7b1381 0x18662328613943e 0x2b5a333c62d13ad 0x19de29b898d07fa)) (q (w 0x23b41e883631f19 0xcbc22c878f08fa 0x1a862278bc88d1b 0x1a8e46484df10b1) (w 0x2fda353c53d1f65 0x3b942ed453d8a7a 0x230442c8db509b2 0x343442c46a9906e))) (q (q (w 0xed61ad83b48e43 0x231a397cc1f0f51 0x1e3e45f878d8066 0xe441cd8a3d1ad5) (w 0xcd423e845d0c7e 0x43e1a5810e8f83 0x37c477f89a50f01 0x12c77e47fb88b2)) (q (w 0x363c19787fb08fa 0x350422c8c771faa 0x207e21b88da8ff7 0x20962dd8a1f1b15) (w 0x369242bc53b1899 0x201459684c70676 0xac481b8f449107 0xa0c13e818104ce)))))) (q (q (q (q (q (w 0x64c17688831706 0x4946c78a7d0a12 0x341446583ab0066 0x2e4445c41939192) (w 0x30a0c9c8c90326 0x64e0c98883957e 0x135c5c782b71a65 0x135c55f8b8e912b)) (q (w 0x3ba246dc8c91172 0x4cc069803f003a 0x1c745308151025a 0x1645fa49018e1a) (w 0x4644d88f31093e 0x1e0c20c89f49277 0x1a3428484df116e 0x28444768dfd10b2))) (q (q (w 0x64c46283af0a82 0x236c22c8df108ce 0x9140b7468d9192 0x1d8c5c1830d0406) (w 0x344c3df806700c2 0x390420c85090a9a 0xcc46088b3116e 0x29cc4d98a0e8407)) (q (w 0x19d43aa86550ff2 0x181430081ef1436 0xc1c18682c9048a 0x14242a5840f119e) (w 0x1be404e801b2006 0xc3416482450e82 0x1b743ad83071d1e 0x1c044f68a6102a2)))) (q (q (q (w 0x131c3c188cf10b2 0x22cc101832f1b4a 0xeec1d588791182 0x21ea04ec4591be2) (w 0x1fea0f7c30705da 0x2cf446588b706c6 0x1d844d989ed1ee6 0x142426f81ef0eb2)) (q (w 0x3d46c9900310b2 0x1a3441b809d0186 0x231446d84591be2 0x22fc46488790326) (w 0x2f443ce409d8066 0x4b4686819381fe 0x1d743b08bd513da 0x364c41b885903de))) (q (q (w 0x7be06184671422 0x1c82101c0ff1cdd 0x30c0f782030faa 0x17e45168a22865f) (w 0xbb435a86b10d7a 0xeac01988a1060e 0x7bc19785090f3a 0xadc04e80c31192)) (q (w 0x28b46cd432f8186 0xafc7ac892b1332 0x30c019832f106e 0xcbe464809d03de) (w 0x18060618967106d 0x2f5430082030259 0x30c0f7832f0eba 0x10d2197c09d1192))))) (q (q (q (q (w 0x143c40d46018996 0x3c4c00e87988c0b 0x343453081030202 0x1ed4380812d0266) (w 0x137c36e87830e0a 0x9a41128e948d1b 0x132c183830d0c6a 0x263c3b0827d0352)) (q (w 0x1c0c3858a290dba 0x81416f47218e0a 0x544112850b0a1e 0xc1c1868d0d14c2) (w 0x1e0c3ad87b50e02 0x216416fc4df0dba 0x22ec1dd88c11166 0xcbe04e88c9065e))) (q (q (w 0x2e3c09681931645 0x27943da879b0e1a 0x64e45d84d7053a 0x22cc5ab885b10b1) (w 0x2904401879b0ec6 0x113c3c8898f12f6 0x27943da8033117e 0xcbc45c88bb053a)) (q (w 0x343204ec8c9013a 0x200c4bd8859054a 0x29043b1898f0f6a 0xa743cd879113ca) (w 0x22fc46488b3089e 0xf0c0a942a58066 0x1e0c3da87010a9e 0x216426f82df0dba)))) (q (q (q (w 0x230445982a51422 0x14cc7ea42a59192 0x37ec08b82df9bd6 0xcbe45c845911da) (w 0xda210cc4d70431 0x232c54a8fd50a6e 0x3a43c081170432 0x135c58c80c301de)) (q (w 0x232415288bb065e 0x86446540ef813a 0x23245c880c3112a 0x116416f8a7c8433) (w 0x86445c809d024a 0xa965df80c28433 0xb7e0c981ef1171 0x354420b89011009))) (q (q (w 0xcbe3ad87b510b6 0xb7c34686dd073a 0x22cc251885909be 0xcba16fc8bb1182) (w 0x137c34686dd073e 0x23044598859065f 0xb7c7ea81ef07c2 0x64e0c988b91176)) (q (w 0x1c1439084db0db9 0x20dc10c819283df 0x27604e88c901de 0x391c7ea8cd3191d) (w 0x10541c040ef90f2 0xecc2988bf88327 0xda620c8ba285bf 0x4ca138c2710185))))))))) (q (q (q (q (q (q (q (q (w 0x428413e43818e42 0xc1c18682250352 0x19542658af6873f 0x1c8679c8a98882f) (w 0x232a3aac6bd1bbd 0x1f5645d8d0514ce 0x23123fdc2ed1825 0x1ed468647d58faa)) (q (w 0x232442c86a30dba 0xe240b280e09037 0x1a8c3ea875b061a 0x1b74464809d0432) (w 0x206c287832f106e 0x216445d88c11166 0x38646482190d46 0x20641c4841f0451))) (q (q (w 0x30c15f85ff0212 0x1efc64686748213 0x4b4382870d1326 0x42441b82030b12) (w 0x21643ea80e10186 0x232404e82190d46 0x38615e893a813b 0x42659c862f1675)) (q (w 0x14d2101c0f111c5 0xa2c0f3432f85fe 0x20145ad41e383c6 0xb24179441f8f36) (w 0x233c1868307048a 0x1a8e38e81510ec6 0x139420f871d02a5 0x6360c680c28fab)))) (q (q (q (w 0x30a149c2930185 0xa44061481b9306 0xade15b80c28523 0x30a079c0f30185) (w 0xa5c0614295852a 0x3de13b80f6852f 0x30a074c0e90185 0x3d406140ed81da)) (q (w 0xa2e14580c281eb 0x30a15ac2b50185 0xa14061426d84da 0xb8617080c2850b) (w 0x30a0cac1950185 0x67406141998332 0xb1613b82c4833b 0x30a0cfc277033d))) (q (q (w 0xb8c06142898512 0x21ee4e380c285c7 0x30a44acb7d0185 0x1e9406148a19772) (w 0x236e5c280c28f4b 0x30a471ca7b0185 0x303c06148ed94b6 0x24ae60b80c29203)) (q (w 0x30a49dcbad0185 0x3084061496795ce 0x25fe61e80c292d7 0x30a4c1cc230185) (w 0x1a7c06148a99152 0x26364dc80c28d3f 0x30a4cccd330185 0x2c0406149a59a32))))) (q (q (q (q (w 0x270672180c29373 0x30a4e3ce530185 0x9dc07d49eb9a2e 0x27c678380c281f7) (w 0x3c3a060c0c10185 0x3e6c06149f584ee 0x283e7f080c29413 0x30a137c26f0185)) (q (w 0x421406142d185a2 0x1fe13b807e9423 0xf2511c27718b1 0x32c061403d84ee) (w 0x280e50180c28197 0x3932516cdbb0185 0x9dc6884a3f84ee 0x29be69180c294b7))) (q (q (w 0x30a1e7c277079d 0x17c4061421f843e 0x29c66c180c28be3 0x8b216dc2db0185) (w 0x9dc23d422d84ee 0x29ce6c680c288f7 0x30a53dca830185 0x9dc3cb43238646)) (q (w 0x1e8e13b87a28f2f 0x30a541cea10185 0x2aa4061436d86da 0xb7616e80c2951b) (w 0x30a13bc2771cc5 0x1fec0614287850e 0x30e0f180c28ff7 0x78e4978033124d)))) (q (q (q (w 0x55a54cc76300c5 0x2d720abcf470d76 0x109423a485f90be 0x94c1078e8e884b) (w 0x17c431f8a7e841f 0xe441cd804f13d6 0x21dc247447594de 0x67407a803b0902)) (q (w 0x2472247ca6f120a 0x389c52c487796d6 0xf4440e4a5986c2 0x357c53c4aa98966) (w 0x2aa47224ab789be 0x206a55fc39706b6 0x3c4558481b856a 0x263c5ea80d89563))) (q (q (w 0x2ae406cc7590eba 0x13342888753172a 0x9fc3cc4ac589ba 0x32841778b7112c6) (w 0x33ac1838dc31b52 0x2b162888ac50f8a 0x1efc6358ed51959 0x1c0c3868ceb1366)) (q (w 0x25b256bcda91b86 0x23944ab4ae19cbe 0x131c5ae8ae095cb 0x25d468689730a92) (w 0x1ec43868ad70f7e 0x9fc481896101b2 0x2b5e316874881b3 0x38e514899301c5)))))) (q (q (q (q (q (w 0x2f84360847912d9 0xc1c186822505da 0x169c32880e30eb6 0x253432989750cae) (w 0x2e0c402867509be 0xc6a23cc62f04fa 0x10141c8847b0056 0xcd425a8d9108ba)) (q (w 0x26da202ca6d156a 0x13dc2788017204e 0x3b145d545a79c8a 0x116419a8a7f0726) (w 0x31c2128cd30a4a 0x391427b84f101be 0x273c71e85a78b4e 0x169e72285a71bea))) (q (q (w 0xb481b8fdd0019 0x132c5bb4651907a 0x19c43378f6309b6 0x4021483d8ca6) (w 0x37ac7ee8a1e8003 0x2a32021c4591e5a 0x149c2914a8d8232 0x28a44f287f68a47)) (q (w 0x2b860c18fa48fef 0x208c2208e711dcd 0x1d6c5ae88dd127a 0x6040cf82831452) (w 0x71c2c148239176 0x388c1418345037e 0x201430d830d1706 0x19d449e875b0f92)))) (q (q (q (w 0x19fc4a0885f0dba 0x2ab42bb85650b62 0x131c19a8033126e 0xd441141bf9246) (w 0x191c45d8033037e 0x19fe49183350f2e 0x2274003802d1db1 0xcd4019867f04ee)) (q (w 0x6fc23e467f9246 0xcd43238aad0c7e 0x2f9c45d41bf9246 0x23420dfc1bf1047) (w 0xe6c1cb822d07a2 0xcc37781dd1db2 0x248c19a867f0c9a 0x234c2b746ef837e))) (q (q (w 0x77431f839b072e 0x1bbc3cb87df08fa 0x248c19a864d037e 0x264c41e41bf9106) (w 0x1bbe3ac875b1366 0x19c433783cb0b6d 0x2b3c4f6817c8b6f 0x1f642db87ff1006)) (q (w 0x36a455c8cb90e86 0x1bc66a81830dde 0x24420bec59b0ca6 0x6542bb45b78cfe) (w 0x1adc17f89188ddf 0x246410886208f2f 0x1f7e58388648fb3 0x24fa41ecd051285))))) (q (q (q (q (w 0x370c73c489d8dda 0x250a468c3071b52 0x35b458748d39b0e 0x5ba48cce191c3a) (w 0x60c0c386330bae 0x1b72573c28304fa 0xfcc1094afd89be 0xcd42b7839707a6)) (q (w 0x38746b6845b0c7e 0x31a1e9c9191c32 0x29b427b8e8718ea 0x162c03c8ab5066a) (w 0x24661e983371c32 0x12e46ba813502b9 0x14c22580c70966 0x246453f83f300ae))) (q (q (w 0xf4419b8e190b16 0x1e41cb83d3156a 0xf4c19b8e190b16 0x162c03c839b066a) (w 0xf4c19b83351c32 0xe4403c831a8897 0x23c51f4b018736 0x387418d831f072e)) (q (w 0xcdc19a89011c32 0x4d42d54a3f87a6 0x12cc7088a7f0c9a 0x109c1e880130972) (w 0x387470c83371602 0xe5c1b183d3156a 0x4d619a844b00f2 0x25340b182ed0211)))) (q (q (q (w 0x14c09a897310e2 0x12cc25c84f500ae 0x28fc03c8013072e 0x10f455a83d11202) (w 0xf4c19b8b01084e 0x112c70e83351c32 0x284c2dd867a80f3 0x14443eb41098a06)) (q (w 0x191c4ba897310e2 0x4d630a861b0d5a 0x3cf40ee81d70559 0x6fc49f4135826a) (w 0x4d410b41bf88ce 0x37424f843d037e 0xac07b809114b6 0x12cc27a84b714fe))) (q (q (w 0x1104213810908b6 0xe5c1c883d1087a 0x42206ec079066a 0x38f419a8e0b0fea) (w 0x6fe2ab815c826b 0x3162b080c50c4d 0x21c01587a314fd 0x76c0cf41d7866a)) (q (w 0x40dc0c08a5483bb 0x85c29d89ca842f 0x12cc281903708ce 0x67a10bc5a7026a) (w 0x341432683a5097a 0x85c4a64337a06e 0xb419b897310e2 0x140c6a990370736))))))) (q (q (q (q (q (q (w 0xd8409a8f5f0966 0x4d606e83350b4e 0x85e1d58ba106e9 0x188c40285b10ce9) (w 0x67c14181db1706 0xe3c0eb83fd1dce 0x131c19a8ed906ea 0x25cc0c0813501ba)) (q (w 0x29fc5138dac83b7 0x273c084845b096e 0x37410b81db06ba 0x77431141db826a) (w 0xd41fe8ed91dce 0x16ec5ff807f19e2 0xcd40ed87f50e9a 0x4d449f807901ba))) (q (q (w 0xe347948974806b 0x2442d882410c3a 0x36c0df8627018a 0xff453f831b14b6) (w 0xe3c0eb83ff115a 0x35541ba89730c7e 0x3ebc55685771db2 0xcd470e80351806)) (q (w 0xd609a80dd00f2 0x22b42dd86c30c3d 0xdd41c783fd1bea 0x4d401a80331db2) (w 0x140a01ac33501ba 0x18fc03d8c45102e 0x8b453f874d04ee 0xcd401a800708f6)))) (q (q (q (w 0x28f407b403580f2 0x11f4242863f08ba 0xd603c8335006a 0x1ee00984271535) (w 0xe4423e843d0211 0xc6c1d683b1063a 0xcd401a8a6f1c3a 0x1ec2198e1e8123)) (q (w 0x284431f898c80f7 0xcd403d8090818b 0x16aa03dc035018a 0x29b41d9807902da) (w 0x15a470f84410972 0x387406283b71bf6 0xd423e84b314de 0x24603d845b066a))) (q (q (w 0x193430d828b0aed 0x2ecc74e40db8c8e 0x213c4a6882b01bb 0x36c048839711fa) (w 0x131c53f8a6d00f2 0x1104204845b08fa 0x31403d83b71c3e 0xcd401a8a6f1c3a)) (q (w 0x231c06e884e8123 0x186c327894d1056 0x2ab42b781950516 0x387c20484410122) (w 0xedc53f847d098e 0x31403d8a6d08b6 0xcd470e803514de 0x116c109403580f2))))) (q (q (q (q (w 0x12c158407b88ba 0x32a2025c395009a 0x6642bb409180ae 0x24402540c58b7e) (w 0x36e17b86ae8097 0x27f206ec4df10e1 0x1842084c98f1366 0x3a3c1f541358dfe)) (q (w 0x4cc385876116ba 0x25b403c884f00ba 0x166469e41bf806a 0xb740c088e512ae) (w 0x3adc4ba41d7909e 0x2694076858a83b7 0x11a20eec0351d4e 0x123a109c9570ad2))) (q (q (w 0xe4c27c89cf06be 0xcd401a8a6d084a 0x109423a4217837e 0xd419a8e1d14da) (w 0x164528847c845b 0x17c202cc33500ae 0x27ac4e38ed308ba 0xd419a8e1d00b2)) (q (w 0x9de6a781ce80b3 0x6fc19a8059072d 0xbdc0d08c7080b3 0x14445748975039a) (w 0x16645ae8d070eba 0x38444638957049e 0x241449f8181032a 0x11dc5418a731276)))) (q (q (q (w 0x3874321845d08b2 0x8b44a681bf066a 0x164263803512da 0x25d480a89e2839b) (w 0x9b45398d070a22 0x25b41278059098e 0x8b6116894d006a 0x8b449f8a3703b9)) (q (w 0xf6c57141cd839a 0x73446386ef04de 0x6fc01a833500b2 0x3d446a890480b3) (w 0x85414a82dd0186 0x30e1ed85cf1c5a 0xb7407a8d0f1209 0x7363428bff052a))) (q (q (w 0x1bbc55686410186 0x6fc01a8335032a 0x73454589728187 0x6fc01a896d066a) (w 0x16c406188c7098e 0x10a4245882a839b 0x75a0eec35f072a 0x231c214882b00d2)) (q (w 0x25b403c884f0186 0x19458f422d806a 0x9040eb8b9f00be 0x1664575882b0192) (w 0xd741ff843512ae 0x3441168395068a 0x24fc11081dd0be2 0x15ac2e78ea717fe)))))) (q (q (q (q (q (w 0x6740cc828b0512 0xcd470e81cd0302 0x213c481803512da 0x1640df896100f2) (w 0x231c10b894d098e 0x3461ed85b10186 0x67632082851559 0xfec1fe8f190da1)) (q (w 0x153c4be882a839b 0x7341ca84090852 0x16642638bff0d12 0x76a0e6c96d129a) (w 0x10a455486d31c12 0x1cdc4d987251056 0x10242a787bf0f66 0x25344ab8599098e))) (q (q (w 0x25d20ebc97312da 0xbb417b87590eca 0x25b41ba804b061a 0x93c456834512ae) (w 0x24fc0e681d7072a 0xa244ab8ea70b32 0x15a40c081990516 0x3442b785770c72)) (q (w 0x25b419a8e1d033a 0x6fc03c884f006a 0x30c463821700b2 0x14442e98e808097) (w 0x3463b08b5c8187 0x9da0cec49112d9 0x4043d880d113da 0x231c0ce812d0daa)))) (q (q (q (w 0x258448188711a86 0x24fc03c884f00b2 0xd44b6804b1c8a 0x16425a894c80b3) (w 0x12e0df8e1d0096 0xe6a02cc1a32085 0xcd44a68a6d084a 0x354a068c1bf006a)) (q (w 0x7ca0cec3931a82 0xe6c55f8d530da6 0x6fc01a833506c2 0x1a320e6c0d10a82) (w 0x7340ce41938326 0x25b419a8193127e 0x1e44278903006a 0x150402581bf12c2))) (q (q (w 0x21c4263897301a2 0x24fc2848f5e833b 0x26cc10980c31ee6 0x25d44388a790ff2) (w 0x25b419a84c7033a 0x30e4b980d1006a 0x213c481819310e1 0x3744b9896d12c2)) (q (w 0x24fc0258973006a 0x1e406880c31c8a 0x292c592848c8187 0x143c2ea8351131e) (w 0x381c1a28aae8327 0x263c3df854d0812 0x1c14381870d1452 0x67602580d1037e))))) (q (q (q (q (w 0x1c540a282c9060d 0x53c0a98dc50952 0x28a438089ed0eb6 0x7c00e82830e9e) (w 0x2584481819d0266 0x34442788710006 0x1e401a896d0096 0x7364e28150833b)) (q (w 0x8c14141d78a92 0x53e38b8a29029e 0x4cc00f801d14a5 0x58c0a1814f0e0a) (w 0x405454b82ff1d1a 0x12c03f80350036 0x19742848079109e 0x3440ce851112ea))) (q (q (w 0x2bc20cec8710186 0x39145ff835b14b6 0x6c0ce893f1d4e 0x12c0df8079066a) (w 0x31f4061419d8186 0xa0c5ae8de083b7 0x6a44388d4f172a 0x1cf40ce89611206)) (q (w 0x28a44ab803512da 0x1efc38587610e0a 0x1c0c4c783670e1a 0x1fc07f80d1025a) (w 0x1e442780c30096 0x29320eec1db127e 0x4cc5ae8e8f0206 0x6744818377025a)))) (q (q (q (w 0x76c49f8079109e 0x1c0c3ac803512da 0x84e84e8dc483e7 0x85e28885d30211) (w 0xa0c6a78da30315 0x93c1258a290f7e 0x4b42c487050e1a 0x7cc4c7836710e2)) (q (w 0x30c03f89570e7a 0x3440ce81db127e 0x1e442789610096 0x62e01a896d1206) (w 0x73626e81cd1a9d 0x64c689859900e1 0x75c2668c5f0752 0x5b405e81cd1e26))) (q (q (w 0x15044b0890310e2 0x40f40b18143109e 0x197454b82ff1d1a 0x34401a896d06ee) (w 0x30c025807f12ae 0x1e647b781f303ba 0x67408086d70dea 0x24fc0c581031206)) (q (w 0x2f603c884f03b6 0x1dfc7648aef0ec1 0x25d428881638ba6 0x4047b786e1017a) (w 0x7cc4d9818b0206 0x3440ce89611206 0x1fc4ab803512da 0x30c02581db127e)))))))) (q (q (q (q (q (q (w 0x25ea05ec079109e 0x407c1dd83a91376 0x317c2a687bf1706 0x392c0ce8e170dca) (w 0x30c025807f12ae 0x1e442789611206 0xd44b681db127e 0x62e05e850901a2)) (q (w 0x344c3df8e5900e1 0x381a038c54d0276 0x12341a280710812 0x58c4ba818b08aa) (w 0x25b40df896106ee 0x1b8437289b3006a 0x67470b86d70dea 0x255c4c78e4b1206))) (q (q (w 0x1424061804b00fe 0x3440ed893f017a 0x21c2038c079109e 0x6744b089030426) (w 0x25b403887b30e06 0x213c0ed893f006a 0x34405e850900f2 0x3fc13e82a480e3)) (q (w 0xbb43178b83042e 0x118c4eb87bf0f66 0x370205ec5d30a92 0x3752068c8190812) (w 0x18dc4fd413b8d82 0x2c4c22c85330a72 0x19dc30c416388b2 0x8641e688bc8317)))) (q (q (q (w 0x5120b1c163118e 0x544389827d01ae 0x3dec64b82ef1b96 0x233c54e880b0e02) (w 0x22cc46086dd0f06 0x22fc2e981631176 0x35e42c88c70066 0xc3413e86031e6d)) (q (w 0x1d8c5c180e30f96 0x2d9c408880b101a 0x174c329851706a2 0x9a464b827c833b) (w 0x35c0ce889903da 0x22cc46088591106 0x22fc2e981631176 0x2d2206bc8c70066))) (q (q (w 0x194c5c18c97100a 0xe0c5d78c30833b 0x1ec1a5847d0642 0x22dc41b88191776) (w 0x59c0b48409086e 0x3fbc2ae85591b7e 0x58c45d8033117e 0x231a03dc8c70d92)) (q (w 0x130c06b88c51bea 0x232a06bc8c70a82 0x22dc6d383f71d46 0xe2441b88191faa) (w 0x59c0b4888f084a 0x1ec2ae8559118a 0xc9c36284f9092a 0x22ec01988bf01ae))))) (q (q (q (q (w 0x27203dc8c702c6 0x1ec45e80d78fde 0x1d4c3bf41bf918e 0x1d643d9854d081e) (w 0x1d4c540877e839b 0x18b4176897b054a 0x2d9c34e80ff0c5e 0x7344c789b30212)) (q (w 0x174c05e84dd099a 0x22cc4608bc5118a 0x58c45d8033117e 0x1e7405ec8c7013a) (w 0x232c03d88bd02c6 0x1b0c690407b837e 0x1ee03d88588213 0x38c445e80bd10b1))) (q (q (w 0x1fbc465807b0a12 0x191c46340bd918e 0x15442a987c0837f 0x2f404e88bd037e) (w 0x23142f2807b118e 0x6fc35f86c91196 0x142405e809d117a 0x22fc0b188bb00f6)) (q (w 0x2cb203dc8c70066 0x3dcc40589931a96 0x1da205ec07b1172 0xbb45b3862b1496) (w 0x22ec2e9869d024a 0x9ec105860a82c7 0x58c6f641bf8496 0x18bc1768125054a)))) (q (q (q (w 0x231c2e98b670d3a 0x1ec45c80011176 0x31b441981cc83b7 0x1ec45c88b31182) (w 0x232471888c6839b 0x73445e41dd817a 0x203c4d989ed03ba 0x161a0e6c0bd03b6)) (q (w 0x6841a282831116 0x15dc158849d0302 0xcc4320863f0aca 0x4940778b090b8e) (w 0x174c30382ed1106 0x15e46a68e31117a 0x22ec46488c70bfe 0x1ec45c80bd0002))) (q (q (w 0x37d445e40bd839a 0x2f44628109013a 0x86445e40bd918e 0x110c2af40ef9bea) (w 0x14c42e38fd4839b 0x10042f389bf0a6e 0x1ec43c88c7013a 0x3f520edc0bd1196)) (q (w 0x15641a78e09199e 0x7762938df51302 0x231a0f9ca69118d 0x232c0ed88bd1be6) (w 0xbc47d340bd817a 0x2f605e878e83b7 0x1ed417687f70549 0x1d0c55d8b3d0ede)))))) (q (q (q (q (w 0x1ec45c88b31182 0x92c6418eec8417 0x22fc2e985970416 0x144c463820b824a) (w 0x2e2437483708427 0x8b617682308433 0x9be2e98a4b0eca 0x38ac40c81691fbd)) (q (w 0x8647ea826f0fc2 0xddc28483e107d2 0x9be45f85d30b2e 0x128c2ad8c8b0245) (w 0x121c284851902d2 0x81c39c87af117a 0x38ac30786091032 0x31fc3f641239182))) (q (q (w 0x174c3f08a4b045a 0x38ac0688122845b 0x84c45e826f045a 0x174c2cb80bd0a12) (w 0x2042091c78d117e 0x22fc2e986fb18fe 0x9146a4421385de 0x9be2e9859705e2)) (q (w 0x3443074277917e 0x142411682451c56 0x22f445f85d30b2e 0x1e34109812304ee) (w 0x42407740d1817a 0x15646678f0281df 0x3d9a084c63b0932 0x48e5bb86df07da)))) (q (q (w 0x34446280ef118d 0x197c6228ba881a3 0x15c2077c6390c76 0x14243bd42139976) (w 0x1424589422d817a 0x3b6c1474277817a 0xb40f5427b8672 0x15bc13d857319a6)) (w 0x117c6bd831d0672 0x22dc116827708c2 0x2f4284887901a2 0x1a3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8322211925),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(20,62871669742819887916654734),(23,114362699792517),(25,2040039),(26,16174981321),(30,9372085527150213128245),(32,1324083581899038729),(33,1139534415213011094),(34,13208337187768711176199),(35,56826647007791321735487001621160362056),(36,2072739),(37,136353737678900),(42,8523377657286786998407),(44,762603104534340582910374240262),(45,936832844864520327),(49,792320012706857735963286274114),(53,1117002668414541833),(56,16644743369),(60,14295834777),(61,14295564328),(63,1139537709519003701),(70,1148541614467752086),(72,109414159106183),(77,9408979024647776108616),(78,1135044006570106920),(83,15905980557),(84,62871669612198455084646532),(85,8523413693230765957263),(87,539804728798110070748749037703),(90,13221855373),(91,123708950913159),(92,1148538315932745878),(94,120957554114600),(96,10268745780),(97,138555109843145),(98,132504305901620),(99,131956026753228),(101,633901773380059437864664465460),(104,990910126796824616),(106,1531274456545288211),(107,1148554805452218408),(108,982999348172499781774869766169),(109,9445881521099196694690),(110,136347831246941),(111,1966243),(112,9187514498681872384153),(113,229256563884085),(114,138555176222816),(116,84122639949876),(118,117107988783156),(119,626473528865913797935939993750),(121,117108257234996),(122,117107988668468),(123,684629066775560245),(125,116558434312245),(126,15237582624165011775561),(131,3173137230899041058820),(132,5192918373956085552022920720212168),(135,1022627332334852472087108984872),(138,84122774044758),(142,23690354729),(145,519972560421526836289109555002274209972268),(151,10331077493571463618582),(154,500916249433725888358710319855722331242540),(157,1148550411231813822),(160,6789122479188067098737),(163,532377689335602946719101558809),(167,1878030183618002949),(170,1153060607929073883),(171,9408979020254428274903),(172,27985403957),(177,68629143578851117640854115830129672232),(183,762603103169222970812621963268),(184,1040449724912705683),(185,954875284611965093),(186,1139543211977056432),(187,9445818456959444263057),(190,172884213855163228780642862887087030738969),(191,138550814466100),(194,508960090381484073),(197,633902378470248618427038736594),(198,95119098552372),(201,124825760307802113252712527),(202,11342749748),(204,11611185204),(206,765085332285332760029490241602),(207,774711505958502453),(211,1324083581899038726),(212,175942530408493),(215,9298239993615932465205),(219,1139534965237276850),(221,1035923583082487942),(223,911216960371609822567739047981),(225,876630),(229,1139534415213011092),(230,9445818456959444811921),(231,67798660490777699302040510613112242205),(235,436900847075696666),(236,1139547060267884750),(237,1720444884227964975),(238,5192928283218981959186144268976168),(241,14227914836),(247,695760084921420339375214444597),(249,140748763897896),(251,1013429776416292997),(252,1153045214363558048),(254,140202162405542),(255,102266259734690),(257,1013427027905290373),(261,2776755872721039990511536506414970422717431848),(262,1207024624592855044),(263,563012083076472849),(264,105016045478050),(265,1062973770095018118),(267,124826276857168573766492182),(268,8486515704233505439944),(271,1062973770631782452),(272,15905955972),(273,13577312602188096593959),(275,1720550988039798831),(276,563003285104361501),(277,945896811412547764048678862926),(280,108207052178256419049242727),(285,8276094662233603991441755194736706),(286,127008761372807),(287,69827377741886),(292,111225787599515054718165033),(300,122060220711065),(304,1148557009375469775),(306,123709488152729),(310,1466420),(311,4685981958111477964847),(312,12013690932),(316,3394439627833014984716),(319,51682885181459),(323,76473265994280010949894196),(324,103916265316404),(326,1085469776657268881),(328,846777896961998900),(329,828760198978109492),(330,846774597487591476),(331,846777896022474804),(332,3547327),(333,53332153114677),(334,186923486994517),(335,1144051210724032608),(345,140204511453359),(346,12416393268),(347,16711622708),(351,101715093651496),(352,140754199715892),(354,1116994423688986677),(355,34156213156237184156172336),(357,155039394127890),(358,15975429841075831193626),(360,1148554254690189364),(362,194072191664211),(363,596755108650588329170550530184),(364,62127306252313),(365,1139508573870653492),(367,1148544363515273416),(368,139100906020916),(369,139100905906228),(370,1139532216055480348),(371,8032705750616561405194426137460765),(372,1711436586065551445),(373,80273342496881),(377,4649056922773817245740),(378,12819202210),(379,140200551743650),(380,119860593467525),(384,77379554490089513927573649),(385,1148550411231920273),(391,80273342496835),(394,188022797295683),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(401,138548733771828),(404,1139543211977121952),(405,1459208065542299652),(406,812186592599899355134134648836),(407,17181958363),(417,954875284611965060),(420,262474421489152474352848510994),(423,1153061706769506511),(425,38387564205347329960124464),(427,108203546837467422681391177),(428,54500457405776322641773450942004379652),(434,105015374389413),(436,106691873013579375486484548),(437,1139547610023682263),(438,7342632892738548441140),(439,963883583378350214),(440,1035941177416278150),(441,1035945575462789254),(445,4169401057655868694553),(446,1135023662652203101),(447,154489773064237),(448,20771337624602265345176693796805746696),(450,3579082725450735493145),(451,1148557009375371469),(452,92368641335345),(453,72544072572557129944342660),(454,69827377856560),(460,794803449715530752860239765528),(463,792374716341868812860834463797),(464,1878170382558535733),(466,76775681912113108325081253),(467,64987621964039613358063668),(468,15053020595190753755202),(474,118211393167513),(475,986377388634980484),(476,1085494518890553545),(486,15101255893),(487,7859236311740372279349),(491,636374026791797746632246788232),(495,1148541614467260563),(497,1040455772696813703),(499,108211478896886720404004943),(503,7933005284632488460420),(504,4685981958111276752969),(508,8302025738899525206166),(512,9408979025201693687970),(513,932349587209011350),(514,68010194880092555701321781),(518,31435650401716857226207240),(523,68725987065947),(527,237502900961365),(528,277323052425788736680382013444),(529,2271892347914856037619194541916176),(530,1080987620258488521),(546,3394583741921914757145),(547,9298239994171863146644),(562,1139542661952872654),(565,3991977687542609296293890848427492571015880708),(567,118211795402847),(572,9150148078140572213277),(573,83572884037685),(580,1013428127752880263),(587,4612235504314728464413),(595,136904298963105),(597,25502392427),(599,1040449725517078678),(600,124826092304153396034289690),(605,4649088471611044479025),(608,33854018585804027250196524),(609,1121488674648490024),(610,508967238280806448),(629,2211045119104011747347490360803356),(630,186922815889437),(631,2515281262251981731506388558430236),(640,138553499295956),(643,1585320401457192977),(653,465527215438950561632823577518010874216470),(654,311992929939422362203222278210),(656,9445881520549575532763),(657,9445881507353758130336),(666,140754602909886),(670,9408771827179080302737),(671,1144037465621446861),(675,279805582297442758076450619465),(682,983023526947101451548082380870),(691,1139543211977023664),(708,3221430294),(709,131951194325124),(710,107764019208325),(713,1144052860663316669),(714,3837161484502868197384),(719,138555176222744),(723,123709488275657),(724,123709488275609),(726,626473226450000462390811525308),(727,1144052860663316666),(731,75263528234126235849523253),(732,4575283464424686731308),(747,108203030288100962167283753),(749,841883855432555732500256227353),(752,990909025943068755),(755,1139528367697362984),(756,1148557009375387855),(759,1148544913740849359),(761,1085480223628624008),(762,7748766872050630666602952947908646),(763,9372026984761090752713),(764,1080995317645164718),(765,54504919637412299927881258994663759942),(766,1144045712428351662),(768,563003285842878534),(770,1585320400987480137),(774,990910129817297058),(777,990911779219087566),(792,3579091739247060000793),(805,140204444491960),(808,72846082635001760146702469),(816,68725181423645),(819,4685968444013859799123),(820,1144045712428294318),(822,114860939934234693262360653),(825,176478126571600),(828,11807303469802111541273),(830,77380661434356521609183406),(831,75263528382790103663804469),(832,3837283095438648614920),(839,2515281262251981731508037960089628),(845,12987079838376689000521),(847,9408979020803176939572),(848,229254349119573),(849,130870869115802265911525405),(850,1157563659545428159),(851,9408965491310919418006),(852,7140250064343108211449647875080232),(853,139104865665236),(874,15090697708023262289945),(876,89168609702059237343117318),(877,1878069769794920477),(878,229256563753013),(879,33853944816841031409844268),(880,1823994134176776196),(881,3318039),(883,136903425425432),(885,563003285104402461),(886,2039961),(888,38387564200843729929707537),(889,140754602934395),(891,14315015698960621871108),(892,3318029),(895,37480722203628425615786028),(896,3514653),(899,4160954376),(901,3514649),(902,3547417),(903,1085484621943611528),(905,3318043),(907,3416349),(909,999887088206897294),(910,3547421),(911,3252517),(912,4685936917166730846270),(913,1842034377115516977),(915,3252519),(917,1139534965237260435),(919,940931148534572090232270340162),(920,29140413784086),(921,3481897),(922,4612077878327770497053),(923,3547433),(925,14352044320389790793794),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(930,124807321944214),(932,563017030140936221),(933,563000536660877348),(936,136901949595795),(937,14942340130748496445506),(938,1148554810352066750),(939,80273342496875),(945,3547457),(946,124826276857169123924820030),(948,886430054901574911579768283234),(949,3318085),(952,26643054691),(955,12138466567739165966416),(956,3481929),(959,1819630179841876074),(960,756685010740740136),(961,235303877705781),(962,900800198816596040),(963,954843394345042004),(964,1134987379439861884),(965,923348437818286216),(966,15503523880),(969,4685981958661636530243),(970,563009332753899549),(971,140204713124078),(972,1787965337157812228),(976,1544804499565822014),(978,101165137297460),(980,940931148534558578333876600898),(981,68010010381126072934875289),(982,140203907670241),(989,9445881515600565166270),(990,1035908187637710950),(993,1008886589873487968),(994,1445725305884565583),(995,14056914437307206746182),(998,279808000370424893023302664236),(1001,309519165886895822622431715353),(1002,68725181227020),(1003,572025878663118877),(1004,633902378470253133023191474338),(1006,968362990125498500),(1007,102770058825416537277112373),(1011,3481969),(1012,9445818456958974943392),(1013,262466260059102798556430442500),(1015,17114833145),(1016,9445818456958035165357),(1017,1139534415078768788),(1018,139102919499972),(1019,229254349103157),(1021,136899465830452),(1022,7748727289405614060789395989651518),(1027,31435023117833409453539336),(1028,762603103169222970812622249990),(1034,1139548160853287132),(1037,104463873523764),(1038,136354073264332),(1039,1139543211977195725),(1041,136903559659560),(1042,9335137995815453892814),(1046,76170628670475435045912726),(1049,1585329197751640141),(1050,1335320),(1052,17114521813),(1053,548888),(1054,1121528812728729686),(1061,981897982155882520),(1066,140204713058492),(1067,9445881516149850865826),(1069,7708187255893969360900892949757981),(1071,563012082002731049),(1078,113260906021007),(1083,1261144248527691801),(1085,990909030103982132),(1086,886442145340362675290324615238),(1087,17181909161),(1088,562996686222655517),(1089,2039860),(1090,136349710737540),(1091,9335137995815655211208),(1092,118211795427461),(1094,1022608294704956338390071697430),(1095,1153060607123661005),(1097,15053034108739421585474),(1098,103366442385460),(1099,1153060609002791125),(1101,1153045214430617760),(1102,14362550358),(1103,1139547609150505044),(1104,136901815468084),(1105,9408979012007419895970),(1106,1035946125218201747),(1108,66498779121447266145042484),(1109,1148550411231764633),(1110,138553499295951),(1112,973058653721318497156032217154),(1114,1153054011731747021),(1121,1040455223410811033),(1126,126457260597391),(1127,68727060791341),(1128,792320012448531250890679009321),(1129,9187564033877646229590),(1131,314470925970277394524391735344),(1132,1135024217307185224),(1133,136900204724276),(1134,21475172369),(1135,4259615217133407014786686021479049996014141484),(1136,1148554259388358860),(1137,17181909044),(1138,1892404),(1140,9408668237791386419350),(1142,17114013748),(1144,945894393560867997995703713862),(1146,1040449725516685447),(1148,9445818456959444811983),(1149,1148554805452210216),(1154,136349240836228),(1156,136904298406024),(1158,116011228774550),(1164,1080987619922878617),(1173,968391031027605556),(1181,828760199582089268),(1188,1008926177124515936),(1199,76775681912113108056670382),(1201,1261055727171215367),(1203,1139514621251829812),(1205,77380661434328480975437876),(1212,12618036868861838114889),(1215,9408668234492180348980),(1216,9445881515601102069975),(1217,101166815035444),(1218,1720444885033271358),(1219,1540282755446382614),(1220,9335137992517187502225),(1221,3468379737509561810952),(1223,3383639),(1224,2810185),(1225,3416445),(1226,563012082338472009),(1227,1013430326977495200),(1228,140202162454580),(1229,1153045214564819104),(1230,382851052867067940),(1231,14093884496544566927422),(1232,1153061708313116883),(1233,1153060609606951132),(1235,31133049971391629963239446),(1236,1139547609150259284),(1237,423386197285609494),(1238,9445881522747390787746),(1239,186923151450197),(1240,122060220809369),(1241,3383679),(1242,111225344864155832655675433),(1243,1013428127551529110),(1244,101166076821556),(1245,20670210101),(1246,14631198875),(1247,1148557009912430812),(1248,990910129816936500),(1249,1531292599292960850),(1252,3800443658184346378262),(1253,139649050722388),(1254,414360306131902490),(1255,1117016417478811854),(1256,16980148387),(1257,1148557009912299708),(1258,4612122919274464075798),(1260,210562987049040),(1261,3449141),(1262,29140413784072),(1263,12654934865557425012774),(1264,140200081932438),(1265,140200082030742),(1266,3416405),(1267,77078245453459833968918681),(1268,139104396001476),(1269,7859209280796557885492),(1270,3514721),(1271,2892097),(1272,96217536315444),(1273,2629941),(1274,12685008949),(1275,3449173),(1276,3394583760615424368652),(1277,990911779084845262),(1279,120960709206164),(1280,1139527817807634633),(1281,77380587593326032367927348),(1282,122060220735623),(1283,9408852905719019782279),(1284,91269733990452),(1285,8892371069611067850902),(1286,108099036648620036),(1287,12617850932),(1290,69517404073944176476626992),(1291,1153060609002799292),(1292,226505905651792),(1293,262470492037476332793191841836),(1294,10920940906132227260433),(1295,119861063303365),(1296,140202162667673),(1297,105016045436981),(1298,112713432350856),(1300,3416373),(1301,9445872508950931939516),(1302,136353737285684),(1303,2793781),(1304,423386198627786759),(1305,3136315825087020679204),(1306,99139185689483229163495449),(1308,1139547608344952904),(1309,25703202864),(1312,3514709),(1313,140204713124024),(1314,9445818447611515347106),(1315,1117024113858846924),(1316,24093007913),(1317,3383655),(1319,1139543212849635536),(1320,116010826121366),(1323,229253879201845),(1324,72544072541028086879649945),(1325,684630166488514613),(1326,99136086532888357612363801),(1327,4686036006804967112752),(1328,1279091020159754252),(1329,138555176542260),(1330,554660008236449400930075508872),(1331,572025878663102551),(1332,17181909145),(1333,14698602649),(1334,123709756711113),(1336,132506319167540),(1337,959367887646138420),(1338,4612235508163019161636),(1339,563017029805056036),(1340,1711437685778554909),(1341,101166211055668),(1342,122060220833942),(1345,950360687451996212),(1346,1445725305683034165),(1347,8486470664937689784454),(1348,563003286044205141),(1350,118207768854580),(1351,32702493085679603648086193128502408789881203933228),(1352,1013423728363749521),(1353,20771337599841348607198328976205774877),(1354,140202431144086),(1355,140204511707358),(1356,1072094461585353678090488348738),(1358,69827377725502),(1359,1315075283132653581),(1360,8855391987228580683805),(1361,4169292949822187552793),(1362,29140413972516),(1363,628941247698974383220416757902),(1365,3514711),(1367,12618960106785448968245),(1368,120960574496901),(1369,1013430876867526816),(1371,4686035998008270258205),(1372,1819630179841818665),(1374,131955824976004),(1376,563017029469773853),(1377,139654687866904),(1378,2576128492271973256361501207535641),(1379,1148557009375166637),(1380,3449175),(1381,1017930077441392789),(1382,1724930340168548422),(1383,3449161),(1384,2892105),(1385,31435650392705809278091272),(1386,31435650401713008532832264),(1387,563003286044172317),(1388,1148557009174143191),(1389,8302025743298712887456),(1390,2150190453584585897409895756611588),(1391,1265559329550417942),(1392,89464532510094128935411720),(1394,16643833908),(1395,59489200073339399277038345881920020486),(1396,3449129),(1398,8523409190179820552345),(1401,7261734054629726982670368962789446),(1402,77380661380305078736748706),(1403,563017030140936284),(1404,563017030140919888),(1405,4868370109736605151514842136494226),(1406,1878069770600226845),(1407,11990861078954968186946),(1409,12618144956902162448454),(1410,89464347903039054343880729),(1411,12545173132139743846429),(1412,139103389196489),(1413,12581147876616525348872),(1416,309519165997544756919495245870),(1418,262474421489161483201370275844),(1420,68725651447861),(1421,572025878663061589),(1422,963839045506080821),(1424,3579091739247999860806),(1425,1585335794821480533),(1426,13208364209916567248966),(1427,89464680084040121072164881),(1429,414377899525873672),(1430,208915733127260),(1431,563009333559525456),(1432,9408807865323961450646),(1433,53332622934078),(1434,104465953792135),(1435,4612235516961729716306),(1436,563017030140674077),(1437,4161183794),(1438,1585329197751697481),(1439,1153054011731607725),(1440,116556621946973),(1441,1148555905367113890),(1442,68727664902192),(1443,1153045214564941969),(1445,68625127656797834895731043890813919302),(1446,3514697),(1448,99136086640974748803276808),(1449,572025877857714205),(1452,8338666980383270862933),(1454,21475762217),(1455,27917492232),(1456,8892267488468502978696),(1457,1387137825644060713),(1458,139104932053020),(1459,14093884496544566927454),(1462,1531292598487629853),(1463,15503769766),(1464,1783483730447679532),(1465,945824577910313307724025806892),(1466,9408979020803647176866),(1467,277331515939624790701357154348),(1468,68010010390135472353722500),(1469,122609976647877),(1471,4169401049959085973529),(1472,77380144799410672321093833),(1473,3547445),(1478,122414069741461539647537158),(1480,68725986992181),(1481,99135717629532080812924953),(1482,14610298737421724516418),(1483,124826276857168573095288894),(1484,208915598639187),(1485,1878069770600489028),(1486,117112150016197),(1490,1157565308677881968),(1491,633901773896662832674883518516),(1498,132506655056079),(1499,31133049971391631775309849),(1502,436899746758729736),(1505,1540300898059345987),(1506,16980582641),(1507,4169378538556072632345),(1509,314474552969070140199497277476),(1510,1771072099553976197128),(1511,684615868541739032),(1513,140203706245310),(1514,3449113),(1515,2629913),(1516,1148557009912471759),(1518,8523382168584002486419),(1519,423388948346871830),(1521,127006345150599),(1522,1148550411634614491),(1523,2039977),(1524,7748194942240954539450896461873196),(1525,124825428261900238379884582),(1526,279807698323500495343442247728),(1529,101167015649303),(1531,8191286718314249896081),(1533,1711436586065502237),(1534,77078282337941328869294242),(1535,1139547059999383758),(1536,828750302635278469),(1538,77380661380305077797257391),(1539,1153060609606951100),(1540,8855473099851636269140),(1541,8855401035659521876039),(1546,1080990367828746281),(1549,1148541614467629206),(1550,108202919607636519171989542),(1554,572017632124321840),(1555,4685981958111276548144),(1556,8043636198483594231950),(1557,62568921720526574835605640),(1559,1148541614467727510),(1560,153936527040529),(1561,7748766889279188731739014729359454),(1563,131951059410985),(1564,1585320400853246025),(1565,999900284091367574),(1567,572025877991956509),(1568,116558434312327),(1569,8892371094902989766861),(1570,132506319429833),(1571,132506654990534),(1572,959382179619610757),(1573,1720444885033402430),(1574,9445881516150320627874),(1575,29059702832),(1576,1139534964834541732),(1577,138004548583588),(1578,9335047913926496329892),(1579,1540300897656692758),(1581,8032705751221024315005589015511069),(1582,508960090515644457),(1584,138003139313814),(1585,1069618581506773910340428619824),(1586,1657386792460812336),(1587,2150116177182228783602249391816713),(1588,3023129),(1589,1585336894333083677),(1596,136354408882380),(1597,1117010919182401686),(1598,1139547059596730569),(1600,13208440776058102145091),(1602,1261048030589820950),(1604,25503432811),(1608,208915598639163),(1609,136353871487108),(1610,2271892346101135253292025345753104),(1612,118209849376915),(1613,436899746758729750),(1614,1148557009375445182),(1615,140754603188439),(1616,153934379556869),(1617,108211847831768195333365839),(1618,9408924972110761820336),(1619,12618036865012607426579),(1621,210015244607582),(1624,990910129817288852),(1625,99135754491495030974652441),(1628,21475876923),(1629,108312969494662),(1631,1040449725718405270),(1632,10367538570177045381128),(1633,14647043593583743614985),(1634,14094897809208564785231),(1635,138001461330070),(1636,118210252128422),(1637,118207567093831),(1638,136354543165644),(1640,29139474259976),(1641,8043748802220925706402),(1643,1819512527466668073),(1645,77380144848951916751347888),(1646,1117014767808692356),(1647,999917329072046230),(1648,1072113504565287500310502473736),(1649,4160954390),(1652,1445725307562344510),(1654,886432171444096440866301599782),(1655,1040449725382860936),(1656,1117025213370474697),(1658,1153060609002537147),(1660,9445881516149313994914),(1661,108202919607636519910301769),(1663,122408425186410819356295234),(1664,9408924972110023606472),(1666,17114800369),(1667,53332622934064),(1668,140202162454706),(1670,1585335794821480477),(1673,436900846270357512),(1674,16711122996),(1677,112713431916677),(1678,3121200),(1679,1040453574143320214),(1682,572010484829167645),(1683,436900847076155474),(1684,1080995317645164735),(1685,77380661434356521609445582),(1688,1720444885033402462),(1695,1117012568382750917),(1697,12416524340),(1699,1076486768202145926),(1702,1080990367829262441),(1703,1585329197751574557),(1704,1585320400316342301),(1708,1139534415078654100),(1709,123709488251033),(1710,132504910069924),(1712,1153060609606516909),(1713,210565000568924),(1714,4686035998008270110749),(1718,7785431311701242953865),(1720,69521167673658758919274630),(1722,101165338599559),(1723,14093884491596093440062),(1724,34156213156237184021954608),(1728,101165808427144),(1730,15839584420),(1732,309516143240291881925116239910),(1733,15839584452),(1735,118211795796118),(1739,139104932995256),(1740,12618036868861838041110),(1742,104465953898535),(1744,272378244514564324466885181462),(1746,120960709206212),(1748,175930383654953),(1749,118211795796103),(1751,120960574963845),(1756,4612068869479248314397),(1760,1013431976714698897),(1761,21475205161),(1762,1010265461698437987236542169117),(1763,572025877857550365),(1765,14093884491596093415511),(1766,9445881521099398504670),(1767,140202162692249),(1771,9445746389467654258838),(1772,140204578373782),(1773,22817710147),(1775,1153061708514320574),(1777,29058572338),(1779,9445746393866841620625),(1780,20605184100367327650158143197099343900),(1781,118211594543254),(1783,549493036112322610),(1784,117112082899092),(1785,17114800353),(1786,16712081633),(1787,123709353992340),(1788,1153061707440586897),(1791,139104396001444),(1792,1153061707440390294),(1793,118211594215559),(1794,1143976435209003075),(1796,77380661420845722727334094),(1799,120410818699412),(1801,138003609215111),(1802,123709488177287),(1806,14295834787),(1807,114362699776135),(1809,117111948648646),(1810,141574580437472461531079393268395602673689),(1812,1013431976714698905),(1813,13577312605488242302993),(1816,16980582625),(1817,2695489),(1818,13577312605488242360361),(1821,108207346826211459544408102),(1823,2576128491667288976621953020477446),(1824,8486502191235465855176),(1826,120960709206217),(1827,14698602646),(1832,8892344063958235422865),(1834,3800452665380647936007),(1835,124825649627337670323806215),(1836,29059063849),(1837,140199679279254),(1838,1139543211977179324),(1839,140204713058524),(1840,140204712902767),(1843,123707407409300),(1845,1139543211977179300),(1846,1117016417277452433),(1853,77380144848943670346965168),(1854,963883583378350223),(1858,67103426629303556386209934),(1860,1153061709319962828),(1861,77380587633858430155210914),(1863,21475762193),(1865,1148541614467629209),(1867,122060220809414),(1869,1148555359436914863),(1870,153934379556881),(1871,139104396042404),(1877,4685981958111478079561),(1878,130857387614409),(1879,15503491181),(1882,14094316844858177626215),(1885,1585335794821365789),(1887,1585320401322975249),(1889,118210252177586),(1891,1040455223679312073),(1893,1040449725517078681),(1894,2576128491667288936085707345477676),(1895,20670013493),(1896,17114833121),(1902,1787970838340345860),(1903,12876304794493026664514),(1904,108202698242201285311119367),(1909,32038674249289998237229062),(1911,1148541614467727558),(1912,37783101264017566357430308),(1913,122060220833990),(1914,262470492037476332790507159556),(1915,14899929235),(1916,118209849475135),(1921,8486484173537817460935),(1922,562997787881807901),(1924,14161494171),(1925,122060220833945),(1928,115460348701902382260281454),(1929,119687567288493311217205314),(1931,1153060607929049303),(1932,9408965508355497230498),(1933,123709488226505),(1934,968375086901149849),(1935,14093884498193834369086),(1936,132506319429828),(1937,99136086636478846428848196),(1938,436899746289098769),(1941,954875284611965077),(1942,1139534415213011140),(1943,1139534415213011077),(1945,123707407409288),(1948,124826276812127629019258942),(1949,2150190453584401461496005454520324),(1952,140754603163873),(1953,89464347903039054343864345),(1955,1148557008301646014),(1957,886468435344661454830715985993),(1958,314474552969101674194794111049),(1960,3221430280),(1962,76472601839432464497975458),(1963,115758705980227952252215369),(1966,1387238442770399285),(1968,169328750534692),(1969,14093884496543895789647),(1970,262463237744567271133242507268),(1971,210015244632123),(1975,15089828501747556081668),(1976,208915598770235),(1978,118207835963539),(1981,1819524075560099884),(1982,67103426737414140121596054),(1984,13208422760010325221414),(1985,124826276857169123925016614),(1986,1711436584052203597),(1988,1589824000480419869),(1989,108207052178212438181470291),(1991,8296352310013454361379438493581316),(1992,7707625168553632337382072375427101),(1993,4686036006804967112745),(1994,2150158273491089234898787252756484),(1998,12618144960200965808201),(2001,169328347815977),(2004,7305658333200229924999),(2006,119688268305299409180672066),(2007,139104395755684),(2008,3800421132487480254486),(2010,487302628465918862920328353238210247467012),(2011,118211795525765),(2013,703230943148113449829527584772),(2014,1144052860529279200),(2016,13577312604388730732585),(2017,131406069620886),(2018,732917934022454233872657055752),(2023,12101532537847171063878),(2025,9445818456958840709280),(2026,981897982156013608),(2027,111225344864159681416372293),(2028,1711436585461579821),(2029,8191336241416805433486),(2030,123709756727446),(2036,1143983581094977621),(2037,128452537793668148296753200),(2039,9187564039927511089359),(2040,1153060607996166317),(2041,186923151433747),(2043,1035942826683719814),(2047,32039854985043498058162180),(2050,314468810091802611547632033836),(2051,1076464776895651990),(2053,15827720793140509253657),(2055,1116962534965567573),(2058,16644235396),(2063,140204377366732),(2064,136347831214165),(2066,136345952165973),(2069,226505905635408),(2071,1927609368179474524),(2075,132504910110884),(2076,1148554259522642124),(2077,77077839584549018143350918),(2078,631424986754742959875395158166),(2080,136347831148597),(2081,93091199117336788429250566),(2091,7342632901535245418628),(2099,1153061707440390297),(2102,62127306121233),(2103,1116971880008982553),(2105,97868280283286),(2110,140204444106905),(2120,1117019159009239113),(2137,51177427995990032112914813648831365161),(2141,40135395975193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610751 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a0f5c09d118d 0x34446581eb0802 0x2f643c80bd0a12 0x232c3c686bf03b9) (w 0x231c05e88bd01a2 0x231c04e88fa817b 0x27603d80bd0bce 0x232c3298ac110b1)) (q (w 0x2f445d8001013a 0x1fe204ec07b1172 0x194c5fd87fb172e 0x1ec45c80011e0a) (w 0x3f6a05ec033117e 0x44c1328461119a 0x2f445d8a6b1ab6 0x2f60198859116e))) (q (q (w 0x7ca068cf050001 0x231405e88cb0d7e 0x148c7ea40bd9bea 0xcc35f89811336) (w 0x4bc6348e2a83bb 0x127c6f380ff1032 0x353445b8f031faa 0x22fc0ee88cb0ba6)) (q (w 0x266c2b088c50066 0xcc1d98218825f 0x1fe45258f8a83d7 0x23243298bfb16a6) (w 0x174c0f5812f0d8a 0x22fc42c81dd1196 0x3534462807b1172 0x1a8c20f412f8066)))) (q (q (q (w 0x22ec0008c3f03bb 0x216446088c5025e 0x20dc6fa807b1172 0x2f604e84c7017a) (w 0x4be04e85510c8d 0x27409784a70179 0x47c25040bd918e 0x19ac280412f88c2)) (q (w 0x7ce03d80bd013a 0x13fc1d5853b1a55 0x1ec01985ff1302 0x17ac3ec42198d6e) (w 0x231460385bb12ce 0x27443c86b70432 0x22ec464865d017a 0x1ec45c81f30002))) (q (q (w 0xbb464e4219918e 0x106418388c5045b 0x15242a7875b0a12 0x1ec45c8f890fee) (w 0x274263821910b2 0x232445b80bd117a 0x9bc105421983e6 0xcc45f85d31ece)) (q (w 0x22dc3d989b3118e 0x1ec45c80011176 0xe7c51786a88417 0x1d6c382850901c2) (w 0x1a6c6358c390a92 0x23040198f890fee 0x1ec45c88591166 0x22f404e84c7118e))))) (q (q (q (q (w 0x445d88b7017a 0x232c03d88b903e6 0x144c0b140e18432 0x2cf43d9820b1366) (w 0x27426388c51a9a 0x22e40f98001116e 0x22fc10c88cb00f6 0x2f445e88c70066)) (q (w 0x2f415b8d96817b 0x7cc46480e1118e 0x20cc3ad8062817b 0x23147c487f70a92) (w 0x22cc4608bc51106 0x140445c8859098e 0x231c03d8541013a 0x11cc1de85da81c3))) (q (q (w 0x7ce1f2872e82c7 0x38446580d7118d 0x3864c98b2c81af 0x2742638d6316cd) (w 0x130c3298033117e 0x22e400080d7118e 0x2c4459b420b80f6 0x202c4cf8f6705e2)) (q (w 0x27426388b30d42 0x174c0008653089e 0x145c28a8033117e 0x22e446384c30416) (w 0x2312105c0d700f6 0x22f4463820b1bea 0xadc463420b81ae 0x86432688c68433)))) (q (q (q (w 0x20b468d87808433 0x4945028ef70712 0x231446485511102 0x231c6fa8e310c8e) (w 0x1ec45c821910b2 0x22f410588bb013a 0x125a03dc0bd01ae 0x290423886350c5a)) (q (w 0x13ec515409d8f06 0x35e2968300817b 0x82e48e8d99127d 0x73210cc3290d55) (w 0x170431241cd8a12 0x19f44fa868a84cb 0x1b8455c426f8cba 0x2d7442642779942))) (q (q (w 0xecc1d7844884f7 0x48e0918be8850b 0xa2e5ca84230aa9 0x6d609381b520e5) (w 0x174c52589b30be9 0xa9613482cc851f 0x1ea166ceab1099 0x195417442dd941e)) (q (w 0x2b9c56e8ee085d3 0x18cc134826b030e 0xc062cd827d0506 0x149c15089a10935) (w 0x34a2193c6bf0c96 0x192c19382a11f86 0x2d041be42a18066 0x163c81d8590864f)))))) (q (q (q (q (q (w 0xd6e1b08eee866f 0x24fc4ba83f112ad 0x15c431c868886bb 0x2d7a1afc5bb0d86) (w 0x19466843678fee 0x13541958a3286eb 0x9ac06a84530ed6 0x17c1ba82771572)) (q (w 0x1d6c5208cd100de 0x1d3c385812d1452 0x65403d405f8506 0xb1c54c87ec81ab) (w 0x17a0cac24f1c6a 0x1d4c6128f7b0306 0x13240ca840f0a86 0x174c127859909aa))) (q (q (w 0xcae3338d2680bf 0x1d744f28bd50bb5 0x18e19580630eb6 0xcae6bc8415081e) (w 0x103c48880630cfd 0x24e46bc8419082a 0x1ec127859911de 0x24f42e9889d1086)) (q (w 0x18e0198937178a 0x166416384190b6d 0x1ec02f85d3049e 0xcc49b889d1086) (w 0x16da163c93911de 0x1f941e28acf14ba 0xb1c2a18e35032a 0x23bc49c806300be)))) (q (q (q (w 0x2274421807b0b32 0x24dc5e2893d0ba6 0x131c4df40638066 0x17442628d790b62) (w 0x16642db84190f2e 0x1ec1278033126e 0x18c4a18bc5127a 0x1c220cac64d056e)) (q (w 0x2a8c099857d1fd6 0x93c2cc806f16fe 0x2e0c4f287de858f 0x1d6a1bec7ed0fc6) (w 0x26fc2638b5d0fee 0x17442e480da8707 0xdf41c185b10c16 0x250c32e86b7032a))) (q (q (w 0x224432682b700c6 0x93c01989370b32 0x18e03d8bc5127a 0x2f9c0318e311269) (w 0x36e0b28bf680c7 0xa420cac1e900f5 0x9c414941e98c86 0x1744311429181d2)) (q (w 0xe0e08c89f086fb 0x43608681171209 0x4f402781e90939 0x10bc40e4117822e) (w 0x7a6038892e827b 0x1ea1c4c6e7125d 0x194c5fd407780ee 0xe4e26f8674871f))))) (q (q (q (q (w 0x4a0f2c1e500f5 0x25fa1cbc4fd09ea 0x25221d6c119056a 0x1d0a1d7c5390a66) (w 0xc1c18682ef048e 0x137c57c43b19b52 0x60417a8fc48777 0xf4613689b91276)) (q (w 0x31a05ec6c70179 0x27a2063c5310a6e 0xc7c2c585bb0426 0x162c6fa88a68427) (w 0x1b0432343d38632 0xaec30e81e087b7 0x194c5ac43e990fe 0xf4c3e1878709ae))) (q (q (w 0xc7c65d8dff0f12 0x5ec1f443eb8b16 0xc7c2c585710632 0x3414457417b9976) (w 0x1d5c175817d07d3 0x20d41e987c3061e 0x37fc3c480330f7a 0x1e1465d831f0b16)) (q (w 0x5ec03d83191c3a 0xc7c65d8dff14c6 0xfa20bdc58b0632 0xc642c5817b07d6) (w 0x1e244e8817b920a 0xc3e07b848085d7 0xbaa18cc43d0849 0x1afc29042eb802a)))) (q (q (q (w 0xebe29483ae87a7 0x39021f4c0331149 0x2c6c00043eb8066 0xfee1d58c4287db) (w 0x206bc16901ad 0xcc70443fd9582 0x109e5918000884b 0x111a214ca890001)) (q (w 0x16642eb4433806a 0xdb615a836c886b 0xe2a223c6c115e9 0x168436f438b81be) (w 0x112e0198a2c8893 0x2dda22fce1d1ea9 0x143c20644638b42 0x11a66c48000881b))) (q (q (w 0x3ba113c653044d 0xb0c03d40498092 0x96e12d807a81df 0x1ea0c7c18f00f5) (w 0xaec03d418d831a 0x97e12f807a8577 0x1ea12ac25500f5 0x23c03d40898112)) (q (w 0x20e041807a811f 0x1ea15cc2b900f5 0x6ac03d42c39a86 0x6b60d6807a8357) (w 0x1ea0d9c1b300f5 0x65c03d41918322 0x21e043807a832f 0x1ea0eac1d500f5))))))) (q (q (q (q (q (q (w 0x78403d41b18362 0x77e0ef807a83c3 0x6ea03dc1e700f5 0x6f40cf41bb837a) (w 0x79e0de8262833f 0x25a04ac1bd0129 0x6f41624097837a 0x98e2d088de837b)) (q (w 0x337a109c2130f11 0x86c0cf42c58a76 0x193223ac56f0ae6 0x75432640ef81de) (w 0x1bb448241d5920a 0x16c43ca801888ef 0x5ec3ee81790aee 0xaec32640198426))) (q (q (w 0xc7c0bd847502f3 0xaec324417b920a 0x123e0bd88e28917 0x7ec45081bb03a9) (w 0x1a942d785930552 0x5fc18e83b70c8a 0x9b415b848f0d7a 0x84c335831f0b16)) (q (w 0x5fe0bd89050066 0x75615c80831932 0x5fa0fdc2b91e39 0x77443842138362) (w 0x3fcc37041dd92c2 0x15dc1988c7a863f 0xede2bb83391926 0x1c14099803f020d)))) (q (q (q (w 0x27e2247c0d30fee 0x8400e82790c6a 0x276c5834279803e 0x123c0a8871913ee) (w 0x1fdc382813304f2 0x96c12a81fe891f 0x125626b86748923 0x772022c0450255)) (q (w 0x2dc2095c87109ca 0x248a0eecfa31dba 0xcec2bb449d8a52 0x1ac5a844a78b7a) (w 0x6ea254c91d1056 0x9c1ac44b3815a 0x329c58281d3034a 0x1bc1a58ac915d2))) (q (q (w 0x3a3a0e9cacf1726 0xd6641584a91c66 0xc61ee80310ae9 0xf766c08b3502fd) (w 0xab417686410ff9 0x6cc44680ff055e 0x212a254c9b3131e 0x4fa25ac4f109ee)) (q (w 0xbc0bf413f8112 0x15a42fb83f707c6 0x31121f1c3611d5a 0x15f457944b78c7e) (w 0x11640c544b98af6 0x12f61a0892a8317 0xdc2261cd711b1d 0x13161d58df108f6))))) (q (q (q (q (w 0xe82264cdaf14b5 0xcd45ae875b1452 0x244c0bc8d051296 0xe843f7894e8743) (w 0x14240d08cec89ab 0x292c4d98c331e22 0x36c04a44f18ba6 0xe940cf40959892)) (q (w 0x3b2c0d98a50874b 0x124227fc2b90232 0xae40fd807b04e6 0x140619885f283f7) (w 0x26cc6bb8ccb0ec9 0x1466341887a8a07 0x148682b8dab02fd 0x148e07a8fb711b5))) (q (q (w 0x3df2299ca3b0d31 0xce455e83af1c8e 0x140c3ac45378662 0x130e22c84c28a73) (w 0x6ea0eac1b303a9 0x47c64c82ab046a 0xd9403d411f84ea 0x7fa03dc2af055a)) (q (w 0x9cc15782358356 0x6521b2c8e905ee 0x9d4109455384b6 0x672109c9e313c2) (w 0x3544dc45558ba6 0x15ae376894c8abf 0x2dba2bac3cb0891 0x1ec0f2457b8366)))) (q (q (q (w 0xaa410881e080f7 0xbc42ef8c4a8afb 0xd5456f89628b0f 0x61c2ca43558206) (w 0x3d9c56e406580ca 0xc143ac89b3051e 0x174c2cc824f1ef6 0x1c2c3ad8276851f)) (q (w 0xa3c7d1874f1452 0x93c2cc80650dc2 0xc161f98e7a851f 0xbaa1f9ccdb0941) (w 0x652175c00b0022 0x6b402681ff031a 0x128601a8920835b 0x5fa182c30507e5))) (q (q (w 0x360068013002e 0x5ca009c4fb09e6 0x12442b78dff02ea 0x285c4d182d30c72) (w 0x5e2dd866b05d6 0x2a320b9c52511f1 0x4c4d6417586da 0xe601c819e85a7)) (q (w 0xbae2df825b0c51 0x2ff21b6c0d50aed 0xfce2f18ca5167e 0x314a049c02b0125) (w 0x66e2e5819b067e 0x12ca0d6c1ad03c1 0x6442b8433f8162 0x20c0bd44b38b92)))))) (q (q (q (q (q (w 0x86c0ca407780ee 0x1364434417b842a 0x86e13a8076842b 0x3a608580e90f49) (w 0x42e29d82ff2079 0xb0c0d8812714f5 0x13ce4b582dc824f 0x15c629d82ff0f75)) (q (w 0x37e16180df09e5 0x1262279c7230751 0x1acc31d8e131a8e 0x4446ec44998d62) (w 0x162e0b3852f13ce 0x322c7c1a11839 0x17040064591903e 0x165621b82ea8b27))) (q (q (w 0x4ec29ac5350019 0x440bf45a18d82 0x32005c0150016 0x461da8113152a) (w 0x15c200ac3191565 0x6342a945718da6 0x2c0ba8e92831b 0x2c175844682eb)) (q (w 0x2e644e145ab8d82 0x16be26b89e51326 0x77e153821103bd 0x1ea153c56b1089) (w 0x6cc08c82b903aa 0xc720eac569047a 0x306c0fb846100aa 0x156763836106b6)))) (q (q (q (w 0x320fbc8871cbd 0xfcc2f7823d886e 0x1b042938dcd0c72 0x1aec169431d97ca) (w 0x15c03d42d38a4e 0x15a45b78337009e 0x401c78c404f8366 0x6202bc1f105fa)) (q (w 0x6604080751dee 0x584663833f10d9 0xbfc092810b1662 0xac411c81ba80eb) (w 0x6ea040c0910d6a 0x190c040410b846e 0xcde61b830c846f 0x30bc60d863b0101))) (q (q (w 0x26c411b849e86b7 0x3f0c16942378232 0x10542dc42d395b2 0x11861908a58886f) (w 0x263c4bc81931bd1 0xf7660083dc8b6f 0x331c085c0510215 0x16f6088816113ce)) (q (w 0x327a2e0c9e51bb5 0x12dc51045c98d72 0x46440d40118022 0xf1e1e38448896f) (w 0x1b0413081550b21 0x198c00641558a4e 0x149c360813b0d62 0x2e6c64883c68277))))) (q (q (q (q (w 0x9864c984d7092a 0x1b045f288b50019 0x45c1d343c78bc6 0x45e4e080f30d06) (w 0x2dd41d3c4f50019 0x3dc224ac3870bd2 0xc720f6c1ed08c6 0x22241c5431d8016)) (q (w 0x11de078847689eb 0x24ca2c8c035107d 0x104446845cb9fd2 0x2d8c22445cf8a1a) (w 0xaec15c884e8baf 0x80413982348bc7 0x3ffa11ac2ab055e 0x28a452b8283004e))) (q (q (w 0x1d8c5c181a88bcb 0x28a43b0839e8bcf 0x3eba1cfc7050e16 0x295c14183210302) (w 0xc1c3ad85eb9452 0x20446628ca28bdf 0x23822f8c7bf0fa2 0x17ce0058b75070e)) (q (w 0x15322fac3fb1039 0x287a1b4c41906d2 0x11f46498e471bd6 0x19e22fbc4591b5e) (w 0x181e3b1870d1706 0x9a466184f31ea1 0x3eea304cb9504d6 0x4b45c686f901a6)))) (q (q (q (w 0x1c3438e85e70efe 0x1efc03080670ec6 0x1064836854d1a26 0x17de2fb892e8c2b) (w 0x424430cc0711239 0x21c426c85f68c37 0x14c42c945f7898e 0x2c2f489bf0802)) (q (w 0x9bc2e68a228a63 0x10044e986b7018e 0x31e0058033137e 0x31a137c1790bed) (w 0x391426140c78a62 0x3692200ca5b08f6 0x14c6005847b8c1a 0x8d47bd4593898e))) (q (q (w 0xc9a11ac00b05da 0x9cc15545cd8a62 0x17de00582f503fe 0x17322facbb50be9) (w 0x9da2e6c4c70cd6 0x235a13bc7630e1a 0x18362cd824f0832 0x3a7c3b08b5d12d9)) (q (w 0x334409981810e16 0x32fa30ec91d00de 0x4a430e89ff0992 0x17c446844c988b2) (w 0x1c342f9876112ea 0xb1c099896d0e16 0x258448e806f0b36 0x13244ab80711206)))))))) (q (q (q (q (q (q (q (w 0x131c43884dd099a 0x13262e6897304de 0x13262649025125d 0x184471a85d50dfd) (w 0x1d7c51487e71f46 0x93c20c8b5d0eb6 0x2dec4d8461d8b36 0x24bc22c847d08b2)) (q (w 0x1326264884f098e 0x28a43f38fa30269 0x4d6127875b0ebe 0x4d43f385d51c69) (w 0x132230fc5990ebe 0x8540f144c9a04a 0x132401984c70a62 0x37fc01c856e842b))) (q (q (w 0xe62dd89a30c72 0x1374266861d11b1 0x25bc49888731b4a 0x2482298c4c7120e) (w 0x13346d2861d066a 0x172c485897109ba 0x42ca2b7c4c710ea 0x103c2a181db1ece)) (q (w 0x1d6c30f89b31452 0x1374266830d0eb2 0x24b46048863049e 0x15bc2c9892911d6) (w 0x9bc2638531018e 0x85426480330b9a 0x14c63768830899b 0x21bc063887500be)))) (q (q (q (w 0x1364193885d10d6 0x9bc26384cd08ce 0x24c202fc2150992 0x36bc200421588f6) (w 0x9be019845913fe 0x131c0058bc50429 0x85602f84c90b9a 0xc9a01cc6c30071)) (q (w 0x17c10a8467178a 0x2e040f5405f8992 0x109210ac23d0d92 0x156418c834f0212) (w 0x42635f83d30a4e 0x102471a8e590fd9 0x2f5c46e423d8ab2 0x3c08f43279d3a))) (q (q (w 0x14ec03a400f8066 0x47e674830680eb 0xd3e21684390019 0x422200c7cd1f69) (w 0x9bc4d441098066 0x1274118442581ca 0x1d6460482ed1496 0x93c5ae893314be)) (q (w 0x37d449681090b32 0x24940bc8033090e 0x78e137842503c6 0x170c34386391fe1) (w 0x140a212c6c30072 0x295c7b381dd05e2 0x1d6c07f89b31452 0x19485d85890eb2))))) (q (q (q (q (w 0x16641278b5d0ba6 0x25444a384251296 0x17da212c033128a 0x1d1415784b30356) (w 0x31c2128178885b 0x211427184e501ca 0x3a2a063c4c710ce 0x190c7fb8091036a)) (q (w 0x126c24f83190c76 0xcc29481250ab2 0x394005836b0d8a 0x8c20dac0c7098e) (w 0x174c17685291492 0x37d443785991f26 0xdae272803310d2 0x4242ac8fef0429))) (q (q (w 0x21d2084c6bf0a4e 0x4240da84e506d6 0x392063c4c7018e 0x31c0bc41099c62) (w 0x1bb402f84c703c6 0xc2c5eb8876818f 0x13941e6892e836b 0x21c40f1c05f129a)) (q (w 0x5cc0064215818e 0x5ce363881f1e2e 0x5cc10ac21512e5 0x31c02f894d0a52) (w 0x21dc427436b898e 0x138c30f8956884b 0x5449784a31d8e 0x156c20484250b4e)))) (q (q (q (w 0x17c4a685291206 0x2d743ae8bd5098e 0x31c438836b12da 0xc9c41581690cd6) (w 0x31c427805f129a 0x247210ac0c7042a 0x156c00a8e6d20de 0x21c018803a884b)) (q (w 0x24741f78cd30666 0x2f541418c310302 0x3a3c3ad875d1452 0x18fc21281691056) (w 0x3bdc24f849b1fba 0x213c1e680fb024a 0x17c4a6800b0a52 0xdac4b68215098e))) (q (q (w 0x14a40b94031818e 0x4fe0b5813e842b 0xdae2948f0b125d 0x4d43f385d91c55) (w 0xae45ae859d0ebe 0x39b448e87ab1056 0x156c00a8adb0812 0x3f74005890302ce)) (q (w 0x138c08c849f12da 0x854294836b09a2 0xc443884c70cd6 0x5602f80c7129a) (w 0x21c400a81e312e5 0x2c4514015818e 0x234558810c826b 0x4d44b984e5125e)))))) (q (q (q (q (q (w 0x21c4018801512ea 0x131c02f80c7129a 0x102c4ec8f62802b 0x147c29286128063) (w 0x16c42b28bec80bf 0xd1401685770ae6 0xb619c802f0736 0xd22017c10d1bd5)) (q (w 0x54a046c45308a2 0x104420d873b0dee 0x2be428685130e3a 0x29e432987d7100a) (w 0xb240698c66818f 0xc3464d8133044a 0x43618381a902a2 0x1c345c1871d10e2))) (q (q (w 0x4d659e87bf0ec6 0x253448e896d0832 0x78e00a89611206 0x9e43cd8b8302dd) (w 0x176c1258245007e 0x103c186812d0266 0x20cc2a7875b0e0a 0x1c44978f890fee)) (q (w 0x213c4818961002a 0x213c0f1887112da 0x2ffc2f941e3929a 0x354480243458bd2) (w 0x1efc0d483070a92 0x1c2c3868a290ec2 0x34c4e643498e0a 0xfc033810704d6)))) (q (q (q (w 0xdae1a4812d0266 0x25cc2a485090929 0x1c143868afd0f7e 0x1e0a212c00b002a) (w 0x12540a889730e02 0x121c083853b01a6 0x19c0058903002a 0x10940968133007e)) (q (w 0x54243836b12ea 0x8b2069c90312c2 0x15242f789750a12 0x258400a848706d6) (w 0x2e444b98f891206 0x213c43880d3125e 0x34e48e81e3129a 0x1efc2a481f30a9d))) (q (q (w 0x1c2c38689930ec2 0x14243eb41078e0a 0x49463e8a7d12e6 0x29f438788e083e7) (w 0x4b409980ff00ba 0x7ce0f98975084a 0x9e45c185e702dd 0x4cc3cd8225007e)) (q (w 0x58c183830d025a 0x153c3ad870507ca 0x24bc7c487f70a92 0x240c4b0801503e6) (w 0x213c0f180d310e2 0x1c14096403f929a 0x173a069c7f7091e 0x2bdc402840b0ec6))))) (q (q (q (q (w 0x78e3298b2d15f2 0x3a5c321810b0561 0x3f74006410b919a 0x2c0ff41f3936e) (w 0x8b60058b4283ff 0x259a13cc00b05ed 0x2c18d42f78016 0xdae0058ba68637)) (q (w 0x27aa212c00b19a5 0x2c57644398016 0xbd600582f488a3 0x280a229c00b1415) (w 0x2c16b447b8016 0x123e0058a4485af 0x35b224ac00b17b9 0x2c5ba449d8016))) (q (q (w 0x84600582108967 0x415a264c00b1899 0x2c14644cd8016 0x13460058b78851b) (w 0x215a223c00b088d 0x2c45444d98016 0x1016005840489c7 0x33e21f7c00b07dd)) (q (w 0x2c1d6451f8016 0xf4600583d0875b 0x1482292c00b0a6d 0x2c0fd45218016) (w 0x77e00581de83f7 0x6b2248c00b0921 0x2c1f941ad8016 0x14de005857c87e7)))) (q (q (q (w 0x1521b2c00b06c9 0x2c02b40558016 0xb4e00582d280af 0x24ba005c00b0d3d) (w 0x296c02145598cc2 0xc7a021c1cb1e5e 0x92c122816f145e 0x1fdc3ad877f061a)) (q (w 0x92c16989748497 0x4cc07f806100ce 0x24bc3fb8705025a 0x240c4b080150086) (w 0x213c4b6891d007e 0x83400182ca8087 0x1c7c54f8a7708f2 0x1d045b886f90e26))) (q (q (w 0xc3418382450592 0x1d6c0a881531d1e 0x1e0c36e88cf0e02 0x258400a804312e6) (w 0x24ba001c87112da 0x17c0b940439632 0x97c415405f89f2 0x1c142158c310c52)) (q (w 0x24bc00b85eb03b2 0xfc36385bb00be 0xe001891d109e 0x10c00bc3cd007d) (w 0xe00a800312e6 0x24bc43b87f70e09 0x213c0018015002e 0x15dc21f80a68007))))))) (q (q (q (q (q (q (w 0xce40cb803b0736 0x18fc66e4017810e 0x324c0f985291612 0x55a02fc03f0006) (w 0x17a02ac97500aa 0xc2d380fb002e 0xf243f5405f807e 0x5440a982c9004a)) (q (w 0x9143ad8701060e 0x27436d878304a6 0x25844b688cf1102 0x40dc268402592e6) (w 0x543298a770302 0x21e01f8003087a 0x5c04385ab12e9 0x9421e897301f6))) (q (q (w 0x169c497887100be 0x5e0018015007e 0xf8c0ee843512ad 0x11c43198f750792) (w 0x3b3c14181430046 0x5440a989bb04fa 0x292c38b8a2913ca 0x1a445ae87590eb6)) (q (w 0x3ec00b837712c2 0x169c497887112da 0x15400a803f0006 0x169c4978871004a) (w 0x15600a803f0006 0x293c1198f1b0bf9 0x17e21e85670772 0xfc001805502aa)))) (q (q (q (w 0xbb41338ec2810f 0x543298a9d092e 0xfc00185a7125e 0x25cc4388017037a) (w 0xce42c64017810e 0x281477b87f102fe 0x1b042938003088e 0xfc02a801712ea)) (q (w 0x391c23289fa8007 0x11f200bc4591bd6 0x12540bf403f96f6 0x21e085816080ab) (w 0x1f8203bc0eb00ed 0xae400140a789e2 0x3ec278902a81f7 0x106400180150226))) (q (q (w 0x24ba07dd09112ae 0x153a0aac0031b9e 0x540aa81579f12 0x25d44b6894d0832) (w 0x25b44a6891d01f6 0x106400a818510e2 0x3ee4a6896d123a 0x3ec0aac1d50005)) (q (w 0x152c28484f482e7 0x55c3b0892f13da 0x3ec0b9824f061a 0xc00a891d0832) (w 0x3ee4a6887112da 0x17dc0bd81910aed 0x207403d81ab0662 0x23c08c83b51c8e))))) (q (q (q (q (w 0x5ce07d80030572 0xbb43b4863304f9 0xc08c85d30a06 0x18ec11b417b9496) (w 0x25d429d82ff1442 0x1d643ad8a2902f6 0x5cc1278599061a 0x5ce001896d12ae)) (q (w 0x23c5128c7904b1 0x11820bdc3610006 0x14242a584710812 0x32fc68f844d125e) (w 0x46476589e513da 0x5ec5ae875b0ec2 0x544a680fb02e6 0x183a07dc96d0006))) (q (q (w 0x25d2053c5d3014e 0x42444ab80a70b16 0x4fc415841d04a6 0x247400182b90232) (w 0xa053c0fb12da 0xae4228413f8b52 0x29e07d8003014e 0x3f740b38e85010d)) (q (w 0x9644668ef70232 0x3ec05380030a52 0x171c17c8f5c82e7 0x18fc186875b1452) (w 0x93c29489b10716 0x3f74461800d12da 0x24bc01280030232 0x5cc012c015027e)))) (q (q (q (w 0x29e07d8871014e 0xc29481d91c51 0x14240b3899a827f 0x194c3fc89b316ce) (w 0x4fc4b986cb071e 0x4fe001896d0d22 0x10c4617849d0735 0x281c1ef817f0666)) (q (w 0x4fc4ba811903e6 0x26dc2d3892f12ae 0xc08c81f30862 0x4fc01284fe827f) (w 0x21c400180fb014e 0x17d44448054804b 0x9402ac45911ea 0x3ee6e78974814f))) (q (q (w 0x8540ec81670fd1 0xfa09fc0250d8e 0x30a201fc459072e 0xbb44158cc902ca) (w 0x2adc6b2841b1c8e 0x14c7018871123a 0xfc4b985091b1e 0x3c2c08c84591bd6)) (q (w 0xc07d8003150e 0x257c1a1403f929a 0x6440ca85770106 0x10b417d82f504b6) (w 0x173a029c5bb0572 0x55c2a4869b0eb6 0x31a07dcf890fee 0x1f543a582090046)))))) (q (q (q (q (q (w 0x25d407d805312e6 0x2474497890312c2 0xc01281190b92 0x21c401f894d002a) (w 0x31e330897280a7 0x21c401f892f00a6 0x14e001813f007f 0xfa02ac055125d)) (q (w 0x3ec02a413f82aa 0x2584481801512ea 0x2534438891d004a 0x156001813f007e) (w 0x9402a834503ed 0x29c01f4055807e 0x1544b985590006 0x1561e6803f90e2))) (q (q (w 0x1544978053018d 0x230c0ec405390e2 0xc01f8025042a 0x6046ae40a780a6) (w 0x207404e8a770642 0x1544618fdd125e 0x9400a86530232 0x14c001803f10e2)) (q (w 0x25d202ac0a712e6 0xfc0298055063a 0x96c311403f804a 0x6ac2fb85fd0b8a) (w 0x44c04782b903f6 0x2141d24053876a 0x20740298501206e 0x44c1da8e4719e2)))) (q (q (q (w 0x14e001803f004a 0xc01f80110049 0x1274677401180a6 0x44c72384af19e2) (w 0x9401f801102e2 0x1c7408640038006 0x34c43040119706 0x21ba012c83f11ce)) (q (w 0x93c195403f81a6 0x156092808680a7 0x102c042cbd70b9d 0x11ca043c6310266) (w 0x2c9423640a79616 0x1c1438189e51496 0x31e595813306f2 0x1de4236808d1965))) (q (q (w 0x29c382870913ca 0x47459e408d80de 0x31c04640a7925a 0x31e0378366811b) (w 0x19cc13d40a7814e 0x246c5e38860821b 0x5e40014113921e 0x4762f1864c8233)) (q (w 0x1ed407f846f0a91 0xe1209fc6dd025a 0x1adc0c541558832 0x1bc043814682af) (w 0x25c422c895d11fe 0x21c16f8156810f 0x5540538033182a 0x29e0838132810f))))) (q (q (q (q (w 0x5544b788ff00de 0x49400b4087810e 0x213420c810c802f 0xc00a8119010e) (w 0x5c029890e810f 0x239c41f80150ba6 0x21c48d8915122e 0xc0198119182a)) (q (w 0xb7c0ab8112802f 0xcc00a80171242 0x464043883f0006 0x247c42f891a802f) (w 0x540438119002e 0x22b429d83ea802f 0x2492043c00304de 0x2dec187410d9632))) (q (q (w 0x29f41f484c3000e 0x44e22c8033024a 0x60c6408b830601 0x19c453b87c9100a) (w 0xa0aac6530dba 0x2f1c43441718226 0xd9c4964173924e 0x4640b8806f05b2)) (q (w 0x2340994171802a 0xe645ae408d80de 0x127c781856102d2 0x14a411e84fb024a) (w 0x21140f58c150d8a 0x211c08c80170ba6 0x5ee42680030066 0x214c0bd815501c9)))) (q (q (q (w 0x5c44248847109a 0x46460a8017002a 0x16e20aac0030066 0x182c1e18633086a) (w 0x54c13e8fa31c6a 0x1c5c51487e71ece 0x1d6c3af8a4b1366 0x93c2e98b5d0eb2)) (q (w 0x3054335886102e3 0x248448d8033122a 0x55400a80030232 0xbb4294823082f7) (w 0x247c36e8a5f0f92 0x24842e9824f02f6 0x55448989151236 0x46460a8017002a))) (q (q (w 0x24920aac0030066 0xcc16f8157018e 0x5540438157908a 0xc00b80150232) (w 0x540ab80e5021a 0x55408c80170006 0x1afc1508498810f 0x244a086c0330a4e)) (q (w 0x5c0aa810d010e 0xcc43440178006 0x43629c830a810f 0x5e00186ed002d) (w 0x117c21283f51de5 0xcd472287f508ca 0x211a0aac4591402 0x8c20abc03302e6))))))))) (q (q (q (q (q (q (q (q (w 0x174c52589b31d6a 0x38d421b860a82e7 0x1d643a387e10352 0xbb417782f102e6) (w 0x174c2cc824f0a66 0x27b41d8823a82f7 0x1da43e887cf0ec6 0x43417681858d26)) (q (w 0x4940bd862b0cb2 0x93c2e9859911d6 0x16643c980528317 0x14e335818b0ba6) (w 0x174c31586590309 0x93c2cc810d05da 0x14c41d812502f6 0x1b3c0aa866b02ae))) (q (q (w 0x150424381c30c8e 0x23fc243803e80a7 0x191c3678155125a 0x54029884d0a82) (w 0xfe00180170232 0x5544998bc710e9 0x214c2a086470d9e 0x46400a803f12e2)) (q (w 0x219a01fc003002e 0x1b144a2859902e2 0x14e32380330cd6 0x14c0728d1d1659) (w 0xc08c8015049e 0x641cd4053807e 0x20a42948525087e 0x39436e875b11ba)))) (q (q (q (w 0x252c2d3892d1c62 0x5c08c801500a6 0x25da00bc03f0006 0x25444b88e3110be) (w 0xc00a803f002e 0x2f1c43940178232 0x6bc42f81af1262 0x6632386b71072)) (q (w 0x1adc4a5885f01c9 0x6600c86471be6 0x191c35b885f0b3d 0x46400b8019109a) (w 0xc3768003002a 0x256c0f18958802f 0x214099401991ee 0xfe205806f0c62))) (q (q (w 0x121c0e1890712ee 0x2bdc34a87c680a7 0x2a745968313062e 0x2162cd81e30ca6) (w 0x2144858107027d 0x642cd814700a6 0x70c5e284590066 0xf3c0064019890e)) (q (w 0x130c7238deb0122 0x2a7409282ed1b1e 0xcc00c8921123e 0x660bc8bc508b2) (w 0x29f46c784c5075d 0xcc22c8019024a 0x1bc01f8bbc8033 0x1c142e088ea807f))))) (q (q (q (q (w 0x14e0378133007e 0x1bc02983671265 0x121c00c81c302f2 0x14c012890e80a7) (w 0x244a012c019090e 0x946fa8925018e 0x20c200cc1790032 0x2114089884101f6)) (q (w 0x20ec424883f10a6 0x666fa81790032 0x62012cdf51249 0x6600b8003002a) (w 0x14e4938b9112b1 0xc00b8d050031 0x21658c80248033 0x241c49880d310e5))) (q (q (w 0x31e01a8bc5090e 0x7140e386330089 0x91c53b827d1012 0x1c345c18a4b061a) (w 0x20143fc82f10ec6 0x23ac5968653153a 0x5e40638b911266 0x121c0e1803300a6)) (q (w 0x212022c035178a 0x5402280e5006a 0xc00b8019178a 0x61c1e481dc808b) (w 0xa0c767809d02a6 0xd442081791062 0x201438e8b831092 0x19c43fc89b30b0e)))) (q (q (q (w 0x2f1442888530ca6 0x1141bb8033108e 0xc00b8019002a 0x1bb400b80031a0a) (w 0x163c5a540038006 0x561a585d31496 0x5e151833f02c1 0xf2c1df87771f9d)) (q (w 0x145c76f84e88033 0xd2c1f88019094a 0x2584481891d1d56 0x1c42e9893f0002) (w 0x1fc35589570c36 0x25d4001893f12e6 0x14e304827c808b 0x1d4c02989f30efd))) (q (q (w 0x216273887080a7 0x21402984d310e1 0x213c48e89611206 0x2164b68975008a) (w 0x3e3a063c66b0185 0x3dec2f281890f3e 0xa0c279826b14be 0x113c2aa8ecf04fa)) (q (w 0x11a069c3a90ea6 0x20ac3cf8b470a12 0x113c4b0820f01c6 0x2e444a68003127e) (w 0x28ec1314047925e 0x3dec6f7826909e6 0x34c02385b50ee2 0x13842678fad0ea6)))))) (q (q (q (q (q (w 0xddc063892f089e 0x131c4b08903010a 0x25d433586cb0ca6 0x1144278003127e) (w 0xd1c557404792da 0x216001893f123a 0xa0c24680271f29 0x24bc227898714ae)) (q (w 0x203456480850186 0x145c0ce8d311016 0x11c1ce83a30bb2 0x258448180450cd6) (w 0x24fc4ba896d109e 0x145c02940278006 0x25b4427891d07e2 0x24fc4b9807f12ae))) (q (q (w 0x240c4b089750006 0x1f847eb8f22808b 0x104c3e78a4b169a 0x69c38586d8808f) (w 0x9f408181010e9e 0xc49f89031f62 0xbc459d4085909e 0x1fc4ab891d010a)) (q (w 0x1f92042c003127e 0x2141278e3503a6 0x11c2c2857f0c66 0x448180450826) (w 0x1aac30d834b0ba6 0x25cc03f8957123a 0x24fc427896d12ea 0x33346e040458006)))) (q (q (q (w 0x1aac0388044808f 0x1862022c00312e6 0x255c022851507e2 0x25b44b9807f0d56) (w 0x116001893f12ea 0x27dc06389af125d 0x216001893f0ffe 0x3f44b0890300a5)) (q (w 0x25b4596891d0ff2 0x14e4ba8003127e 0x2cb440281b30c0d 0x16747e040c392ea) (w 0x14c2d984130186 0x2cb440087e712da 0x158a029c91d12ea 0x3fc1768403139e))) (q (q (w 0x315c73689850286 0x128c28a84550962 0x2cf44a6816900a6 0x1b2c329891d0086) (w 0x1fe44d9898f0cd6 0x3a3c415880313da 0x2cb4402896d0ec6 0x10e001893f12ea)) (q (w 0x18cc0de81bf1dd5 0x547b38e57183a 0x42444ab85d306ae 0x25b44b0891d0086) (w 0x20043f38a4b1706 0x1d8c3fc89b3044e 0x1140138b2d100a 0xc49f8975109e))))) (q (q (q (q (w 0x9c0228b2d010a 0x604757401592ea 0x106406e8ef1165e 0x1fc4b9896d123a) (w 0x24bc0388003127e 0x255c03f89731722 0x1eca013c003127e 0x3c4c6e28729021e)) (q (w 0x19c6618f6f0dc2 0x137408181010d02 0xd2c1bd84191f62 0x13bc2e880188087) (w 0x1424285850f152e 0x1ecc1e285b68033 0x10c00c854d06d2 0x186c23389611206))) (q (q (w 0x24fc1a584190af2 0x4d44b9865d0006 0x25b420c89611206 0x7bc0964019923a) (w 0x3c4c6618380808b 0x1efc3198de280a7 0x404029854d1c4a 0xdec00c8995008a)) (q (w 0x2584481891d0832 0x25b430d8003127e 0x103c50c40198af2 0x1c400c40858326) (w 0x6414d892e8033 0x213c001893f004e 0x9a425d4019802a 0x25843988ce30b12)))) (q (q (q (w 0x213c00a869112da 0x6f46ce8aa2804f 0x2b41b7857b049e 0x20ac0b48a9102c2) (w 0xc427896d20da 0x5429782ff123a 0x9c07f8019129a 0x24fa013c07112ae)) (q (w 0x30e48e80031f62 0x273c331834f0ab5 0x14bc0b48a91207a 0x5417f80c301fe) (w 0x24fc48e834b06b2 0xc01385790c36 0x644a6884f12da 0x4104000401580e2))) (q (q (w 0x54013c92f0033 0x11aa00ac003127e 0x18cc0c381831496 0x30c44ee8cd10e06) (w 0x160a061c59b00de 0x18cc3e48b8300b2 0x13b46dc87f70f36 0x166000844f09ca)) (q (w 0x291a063c035125d 0x225c3108629111e 0x263c4dd897881a7 0x37638287031452) (w 0x1ecc2f38f7b1e71 0x2e346618c5b0f7e 0x40c28880dd0266 0x3a2206ecfb10202))))))) (q (q (q (q (q (q (w 0x25d407dc6b9070e 0x240c35580dd01fb 0x213c48e801512c2 0xb9a087c003127e) (w 0x2bf409987b51986 0x404087897303de 0x24fc4b089031f62 0x43e4278003123a)) (q (w 0x3dbc03381ef0265 0xc426d83a91356 0xc6329851114ce 0x2534087c10f10e1) (w 0x20143d4411392ae 0x181475d86070a16 0x1d6c3da81b31a1a 0x247448184df15fa))) (q (q (w 0x24fc03f8973109e 0x253408988710006 0x46634786308227 0x4647ce82770f4d) (w 0x28c44c58ad50202 0x10341a580010a22 0x255a08cc06f0b36 0x24fc4b9807f021e)) (q (w 0x41a087c94d0006 0x1bc64288070a86 0x29e26f80a6820f 0x44c037810f10e2) (w 0x240c427894d123a 0x1b840a2814e821f 0x3dec28a82ef0e26 0x1d8476881a912ea)))) (q (q (q (w 0x404382870b1452 0x3ec461887070206 0x255c48e89611206 0x20ac035893f00fe) (w 0x1aac27c85091312 0x213c00a810f0006 0x2aba089c97310e2 0x1c143818a29131e)) (q (w 0x17f41328ccc826b 0x35c12f898916c2 0x20ac02e81690886 0x3b4409a8c310266) (w 0x1b1c35584f9109e 0x255c1a58015021e 0xc49f897300fe 0x4ca06bc113123a))) (q (q (w 0x213c001893f026a 0x44c06b806f026b 0x25cc03f89570696 0x213c001891d127e) (w 0x89c0d48a9280ff 0x264c28a8517165a 0x1c2c3b087031366 0x35e3828a291d9e)) (q (w 0x132417f85950b41 0x240c06b89750d82 0x1424087801512c2 0x1fc001893f10e2) (w 0x1e0c38081528227 0x145428b8b9509ce 0xbfc05185a0827f 0x4fc4ba86c10992))))) (q (q (q (q (w 0x97c66180cf0132 0x40402e81690886 0x30c409681331056 0x544b089030226) (w 0x21c4284810f123a 0x1fc4278003127e 0x224c10387428133 0x19bc2c38cb9061a)) (q (w 0x264c4d98761165a 0x194c38287030e16 0x21c406b81328227 0xc49f89611206) (w 0x247404c806f00fe 0x13ac33740d7909e 0x314a09fc653165a 0x1de42df8957146a))) (q (q (w 0x1c2426487ad1e82 0x24fc66881330302 0x26403785090006 0x25d4360884f123a) (w 0x266087801501ae 0x114c4ba820116e5 0x4d40d987ad068e 0x9f44bc862f12ae)) (q (w 0x28a44c789b31376 0x4cc07f87050e06 0x542ff893f1356 0x43c4278003123a) (w 0x6a42ba40d78132 0x28a436e80e30ec2 0x4d609987050e16 0x61c0a3c2ef1ec9)))) (q (q (q (w 0x9fc518811f2176 0x24744b0890319a2 0x24fc06b8099109e 0x53e03f86530006) (w 0x47c17882ef0269 0x3fc70041358ca6 0x213c001893f1356 0x1b0406b81bd0132)) (q (w 0x43c00a814f12ea 0x34c42d8837c81af 0x179c40288110cde 0x9fc08f86e11ef6) (w 0x18404c89611206 0x97c087844300ce 0x35c037801500d6 0xc49f884f123a))) (q (q (w 0x37e2030c07f0ca6 0x213c06b806b0886 0x5403089750d82 0xd43554061821e) (w 0x19e03080150006 0x1ae09985e50e09 0x3dbc00f80211339 0x113c035839f025a)) (q (w 0x7e58c84e10752 0x540308661018d 0x56438806712e6 0x8655383ff1cf9) (w 0x18674d86390155 0x183c2fd85d515fd 0x19b42eb40678c22 0x1fe43a387b30cde)))))) (q (q (q (q (q (w 0x151416a854680d7 0x52450f407f8832 0x2ae56686968133 0x35e1a5859b15a9) (w 0x12a2087c59b17d5 0x15343d98c5d0572 0xc2a0a4c4190a22 0x53e329824f19d2)) (q (w 0x25b4755814912ad 0x24fc48e8975002a 0x144439041498006 0xab410d807a82ab) (w 0x11da03dc2b90366 0x4dc056815781d6 0x10240b28089019a 0x141c2a682411056))) (q (q (w 0x3ce43ac87b30612 0x22648e89750a22 0xbb408882b90859 0x44403d89570112) (w 0x34943eb892f12e6 0xc49f89750a22 0x1ee43880150572 0x226036841b01ad)) (q (w 0x14fc25f813d0151 0x2414056816102b6 0x2a60b280eb01e2 0x1b8c0c38cd71549) (w 0x18d422b8105141a 0x2fac1058979034a 0x540948961131e 0x554177859b0a22)))) (q (q (q (w 0xc49f891d00f6 0x18141d440cd92ea 0x1ecc1d88d5118d6 0x27bc46e40d78eb2) (w 0x56411540eb8a0e 0x1cfc46887db0eb6 0x14446a88c6b0c0a 0x123209ec0d71366)) (q (w 0x2e0c821834d0bc2 0x2ffc054898f1b52 0x44418382ed1856 0x1efc3b1830d0482) (w 0x17fc06b80cd027a 0x59448189610292 0x247403d80eb1056 0x25cc692892f002a))) (q (q (w 0x25d428885410fae 0x3ea20acc003127e 0x264241415b8372 0x5fc22e827501ce) (w 0x30ac5ff815902b6 0x1f5c4b9892f0152 0xc3412089571a4a 0x1d8c18382ed0042)) (q (w 0x35c066813d0f7e 0x240c4b081490bfe 0x3ac41581650222 0x24fc288891d00f6) (w 0xc2a0801512ea 0x287c395817e8133 0x16ec6c58569188e 0x8404c807d00e6))))) (q (q (q (q (w 0x1efc3b1830705da 0x3ac4158165027a 0x44406b80cd12ae 0x34943eb892f12e6) (w 0x144400a89611206 0xc49f891d12ea 0x1ec0a485ff0a82 0x34940f4402190e2)) (q (w 0x84001893f12ea 0xa643df402190e2 0x131c5ff8ebf1bbe 0x2b1a039c6b90966) (w 0x52c0ff40298052 0x5840af881d0162 0x377a03dc16501b6 0x131c5ff8b3305da))) (q (q (w 0x1ae41c3901f0966 0x2cc12e80288133 0x2ffc0b2851f085e 0xe1c03984b31056) (w 0x2bea014c92f0d72 0x18f41b28a970aa6 0xbfc155827504e6 0xae44f081ab0366)) (q (w 0xcf401d40738222 0x11a4052892f01e2 0x255c0398509203e 0x6840d98083031e) (w 0xae44f0821306ca 0x39844da403b8222 0x1d7c11487e712e6 0x1ce20c8b5d049e)))) (q (q (q (w 0x28421d83d7152d 0x2c4264807b045a 0xbfc088816502c2 0x185c5e9407b80fa) (w 0x27c0a680cf065e 0x1f403d81f504ba 0x4440b2815f0012 0x340400b400985fe)) (q (w 0x5fc13a89e31cb6 0x14f40b080ad0012 0x137c792882b02ca 0x1cc4b6802912e6) (w 0xec068811105fe 0x24fc48e80150042 0x91c17940098006 0x2ccc6838657044a))) (q (q (w 0x2644b984df0e92 0x242848c5d12da 0x258401d80d1125e 0x24740108691002a) (w 0x4242004c003127e 0x864b6891d009e 0xa626f8ad71641 0x1ed4112824704c1)) (q (w 0x135c2138b331a0e 0x24438403b8002 0xc49f802700e2 0x158c44d8d3e8013) (w 0x2464497402783f2 0x1ce272809c80e3 0x59c73380771b01 0x253449780778572)))))))) (q (q (q (q (q (q (w 0x255a03dc0150012 0x847ec8675151e 0x25d45258803009e 0x195432b87911482) (w 0xff45b68b530c56 0x5415c890309ca 0x448e844f12da 0x21c4001893f00f6)) (q (w 0xae40478f328043 0x54004894d0042 0x2403b894c8043 0x403c000404f802a) (w 0x24fc027892f00ef 0x1b04833404f8006 0x244a6804f12ea 0x8601080150572))) (q (q (w 0x383c78480951039 0x52027c13902be 0x1ee004894d02ce 0x2ac42b2832108e9) (w 0x292c5678cfb1e46 0x102471a87e10fca 0xd742e985090ab6 0x167449f803d12ae)) (q (w 0x54004894d0042 0x24bc4ba800300f6 0x243203ec91d12da 0x55c23e81b905da) (w 0x1424242835d029e 0x25cc365855d004e 0x244a6802100fa 0x25d4001807b002a)))) (q (q (q (w 0x9e48e896d125e 0x2cb46eb8c4f1009 0x273c27c89730d96 0x244a68027098e) (w 0x25d403d8021049e 0x54088896d125e 0x2f8c14289bc804f 0x383c736407d815a)) (q (w 0xfe403e81570176 0x59c0af81610ab6 0x1994027407d8222 0x13dc05b86a702ae) (w 0x584030807d139e 0x44429782ff0b7a 0x9c010800302ce 0x24bc004894d002a))) (q (q (w 0x66001893f0032 0x48a013c19f0aed 0x2cb457084d309ce 0x26cc4c98ae90b0e) (w 0xe343ac875b0eba 0x25cc329824d11ba 0x240c068892f0652 0x17fc004894d12c2)) (q (w 0x166c001893f0032 0x21c44ba895700f6 0x20ac48e802100da 0x28c1ec8026809f) (w 0x840ab805b0442 0x6422180470406 0x37dc004894d002a 0x640278443008e))))) (q (q (q (q (w 0x312a013c009129a 0xbb44d984070ba2 0x2a4405987f906e6 0x273c59680b70a5a) (w 0x25cc0888027098e 0x24fc068892f0652 0x21c44ba807b0006 0x253400c804f0886)) (q (w 0x98a013c0150012 0x3d84100844905e2 0x2ac46c28181033e 0x2cb426384d309ce) (w 0x24bc4d98a291326 0x3443ac875b0b62 0x20ac12688dd071a 0x17fc01080151206))) (q (q (w 0xf44b986530032 0x25d4001893f0012 0x265c1fd8046809f 0x64068892f0886) (w 0x13c0b58003127e 0x244a68871004e 0xa94260405b802a 0x312c1008143044e)) (q (w 0xbd40ae87631366 0x2cc40287f905da 0x2cb41f0852d1522 0x44402d84c7139e) (w 0x13c0b580d1125e 0x15e401e89730ca6 0xc49f8975004e 0x17fc004894d002a)))) (q (q (q (w 0x5ba013c8710032 0x60c0c381a50346 0x28a45748a1d03a2 0x240c186875b0eba) (w 0x2474036859b12c2 0x1aaa01ec021049a 0xf44ab404f89f2 0x16e07d86aa807b)) (q (w 0x1b047e9903902ed 0x14bc43e406182d6 0x272431987c901fe 0x24bc27287350fee) (w 0x166c01e882b00c2 0x5449f89570696 0x2474004894d0042 0x9c02d897310e2))) (q (q (w 0x373201ec0030032 0x1b04295842b07e6 0x244a68019007a 0x244a683c7004e) (w 0x6601e8019004e 0x1b2c013c9190d55 0xc0b3855d007b 0x244a680150032)) (q (w 0x10c401e856280b7 0x640018167199a 0x16c004894d002a 0x20143b188dc807b) (w 0x13c4b986530ce2 0x84001803d098e 0x20ac4ba8009129a 0x1d6c36d80c6807b)))))) (q (q (q (w 0x8644b9824d061a 0x64010800302ce 0x20ac004894d002a 0x9a01ec871007a) (w 0x244a680190006 0xc841cd4027802a 0x1e0c5208471009f 0x2464497844f09ca)) (q (w 0x24fc438802712e6 0x244a6843f0006 0x6400a803d0116 0x1cc1908e50804f) (w 0x44416b89cf125e 0x21c4013821912e6 0x5ac00c808b0006 0x54004894d007a))) (q (q (w 0x16c280804680b7 0x9c00c808b087e 0x54004894d007a 0x25cc4408070804f) (w 0x641bb81670136 0x9c004894d002a 0x20ac010896d04a2 0x13c039402190e2)) (q (w 0x10fc4388919125e 0x5ac04d89730116 0xddc013894d0042 0x22ac00a80090032) (w 0x244a680150032 0x9804e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8322211925),(1,1761333),(2,1805979735667294212),(4,2031669),(5,1148557009375387700),(6,14631420108),(7,1121514517064474665),(8,4828546943436668739453934621246829103019171865),(9,139103322218702),(11,569519520464859544133446017065),(15,20771337592412801935429804280315813913),(18,1121528812594266196),(20,4612122919274128392221),(22,515043809772496720318817951792),(23,9150553449942435963012),(24,172884213733461341704850207277022378893337),(25,2040039),(26,16174981321),(28,76473745654662470675374121),(29,4132507573357680173097),(31,314468810091789099099482300441),(32,1324083581899038729),(33,1260136400722607958986837379773423189779259417),(34,2535563674878206218888140948709398),(36,76473819441639867912102038),(37,136353737678900),(41,1393940871747516498951741343574481127803658258),(42,69521425950593788385951785),(43,9408965499556854096022),(44,144297005627726728850032801125157212233734),(47,9372085532656429359305),(49,139104932773974),(50,3837161484502868107269),(51,2256078886312796880064359934389262872076377081645701283888),(53,560806112347872026632378566714546637357097),(58,9408920467960707153961),(59,136347965382741),(60,14295834777),(63,309519165776215362030210310217),(64,5172633488472244526774694624542761),(66,34155991790804700014239823),(67,16710942748),(68,31133418946813199529615377),(70,2231327531125884000889918827339801),(72,109414159106183),(73,7379382258550462029958),(75,7379382251952721133609),(83,4612122903877072920584),(85,38387896273766103323918406),(87,539804728798110070748749037703),(90,13221855373),(91,123708950913159),(92,1148538315932745878),(94,1139543211977056444),(96,10268745780),(97,2150190455700648902679054847778833),(98,132504305901620),(101,633901773380059437864664465460),(104,47834460495901),(105,77380587624862778792779952),(106,11073388584),(107,8356667225514579981247368875286557),(108,982999348172499781774869766169),(110,21103644623548494313389134762993754137),(111,9445881522748597370920),(112,229256698241116),(113,229256563884085),(114,138555176222816),(116,101165338615860),(118,117107988783156),(119,16711360552),(121,117108257234996),(122,117107988668468),(123,684629066775560245),(126,1139547061341560958),(131,20771297044927172590965619626489356310),(132,136904298168416),(133,569519521387264314457046769705),(134,532359556296931025462311239728),(135,124825391327875845083963430),(137,695760690085319935588718723138),(138,84122774044758),(139,77682818931132251730288692),(140,172884047579961868590255350782452834730009),(142,16710434840),(143,69827176415294),(147,118206560108584),(149,1116961985209966677),(151,122060220711059),(154,38388006963237742553800712),(157,9408924968811555815614),(159,63140905975320217622819765365561114652),(160,6789122479188067098737),(163,2576128482901691178553171251347460),(170,4685936918815998287934),(171,117108257235078),(177,841883855432555732500457570329),(183,762603103169222970812621963268),(185,1022603459222863165624916181095),(186,1148541614467260468),(188,2039848),(190,172884213855163228780642862887087030738969),(191,9798992004),(198,8892159400976323084328),(204,11611185204),(205,138002468020357),(213,11745419304),(214,56221839806623085169639464),(216,11208286248),(218,9150485814573493723161),(219,1139534965237276850),(221,1035923583015108649),(223,911216960371609822567739047981),(225,876630),(229,1139534415213011092),(230,9445818456959309979743),(231,67798660490777699302040510613112242205),(233,69952732903821922914033695318264324121),(235,436900847075696666),(237,1720444884227964975),(239,57733181584610906826932264),(240,828759099600830504),(242,828753601908244520),(243,1080961229026328617),(246,940872212921228005448501182523),(249,1013428127350202518),(254,140202162405542),(255,12483674284),(264,12819341489),(265,1148519070116642856),(267,124826276857168573766492182),(271,1062973770631782452),(273,13577312602188096593959),(275,1720550988039823407),(282,122108296858506441968312360),(287,69827377741886),(292,111225787599515054718165033),(298,132503030849576),(310,1466420),(312,12013690932),(316,17114325164),(319,51682885181459),(323,76473265994280010949894196),(324,103916265316404),(325,29962032551311633023828754033677628698882195603472),(326,132503634845841),(327,21103786607845172724670469152786497542),(328,828752501658509364),(329,828760198978109492),(330,846774597487591476),(331,846777896022474804),(333,53332153114677),(334,186923486994517),(335,1144051210724032608),(339,15033171992),(345,140204511453359),(346,12416393268),(347,16711622708),(349,16711622696),(351,101715093651496),(352,140754199715892),(353,12415565864),(354,1148536116775272598),(355,4169428084751191056409),(358,594257162724064806676216750104),(360,1148554254690189364),(364,62127306252313),(365,1139508573870653492),(366,12616892456),(368,139100906020916),(369,139100905906228),(370,1139532216055480348),(372,208915598630997),(373,1153054009718054952),(377,4649056922773817245740),(378,1564844),(379,139100905914420),(384,59489200073339399240009749745679826985),(385,1148550411231920273),(386,5192893616968319584908098972024982),(394,188022797295683),(396,123709689569481),(397,109411205955716),(401,138548733771828),(403,2751668241),(406,812186592599899355134134648836),(407,17181958363),(411,175937967751209),(420,5699671567436211178228277093769245),(423,123709689569425),(425,38387564205347329960124464),(426,3800421137434477273095),(429,5172583969359515909103006229119017),(431,1139547611097170084),(435,414377898519240712),(437,77380587633869974691758132),(438,129755525840936),(440,1035941177416278150),(442,238713322655129605),(445,4169401057655868694553),(447,154489773064237),(449,118209245290548),(451,1148557009375371469),(452,14227767320),(457,1711436585126076445),(464,631424683932915631333107630133),(467,1139532216055480524),(468,15053020595190753755202),(470,1148536114023440436),(475,9150648028283591532708),(477,563017030140821533),(486,15101255893),(488,732916119379337207718128984072),(489,1148554810285105371),(493,140204444623073),(494,7010591498312264892562),(499,108211478896886720404004943),(502,69825498636373),(503,968384434159108228),(504,4685981958111276752969),(512,267897727153599900899320616305844604843880597646811140),(514,8302025742198798221365),(518,3837359664329499680776),(523,68725987065947),(527,237502900961365),(528,277323052425788736680382013444),(529,2271892347914856037619194541916176),(532,53332622893141),(537,1135024217777578132),(538,13208377720165357707305),(540,959376132037197876),(546,3394583741921914757145),(547,1148550411231879340),(549,127007888449588),(561,33853944744784538091667500),(573,9445872508950931685428),(580,1013428127752880263),(581,17181909032),(583,1153054009718202557),(584,132503634845736),(592,1144046810798473288),(595,132505447014564),(597,25502392427),(602,8302030245798761136152),(603,118210251923508),(604,7261734054629726982674217320636455),(606,968391028141760564),(612,1153061708514443436),(614,896317492863058052),(618,77078208487904738206613557),(620,1153061708514386092),(625,8117526743274465820724),(630,186922815889437),(652,77682818922123403543650356),(653,465527215438950561632823577518010874216470),(654,311992929939422362203222278210),(655,1153061708514320556),(656,7933059319582753439876),(657,1121514519010517044),(664,16710336536),(665,572024230267830320),(666,1153061706165485758),(667,6973698020061322969128),(682,765085332285332757830265659458),(687,101165002293288),(693,15033639008),(696,9408974521053518495959),(708,3221430294),(712,1085484618385784856),(719,138555176222744),(720,1148550411231789246),(726,626473226450000462390811525308),(727,229256563794005),(740,140204713058519),(760,15938558894019246301263),(763,101166748106902),(764,1080995317645164718),(766,1144045712428351662),(768,563003285842878534),(774,38387564200849228897525801),(778,172882219891452808143358490403853473914905),(805,140204444491960),(808,72846082635001760146702469),(816,68725181423645),(820,1144045712428294318),(822,114860939934234693262360653),(832,3837283095438648614920),(849,130870869115802265911525405),(874,15090697708023262289945),(880,1823994134176776196),(883,136903425425432),(885,563003285104402461),(886,2039961),(888,38387564200843729929707537),(889,140754602934395),(896,3514653),(899,4160954376),(901,3514649),(902,3547417),(909,999887088206897294),(910,3547421),(915,3252519),(921,3481897),(923,3547433),(925,14352044320389790793794),(928,1819512527466643500),(932,563017030140936221),(936,136901949595795),(937,14942340130748496445506),(938,1148554810352066750),(945,3547457),(956,3481929),(961,235303877705781),(965,923348437818286216),(972,1787965337157812228),(976,1544804499565822014),(978,101165137297460),(994,1445725305884565583),(998,279808000370424893023302664236),(1001,309519165886895822622431715353),(1002,68725181227020),(1011,3481969),(1015,17114833145),(1017,1139534415078768788),(1027,31435023117833409453539336),(1028,762603103169222970812622249990),(1034,1139548160853287132),(1038,136354073264332),(1041,136903559659560),(1042,9335137995815453892814),(1049,1585329197751640141),(1053,548888),(1054,1121528812728729686),(1066,140204713058492),(1069,7708187255893969360900892949757981),(1071,563012082002731049),(1083,1261144248527691801),(1088,562996686222655517),(1089,2039860),(1090,136349710737540),(1098,103366442385460),(1102,14362550358),(1103,1139547609150505044),(1110,138553499295951),(1112,973058653721318497156032217154),(1128,792320012448531250890679009321),(1129,9187564033877646229590),(1134,21475172369),(1137,17181909044),(1138,1892404),(1142,17114013748),(1144,945894393560867997995703713862),(1154,136349240836228),(1156,136904298406024),(1164,1080987619922878617),(1212,12618036868861838114889),(1217,101166815035444),(1218,1720444885033271358),(1221,3468379737509561810952),(1223,3383639),(1224,2810185),(1225,3416445),(1226,563012082338472009),(1228,140202162454580),(1235,31133049971391629963239446),(1237,423386197285609494),(1241,3383679),(1242,111225344864155832655675433),(1244,101166076821556),(1248,990910129816936500),(1253,139649050722388),(1258,4612122919274464075798),(1263,12654934865557425012774),(1266,3416405),(1270,3514721),(1275,3449173),(1284,91269733990452),(1286,108099036648620036),(1290,69517404073944176476626992),(1293,262470492037476332793191841836),(1295,119861063303365),(1300,3416373),(1304,423386198627786759),(1308,1139547608344952904),(1312,3514709),(1313,140204713124024),(1317,3383655),(1319,1139543212849635536),(1327,4686036006804967112752),(1328,1279091020159754252),(1330,554660008236449400930075508872),(1331,572025878663102551),(1332,17181909145),(1334,123709756711113),(1336,132506319167540),(1337,959367887646138420),(1338,4612235508163019161636),(1341,101166211055668),(1345,950360687451996212),(1346,1445725305683034165),(1350,118207768854580),(1355,140204511707358),(1358,69827377725502),(1360,8855391987228580683805),(1361,4169292949822187552793),(1365,3514711),(1368,120960574496901),(1372,1819630179841818665),(1377,139654687866904),(1378,2576128492271973256361501207535641),(1381,1017930077441392789),(1383,3449161),(1384,2892105),(1385,31435650392705809278091272),(1386,31435650401713008532832264),(1392,89464532510094128935411720),(1394,16643833908),(1396,3449129),(1403,563017030140936284),(1404,563017030140919888),(1405,4868370109736605151514842136494226),(1406,1878069770600226845),(1409,12618144956902162448454),(1410,89464347903039054343880729),(1416,309519165997544756919495245870),(1418,262474421489161483201370275844),(1420,68725651447861),(1422,963839045506080821),(1425,1585335794821480533),(1427,89464680084040121072164881),(1430,208915733127260),(1431,563009333559525456),(1433,53332622934078),(1434,104465953792135),(1436,563017030140674077),(1437,4161183794),(1438,1585329197751697481),(1442,68727664902192),(1449,572025877857714205),(1454,21475762217),(1458,139104932053020),(1459,14093884496544566927454),(1462,1531292598487629853),(1464,1783483730447679532),(1469,122609976647877),(1473,3547445),(1478,122414069741461539647537158),(1480,68725986992181),(1481,99135717629532080812924953),(1482,14610298737421724516418),(1486,117112150016197),(1490,1157565308677881968),(1498,132506655056079),(1499,31133049971391631775309849),(1505,1540300898059345987),(1506,16980582641),(1509,314474552969070140199497277476),(1510,1771072099553976197128),(1511,684615868541739032),(1514,3449113),(1516,1148557009912471759),(1519,423388948346871830),(1525,124825428261900238379884582),(1529,101167015649303),(1533,1711436586065502237),(1538,77380661380305077797257391),(1539,1153060609606951100),(1541,8855401035659521876039),(1546,1080990367828746281),(1554,572017632124321840),(1555,4685981958111276548144),(1565,999900284091367574),(1568,116558434312327),(1570,132506319429833),(1576,1139534964834541732),(1577,138004548583588),(1578,9335047913926496329892),(1581,8032705751221024315005589015511069),(1582,508960090515644457),(1584,138003139313814),(1585,1069618581506773910340428619824),(1586,1657386792460812336),(1589,1585336894333083677),(1596,136354408882380),(1602,1261048030589820950),(1604,25503432811),(1608,208915598639163),(1609,136353871487108),(1610,2271892346101135253292025345753104),(1616,153934379556869),(1619,12618036865012607426579),(1621,210015244607582),(1624,990910129817288852),(1632,10367538570177045381128),(1636,118210252128422),(1640,29139474259976),(1643,1819512527466668073),(1648,1072113504565287500310502473736),(1658,1153060609002537147),(1663,122408425186410819356295234),(1666,17114800369),(1667,53332622934064),(1668,140202162454706),(1670,1585335794821480477),(1674,16711122996),(1678,3121200),(1703,1585329197751574557),(1704,1585320400316342301),(1708,1139534415078654100),(1712,1153060609606516909),(1722,101165338599559),(1744,272378244514564324466885181462),(1748,175930383654953),(1761,21475205161),(1763,572025877857550365),(1765,14093884491596093415511),(1785,17114800353),(1786,16712081633),(1788,1153061707440586897),(1791,139104396001444),(1794,1143976435209003075),(1802,123709488177287),(1807,114362699776135),(1809,117111948648646),(1821,108207346826211459544408102),(1823,2576128491667288976621953020477446),(1834,3800452665380647936007),(1838,1139543211977179324),(1839,140204713058524),(1843,123707407409300),(1845,1139543211977179300),(1867,122060220809414),(1870,153934379556881),(1871,139104396042404),(1877,4685981958111478079561),(1885,1585335794821365789),(1889,118210252177586),(1894,2576128491667288936085707345477676),(1895,20670013493),(1896,17114833121),(1914,262470492037476332790507159556),(1915,14899929235),(1916,118209849475135),(1933,123709488226505),(1935,14093884498193834369086),(1936,132506319429828),(1937,99136086636478846428848196),(1941,954875284611965077),(1942,1139534415213011140),(1943,1139534415213011077),(1949,2150190453584401461496005454520324),(1952,140754603163873),(1953,89464347903039054343864345),(1955,1148557008301646014),(1957,886468435344661454830715985993),(1958,314474552969101674194794111049),(1963,115758705980227952252215369),(1975,15089828501747556081668),(1981,1819524075560099884),(1984,13208422760010325221414),(1985,124826276857169123925016614),(1986,1711436584052203597),(1991,8296352310013454361379438493581316),(1992,7707625168553632337382072375427101),(1993,4686036006804967112745),(1998,12618144960200965808201),(2001,169328347815977),(2008,3800421132487480254486),(2014,1144052860529279200),(2028,1711436585461579821),(2043,1035942826683719814),(2047,32039854985043498058162180),(2053,15827720793140509253657),(2058,16644235396),(2064,136347831214165),(2066,136345952165973),(2071,1927609368179474524),(2075,132504910110884),(2076,1148554259522642124),(2110,140204444106905),(2141,40135395975193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610751 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21a443a8eab10c1 0x2e3411a401590de 0xaec26e83491666 0x254c4aa8c5d0c2a) (w 0x37200cc03311ee 0x6475588ff12ba 0x26ac081810101fe 0x1c3400840198a22)) (q (w 0x10c2a787bf0ec6 0x8616c81788023 0xcc00c82cd108d 0x40c14781788033) (w 0x246c41f89ab0202 0x644738917122a 0x5e200cc0330a22 0x256c4b88921058e))) (q (q (w 0xcc00a801910a6 0x56004800300c6 0xa9c4a580211225 0x5600480150033) (w 0x5600a8fbd0011 0x54013c6ed0011 0x543f78008802b 0x10e20c86ea807b)) (q (w 0x11e001893d1282 0x10e019804312b1 0x106448389650021 0x4620c86eb0b2e) (w 0x292c3f382230b01 0x1ee42878b110f9a 0x195c2da85b30f66 0x2cbc2a7807f0c56)))) (q (q (q (w 0x214426f83bb0c02 0xd2c2cb80111076 0x14a008c4190086 0x2bf408087b51aa2) (w 0x257447f8fb10052 0xcc4aa80031816 0x444b7884d0012 0x9c01e80470012)) (q (w 0x1ad402b8afa8023 0x44431e827304ea 0x9e284907d05fe 0x14c00d80851de9) (w 0x3fc08081030426 0xdec4ca82bb008a 0xd2c435885d0c02 0x219401988690b2e))) (q (q (w 0x21cc43780090006 0xaf401980268037 0x1c9c1278040804f 0x1f9c5ca80670446) (w 0x1edc3dc8beb159e 0x21456a854d0f66 0x165c1a584190c02 0x5046ba81568083)) (q (w 0x136c26b80408087 0x6c418802700fe 0x21a4439885d10d6 0xc008886510de) (w 0xf400a80090066 0x1ed4402885a8023 0x143c57e86a30eb6 0x245c47386910a16))))) (q (q (q (q (w 0x1200dc91b09be 0x1c4414081530046 0x40c0a28b830e3a 0x1efc31786570202) (w 0x105c3a489d503ae 0x239c41f801b1a1a 0x1626f80031222 0xe4c7c8843501dd)) (q (w 0x18ac1a889931496 0x2bdc01487b50f66 0xcc48a88e70a92 0x246c26f80031222) (w 0x218400280270012 0x540048011123e 0x640044005807a 0x217c0bc4005800a))) (q (q (w 0xc03189410023 0x18c4a084df0012 0x560048003127a 0x1c0a00cc18706e9) (w 0x191a00dc12d042e 0x1e44284023974a 0xf60bc8008804f 0x4047b78799039d)) (q (w 0x242a020cd4f0206 0x72463280411786 0x1f9c4f682830266 0x1d844c78a2917aa) (w 0x1d643ad875d0ebe 0x641278b5d0b12 0x341c0818146808f 0x2b144d5827f1666)))) (q (q (q (w 0x23fc4ae89710a22 0x11e01e8019008e 0x286a027c079108d 0x18bc1a88415037e) (w 0x2d9c478860f05de 0x166461385d31b96 0x144465581db009e 0x26cc51487e71586)) (q (w 0x1d643ad875f1496 0x20ec019824f16ba 0x2132029c6e702f2 0x11c373805300f2) (w 0x38ea023c0090002 0x31940208313062e 0xa0c09981c10392 0x28a45ea87e713da))) (q (q (w 0x1d743af87611496 0x2d742c487590eb6 0x8c020c019049e 0x2402381790066) (w 0x1b9c3f780268047 0x400480470046 0x5e2011c015000a 0x7428784210082)) (q (w 0x3aec53080bf040a 0x1c0418681330a92 0x1e0c3ad87050f6a 0x137c1bb803315fa) (w 0x4626f8010803b 0x7400886ed1099 0x8c00a80050012 0x56081828e8023)))))) (q (q (q (q (q (w 0x2174288801b04fe 0xcc434817910d6 0x6e437887316ca 0x21bc00d87d302f1) (w 0x24298886b10ba 0x46008800310ca 0x16244a881010029 0x24940bc824f09aa)) (q (w 0x251c47983770002 0xa9c49a8033128a 0x3ef200ac0090006 0x19ac33089250742) (w 0x444a58867002a 0x16004800506ee 0xf4c008c34f1bf1 0x227442140158d7e))) (q (q (w 0x76362848a8037 0x39400e82d91471 0x2200ec0090a82 0x3b3c20040218042) (w 0x292c5148fa304fa 0x134c27387590eb6 0x93c42f8b5d00ca 0x245c48a803d182a)) (q (w 0xcc00e802111ce 0x1de4196401d8012 0x4cc7b787090eda 0x3054037801900b2) (w 0x302c7d8810302f2 0x23fc4ae893d1236 0xcc001801d12aa 0x2200ec0050012)))) (q (q (q (w 0x23c2010c5410212 0x16cc52589b31d9a 0x2d745a287590b6a 0xbc41778653049e) (w 0x92418040239f26 0x28a43ac8a4b083a 0x23743af87e70eb6 0xab41338b3a804f)) (q (w 0x55c59a804d05da 0xaf473389090222 0x11e01988470083 0x204a029c34b0045) (w 0x1afc1e980270022 0xcc50a805310a6 0xc00d824f0012 0x5ac02140119076))) (q (q (w 0xaf43258027105e 0x11c50a80530022 0x6c41d80d10dce 0x240198c150006) (w 0x46010803d049e 0x1d440b3811107b9 0x192c4908f9305da 0x4448a883f057a)) (q (w 0x240198021007a 0x2a82008c01d000a 0x4442680210082 0x460028009003a) (w 0x248a00ec0210009 0x1012010c0031102 0x2274013c85f098e 0x4a401340438006))))) (q (q (q (q (w 0x3cea013c033009e 0x2c542c1857f1c0a 0x3e8c255863304d6 0x292c514899304fa) (w 0x1d643ad84d309ce 0x93c186806510be 0x1c6c18d40478b32 0x387c01683ff0866)) (q (w 0x15442ab84b509ee 0x191c20283190722 0x19ac3768a6d066a 0x2b0c2e98599049e) (w 0x10c6f98027008e 0x7400280090022 0x19844934027807a 0x37cc023402d8066))) (q (q (w 0x10c33086e68087 0x93c0138021005a 0x24002803d003a 0xac38d80f68043) (w 0xe6c219800d07fe 0x15442ab84f71c46 0xcd432384050632 0x104335802794da)) (q (w 0x4400e80211542 0x4fa008c0050012 0x21d2010c3531b96 0x203419b8021002a) (w 0x15040e9875d0ffe 0x1664127886b10ba 0x119c019886910de 0x192c0118874802b)))) (q (q (q (w 0xd2c00a8831057a 0x21bc2cc886b10ba 0x9a00ac03310d2 0x219400a88611232) (w 0x74002866b0006 0x560048011007a 0x1941aa8fa302dd 0x3e4c17886ed1062)) (q (w 0x113c6f988750aaa 0x93c2cc801510c6 0x2174435801d007a 0x44432886f10d2) (w 0x240198003000a 0x460318940800b 0x56109812102fd 0x7626d841115a5))) (q (q (w 0x5fa010c1d30eb9 0x84c09082130236 0xc41180088047 0xb66fa8934804f) (w 0x17fc0be80351221 0x24dc49c88ef000a 0x4401389230066 0x1441e80030012)) (q (w 0x2401680030012 0x42013c003000a 0x9c0048003163a 0x14141ea8f20804f) (w 0x3d0419783030c72 0x227c498402d8d92 0x10e04380088083 0x1c141838bf30259))))))) (q (q (q (q (q (q (w 0x180401840478eb6 0x245c02240318696 0x287c790404f91ce 0x2b1401f4053801a) (w 0x23dc4a98869007f 0x240198027007a 0x1b843e28ab880af 0x37d44a240598752)) (q (w 0x24002803300ae 0x15c01a891480af 0x16e00480050066 0xac458181a113bd) (w 0x18613386330c6a 0x2e4a01fc03f0231 0x18e1888bc31322 0x168c2d28f571955))) (q (q (w 0x194018803e80cb 0xc62cd851100c6 0x2e4c55c83bd0ea5 0x1c2438587790ec2) (w 0x166c03788070262 0xfe28b85150696 0x42ec00c81470e0d 0x2f14004406380de)) (q (w 0x10ec0064067800a 0x404081806280db 0xfe0378135007e 0x203c57082271011) (w 0x1d8c39b8b8301c6 0x18e3d3879f1556 0x24033803f01c9 0xfe01880050bfe)))) (q (q (q (w 0x1c6013803d00b6 0x240028df511e5 0x1c46fa894680e7 0xf4002803100e6) (w 0xc602d80270012 0xea40c185dd1795 0x3dbc3708741162a 0x40c17882ef09b6)) (q (w 0x299c20b80190202 0x144448f804f047e 0x136c7b78058809f 0x105c00c81010206) (w 0x116288804514ce 0x140338035009d 0x9c018805b007a 0x16601a88e6809f))) (q (q (w 0x2f1440589931911 0x144402c804f1956 0x240028031004e 0xd46fa8912809f) (w 0x240028031009e 0x341c26380388063 0x24c47bd8cd70402 0x249c49488eb008a)) (q (w 0xec01880090066 0xf428880050bfe 0x2ae454282ef004e 0x23ac49480190dc2) (w 0xec4938e5504fe 0x2401980050bfe 0x9c01e85110062 0x9c01f803c806b))))) (q (q (q (q (w 0x23ac4948033124e 0x10a01cc0310012 0xee000844f16a6 0x471f806312f1) (w 0x73201fc59b089e 0x251c03288270d92 0x10c188803e8087 0x269c5db83550202)) (q (w 0x2c6426380570b36 0xe4000844f064e 0x9c002800900de 0x1201cc035007a) (w 0xd40188009004a 0xc6013803b004b 0x145c2ee83510155 0x133c01c801e806b))) (q (q (w 0x194c01880351632 0x9c012844f0002 0x113c5a9886b10ba 0x7e01380250002) (w 0x1db439d84551f1d 0x1de4653832d0ece 0x1c24208840b131e 0x6409986810e06)) (q (w 0x961a5859b00de 0xe1c4ac80a710d1 0xbfc3aa832f001a 0x7c4ad86bd11ee) (w 0x1bc0048033000a 0x240198927007a 0x1bc083898a8063 0x7c4b48024806b)))) (q (q (q (w 0xe60138031007a 0xd7c72f8bd918a9 0x334401289650302 0xc40378005014e) (w 0xe40048027007a 0x397c5ec82e4804b 0xee004800510e6 0x744c98c890751)) (q (w 0x3dbc3b6832d0eea 0x180401a8019081a 0xea00cc06f0cd6 0x166c1a58019004a) (w 0xe4013803d0062 0x7c00480190082 0xc41a5803d0b36 0x142425c4019804e))) (q (q (w 0xc542bf858301fe 0x1c344c78a4b190a 0x2e4c17f877d0ee6 0x6418883171216) (w 0x9c018859b0696 0x251200cc01f007a 0x14019895b07b6 0x9600c801f0012)) (q (w 0x15fc07f8ce10fa1 0x60428485d11b42 0x159425386b10d5e 0x14c00686390c82) (w 0x1af417f832f0eaa 0xd2c00f829f0b36 0x9c01e806f004a 0x360048019000a)))))) (q (q (q (q (q (w 0x3b4401680c31041 0x9c012834b007a 0x24a4002801f053e 0x6400689250012) (w 0xd9a006c01900e6 0x7c43a401989ca 0x146828008804b 0x340008019004a)) (q (w 0x3601e802700de 0x7c00684a11265 0x142c20b400d800a 0x24682800c8033) (w 0xa7c002400d800a 0x45c8801f0012 0x14682800d004e 0x1bb4423400d8012))) (q (q (w 0x7e004800d0066 0x167a012c48b0011 0x1400486c3001a 0x14440148830804f) (w 0x9401386ed10a6 0x6c00f834b0012 0xa3200fc003001a 0x1744158862104e6)) (q (w 0x124c7a581a101fe 0xbb44c78a4b021e 0x16ec418815501ae 0xd2c2cd88491076) (w 0x211c28880891026 0x34001801b0066 0x9600280090d86 0x19b42658fa308c5)))) (q (q (q (w 0x264c3d986710cde 0x1e9c3cf898f1706 0x20ec00285ff0926 0x3d342ee86530a22) (w 0xc006801b0696 0x22c453a40278b36 0x283408281870dfa 0x19b40f640299076)) (q (w 0x43c3fc87b300d6 0x2c0c22b8029034a 0x20ec00285ff1f3a 0x17742ef86530a22) (w 0x3400d834b1e9a 0xa6013859b0006 0x1ac40782ef1309 0x17fc014898f1556))) (q (q (w 0x177c3298511000a 0xc006801b1e9a 0xbb43d040298b36 0xa431a80611606) (w 0x94428802701fe 0x211c424859b0696 0x144400f80090066 0x1bb4001800d0036)) (q (w 0x340048ac30012 0x7e00480051a0a 0x1bb4002800d0b21 0x1b9a00fc01f0012) (w 0x7e00f8009001a 0xa9c0048df50009 0x200fc00d003e 0xc006801b179e))))) (q (q (q (q (w 0xa6c00d4025803e 0x15ac00f8003001a 0x1b245344003804a 0x2401280050006) (w 0x1629480548007 0xe9a004cbb51049 0xbd4664400d89fa 0x9609281f2803f)) (q (w 0x9e6ac8b9d0fe5 0xc16082bd022d 0x270425e800d005e 0x36001832308b2) (w 0x2ac427180b7004d 0x35415f89b8804f 0xb02014c00301e6 0xc48e802d8d86))) (q (q (w 0xb6001802c805f 0x4dc396805d07a1 0xabc0d0816517d6 0x221415a815505da) (w 0x224415859b0182 0xc28888e512ae 0x3cc017802d0063 0xa6001802900f2)) (q (w 0x25b4755844b12ad 0xc0148079123a 0xb444ba40298dda 0x227400180f30052) (w 0x2a0c28c8296805b 0xaf41608a431396 0x3cc2338029005a 0x9a014c003113a)))) (q (q (q (w 0x3cc014856b09f2 0xc191800d0006 0x29cc076817e801b 0x9b416181270abe) (w 0xa1c74f40278006 0x2600185bb0012 0x6ec11780b514c9 0x42c0488ff7012e)) (q (w 0xd045bd8e9700aa 0x7c17a812508b2 0x1482014c00304da 0x9b415b8523001e) (w 0xc4b98179001f 0x241419d8488805b 0x72c7978f2d01da 0xc441402f929a))) (q (q (w 0xd6006884f0067 0x17c46358d5111a1 0x1c2c38687610f7e 0x21c409980398b36) (w 0x244ba89570077 0x240c4b0802d0016 0x247401a802700de 0x255a004c0030096)) (q (w 0xc025891d058e 0x9c004896d11ca 0x11640178003006a 0x9c0078003005a) (w 0x6b448240098006 0xbdc17080ed04aa 0xb0c16e855f14e6 0x2474755896d04da)))))))) (q (q (q (q (q (q (q (w 0x2b9400180d50096 0x354735400b8006 0x405461d400f8006 0xb740b48a7305ee) (w 0x20ac284826d0586 0x24744ab86f107e2 0x13e4007896d0096 0x2c4a688e50006)) (q (w 0x2449f800d109e 0x1242005c00312e6 0x1ae442a80d305c2 0x3c8a007c0030b76) (w 0x131c1908b3d15a2 0x9e20c847f0902 0x314440e82b305ed 0x190c31f845b052a))) (q (q (w 0x1974025891d004e 0xb0c00a40278006 0x35401380ed01ea 0x2b94001800f12da) (w 0x25d44b98009127e 0x37a007c0030016 0x253427c86bb1cbe 0x25cc0058975001e)) (q (w 0x196c08f400b8006 0x36a45c68b711ef6 0x1efc3b1870d1b86 0x28c406c827f18b6) (w 0x3f448189610a22 0xc025891d10e2 0x25b41638ae4801f 0x213c025891d001e)))) (q (q (q (w 0x25cc004893f001a 0x293a007c0030016 0x32c50f842b0bda 0x205423d863b0cbe) (w 0x253427c85bb0d8e 0x3e0018973001e 0x560e9875d16b9 0x93c48188e512ae)) (q (w 0x24fc23380030b3a 0x213c025891d0012 0x2c007896d001a 0x260018d150006) (w 0x2e00182e119e9 0x3613880ed0525 0x32007cb3910e1 0x3cc546400d8006))) (q (q (w 0x84459a40278006 0x6c416181e103ca 0xc448e402d8006 0x25d415a855f0096) (w 0x3cc1688027127e 0x399c15340278006 0x213c07982b5004e 0xb448240278006)) (q (w 0xb0c16e800d14e6 0x36001826d01aa 0x1bc48189610075 0x23944ab891d001a) (w 0xf344a6804b004e 0x32c2017c003127e 0x6ec45681f10052 0xb1404883710872))))) (q (q (q (q (w 0x19ac09282ff03fa 0x9b4472804b0012 0xc1e680270252 0x24fc006802f12ea) (w 0x264c23186748053 0x137c36a870506fe 0x18041d485ff10e2 0x2584481834b003a)) (q (w 0x255c2cd8009081a 0x9c006806f11ca 0xc025891d0052 0x74163896c803b) (w 0x12c48e8027001a 0x7600188e512ae 0x166c126802111b9 0x264c2738f848043))) (q (q (w 0x1c1428b85150846 0xbe098898b100e 0xf9c14583251725 0x292c3bc86e11f3a) (w 0x1c241778cd7131e 0x1c1c85d86810e06 0xbc08081030266 0x2423388710042)) (q (w 0x166c037890312c2 0xa41a58027001a 0x23944ab804b123a 0x2600185ff003a) (w 0xbfc629833b0b41 0x13240cc85bf1e82 0x244ba852f0d82 0x26001801d129a)))) (q (q (q (w 0x244b6824f0029 0x342cd890308ce 0xa44728957123a 0x220c00180270096) (w 0x194c00740098006 0x3e812854e801b 0x343400ac5af0f69 0x1d8c401885a803b)) (q (w 0x6414e879b1482 0x7428780150002 0xeda00ac8710002 0x16ec6ff80198c7e) (w 0x29041e0902e803b 0x8674e8163192a 0x29c413c851f0a69 0x9b2013c003188a))) (q (q (w 0xc0cc40298006 0xc60018288805f 0x225201ac00305c5 0xc3d2403b8006) (w 0xfe00188e2807b 0xbda020c00311d9 0xc4c140438006 0x12e001836a808b)) (q (w 0x302027c0031331 0xc50440538006 0x15e001821e80ab 0x239202cc00305b5) (w 0xc53d405b8006 0x18e00182b480c3 0x312032c003056d 0xc06a40678006)))))) (q (q (q (q (q (w 0x1be00183ac80d7 0xe0a038c0030585 0xc14840738006 0x1ee00182dc80f3) (w 0x3a203ec0030abd 0xc0c6407f8006 0x216001836c8107 0x5d2043c003024d)) (q (w 0xc25b40898006 0x22e364848a8007 0x9c01785bf0031 0x30140ff401989b2) (w 0x10f436082eb0922 0x240bc892e804f 0x236272808c811f 0x25cc02181ab0a6d))) (q (q (w 0x1ec038806b0052 0x5fa048c0710c9a 0x1c4035805300f2 0x1ec035884f005a) (w 0x4942fb402d823a 0x19ac34886cd05d6 0x1c403585370356 0x12b428e802900f6)) (q (w 0x54420483e50786 0x1ed438e8ebb1646 0x135c2d787d5083e 0x23c481894d10e2) (w 0x193424381c30122 0x3424367407980e2 0xa403c896d007e 0xfe048866b00e2)))) (q (q (q (w 0x19c0ff82cf1d85 0x1ffc4fb84730642 0x6ac43884e5165a 0xa4038806b0a6e) (w 0x110c049406780f6 0x7d41758083004e 0x19c4ba86c1088e 0x21c01f817912da)) (q (w 0x4a4048807100fa 0x212016c08f005a 0x8c33a80370b62 0xa744ba8a411006) (w 0x24fc4a683ed09ae 0xb40bc807100fa 0x1ac2011c091011e 0x9c24790390cca))) (q (q (w 0x1ec035843d206e 0x18e47a040278d82 0x25d436080271596 0x25b4227887116a6) (w 0x1f40358009127e 0xb4011809100e2 0x2d4c4374027811e 0x192c49e8971089e)) (q (w 0xb401180270116 0x8e0388091011e 0xaa4649802b03bd 0x25cc02181ab008a) (w 0x1f403d806b0052 0x18b45fd402780e2 0xae4f2899316da 0x3c7a016c009125d))))) (q (q (q (q (w 0x2cb43fc89b31df2 0x34244ba40378052 0x255c43884e5006e 0xa40bc808f004e) (w 0x9e011807100b6 0x142440186f30ce1 0x10a426b8a4112ea 0x24fc4a6829d07da)) (q (w 0x19ac01385ff0da6 0xde04780910046 0x9c49f8077011d 0x3fc28d8bde807f) (w 0x180c7c04067889e 0xab417681a10612 0x16cc3e680670556 0x324433886751fb2))) (q (q (w 0x1e7c3e4880305d2 0x13940158a410eb6 0x258401f887109da 0x15044818957127e) (w 0x1c402d8029006e 0x23c0488023004e 0xbc2fb402382f2 0x9e03980430076)) (q (w 0x121c0298063022a 0x1334630804a8057 0x18c08a807f00e6 0x2c243802900a6) (w 0x5a400b40378d8e 0xc176810c802f 0x93c2438053022a 0xb201fc0230b32)))) (q (q (q (w 0xbc01d40678066 0x164057406b8086 0x3104026878b0766 0x8e40dd86690bfa) (w 0x93441584410c46 0x16c01480090482 0x3a72038c5bb0046 0x16b203cc0691982)) (q (w 0x15b463c81b70092 0x16ec00483950f16 0x49401482ab0062 0x110400e802f05ea) (w 0x95c11c86228063 0x110401883630376 0x16c02e80691056 0xbc00f85bb0046))) (q (q (w 0x1c45e68029003a 0x604017801f0342 0x1a440118029003a 0x21da00ec02b109e) (w 0x247448188710072 0x6d40114031909e 0x8c00e80308073 0x16c4ab84870386)) (q (w 0x25b44b9802b129a 0x25cc2e48974803b 0x7600e802b92da 0x38543288ef702fd) (w 0xc678d81250a52 0xc12002c2f50009 0x301c009863b0856 0x4e2dd86c71cba))))))) (q (q (q (q (q (q (w 0x171c31f805707dd 0x9424d849f1dee 0x314a012c529024a 0x5a400240499e56) (w 0x934009882b006a 0x494011805b0482 0x12c05e8048800b 0x7c0f8803500b2)) (q (w 0x2c147a181a10302 0x166c3848733000a 0x2c427891d10ee 0x1b1c2dd803700be) (w 0x1a444b6895712e6 0x7402d80290012 0x9a002c02b0046 0x2e0298063110a))) (q (q (w 0x27b4007854308d9 0x1d6c3b0862d13ca 0x19c1858533184a 0x16c4ab85d3049e) (w 0x11ca007c94d0046 0x328441985431ffe 0x27b463185f10a1a 0x1d8c7c189e517aa)) (q (w 0x1d643ad875d0ec2 0x6845ae80230b32 0xddc00782ed1992 0x19c24381c30052) (w 0x25344b9800b109e 0x16c4ab8023049e 0x1a4c0b9400f800a 0x26d430682ed0fc2)))) (q (q (q (w 0x213c007891d0072 0x25cc127894d0016 0x255c2e980230b32 0x2a8a005c00500b6) (w 0xe41768cc90342 0xfc4278025123a 0xa44ab89730016 0x8c002824f00b6)) (q (w 0x1cc035806e8017 0x79c057400f80c6 0xfdc07c816d00b2 0x17e4003804d0756) (w 0x8e405c812f0376 0x14ec03a8a970102 0x2409282ff03fa 0x17fc011805b0052))) (q (q (w 0x25d4007865d000a 0x3582002c9730016 0x3d1c17e82790086 0x25d432e80050d76) (w 0x21c2002c00b12e6 0x19c00182ed1b8e 0x340024007800a 0x1044010400b929a)) (q (w 0x33fc28981130a1a 0x70c66b8af715f2 0x8c3298903090e 0x1c427800b05de) (w 0x255c033800509ae 0x19c2005c94d00b6 0x135c005800d9a3a 0x143298067129a))))) (q (q (q (q (w 0x1481080668017 0x5a007c005153a 0x1e2009c02300b6 0x684009882b049a) (w 0x4942948cc90556 0xa4005800f05da 0x3e0118007109e 0x2a006c4d70019)) (q (w 0x3c2cd891d0062 0x16c4ab802312da 0x194c006894c8017 0x2c9c0b9872c801b) (w 0x3429480131056 0x49466482ab0342 0x93c2cc8a5f05da 0x194c003884f0016))) (q (q (w 0x1403380230052 0x1b2003c05b12ae 0x1d6a005c0c9085e 0x20ac12683090b5e) (w 0xec108821d0016 0xbc05c8051009a 0x1bc266805502fe 0x18c442800300fe)) (q (w 0x19c011802900a6 0x144a6800712ea 0x402c3b083068017 0x213c438802309ae) (w 0x144a6896d0016 0x402c401400b80ce 0x91c17988711922 0x1c24381c30486)))) (q (q (q (w 0x8c002894d09ae 0x2c1768003109e 0x1114438400d80ce 0xbb4001884f001a) (w 0x8c4a684d70016 0x232001c067000a 0x110c31288710ba2 0x70c120824d1056)) (q (w 0x16fc3608005090e 0x213c033896d088e 0x1c4ba80030112 0x16c4ab891d0b36) (w 0x8c0da800b8046 0x25d40018089109e 0x1b0400c400d800e 0x68464982b0801f))) (q (q (w 0x4ec3588b050336 0x166c38482ed0e66 0x24740058877001a 0x1b04223884f001e) (w 0x25b400180890a4e 0x16c4ab80230052 0x15c2001c00712ea 0x17fc00389750cd6)) (q (w 0x20aa002c003000a 0x7f40d08013164e 0x1d74574804f05fe 0x166412780290616) (w 0x8c02d89570006 0x14044884f0a4e 0xd6a001c00712ea 0x149c00182ed024a)))))) (q (q (q (w 0xa40038975000a 0x3102001c02300b6 0x1140dd86ed0012 0x16c092803d00c2) (w 0xe00180650046 0x1603288d31279 0x11a003c003127d 0x1b2449a84d701c2)) (q (w 0x19400880050c92 0x6c491893d000e 0xe00180290012 0x25d2002c0090711) (w 0x1442780770082 0x1dc01640058006 0x52005c0030013 0xc016894d1206))) (q (w 0x1e6c3868876801b 0x21c431c84ed188a 0x3436085a11e82 0x2c4ba896d05fe) (w 0xc0118005005a 0x2400340038066 0x1c01680010256 0x330006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h10 h15 h16 h27 h28 h30 h32 h44 h58 h59 h64 h78 h79 h91 h108 h114 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u101 Z1998 101),Z2869⟩,⟨⟨Z180,Z3990,Z180,Z180⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z2167 u108 108) u122 122),Z3199⟩,⟨⟨Z516,Z4096,Z516,Z516⟩,(R u79 Z1599 79),(R Z2378 u78 78),Z3428⟩,⟨Z883,(R Z1839 u44 44),(R Z2616 u59 59),Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2034,(R Z2907 u116 116)⟩,⟨⟨Z286,Z4009,Z286,Z286⟩,(R u91 Z1373 91),(R Z2222 u123 123),Z3239⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4113,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,Z1712,Z2411,Z3495⟩,⟨Z936,(R u37 Z1876 37),(R u37 (R u21 Z2710 21) 37),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3929,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,Z2056,(R u121 Z2943 121)⟩,⟨⟨Z380,Z4028,Z380,Z380⟩,Z1436,(R u101 Z2320 101),Z3298⟩,⟨⟨(R Z617 u108 108),Z4131,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u114 Z1758 114),Z2435,Z3524⟩,⟨Z992,(R u37 Z1908 37),Z2793,Z3769⟩⟩,⟨⟨⟨Z150,(R Z3949 u78 78),Z150,Z150⟩,(R Z1229 u96 96),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z446 65),(R Z4047 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1533,Z2346,Z3325⟩,⟨⟨(R u79 Z775 79),(R Z4156 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,Z1799,(R Z2486 u108 108),Z3618⟩,⟨(R Z1037 u116 116),Z1958,Z2829,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),Z2011,(R Z2880 u64 64)⟩,⟨⟨Z184,Z3994,Z184,Z184⟩,Z1325,Z2183,(R Z3206 u122 122)⟩,⟨⟨(R u79 Z539 79),Z4100,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2382,Z3436⟩,⟨Z900,(R Z1844 u44 44),Z2636,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),Z2044,(R Z2911 u116 116)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4013,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R u91 Z1389 91) u123 123),(R u37 Z2285 37),Z3246⟩,⟨⟨Z565,Z4118,Z565,Z565⟩,Z1730,(R u79 Z2415 79),Z3505⟩,⟨(R Z962 u27 27),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1195,Z2060,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R u21 Z1461 21),Z2330,Z3307⟩,⟨⟨(R u79 Z657 79),Z4136,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1771,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3564⟩,⟨Z1005,(R u37 Z1912 37),(R u114 Z2797 114),Z3786⟩⟩,⟨⟨⟨Z158,(R Z3954 u78 78),Z158,Z158⟩,(R u57 Z1242 57),(R (R Z2138 u44 44) u58 58),Z3155⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,(R (R Z1550 u78 78) u96 96),Z2350,Z3331⟩,⟨⟨(R u79 Z812 79),Z4160,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1809,(R u121 (R u114 Z2516 114) 121),Z3635⟩,⟨(R Z1041 u116 116),(R u37 Z1969 37),Z2840,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),Z2022,(R Z2885 u64 64)⟩,⟨⟨Z188,Z3998,Z188,Z188⟩,(R Z1337 u122 122),(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4104,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2388,Z3446⟩,⟨(R u114 Z922 114),(R (R Z1865 u108 108) u116 116),(R (R Z2644 u116 116) u123 123),Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3918 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),Z2048,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z334 79),Z4017,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R u91 Z1393 91) u123 123),Z2299,(R Z3260 u123 123)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4122,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u114 Z1750 114),Z2420,Z3510⟩,⟨(R u91 Z970 91),(R u101 Z1894 101),Z2753,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,(R u57 Z2070 57),Z3105⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,(R u85 Z1481 85),Z2336,(R Z3315 u96 96)⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z4140,(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,Z1782,Z2464,Z3570⟩,⟨(R Z1014 u28 28),(R u101 Z1933 101),Z2806,Z3792⟩⟩,⟨⟨⟨Z164,(R (R Z3958 u60 60) u78 78),Z164,Z164⟩,(R u121 Z1271 121),(R (R Z2142 u10 10) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z500,Z4084,Z500,Z500⟩,(R u32 Z1562 32),Z2356,Z3339⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4164,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1814,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3645⟩,⟨(R u85 Z1060 85),Z1983,Z2850,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2028,Z2894⟩,⟨⟨Z247,Z4004,Z247,Z247⟩,(R u91 Z1368 91),(R (R Z2217 u108 108) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4109,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2404 u15 15),Z3454⟩,⟨(R u114 Z927 114),(R (R Z1869 u108 108) u116 116),Z2654,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2052,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z346 79),Z4023,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u91 Z1428 91),(R u101 Z2311 101),Z3292⟩,⟨⟨(R Z613 u108 108),Z4127,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u114 Z1754 114),(R u79 Z2426 79),Z3517⟩,⟨(R u91 Z982 91),(R u101 (R Z1904 u69 69) 101),(R Z2778 u50 50),Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3943 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1488 85),Z2342,Z3319⟩,⟨⟨(R u79 Z759 79),Z4152,(R u79 Z759 79),(R u79 Z759 79)⟩,Z1788,(R Z2482 u108 108),Z3614⟩,⟨Z1023,(R u101 Z1938 101),Z2814,Z3817⟩⟩,⟨⟨⟨Z176,Z3982,Z176,Z176⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),Z2152,Z3187⟩,⟨⟨(R Z507 u78 78),Z4090,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u79 Z1595 79),Z2367,Z3378⟩,⟨(R u85 (R u65 Z862 65) 85),Z1819,Z2594,Z3656⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),Z2855,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u101 Z1999 101),Z2872⟩,⟨⟨Z181,Z3991,Z181,Z181⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z2168 u122 122),Z3200⟩,⟨⟨Z521,(R Z4097 u60 60),Z521,Z521⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2379 u78 78),Z3432⟩,⟨Z894,(R Z1840 u44 44),(R Z2618 u59 59),Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3908,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1130 21),Z2035,(R Z2908 u116 116)⟩,⟨⟨Z289,Z4010,Z289,Z289⟩,(R u91 Z1375 91),Z2276,Z3240⟩,⟨⟨(R u79 Z556 79),Z4114,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1723,(R u79 Z2412 79),Z3496⟩,⟨Z943,(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37),Z3721⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3930,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),Z2057,(R u121 Z2944 121)⟩,⟨⟨Z388,Z4029,Z388,Z388⟩,Z1440,(R u101 Z2322 101),Z3301⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,Z1760,Z2437,Z3525⟩,⟨Z996,(R u37 Z1909 37),Z2794,Z3773⟩⟩,⟨⟨⟨Z151,(R Z3950 u78 78),Z151,Z151⟩,(R Z1230 u96 96),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1544,Z2347,Z3326⟩,⟨⟨(R u79 Z776 79),(R Z4157 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,Z1800,(R Z2487 u108 108),Z3619⟩,⟨(R Z1038 u116 116),(R u37 Z1959 37),Z2837,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2016,(R Z2881 u64 64)⟩,⟨⟨Z185,Z3995,Z185,Z185⟩,Z1328,Z2188,(R Z3207 u122 122)⟩,⟨⟨(R u91 Z541 91),Z4101,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2383,Z3437⟩,⟨(R Z906 u50 50),Z1845,Z2639,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2045,(R u57 Z2923 57)⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,(R (R u91 Z1390 91) u123 123),(R u37 Z2287 37),Z3252⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z4119,(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,(R Z1735 u50 50),Z2416,Z3506⟩,⟨(R u91 Z967 91),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3935,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1197 32),Z2061,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z403,Z4033,Z403,Z403⟩,(R u21 Z1467 21),Z2332,(R Z3312 u96 96)⟩,⟨⟨(R u79 Z660 79),Z4137,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1773,(R (R Z2459 u16 16) u64 64),Z3566⟩,⟨(R Z1010 u28 28),(R u37 Z1913 37),(R u114 Z2798 114),Z3787⟩⟩,⟨⟨⟨Z159,(R Z3955 u78 78),Z159,Z159⟩,(R u57 Z1245 57),(R (R Z2139 u10 10) u44 44),Z3158⟩,⟨⟨Z489,Z4081,Z489,Z489⟩,(R (R Z1552 u78 78) u96 96),Z2351,Z3333⟩,⟨⟨Z821,Z4161,Z821,Z821⟩,Z1810,(R u114 Z2574 114),Z3639⟩,⟨(R u21 Z1045 21),(R u37 Z1971 37),Z2841,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2023,Z2887⟩,⟨⟨Z189,Z3999,Z189,Z189⟩,(R Z1338 u122 122),(R (R Z2195 u44 44) u59 59),Z3227⟩,⟨⟨(R u79 Z545 79),Z4105,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2390,Z3447⟩,⟨Z923,(R Z1866 u108 108),(R (R Z2645 u116 116) u123 123),Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2049,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z335 79),Z4020,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u91 Z1422 91),(R u101 Z2304 101),(R Z3262 u123 123)⟩,⟨⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z4123,(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44)⟩,Z1751,(R u79 Z2421 79),Z3512⟩,⟨(R u91 Z971 91),(R u101 Z1895 101),Z2767,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1202 32),(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1482 85),Z2339,(R Z3316 u96 96)⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z4148,(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,Z1783,Z2469,Z3596⟩,⟨(R Z1015 u28 28),(R u101 Z1934 101),Z2811,Z3800⟩⟩,⟨⟨⟨Z172,(R Z3959 u78 78),Z172,Z172⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z501,Z4085,Z501,Z501⟩,(R (R Z1579 u15 15) u27 27),Z2358,Z3341⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4165 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1815,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3652⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),Z2851,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R u85 Z1109 85),Z2029,Z2899⟩,⟨⟨Z265,Z4005,Z265,Z265⟩,(R u91 Z1369 91),(R (R Z2219 u108 108) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4110,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2406 u15 15),Z3456⟩,⟨(R u114 Z928 114),(R (R Z1870 u108 108) u116 116),Z2657,Z3715⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,(R u85 Z1169 85),Z2053,(R u121 Z2940 121)⟩,⟨⟨(R Z349 u69 69),Z4024,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1429 91),(R u101 Z2313 101),Z3293⟩,⟨⟨(R Z614 u108 108),Z4128,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u114 Z1755 114),(R u79 Z2427 79),Z3519⟩,⟨Z985,Z1905,(R u114 Z2790 114),Z3762⟩⟩,⟨⟨⟨Z139,(R Z3944 u78 78),Z139,Z139⟩,Z1221,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),Z4044,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1490 85),Z2343,Z3321⟩,⟨⟨(R u79 Z771 79),Z4153,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1796,(R Z2483 u108 108),Z3615⟩,⟨Z1027,(R u101 Z1939 101),Z2815,Z3820⟩⟩,⟨⟨⟨Z177,Z3983,Z177,Z177⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2161,Z3193⟩,⟨⟨(R Z508 u78 78),Z4091,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u91 (R u79 Z1596 79) 91),Z2369,Z3380⟩,⟨(R u85 (R u65 Z868 65) 85),Z1822,Z2607,Z3658⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),Z2856,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1079 21),(R u101 Z2000 101),Z2875⟩,⟨⟨Z182,Z3992,Z182,Z182⟩,Z1316,(R (R Z2169 u108 108) u122 122),Z3204⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R Z4098 u60 60),(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2380 u78 78),Z3433⟩,⟨Z895,(R Z1842 u44 44),(R Z2619 u59 59),Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3909,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1131 21),Z2042,Z2909⟩,⟨⟨Z292,(R Z4011 u60 60),Z292,Z292⟩,(R u91 Z1378 91),(R u37 Z2278 37),Z3241⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4115,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,Z1725,Z2413,Z3500⟩,⟨Z946,(R u37 Z1880 37),(R u37 (R u21 Z2719 21) 37),Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1191 32),Z2058,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z396,Z4030,Z396,Z396⟩,(R Z1446 u96 96),Z2325,Z3302⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4134,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1765,(R (R Z2456 u44 44) u64 64),Z3536⟩,⟨Z1001,(R u37 Z1910 37),Z2795,Z3774⟩⟩,⟨⟨⟨Z155,(R Z3951 u78 78),Z155,Z155⟩,(R Z1232 u96 96),Z2112,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1547 u78 78) u96 96),Z2348,Z3327⟩,⟨⟨(R u79 Z808 79),Z4158,(R u79 Z808 79),(R u79 Z808 79)⟩,Z1801,Z2488,Z3620⟩,⟨(R Z1039 u116 116),(R u37 Z1960 37),Z2838,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1086 21),Z2017,(R Z2883 u64 64)⟩,⟨⟨Z186,Z3996,Z186,Z186⟩,Z1331,(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z542,Z4102,Z542,Z542⟩,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2385,Z3439⟩,⟨Z920,Z1848,(R (R Z2641 u116 116) u123 123),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1154,Z2046,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z331 79),Z4015,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R u91 Z1391 91) u123 123),(R u37 Z2291 37),(R Z3258 u123 123)⟩,⟨⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z4120,(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44)⟩,(R Z1737 u50 50),(R u79 Z2417 79),Z3508⟩,⟨Z968,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1199 32),Z2064,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,(R Z1470 u30 30),Z2333,(R Z3313 u96 96)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4138 u60 60),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1774,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3568⟩,⟨(R Z1011 u28 28),(R u37 Z1915 37),Z2799,Z3789⟩⟩,⟨⟨⟨Z160,(R Z3956 u78 78),Z160,Z160⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z495,Z4082,Z495,Z495⟩,Z1553,Z2353,Z3335⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z4162 u60 60),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,Z1811,(R u114 Z2577 114),Z3641⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),Z2842,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2025,Z2888⟩,⟨⟨Z190,Z4000,Z190,Z190⟩,(R Z1339 u122 122),Z2207,Z3231⟩,⟨⟨(R u91 Z546 91),Z4107,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u37 (R u1 Z1677 1) 37),Z2394,Z3449⟩,⟨(R u114 Z924 114),(R Z1867 u116 116),(R Z2646 u123 123),Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3921,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2050,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z343 79),Z4021,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u91 Z1423 91),(R u101 Z2307 101),(R Z3263 u123 123)⟩,⟨⟨Z603,Z4124,Z603,Z603⟩,(R u114 Z1752 114),(R u79 Z2424 79),Z3514⟩,⟨(R u91 Z979 91),(R u101 Z1896 101),Z2768,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3941 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z421 1),Z4040,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1484 85),Z2340,Z3317⟩,⟨⟨(R u79 Z751 79),Z4150,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1785,Z2475,Z3610⟩,⟨Z1017,(R u101 Z1936 101),Z2812,Z3810⟩⟩,⟨⟨⟨Z174,(R Z3960 u78 78),Z174,Z174⟩,(R u121 (R u91 Z1277 91) 121),Z2148,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z505,Z4086,Z505,Z505⟩,(R u91 (R u79 Z1591 79) 91),Z2361,Z3351⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1817,(R (R u114 Z2592 114) u122 122),Z3653⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),Z2852,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3905,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1110 85),Z2030,Z2900⟩,⟨⟨(R Z270 u5 5),Z4007,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1370 91),(R (R Z2220 u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),(R Z4111 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2408 u15 15),Z3458⟩,⟨(R u114 Z929 114),(R u37 Z1873 37),Z2666,Z3716⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,(R u85 Z1170 85),Z2054,(R u121 Z2941 121)⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,(R u91 Z1430 91),(R u101 Z2316 101),Z3295⟩,⟨⟨(R Z615 u108 108),Z4129,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1756,(R u79 Z2428 79),Z3521⟩,⟨Z989,(R u37 Z1906 37),(R u114 Z2791 114),Z3763⟩⟩,⟨⟨⟨Z141,(R Z3947 u78 78),Z141,Z141⟩,Z1224,(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1493 85),Z2344,Z3322⟩,⟨⟨(R u79 Z772 79),Z4154,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1797,(R Z2484 u108 108),Z3616⟩,⟨Z1029,(R u101 Z1941 101),Z2823,Z3823⟩⟩,⟨⟨⟨Z178,Z3984,Z178,Z178⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z2164 u108 108) u122 122),Z3194⟩,⟨⟨(R Z511 u78 78),Z4093,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u91 Z1597 91),Z2372,Z3424⟩,⟨(R u85 (R u65 Z873 65) 85),Z1830,Z2613,Z3660⟩,⟨(R u85 Z1069 85),(R u101 Z1996 101),Z2858,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2009,Z2878⟩,⟨⟨Z183,Z3993,Z183,Z183⟩,Z1319,Z2170,(R Z3205 u122 122)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4099,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2381 u78 78),Z3434⟩,⟨Z897,(R Z1843 u44 44),(R Z2620 u59 59),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3912,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2043,(R Z2910 u116 116)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4012 u60 60),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u91 Z1384 91),(R u37 Z2281 37),Z3245⟩,⟨⟨(R u91 Z558 91),Z4117,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1727,Z2414,Z3501⟩,⟨(R Z957 u27 27),(R u37 Z1885 37),(R u37 (R u21 Z2720 21) 37),Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1193 32),Z2059,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z401,(R Z4031 u60 60),Z401,Z401⟩,Z1447,Z2329,Z3304⟩,⟨⟨(R u79 Z656 79),Z4135,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1770,(R (R Z2457 u16 16) u44 44),Z3563⟩,⟨Z1002,(R u37 Z1911 37),(R u114 Z2796 114),Z3784⟩⟩,⟨⟨⟨Z156,(R Z3952 u78 78),Z156,Z156⟩,Z1235,Z2117,(R u121 Z3150 121)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,(R (R Z1549 u78 78) u96 96),Z2349,Z3328⟩,⟨⟨(R u79 Z810 79),Z4159,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1808,(R Z2511 u50 50),Z3632⟩,⟨(R Z1040 u116 116),(R u37 Z1961 37),Z2839,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2019,(R Z2884 u64 64)⟩,⟨⟨Z187,Z3997,Z187,Z187⟩,(R Z1336 u122 122),(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u79 Z543 79),Z4103,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1659,Z2387,Z3445⟩,⟨Z921,Z1851,(R (R Z2642 u116 116) u123 123),Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3917,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2047,(R u57 Z2925 57)⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,(R (R u91 Z1392 91) u123 123),(R u37 Z2296 37),(R Z3259 u123 123)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z4121 u60 60),(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1749,(R u79 Z2418 79),Z3509⟩,⟨Z969,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3937 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1200 32),(R u57 Z2067 57),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,(R u85 Z1475 85),Z2335,(R Z3314 u96 96)⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z4139,(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,Z1775,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3569⟩,⟨(R Z1013 u28 28),(R u101 Z1932 101),Z2803,Z3791⟩⟩,⟨⟨⟨Z161,(R Z3957 u78 78),Z161,Z161⟩,(R u121 Z1268 121),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,(R u32 Z1557 32),Z2354,Z3337⟩,⟨⟨Z830,Z4163,Z830,Z830⟩,Z1813,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3644⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),Z2849,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2026,Z2893⟩,⟨⟨Z191,Z4003,Z191,Z191⟩,(R Z1340 u122 122),Z2211,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,(R u37 (R u1 Z1678 1) 37),Z2399,Z3452⟩,⟨(R u114 Z925 114),(R (R Z1868 u108 108) u116 116),Z2653,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2051,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z344 79),Z4022,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u91 Z1424 91),(R u101 Z2310 101),Z3291⟩,⟨⟨Z612,Z4126,Z612,Z612⟩,Z1753,Z2425,Z3515⟩,⟨(R u91 Z980 91),(R u101 Z1898 101),(R Z2776 u50 50),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3942 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z423 1),Z4041,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u85 Z1487 85),Z2341,Z3318⟩,⟨⟨(R u79 Z756 79),(R Z4151 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1787,Z2477,Z3613⟩,⟨Z1018,(R u101 Z1937 101),Z2813,Z3816⟩⟩,⟨⟨⟨Z175,Z3981,Z175,Z175⟩,Z1288,Z2150,Z3186⟩,⟨⟨(R Z506 u78 78),Z4089,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u91 Z1592 91),Z2366,Z3372⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4167,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1818,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3654⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),Z2853,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),Z2031,(R Z2906 u116 116)⟩,⟨⟨Z285,Z4008,Z285,Z285⟩,(R u91 Z1372 91),(R (R Z2221 u108 108) u123 123),(R Z3237 u59 59)⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u101 (R u65 Z1704 65) 101),Z2409,Z3491⟩,⟨Z930,(R u37 Z1875 37),(R (R Z2668 u50 50) u60 60),Z3718⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3928,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2055,(R u121 Z2942 121)⟩,⟨⟨Z365,Z4027,Z365,Z365⟩,Z1434,(R u101 Z2317 101),Z3296⟩,⟨⟨(R Z616 u108 108),(R Z4130 u60 60),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u114 Z1757 114),Z2429,Z3522⟩,⟨Z990,(R u37 Z1907 37),(R u114 Z2792 114),Z3764⟩⟩,⟨⟨⟨Z149,(R Z3948 u78 78),Z149,Z149⟩,Z1227,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1496,Z2345,Z3323⟩,⟨⟨(R u79 Z773 79),Z4155,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1798,Z2485,Z3617⟩,⟨Z1036,Z1957,Z2824,Z3825⟩⟩,⟨⟨⟨Z179,Z3989,Z179,Z179⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2166 u108 108) u122 122),Z3198⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,(R u91 (R u79 Z1598 79) 91),(R Z2377 u78 78),Z3427⟩,⟨(R u85 (R u65 Z875 65) 85),Z1831,(R Z2615 u59 59),Z3661⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z2859,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
