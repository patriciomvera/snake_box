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
private def s2610358 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819325107) (lf 13208364209916567371846) (lf 98966247473176)) (node (lf 7674638256168252833928) (lf 127007083520135) (lf 1153054011597390000) (lf 131952670539816)) (node (lf 10805797015) (lf 16040714383) (lf 141303956250849) (lf 139653010145376)) (node (lf 892973) (lf 14832853147) (lf 3244363) (lf 892973))) (node (node (lf 11074117765) (lf 8523341883) (lf 876643) (lf 12080021532)) (node (lf 46731190542357) (lf 114912455614661) (lf 17181909176) (lf 139650057355316)) (node (lf 1859747) (lf 132505178579145) (lf 3383707) (lf 17047683198)) (node (lf 11745419407) (lf 139103053766869) (lf 3318163) (lf 11745419407))) (node (node (lf 11208351879) (lf 1614019) (lf 9298240007368015970476) (lf 12080930868)) (node (lf 954862087250813074) (lf 1695939) (lf 141304224768237) (lf 17047249022)) (node (lf 11342766215) (lf 14698602707) (lf 3457321) (lf 11342766215)) (node (lf 1482931) (lf 123710025162959) (lf 3285391) (lf 1482931))) (node (node (lf 110511187370119) (lf 14295801989) (lf 8855513644349823500462) (lf 16107044899)) (node (lf 1237127) (lf 15906611405) (lf 141304358985919) (lf 131955623329876)) (node (lf 792726454291169416) (lf 1761367) (lf 3473729) (lf 792726454291169416)) (node (lf 12416606359) (lf 1585320401457348688) (lf 3359103) (lf 12416606359)))) (node (node (node (lf 1597573) (lf 1126004372998078618) (lf 127008828350631) (lf 116558433779736)) (node (lf 12013707411) (lf 127008023044231) (lf 811091) (lf 12080144436)) (node (lf 999903581216882830) (lf 62128917192783) (lf 3187075) (lf 138553901154406)) (node (lf 15906218149) (lf 9224371956933029675162) (lf 3359055) (lf 15906218149))) (node (node (lf 13221798021) (lf 17114325179) (lf 1925347) (lf 14227767324)) (node (lf 46732801187861) (lf 936859236700815496) (lf 8523849851) (lf 14228676692)) (node (lf 10773132750418740527108) (lf 8855446076609906966728) (lf 3277077) (lf 10773132750418740527108)) (node (lf 1450033) (lf 139103053717709) (lf 3473761) (lf 1450033))) (node (node (lf 13356032135) (lf 1613893) (lf 62129856897071) (lf 13422362659)) (node (lf 47830433718279) (lf 1053962173398220994) (lf 140754468946156) (lf 126457259802696)) (node (lf 8486285992611741450374) (lf 1744981) (lf 3260715) (lf 8486285992611741450374)) (node (lf 1466515) (lf 140202699612375) (lf 3441009) (lf 1466515))) (node (node (lf 110512261177481) (lf 56630151028807) (lf 13577312605488510992464) (lf 16912449571)) (node (lf 1253401) (lf 7449747535) (lf 1153061709118554302) (lf 123159664394326)) (node (lf 385069) (lf 1540282755446358038) (lf 3178821) (lf 385069)) (node (lf 104465954128038) (lf 1153045214564941984) (lf 3473791) (lf 104465954128038)))) (node (node (node (lf 1335443) (lf 434221) (lf 127008761233574) (lf 10201423896)) (node (lf 7748434236364146507923) (lf 1646665) (lf 2056403) (lf 117659824472116)) (node (lf 123156108083344) (lf 62128917192777) (lf 3260675) (lf 2031851)) (node (lf 7449485359) (lf 53332555767885) (lf 3490133) (lf 7449485359))) (node (node (lf 4764803079) (lf 2089151) (lf 16980517101) (lf 876572)) (node (lf 117108257235091) (lf 114362699776136) (lf 16980599003) (lf 15436636262)) (node (lf 12148056197) (lf 5839167571) (lf 3424537) (lf 12148056197)) (node (lf 3288670225) (lf 53332690034775) (lf 3359079) (lf 3288670225))) (node (node (lf 40134925950983) (lf 11953868503918561476612) (lf 140203907735783) (lf 14362001443)) (node (lf 10268893319) (lf 7315529805) (lf 2089087) (lf 16644636744)) (node (lf 10920940888539839889416) (lf 1531270608053633044) (lf 3391797) (lf 10920940888539839889416)) (node (lf 101716973740197) (lf 14967038159) (lf 3539313) (lf 101716973740197))) (node (node (lf 112161729912964) (lf 56630687883271) (lf 13577312604388730732592) (lf 98967321215016)) (node (lf 153933305790472) (lf 100949364644900102929432590) (lf 141304359002361) (lf 16644751446)) (node (lf 1532077) (lf 118211661586583) (lf 3375433) (lf 1532077)) (node (lf 104465551376534) (lf 15235326117) (lf 98965710602256) (lf 104465551376534)))) (node (node (node (lf 4630814725) (lf 1024045) (lf 57731273269289) (lf 139648178307096)) (node (lf 46730922074131) (lf 12101532530700077023300) (lf 1728691) (lf 15772057652)) (node (lf 417827) (lf 132505178595529) (lf 3350935) (lf 16644964464)) (node (lf 7449468943) (lf 68725987057693) (lf 3473751) (lf 7449468943))) (node (node (lf 79187223900077411688054791) (lf 565315) (lf 139104396091565) (lf 17046683676)) (node (lf 117110136316053) (lf 12175328519692063703106) (lf 16846119099) (lf 16107724912)) (node (lf 56627600613383) (lf 5839151123) (lf 3309861) (lf 56627600613383)) (node (lf 132503030849681) (lf 69825498701903) (lf 3506535) (lf 132503030849681))) (node (node (lf 40133852274697) (lf 117111478853765) (lf 140203773452495) (lf 15435874339)) (node (lf 14429659287) (lf 15906513101) (lf 1720444884832075838) (lf 123159530176596)) (node (lf 92919941079177) (lf 120960574963860) (lf 3277119) (lf 92919941079177)) (node (lf 828761849185206420) (lf 53332690051153) (lf 3219847) (lf 828761849185206420))) (node (node (lf 927837190414786694) (lf 127007486189767) (lf 141303419347121) (lf 116559507521576)) (node (lf 828750302635278472) (lf 14966972615) (lf 141304358969569) (lf 15772418144)) (node (lf 1053944579064430754) (lf 122060220711062) (lf 3490121) (lf 1053944579064430754)) (node (lf 16711622825) (lf 129757540286628) (lf 10200776728) (lf 16711622825))))) (node (node (node (node (lf 1106053) (lf 16845889723) (lf 13208364209916567371814) (lf 10201096216)) (node (lf 1204243) (lf 127008023109831) (lf 1007715) (lf 16644374568)) (node (lf 14966595727) (lf 1712209) (lf 1157564759124345056) (lf 15435915366)) (node (lf 11879686309) (lf 14967070931) (lf 3260747) (lf 11879686309))) (node (node (lf 13221601413) (lf 8523341871) (lf 1007723) (lf 548892)) (node (lf 29138736029701) (lf 110514274869385) (lf 2039992) (lf 13422362691)) (node (lf 1351717) (lf 114912724066449) (lf 3408135) (lf 139654889193596)) (node (lf 16040452263) (lf 123709890928845) (lf 3375457) (lf 16040452263))) (node (node (lf 13355835527) (lf 1630403) (lf 1957999) (lf 1597475)) (node (lf 954862087250813060) (lf 1794255) (lf 141304224768221) (lf 116561655005256)) (node (lf 15503532199) (lf 14430134419) (lf 3506473) (lf 15503532199)) (node (lf 12550840499) (lf 140202833862871) (lf 3342703) (lf 12550840499))) (node (node (lf 110512261111943) (lf 7822338331541218279556) (lf 9372026984762365821102) (lf 16107462768)) (node (lf 14429642887) (lf 15906480269) (lf 141304358887647) (lf 16644735060)) (node (lf 828755251310133384) (lf 52232641470487) (lf 3506497) (lf 828755251310133384)) (node (lf 12819308711) (lf 193520556818512) (lf 3383707) (lf 12819308711)))) (node (node (node (lf 1204359) (lf 483381) (lf 131407143297191) (lf 117657945423896)) (node (lf 14161191059) (lf 7896134315035445444742) (lf 679987) (lf 13087703092)) (node (lf 10805780625) (lf 53331750395977) (lf 3195139) (lf 16107044971)) (node (lf 15906218125) (lf 1810525) (lf 3375445) (lf 15906218125))) (node (node (lf 7231862348606289805445) (lf 17114325179) (lf 2056427) (lf 14362001436)) (node (lf 46732801122309) (lf 936859236700815496) (lf 8523833435) (lf 14362894422)) (node (lf 99517145063557) (lf 8855378520966094717072) (lf 3211543) (lf 99517145063557)) (node (lf 3288719401) (lf 1008927827197329612) (lf 3490145) (lf 3288719401))) (node (node (lf 1122313) (lf 46734412161093) (lf 69826572574799) (lf 13423108168)) (node (lf 1252013892092182534) (lf 1679437) (lf 140754468946140) (lf 13422649416)) (node (lf 1384489) (lf 51132995510293) (lf 3309867) (lf 1384489)) (node (lf 1482805) (lf 14967070935) (lf 3457393) (lf 1482805))) (node (node (lf 110512261243017) (lf 56630687899719) (lf 13577312605488510992432) (lf 16912769148)) (node (lf 13745439023113) (lf 7449731143) (lf 1153061709118423230) (lf 14362173526)) (node (lf 10994736881380318609442) (lf 1540278906820018198) (lf 3211591) (lf 10994736881380318609442)) (node (lf 104465954128022) (lf 1859683) (lf 3506559) (lf 104465954128022)))) (node (node (node (lf 1597587) (lf 434205) (lf 130857387475110) (lf 131951596797976)) (node (lf 1220629) (lf 44535120453701) (lf 2056371) (lf 123157382692916)) (node (lf 1335331) (lf 62127843385361) (lf 3293443) (lf 16912449643)) (node (lf 7449468967) (lf 68725987057749) (lf 3539285) (lf 7449468967))) (node (node (lf 2617434119) (lf 17114325167) (lf 16175177933) (lf 16107044892)) (node (lf 117110136283283) (lf 876621) (lf 16980598971) (lf 876611)) (node (lf 6641602578041397330052) (lf 6107603027) (lf 3473689) (lf 6641602578041397330052)) (node (lf 7583703081) (lf 69825498701915) (lf 3408231) (lf 7583703081))) (node (node (lf 22541666164741) (lf 117111747322053) (lf 132507192058063) (lf 14362632278)) (node (lf 1253527) (lf 6241755205) (lf 69827243532351) (lf 138551887888456)) (node (lf 10920940892388331929608) (lf 1531274456545656852) (lf 3473717) (lf 10920940892388331929608)) (node (lf 101716973625493) (lf 17114587351) (lf 3359091) (lf 101716973625493))) (node (node (lf 9731956871) (lf 98530627489893313900199942) (lf 141303419363565) (lf 11274838056)) (node (lf 153933305774088) (lf 14027448519) (lf 141304359002353) (lf 138552827412566)) (node (lf 1925293) (lf 122060220809414) (lf 3408201) (lf 1925293)) (node (lf 12416622761) (lf 15839543492) (lf 13087408144) (lf 12416622761)))) (node (node (node (lf 10000343173) (lf 1024029) (lf 62129453998121) (lf 286748)) (node (lf 46732801122323) (lf 12101532526851584983048) (lf 137454121795762) (lf 131953475846196)) (node (lf 1351843) (lf 114912858284177) (lf 3416479) (lf 138554572243056)) (node (lf 11879702695) (lf 105181121517887267174711324) (lf 3490135) (lf 11879702695))) (node (node (lf 10134560903) (lf 581699) (lf 16980484301) (lf 11274616867)) (node (lf 117110136283269) (lf 1695949) (lf 9372081034554964132026) (lf 2031683)) (node (lf 10846892702916925472774) (lf 14430150867) (lf 3309863) (lf 10846892702916925472774)) (node (lf 1080961229026328744) (lf 69825364451415) (lf 3539303) (lf 1080961229026328744))) (node (node (lf 40134926082057) (lf 13490495621) (lf 140203773452463) (lf 15436374118)) (node (lf 1237139) (lf 14832738501) (lf 1720444884831944766) (lf 126458065109076)) (node (lf 97318121808009) (lf 117112082825364) (lf 3375425) (lf 97318121808009)) (node (lf 99517749035156) (lf 1585320401457348688) (lf 3391869) (lf 99517749035156))) (node (node (lf 10035389090457605750792) (lf 113812943986823) (lf 1153054011731837136) (lf 117659019165736)) (node (lf 1946329101) (lf 16040714439) (lf 141304224751857) (lf 131956428636256)) (node (lf 1417261) (lf 999917328870719638) (lf 3539273) (lf 1417261)) (node (lf 16711622809) (lf 15839297700) (lf 10200834072) (lf 16711622809))))) (node (node (node (node (lf 1204357) (lf 12550824091) (lf 13208337187768711561254) (lf 13087473688)) (node (lf 5570224147) (lf 118211393151111) (lf 1007699) (lf 138549740404776)) (node (lf 999887088542466190) (lf 53331750412361) (lf 1157564758855909600) (lf 131956831289446)) (node (lf 15906250925) (lf 14698569883) (lf 3293515) (lf 15906250925))) (node (node (lf 11074183301) (lf 1432213954964701230) (lf 1941739) (lf 1597468)) (node (lf 46730922074117) (lf 114912455614601) (lf 17181909176) (lf 13423370312)) (node (lf 29140078370853) (lf 132506252353737) (lf 3457297) (lf 29140078370853)) (node (lf 16040583343) (lf 139103322218709) (lf 3408225) (lf 16040583343))) (node (node (lf 11208417415) (lf 1728707) (lf 69826572574823) (lf 1335363)) (node (lf 1237015) (lf 1925327) (lf 141304224653533) (lf 117661166649416)) (node (lf 15503581351) (lf 14698569875) (lf 3522857) (lf 15503581351)) (node (lf 12148170899) (lf 15101321431) (lf 3375473) (lf 12148170899))) (node (node (lf 110510650499205) (lf 1630279) (lf 9372022478413690945710) (lf 2031651)) (node (lf 1761431) (lf 1695823) (lf 140204578824383) (lf 138552693194836)) (node (lf 828759099802173576) (lf 52232641372183) (lf 3522881) (lf 828759099802173576)) (node (lf 12819308695) (lf 193520556802128) (lf 3408255) (lf 12819308695)))) (node (node (node (lf 1335431) (lf 483357) (lf 130857387704518) (lf 123155503644696)) (node (lf 14161207443) (lf 8486430125394151096454) (lf 1666398938913718322) (lf 109963242962996)) (node (lf 15100813465) (lf 62127843418185) (lf 3227907) (lf 16108052592)) (node (lf 3288719399) (lf 53332555817045) (lf 3391829) (lf 3288719399))) (node (node (lf 1105927) (lf 1564847) (lf 1941613) (lf 15033171996)) (node (lf 83418980840616371454885892) (lf 110514207752328) (lf 8523833403) (lf 15033983072)) (node (lf 12148088997) (lf 8855446076609906966672) (lf 3375385) (lf 12148088997)) (node (lf 7583703087) (lf 1135030266232520908) (lf 3514795) (lf 7583703087))) (node (node (lf 22541666164743) (lf 46734143692805) (lf 69826572574767) (lf 14227767331)) (node (lf 10268893331) (lf 5436448837) (lf 139105000063196) (lf 15772221512)) (node (lf 10920688686960707141640) (lf 1531274456545771588) (lf 3326251) (lf 10920688686960707141640)) (node (lf 3557072917) (lf 17114587355) (lf 3482023) (lf 3557072917))) (node (node (lf 6198790635083801870468) (lf 47833655336967) (lf 13577312605488510795824) (lf 17046683683)) (node (lf 153933305790484) (lf 5302181903) (lf 1153061708313116862) (lf 15772336214)) (node (lf 1433773) (lf 1540282755446259734) (lf 3227975) (lf 1433773)) (node (lf 101167016493206) (lf 1892579) (lf 3539327) (lf 101167016493206)))) (node (node (node (lf 873787397950718084) (lf 1024053) (lf 62129454243913) (lf 16644243480)) (node (lf 15944596496403) (lf 40136939708425) (lf 1859795) (lf 126455917625396)) (node (lf 303139) (lf 62128917192721) (lf 3318163) (lf 17046683755)) (node (lf 4228243471) (lf 53332555767837) (lf 3359063) (lf 4228243471))) (node (node (lf 4764917767) (lf 21475344432) (lf 16175177901) (lf 2031644)) (node (lf 99516071190661) (lf 876623) (lf 17114816731) (lf 1597547)) (node (lf 1368103) (lf 5704933395) (lf 3490073) (lf 1368103)) (node (lf 62125695639569) (lf 53332690001999) (lf 3424615) (lf 62125695639569))) (node (node (lf 40133852209157) (lf 13758963909) (lf 132507192058031) (lf 15033172003)) (node (lf 10268893319) (lf 14027432133) (lf 69826438225983) (lf 139651399532616)) (node (lf 10920940892388331913224) (lf 117112149942421) (lf 3506485) (lf 10920940892388331913224)) (node (lf 101167217918116) (lf 17114587343) (lf 3252619) (lf 101167217918116))) (node (node (lf 113809185431687) (lf 98531217785703672605851654) (lf 132507192107217) (lf 13087604776)) (node (lf 101715631349909) (lf 14966989007) (lf 141304359002337) (lf 126458870415456)) (node (lf 1433763) (lf 122060220809366) (lf 3424585) (lf 1433763)) (node (lf 12416622745) (lf 15839543460) (lf 123154966773776) (lf 12416622745)))) (node (node (node (lf 11074084997) (lf 8389042205) (lf 893035) (lf 1335324)) (node (lf 15944596496389) (lf 12101532530700077023240) (lf 2097401) (lf 16644472884)) (node (lf 1368227) (lf 132506252353743) (lf 3449251) (lf 139654083887216)) (node (lf 16040468655) (lf 123709890978005) (lf 3539287) (lf 16040468655))) (node (node (lf 11208302727) (lf 680003) (lf 16980484269) (lf 11275624488)) (node (lf 810731505810817156) (lf 1679555) (lf 2072701) (lf 2031811)) (node (lf 10847144907794593103878) (lf 14698586323) (lf 3375401) (lf 10847144907794593103878)) (node (lf 1080961229026328720) (lf 69825364418639) (lf 3309933) (lf 1080961229026328720))) (node (node (lf 84122371432583) (lf 14295867589) (lf 131407143362735) (lf 1335403)) (node (lf 14429642899) (lf 15906480325) (lf 1720444884026638398) (lf 14227955796)) (node (lf 101716168319113) (lf 990909030104334484) (lf 3408193) (lf 101716168319113)) (node (lf 101167217803412) (lf 1585320401457348688) (lf 3416479) (lf 101167217803412))) (node (node (lf 10035389090457605734408) (lf 127008023060679) (lf 1085498367919390896) (lf 123156577386536)) (node (lf 6241361941) (lf 13893165199) (lf 141304224751841) (lf 16644833376)) (node (lf 7315267629) (lf 14967087323) (lf 3162443) (lf 7315267629)) (node (lf 136901614280873) (lf 1892455) (lf 10939990040) (lf 136901614280873))))) (node (node (node (node (lf 1335429) (lf 16845856923) (lf 13208364209916567142438) (lf 109961363914776)) (node (lf 10134659219) (lf 127007486173319) (lf 1007667) (lf 139649252048936)) (node (lf 999903581619536014) (lf 62127843434569) (lf 3162371) (lf 16644882534)) (node (lf 11611185293) (lf 16846119067) (lf 3342667) (lf 11611185293))) (node (node (lf 13221666949) (lf 1564859) (lf 1958123) (lf 13422362652)) (node (lf 46732801155093) (lf 114362699792580) (lf 2056315) (lf 14227767363)) (node (lf 29139809902597) (lf 132505178546321) (lf 3522833) (lf 29139809902597)) (node (lf 16040452239) (lf 139103322218701) (lf 3440993) (lf 16040452239))) (node (node (lf 13355901063) (lf 1859779) (lf 62129856897103) (lf 1597603)) (node (lf 47830433718291) (lf 1794243) (lf 1153060609606910172) (lf 123158724870216)) (node (lf 15503515783) (lf 8043744303020015894674) (lf 3244331) (lf 15503515783)) (node (lf 1532083) (lf 17114603743) (lf 3408241) (lf 1532083))) (node (node (lf 110511187370117) (lf 47834058006599) (lf 1974385) (lf 2031779)) (node (lf 14429642887) (lf 5436465223) (lf 1153061709118554334) (lf 139652204838996)) (node (lf 828759099802157192) (lf 1540282755446358086) (lf 3547567) (lf 828759099802157192)) (node (lf 12416508055) (lf 1153045214564942032) (lf 3441023) (lf 12416508055)))) (node (node (node (lf 1597575) (lf 1024059) (lf 130857387704486) (lf 126454038577176)) (node (lf 14161240211) (lf 8486466157489704943750) (lf 2056419) (lf 116560312827956)) (node (lf 15100813457) (lf 62128917192781) (lf 3252619) (lf 2031723)) (node (lf 4228259887) (lf 53332555816989) (lf 3424597) (lf 4228259887))) (node (node (lf 1543577607) (lf 17114325167) (lf 13429788191944845393964) (lf 15435874332)) (node (lf 99516071190675) (lf 114362699792520) (lf 17114833147) (lf 15435874371)) (node (lf 12148121765) (lf 1728595) (lf 3408153) (lf 12148121765)) (node (lf 3288703017) (lf 1826911) (lf 3539297) (lf 3288703017))) (node (node (lf 40133852209159) (lf 11953832472922519257092) (lf 110620845065368920025317422) (lf 14228414548)) (node (lf 118207768879251) (lf 6241787981) (lf 140754468831452) (lf 131954818023496)) (node (lf 10920940892388331929636) (lf 1531274456545771540) (lf 3375413) (lf 10920940892388331929636)) (node (lf 1387137825643986964) (lf 140202699579599) (lf 3506545) (lf 1387137825643986964))) (node (node (lf 7379454317793297612932) (lf 56629748359175) (lf 13577312605488242360368) (lf 17046986878)) (node (lf 1261021641035644936) (lf 7449731087) (lf 1148555359906676926) (lf 131955757547606)) (node (lf 1417379) (lf 122609976631495) (lf 3342663) (lf 1417379)) (node (lf 104465954029718) (lf 15906660517) (lf 10939924496) (lf 104465954029718)))) (node (node (node (lf 4630585349) (lf 368669) (lf 62129454243881) (lf 138548666662936)) (node (lf 29138736029715) (lf 44535120437257) (lf 1859763) (lf 12080472116)) (node (lf 319523) (lf 123709085573321) (lf 3326211) (lf 17047576702)) (node (lf 7449600047) (lf 53332555702301) (lf 3424599) (lf 7449600047))) (node (node (lf 4765048839) (lf 1597507) (lf 139104396091597) (lf 16912449564)) (node (lf 117108257235077) (lf 876635) (lf 17114816699) (lf 16107044931)) (node (lf 56628003282983) (lf 6107619411) (lf 3522841) (lf 56628003282983)) (node (lf 7583703057) (lf 69825498701911) (lf 3457383) (lf 7583703057))) (node (node (lf 22541666230281) (lf 14295834821) (lf 140203907735759) (lf 15033720928)) (node (lf 118207768879239) (lf 14832771277) (lf 1720444884832075870) (lf 117661971955796)) (node (lf 101716168335525) (lf 120960574963908) (lf 3522869) (lf 101716168335525)) (node (lf 101167217918100) (lf 1843297) (lf 3449251) (lf 101167217918100))) (node (node (lf 11745239183) (lf 118211393167559) (lf 141303419347153) (lf 109962437656616)) (node (lf 828750302635278484) (lf 16040730831) (lf 141304358969585) (lf 15033262176)) (node (lf 1532079) (lf 118211594469526) (lf 3457353) (lf 1532079)) (node (lf 16711622837) (lf 15168209060) (lf 16644177936) (lf 16711622837)))) (node (node (node (lf 13221568645) (lf 1564735) (lf 909419) (lf 11274616860)) (node (lf 29139004497941) (lf 12101532530700077006856) (lf 17181909176) (lf 138550545711156)) (node (lf 1466531) (lf 123709085556937) (lf 3547567) (lf 16913465468)) (node (lf 12819226791) (lf 139103322218715) (lf 3277149) (lf 12819226791))) (node (node (lf 13355786375) (lf 811075) (lf 15906480301) (lf 12080021539)) (node (lf 954846693886673028) (lf 1794253) (lf 1711436586065690716) (lf 16913031292)) (node (lf 11745435815) (lf 14295916691) (lf 3424553) (lf 11745435815)) (node (lf 3557187603) (lf 123710025195735) (lf 3342701) (lf 3557187603))) (node (node (lf 110510650499207) (lf 13758931077) (lf 9372026984762366017742) (lf 1925283)) (node (lf 14429642899) (lf 13758931085) (lf 141304358985967) (lf 15772319828)) (node (lf 828759099802173604) (lf 120960574849172) (lf 3440961) (lf 828759099802173604)) (node (lf 12416606375) (lf 193520556818524) (lf 3441021) (lf 12416606375))) (node (node (lf 7674638247921714299016) (lf 118210990497927) (lf 9445818464107209818288) (lf 11275165736)) (node (lf 6241361933) (lf 16040845519) (lf 141304224686305) (lf 138553498501216)) (node (lf 368677) (lf 14832853203) (lf 3195211) (lf 368677)) (node (lf 136901614182553) (lf 61029808136231) (lf 92369177608216) (lf 136901614182553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18d2392c26b06cd 0x175c2d347278426 0xf7c395c5310e53 0x29c1c980ed0e5b) (w 0x1cc60e081ea8e5f 0x136a399c33106d1 0x16541b64735890a 0x1cde078852d0a42)) (q (w 0x165239cc3cf06e5 0x17742ed473b8bc6 0xf7c25f85a50e7b 0x13402980008e7f) (w 0x1d0e24b840e8e83 0x1fa3a2c44509b1 0x1d6164807100ea 0x131a3a3c49109cd))) (q (q (w 0x14b23a4c4b10862 0x1d361b4874b8e76 0x17823a7c4af098d 0x9dc1bc47518bc6) (w 0x9641ad47538782 0x13c43a747558176 0x1d5e34e869f0d42 0x1d662ca85e30b15)) (q (w 0x168a3adc4af0995 0x1d7e2f0875d8bc6 0x174c246476187c6 0x13c424e448d8a42) (w 0x16dc2e685988ba7 0x16de11881ea8b33 0x16943b1c5dd0b19 0x1d9e21883f28ecb)))) (q (q (q (w 0x10423aec75d0b29 0x16b42d5476984fa 0x1dae1f185630b57 0x135a3b6c27d06ed) (w 0x1dc61b3876f890a 0x13223b9c25306ad 0x178c2ad4775895e 0x1de627a875a8eef)) (q (w 0x1712065c52b0195 0x1dee2d8852b8bc6 0x171a3bec431099d 0x16842c2477f8bba) (w 0x1e060b582b90a96 0xbb617682ef0ee1 0x1532177c27f0029 0xd622a6c16b0a32))) (q (q (w 0x1cd41b347718676 0x1e1610f82348f07 0x523c3c5dd0aa1 0x133a35ec6670d7a) (w 0x1d941f24789886e 0x1e3613f83768f17 0x5e23c7c13f03dd 0x1ddc2f042298452)) (q (w 0xd4a3c8c2350eef 0x16b42c847938f16 0x1e56278849e8b23 0xdda177c24305dd) (w 0x4740b147978932 0x178c2d847998236 0x1e7625584da8f37 0x7b23cfc43108f5))))) (q (q (q (q (w 0x12c41c447a18932 0x1e8e24583508713 0x1de23d2c54b02d5 0x14ac2f04779874a) (w 0x1e9e17d84648a57 0x1ea608e811f03d9 0x1eae14182790d89 0xd7c19e82e10591)) (q (w 0x624099802506b6 0x95c1f983f702ae 0x7dc25186ed023a 0x95c1ad47ad8946) (w 0xc0c02582b08f5f 0x1ece130835a8f63 0xca416a82d907e5 0x7ec0fb86008653))) (q (q (w 0x1ede10a86168f6b 0xd5a3dcc4c30935 0x1eee26182c904ba 0x1ef629f85d70abd) (w 0xb223dfc25707ed 0x943df47c1867a 0x12e424d47c386be 0x1f1e0fb84a28f8b)) (q (w 0x1f1c3e4c2130c01 0x1f242fc47cb8bf2 0x165e2eb85968f93 0x17e23e6c3670bce) (w 0x175c2ba47cf8426 0xa743e8c5a70aeb 0x139a3eac3e30fa7 0x175428647d7895e)))) (q (q (q (w 0x151e00085470fb3 0x1f6e216824907e5 0xfcc1fb81890881 0x6140c481668fbb) (w 0x175c29f47df8882 0x16023f1c5c90fc3 0x1f6615c80010fb2 0x72424d84e103d5)) (q (w 0x1f9e13087dc8fcb 0xd9a3f4c1c103b1 0x10b41f947eb876e 0xd343ed84be8fdb) (w 0x16342ee85728fb7 0x81410081088ae7 0x1fbe21d83f28403 0x145a3f8c43b07e9))) (q (q (w 0x71404845178a32 0x1fce0e081d68a33 0x166a3fac1c70935 0x15a4127459b8b5a) (w 0xae42be824f8a12 0x1fde0e381788afb 0x165429085a307bd 0xe4c19887f986ce)) (q (w 0x1ff6258849a8ff7 0x1ffe1ca80a9069d 0xfda3f6c7ed097d 0x10ec16448018492) (w 0x14742ef84be9007 0xf92402c34f0b1e 0x86c31048078622 0x202e1cc86289013)))))) (q (q (q (q (q (w 0x1f5225bc4b702f1 0x16b42bc480d8836 0x54c14e8543101f 0x20460d9841b0622) (w 0x3cc29bc51f0a6d 0x205618a83e29027 0x240bc0a10c41 0x3ca40cc50f0a1a)) (q (w 0x1faa40dc51b0a5e 0xcc41a787598eb2 0x1cb639680f2903b 0x98a40fc05b01e5) (w 0xfd423e802905aa 0xb241a087c49043 0x109421a843302f2 0x1f1441083f28f8b))) (q (q (w 0xd2408e814503be 0x60c01481329043 0x11e41fa83f303ee 0x12f4281811d1042) (w 0x170a23cc3d709a2 0x90c23c45c38a9a 0xa0c13e84090816 0x75223cc143093a)) (q (w 0x1ca429f48218382 0x151628f85448a7f 0xa7223cc4790945 0x16c394c3110836) (w 0x147e28f85569047 0x1fa22a3c54702d5 0x204434d455783ee 0x12143f6482580b6)))) (q (q (q (w 0x16343c9834f0492 0xf942d2851b0bb6 0x1a6c18888170726 0x85434686a109ee) (w 0x1f2c20484790f8e 0xa6a23cc49d04fa 0x160415c482780b6 0xc4402d86809053)) (q (w 0x172e2e685ca9057 0xf94238882d8b52 0x13c427b871a905f 0x1c8c27d871c9063) (w 0x16c40848319062 0x15442ee852e9067 0x16343d181ce906b 0x1e8e28d85518aa2))) (q (q (w 0x209405380f30a5e 0x1e8c2d2482580b6 0x19c418880a707c6 0x189a3d1c8250d02) (w 0x20de34688258426 0xebc1f982490f46 0x10240fb81e706ea 0x4d413e812302ae)) (q (w 0x127427d87cb04ca 0x5401483f28f47 0x47412187a30686 0x200a3d1c4090092) (w 0x1094260849b0682 0x102412181df0f46 0x1e8e251849d0506 0x15da401c0a7039d))))) (q (q (q (q (w 0x20e629985778b9a 0x126a40bc0a7102d 0xfd2100c4b30402 0x3ca41dc49b0982) (w 0x1fc4164483d9072 0x28440087928fe3 0xc44419861f072a 0x20fe0fb88209003)) (q (w 0x102413281351001 0x20060a187a30f96 0x20f602d883d0e51 0x3cc420c72b07c9) (w 0x21160fb87309087 0x5e4423c43d07e9 0x200442288369093 0x89c424483784fa))) (q (q (w 0x20dc366811d033e 0x20043d1840901ca 0x9241a846cd84fa 0x20de27d849c9003) (w 0x127427d870d0fe1 0x20ea3f8c2430682 0x1fc424e84a303be 0x136a3f8c2830812)) (q (w 0x1b343f84487890e 0x1d8c29746cd8f46 0x142428380008f47 0x1fc61ca86368a13) (w 0x154409187c507e9 0xfca2a8c0a70486 0x146c2a882490f8a 0x1a7c05380f30a5e)))) (q (q (q (w 0x47412181f703be 0x51434284a300b6 0x1b4c14184090286 0x1a122a8c71b04fa) (w 0x1b4c2a881431066 0x99413e84790d9a 0x150223cc7cb026a 0x1b3629985518b9a)) (q (w 0x141a3e2c0f3029a 0x18da127c001049e 0x20ee34f85078426 0xe541ef48458f8e) (w 0x212e1db87fa9093 0x1f92426c0c506d9 0x9400a808b010e 0x7040fb883f03ae))) (q (q (w 0x12de21584b68fcb 0x1f6a3f2c11d0fc9 0x1fb22edc58d0bb6 0x32401c47db84aa) (w 0x26405280010e82 0x177c28e858f069e 0x157411a81950fb6 0x5ac2ed851b0a46)) (q (w 0x143c28a850d0a96 0xb2c15c85810b0a 0x13bc25384b50592 0x1fec1d783b50762) (w 0x1a3413c8219041e 0x19c40d982311066 0x1a5c31f86990d36 0x13dc0a187e50d12))))))) (q (q (q (q (q (q (w 0x102c02481350486 0x9941c983310812 0xe410d86388073 0xd3c3d180ec8073) (w 0x9944258038832b 0x45408c88028073 0xe610a8038841f 0x1a4210cc2130c55)) (q (w 0x127401c82150f8e 0xe63e58479108a 0x29c132881d0431 0x143610986388597) (w 0x18e2165c4f10596 0xb2c1ca850f89e2 0x153c107824e8a2b 0x8e407680c70192))) (q (q (w 0x14b407980170722 0xcc4053858b06a2 0x3cc1a883e3052e 0x1484296858b0b46) (w 0x14541db87eb0b2a 0xb2c05382650662 0x14562eb8530852f 0xa5c315451b8abe)) (q (w 0x188214bc2cb072a 0x168c1ef82cb872a 0xedc3f585950a42 0x99434886a10662) (w 0x13c43e582970f8e 0x13a201cc03908f2 0xcc43f54297895e 0xe601c849c88f3)))) (q (q (q (w 0x65c22782210b85 0x18ca227c4d709b6 0x14b4079851d813e 0x14c613c88248a47) (w 0x20322a5c2130c51 0x152c34745818622 0xe625181f70072 0x20cc3d587ad0d89)) (q (w 0x99412186ef0cf6 0xdd22c5c409026a 0x79c2c5858f8676 0x1b122e1c1430946) (w 0x176e377867b1066 0x13ec1d783b70b85 0x1a66109861e8bbf 0x17843f58485089d))) (q (q (w 0x5ec29185210b2a 0x1672227c6610e16 0x18cc3f5809f1026 0x113c0bc8201065e) (w 0x1a04367869b00b6 0x20cc298868c8403 0x1a64338444f84ca 0x90c1b0828b089e)) (q (w 0xb9417e82f90402 0x90c1b0828b058a 0x1eea100c3fd04ca 0xdbc24d842b0962) (w 0x8042e185db05f2 0x4d408e82650486 0x177c27d84090092 0x50c3e5849d0072))))) (q (q (q (q (w 0x128c0ef81e7028a 0x130c3b982c88403 0xf8a162c49b0962 0xd7c04980f30f62) (w 0xdbe2d1852d0752 0xfca227c7c10589 0x95c1b7844f084a 0x126c21582c486df)) (q (w 0x14842ca87eb065e 0x9f413c858b06de 0x50c25181df0402 0x13ec20482650486) (w 0x1f2c24e80390bbe 0x94c3e180148403 0xb14227833f0752 0x1b5413c84a303be))) (q (q (w 0x1c5c0a186871066 0x99412182011062 0x10240248135023a 0x127427884bd0f96) (w 0xfda01cc7c70072 0x8c4277420184c2 0xdbe3ae83e2858b 0x20e4078440986da)) (q (w 0x130e3ae87ea889f 0xac2290c07f0221 0xe4283452384ae 0x162e12b83568a63) (w 0x165633d83b70d0d 0x170e19f81c90935 0x20222edc8130b5d 0x1a7a2efc2150f8e)))) (q (q (q (w 0xe43e385df0a62 0x14c63da84a28073 0x128a204c3110811 0xe601c85df83f6) (w 0x128a2f0c5e30a79 0x1e2c3ff469983fe 0x12fa36ac331072a 0x81424d44bf8716)) (q (w 0x68403c4205840e 0x81e09881d880f3 0x127a0ffc1ff093d 0x206c2c6449f83ee) (w 0x173429980f28e2f 0x150620d81530a82 0x1c0427e82150e45 0xfd23a0c49d0072))) (q (q (w 0x1a823c5c3f705ba 0x18b23a0c7410f8e 0x85437f47ab813e 0x12743a084f909e2) (w 0x1f1c34947ad8072 0x12743a084f90f5a 0x16c2a047418072 0x1eb602d81528a83)) (q (w 0x122420047b18836 0x135a3ddc36b0f6b 0x14ac23747c1888a 0x1f2e1f684108f87) (w 0xdca3edc573053d 0xdda3f2c341077e 0x16e23f6c0df0686 0x16ca2bcc5790b5a)))))) (q (q (q (q (q (w 0x1240f645b38bba 0xbec23145dd808e 0x11ac3bd84008ff7 0x1ffe1f6840e8ef7) (w 0x1632401c4830801 0x17842d845b38b66 0x3e400d80f68b63 0x203621884c88bc3)) (q (w 0xd6a409c03f0821 0x125c0ea481b8172 0x20ce1718070903b 0x8a228bc5170001) (w 0x67c0f64229845e 0x1372117c1c10e62 0x8bc0bc47778eee 0x1dfc2c648398966))) (q (q (w 0x1114235458d88d6 0x15962b385648eff 0x2fa425c2290e61 0x16d2427c00b0006) (w 0xe941ac45b58bae 0x10cc12a83f28baf 0x214e1f6840c90a3 0x16de0e080d30b6d)) (q (w 0x13aa42ac48f07f1 0x8ae25b81790456 0x12ea03cc04100f1 0x109c232442b8856) (w 0x117e213845e88cb 0x1182147c243051d 0x90c1464461884e 0xa2e121828a851b)))) (q (q (q (w 0x98a1a3c245068d 0x4740a442638482 0x118e21384628293 0x4ca220c4250881) (w 0x109c3d341338236 0x16de0fa85b68977 0x10ba213c4270ff5 0x45c09d442f883a)) (q (w 0x4f608b813c8277 0x9ca128c23904a1 0x8ec13a42738476 0x4a608a812884eb) (w 0x1f7a3d3c1f90945 0xef417647df884a 0x1d6007807485db 0x2289c5130001))) (q (q (w 0x1444000450b8a16 0x5ae2a4816a8003 0xae2288c57f0571 0x161415c45498b06) (w 0xae62c382b88aff 0xbc62f1858905e1 0x14d2292c5cd0a49 0x159c29345358b5a)) (q (w 0x142e2ec850a8a4f 0x15b2288c5d90a21 0x170400045678baa 0x5ae2e0816a8003) (w 0x144a2a4c5c10a91 0x16842bf45138b42 0xb0616080148adb 0x52122c2450029))))) (q (q (q (q (w 0x190c00a42418482 0x160e35a80148aff 0x5211bc2370029 0x91c00a42438486) (w 0xaf615e8014848f 0x52163c2c70029 0x1a9400a45858cea 0x162635480148b0f)) (q (w 0x522d0c6bf0029 0x1ae400a45ad8d82 0x173635580148b83 0x522eac6b10029) (w 0x1ab400a45d98c0a 0x181634580148bc7 0x522f9c5f30029 0x4c16440158c4a))) (q (q (w 0x189632382c88027 0xb22004c0090591 0x197c312400f801e 0x44e089857e8593) (w 0x8da2bfc65d0b05 0x48412342378c8a 0x160e31e8584848f 0x16222c2c64b0b0d)) (q (w 0x19ac2d045878c9e 0x168633785ac8b13 0x17322d6c6630b81 0x196c2ea45c18ca6) (w 0x17562fe85d88b9b 0x18122ecc6570bc5 0x17bc2f945e38c82 0x5630e80148bdf)))) (q (q (q (w 0x18da03ac00300e9 0x148a2f9c213042a 0x4c35e4605864a 0x18963888009001e) (w 0x190e06a80cd0d79 0x1a52323c1430821 0x762327c69b088a 0x50c207412b8256)) (q (w 0x7663f184708287 0x6d402b831502aa 0x19d606283768cbf 0x1f62345c02503a9) (w 0xd4a352c3350666 0x151a354c0f30f46 0x13aa2a3c1370272 0x110c23546ab895e))) (q (q (w 0xecc3ce46ad885a 0xc2418782b88d63 0x1ae624883768d6b 0x11aa35fc09d01e5) (w 0x53a360c41d083e 0x10ba3cec117022a 0xf7a2dec56d0b7a 0xe341d986b10ebe)) (q (w 0x1f661d983de8f47 0xf4c35547e3871a 0x600085288ff7 0x1c2294c38f0fb1) (w 0x9ec15447d985be 0x216617084ca90af 0x18923b9c3a90ee5 0xdd442dc3d10796)))))))) (q (q (q (q (q (q (q (w 0x217e04a851290bb 0x1002430c38b069d 0xc3c1f24863888a 0x219e091882090cb) (w 0x1af23c6c0e30f19 0x1362434c0dd01c6 0x1aaa0c7c18f0322 0x4056486b8462)) (q (w 0xd601a84048003 0x2b602980a501e5 0x13aa01ac0330069 0x21b6257823107a6) (w 0xe6a437c3051051 0x20642cf8099012a 0x135a1cdc8290a92 0x136a2a4c423083e))) (q (q (w 0x1032256c221095a 0x16c14e459f84fa 0xf8c17484d690e3 0xa412042e98772) (w 0x264042834e90e7 0x1db619d876c810b 0x21d607986cd02a9 0x21ca26dc21f09b5)) (q (w 0x3940f848738236 0x9941d7837890ef 0x21ee009824290f3 0x1e9243ec5671051) (w 0x103a0d7c1ab035e 0x170222ac455028a 0x1bb40098009001e 0x21fe3e8829e8ddb)))) (q (q (q (w 0x1564112488187c6 0x8d43de8152844b 0x1ef610d86348ab3 0x10123e9c7d307c9) (w 0x12b43c048838272 0x1dde3bb8234895b 0x221618c83210c49 0x1322443c2c30759)) (q (w 0x10e426448898966 0x92414d488b82f2 0xee41d9856c911b 0xee41d98828911f) (w 0x19d613286749123 0x1dd2449c4f70939 0x1b34078489589e2 0x225e27886aa8d9b))) (q (q (w 0x75244cc39907bd 0xf8a44dc11f0236 0x227e079889d8e56 0x21ea43fc87f07b5) (w 0x16b243dc27704fe 0x22863868013001e 0xa9a451c0b30485 0xd6a452c2af003e)) (q (w 0x1d941a748a78166 0x75a455c3df1153 0x694230468b8d16 0x22be35587d7115b) (w 0x91242cc8591129 0x1d7c26b48958686 0xea43a7475f87be 0xbdc231474f886e))))) (q (q (q (q (w 0x22ce13283729163 0x1a8a45ac03704e5 0x22de11d82390532 0x103a45cc3c906e5) (w 0x22ee268840d0e82 0x10aa45ec2fb0519 0x1282270c4e10406 0x13e425048bf89fa)) (q (w 0x230613e87ec8943 0x204a461c3a506bd 0x1d741b44813807a 0x10f4264475d87be) (w 0x231e0308244918b 0x23261ba82f90519 0x3e2465c34306ee 0x17602e810b01a2))) (q (q (w 0x34622382690801 0xf92085c44509b9 0xaaa223c46f105a 0x4bc1fa48cd8606) (w 0xe420748cf886a 0xfb41fa4039881a 0x234e1f683f291a3 0xdda46ac0bb040d)) (q (w 0x95c1af48d78676 0x236e0a387ca91b3 0x135a46ec3ed0071 0xbb417848df8896) (w 0x1d4439d844b04ce 0xbc62cc840085db 0xcec1ab459986da 0x1cec3cd87ba91c3)))) (q (q (q (w 0x238e2b8829c8f77 0x23960f78041020d 0x126a473c0e711ad 0x9c1ac48e987da) (w 0x96c1fb48eb86ae 0x23be22188dc91db 0x188a424c3b71091 0x9e420648f18152)) (q (w 0x23d60c4813291e7 0x8e411e88f106a1 0x23de13e82ac91e3 0x23e61ba82f906ed) (w 0x127247dc4f90939 0xe8c1af48fd8a02 0xdcc023837491ff 0x38c14283789203))) (q (q (w 0x241619d89009207 0xfda483c43107e9 0x22b4275490984c6 0xcec3b944e789ce) (w 0xa16142837a9217 0x2402486c2810559 0x10c4444490f8922 0x24460c584409113)) (q (w 0xfda489c33f0f5d 0xefc1c4491587da 0x245e12b82a68713 0x127248cc3411201) (w 0x203c45b491b89fa 0x203e20a84010b72 0x203a45bc1b308dd 0x1a8c11f823b088a)))))) (q (q (q (q (q (w 0x9dc18c8916901f 0x247612b88e0922f 0x247e1a083cb06e9 0xfca490c34106e9) (w 0x23d41f94923892a 0x249624a88f587ee 0x244a493c1fb0d75 0x18407c40b18162)) (q (w 0x128c35d40f981aa 0x8c40f84913924e 0x1e163c281f0924f 0x131a494c4ff0ef9) (w 0x24ae257843109e6 0x3da496c3a506ad 0x8ec43140f7821a 0x61c099423f847e))) (q (q (w 0x7cc09687e8830f 0x218e03282a88fd3 0x3c00480130b0d 0xa2444a46df8dbe) (w 0x75244ac37906ea 0x1cfa0e1c12d0386 0x4ca497c3930952 0x13ec3be49318052)) (q (w 0x10140c9813a8efb 0xfb4323413b8802 0xe4c254875e8327 0x34620a80d0880b) (w 0x12a604d80ab0a2d 0xe261cf83410711 0x191e18b831f001d 0x2282499c229052d)))) (q (q (q (w 0x22e2386c70d0012 0xc0423048a18682 0x2a430d48b9834e 0x24de10e861a926b) (w 0x19923e9c3110fa5 0x2ec09549398f8e 0x1ffe0a287fe8257 0xdea3cfc4ff0f3d)) (q (w 0x1dbc1b4493b81ca 0x24f602b80f28edf 0x234249fc1b30f39 0x127433249418862) (w 0x251609788469287 0x98a4a3c33b0f5d 0x12441bd494985ba 0xebc3e0494b89de))) (q (q (w 0x1f044778658929b 0x12c466494f89ae 0x103c17d828a919b 0x24e449b863e92a3) (w 0x73c04f861a92a7 0x255612b835c8c37 0x45408c8935039d 0x219249ac9390c7e)) (q (w 0x177c2fd48658722 0x24e431f820f12af 0x29c40082aa841f 0x177c0a285fb1162) (w 0x196432488dd0f96 0x99420b841b0096 0x164423c879d029a 0x154c2aa873b0aa2))))) (q (q (q (q (w 0x45c0d9820f0a9e 0x24e431f8331022a 0x18ea107c6610cda 0x195410784798f4e) (w 0x19a427884fb09fa 0x83e332894312a6 0x153e4a9891b0cd1 0x18fc08a81190c35)) (q (w 0x6cc0a645559272 0x73c1b4863b01d6 0x1d444a784850f4e 0x168c2a2851f0e76) (w 0x45408c81170b5e 0x13ec33089390c7e 0x1274278866d076e 0x153c32a89530cd2))) (q (q (w 0x1e9c00d89248233 0x95c1af83570562 0xc0c188838b0c92 0x24e408c83e307be) (w 0x13ec330820f0c9a 0x1274278866d076e 0x153c32a89530cd2 0x1faa08cc66512ae)) (q (w 0x83e17482e7090a 0x18fc27d89370cd1 0x1982174c49d1272 0x154c2a882e9127e) (w 0x79c3e5451f8aaa 0x192432c876d04fa 0x147c20d84170946 0xba433081190ca2)))) (q (q (q (w 0x44a28fc95708f2 0x236c3f682ad04b6 0x12c324865904fa 0x1e740a6841b082e) (w 0x194408a81170366 0x154417486610232 0x1932089c4790aa6 0x44e089851f126a)) (q (w 0x175a08ac02904c5 0x44c33241178676 0x46648986028227 0x1d22171c2e31221) (w 0x2c46542e98742 0x147e257885888f3 0x221a2a7c41d0b79 0xef417645538576))) (q (q (w 0x30400280c285db 0x30e278851e8183 0x1af2176c30705d9 0x217a28fc68300c6) (w 0x93a2aac113013a 0xb74267424f8226 0xce4063836a8b23 0x1d2c39945bd84d6)) (q (w 0x9ac20045d781da 0x180e257849a8bf7 0x228a30dc0c706d1 0x18fe1ac863b8176) (w 0x1f5a324c34106f5 0x121446f464d89e2 0x11bc0be854e8ca3 0x1d843e0417d88d2))))))) (q (q (q (q (q (q (w 0xec01f83788cab 0x19863e184dc8cb3 0x218a332c27d0fc9 0xeec26b466984b2) (w 0x15bc13a466d8956 0xeec1de87808adf 0x13d443547498226 0x1d8621e84c68e97)) (q (w 0xf7a3b6c49506b9 0x151a167c3e3059e 0x44c28445478226 0x142e089850a8a13) (w 0x145a352c1130d49 0x44c40c45178226 0x144e08985128f3b 0x15323d2c1130f49))) (q (q (w 0x44c0b5454d8226 0x12b608984ac82d7 0x6ba3c0c1130f01 0x44c1cd41af8226) (w 0x608980008737 0x1df2089c1130951 0xfb40a144a98716 0x1f0e08982b88287)) (q (w 0x20660c4818308f9 0x22aa42cc31108dd 0x137242fc3b1071a 0x3c2ec4863876e) (w 0x176637c80130012 0xa6237cc5170571 0xdd2443c30504ce 0x1202451c34301be)))) (q (q (q (w 0xb6c2c844818862 0x29c04f86288b23 0x232e0fa822e9163 0x892065c50b0195) (w 0x7cc410416b82d6 0xed41d88828844b 0x7ac09f87f68a17 0x81a09fc1f903de)) (q (w 0x13ba05ac0b503ea 0x92c37c41ef8452 0x1fde00d82a8840f 0x1032095c1f30255) (w 0x9d246fc40f0092 0x3ba13ac8290ace 0x14dc0774829814e 0x15be28b856e9223))) (q (q (w 0x21360f882651099 0xfca489c02704c5 0x5cc498c3f51262 0x13320b9c429084a) (w 0xcec49643ab8756 0xe9419d88ea884b 0x1cec3a887828853 0x82c108854c8f07)) (q (w 0x24de3ce8890926b 0x55249cc0e506f1 0x151c0a7493f80b6 0x32e04d80ca829f) (w 0x17ea0b9c1f902e5 0x19542d184830f36 0x1114188841507c6 0x7dc0b94547876e))))) (q (q (q (q (w 0x144c29d41738946 0xedc1ed413b8276 0x1f343e046558622 0x12242da85fa8f9b) (w 0x11143e087cd0bce 0x176c40345b584d6 0x179e021828c8bb7 0x145a3e6c0e50b1d)) (q (w 0xf8a4a1c0c70192 0xe441f2494f8d6a 0x88c11087a492a7 0x2566401874492af) (w 0x100a4adc135080d 0x10c082495d8906 0x5ce0b9871092bf 0x1aaa1e3c3c70e95))) (q (q (w 0x15c0aa471189ea 0x258601b81508e97 0xa5600b8295049d 0x8ce22d8233052d) (w 0x1be24b1c325054d 0x20e237cc24d04ce 0x51c208483982e6 0x129c26d81ea92cb)) (q (w 0x46405580ca894f 0x32e05485f88157 0x93a26dc43107f5 0x93e1a7835105a6) (w 0xb4e125826d0df1 0x542018c03112c1 0xc41b58033005e 0x8601081868063)))) (q (q (q (w 0x54608f811d03d1 0x61e13680510535 0x11c237cc43d0265 0x5cc0bc49618366) (w 0x1d60b9807482f3 0x1f723f3c1730fcd 0x5cc11447dd82e6 0x8ae0b9822a8453)) (q (w 0x22425c1731095 0x5cc007400982e6 0x4e0b98012801f 0x21ea445c1731115) (w 0x5cc499487b82e6 0x191e0b986469267 0x7ba09fc173027d 0x242f1417382e6))) (q (q (w 0x205c065860083df 0x4c00781ee902f 0x24009858283df 0x82c10887a492cf) (w 0x1834053869292d3 0x896096822492d7 0x5e2165c2cb0d25 0xf8a113c22d044e)) (q (w 0x52466c0f3119a 0x25b60048013001e 0x32a4b7c2d90555 0x3c4b340cb814e) (w 0x250c17382b892cf 0x2941f187e3059e 0x5e2173c23b076e 0x93410349718412)))))) (q (q (q (q (q (w 0x15f611c857c840f 0x1d123c7c22d0f1d 0x50a2fdc5fb0906 0x3da0a1c193084e) (w 0x36c35e40f781a6 0x2544208419381c2 0x18d4050861492a3 0x20b6416846e92e7)) (q (w 0x16ac39982e706cd 0x22a2173c3310b36 0x22a61988849072a 0x1a723adc4f10eb5) (w 0x1a724bac2250946 0x25d40f9c1f903e6 0x25de1e6862492eb 0x238e176826711c5))) (q (q (w 0x5e24bcc3950c69 0xb6c1314847908e 0x70c40e884685b7 0x59e0b181670336) (w 0x17420e1c79d0a15 0x1d9432a481d8aca 0x130e26186548ecb 0x59e096879902cd)) (q (w 0x25223ccc9110b39 0x211e1fb83f5004e 0x188240ec81d0469 0x257a424c5ab1092) (w 0x98c3ee4911808e 0x257e48d869e9293 0x1af24bdc5770539 0x9541fd497d815e)))) (q (q (q (w 0xf544bb497f8866 0xac4179828e92ef 0x22e42774981855a 0x85438f48b9820e) (w 0x26161de82069307 0x90a41ac83501d9 0x2a445449878bba 0x36c07085889313)) (q (w 0x1c9424182f09317 0xedc178c5b504d6 0xc541f2498d888a 0x8b611681f0931f) (w 0x57e08d811d02bd 0x255a4c8c72712e9 0x21940e149938a26 0xd9c35a836e8387))) (q (q (w 0x31c00b82951286 0x12bc3b042958192 0xc4436a863886df 0x1d864c486328dab) (w 0xc540db882d1029 0x26564c485f8902b 0x8fa178c44505e1 0x3b211fc8f10b66)) (q (w 0x32413887bb0a5a 0x46c483866284e3 0xcc43b2834e8b67 0x13a417f86aa8ecb) (w 0x263434d44e9895e 0x1f2a355c6950d26 0x172c42c47bb8346 0x1e663cc8732932f))))) (q (q (q (q (w 0x266613281350f95 0xe6a4cdc239040d 0x21943f1804d0612 0xcc4078875d07c6) (w 0x168c2ce8537014a 0x1d761db87330e76 0x1af2432c37d0c49 0x1be41fb499d828e)) (q (w 0x4c41fb46f987e6 0x6743ff499f84b6 0x120619284809343 0x4c004800f0b09) (w 0x1fbe12a87ee8b0b 0x73a479c45311e5 0x29c4554487890e 0x115c43284ea9347))) (q (q (w 0x10e421b89330452 0x12bc33387750996 0x25dc435443789e6 0x24c40c183f48873) (w 0x12cc22a81788307 0x3244c24457891e 0xb4c198836b06ce 0xfd42c8811486cf)) (q (w 0x13ec406848f07e6 0x1c9c34e41158862 0x93a2c8c83706d7 0x179429b8763015a) (w 0x1cec01847758bda 0xa5a018c1130a8a 0xebc435411388c2 0x169405681c2852f)))) (q (q (q (w 0x1d8c06480c70a6e 0xcc41a781950b26 0x1274278850c832b 0x143e287849c8387) (w 0x23c2432c56d12ad 0x1d66198823b0eb2 0x264a478c5df1329 0x15940d98235015a)) (q (w 0x1343cc49338a6e 0x84c31647998192 0x26162ef881692ef 0xc2443a841704e9) (w 0x1fac1f18295024e 0x16742d78351049e 0x1dd42a489330b26 0x175c1c880c70422))) (q (q (w 0xcc44d1879910be 0x23c40d98759076e 0x15344a742758ec2 0x262413a861e852b) (w 0x12744c284fd12ee 0x3c20e1c5910386 0x105c09e4275809a 0x255c0bf814d02aa)) (q (w 0x8d428982230a76 0x158c2a180c901d6 0xb9c04c80a50eba 0x2661db81b3097a) (w 0xedc19882cb1155 0x13c435084fd0d26 0xb2c04c85308597 0x1a4c34d86890d2e))))))))) (q (q (q (q (q (q (q (q (w 0x127427886a109fa 0x2662c881c30ce2 0x44a0e1c05b113d 0xc440e1411389d2) (w 0xbb410887808597 0x8b60a2822c85cf 0x133a176c2630df1 0x2ac399443d887a)) (q (w 0x130c2d1826d0e76 0xedc05383310caa 0x61c44387c28157 0x61e1a58391071a) (w 0x81c16980510e51 0xd341ed83b50762 0x1d8c2ba85ab030e 0xcc42e385c90b9e))) (q (q (w 0x26e04d83110836 0x12f441886d50e01 0x1bea103c4f109fa 0x127410384fd0ec2) (w 0x88411182e685a7 0x106c42c86610b8a 0xb9e18883b70366 0xb9c2e287510a91)) (q (w 0xedc0d9841b10b2 0x112c2b6896885cf 0xe34173841f089a 0x25dc3ac87650722) (w 0xc2173c4fd040e 0xae42bd8571024a 0xe340c3844b0a9e 0x2ac45b84710722)))) (q (q (q (w 0x106c25e83310136 0xc4405381190366 0x152429586c08063 0x6cc20d83b70062) (w 0x26e0bd89308063 0xb9c05480310c59 0x127427e820705a6 0x2a60d689688063)) (q (w 0x13f433e89890c3d 0xc424e84f10d0e 0xc42e986a08063 0x173a055c5910132) (w 0x237422188591092 0x106c1eb86ab0366 0x1a4a0bdc3310d36 0x19c40bd81879236))) (q (q (w 0x164404c80ab0062 0x26622d87fe8063 0xfe2055c03106d5 0xe141a3417b84c6) (w 0x1fd4104808f811e 0x8c3ec41ad838e 0x8261e48648840f 0x2d2095c1c10255)) (q (w 0x4842d940b58382 0xb9e27f848085a7 0x15ba1a5c23d0d49 0x124c253436b8476) (w 0x11c620a85b4870b 0x238a178c41505e1 0x6544554481860e 0x129e02d8874832b))))) (q (q (q (q (w 0x652018c7c70061 0x246c33e41958662 0x172c356840e8987 0x48c299813507ea) (w 0xfb425380f30a82 0x129e0d9841b00b6 0x13a620d84190e09 0x3ca295c7a70061)) (q (w 0x14ac4c8453180b2 0x7c22b8c0ab0adf 0x10dc38c44938926 0x89c0d68178886f) (w 0xfb4116894508ae 0x167638385918382 0x14ac39088a90c69 0x25122d9c52b0dfa))) (q (q (w 0x22244068179091e 0xb9c218847b033a 0x15c42958667064a 0x1a0a2dac5b309fe) (w 0x195630a8649903e 0x7b434580af1339 0x1c9406287070fe6 0x19860fa81c106d2)) (q (w 0xda439280c50b39 0x199c198834906c2 0x16f41b3829a8b3b 0xd9e02d826b0832) (w 0x234409881930b21 0x16741dd83670e0e 0x14b4299873b0aee 0xd241b086830caa)))) (q (q (q (w 0x15c433386bb0e1e 0x10c42da86d10e42 0x20e21b3c52b0c2a 0x70440681d5025e) (w 0xd9c0fa80b50c86 0x15c433384ff044a 0xdaa1b3c5b30a56 0x6b22c8c44b088a)) (q (w 0x251411381790966 0x16760e083ed045a 0x2b40c0858d049d 0x11140d985371266) (w 0x5c43a40ad882e 0x164c1a8824f0032 0x2b60d98417015a 0x314063859d0e0e))) (q (q (w 0xcc41a483610bae 0x1c6433386bb0e1e 0x1a0c3cc872106ce 0x18542b88291044a) (w 0x31c056424f8a56 0x105c22282710662 0xb440c08864815b 0x158c45b846b046a)) (q (w 0x3b429985350b96 0x6cc2228417015a 0x64a056c3bb077a 0x1c1c1f6859d133e) (w 0x894341824f015a 0x1c3c1a483610522 0x1c842b886670d76 0x14ac30a83670e32)))))) (q (q (q (q (q (w 0x64e09a8784815b 0x14d42a080c50ac6 0x1a0c32481b30bae 0x4b442387e8844b) (w 0xbc438383ed044a 0x1c840e083310692 0xc343a442258da2 0x88c26a817f116e)) (q (w 0x172c2b182350442 0x106c299853510ea 0x1a0c32481b300b6 0x8944c886bb0e1e) (w 0xd9c38c85710e42 0x14ac05686d10c2a 0x178407c897c815b 0x7d4069810d01ee))) (q (q (w 0x2b42d9852b0ae2 0x2bc0a3824481ef 0xe143f981ed0936 0x17ac05a83ed0c86) (w 0x1984178859b0e0e 0x1c640e086670662 0x2b40fa872106ce 0x14ac07b86d10ae2)) (q (w 0x4bc11388e481ef 0x75c34580af0d7a 0xebc069810d03aa 0x16cc05681f501ee) (w 0x14ac2b886670382 0x34e2958437015b 0x6541e389790df9 0x16dc30a86bb0e1e)))) (q (q (q (w 0x2b41e386fd0ae2 0x14ac34180d30a56 0x1e1c24340ad8ade 0x34e2ad855d0ea2) (w 0x144c09a81af0299 0x31407580c903e2 0x3e64b980ac81ef 0x22ea086c1f50fe5)) (q (w 0x1dda0bfc3ed08b2 0xc407c4195889a 0x24c08680aa8063 0x14ac4c88031015a) (w 0xa8416a82628063 0x7c410f84dc8157 0x104420984970886 0x1fac1b48265018a))) (q (q (w 0x2b61db873b0ea2 0x3c0098009048d 0x6be24e86d081f3 0x8d20eac74d01d9) (w 0x20d40e740d381a6 0x25a20dfc1bf018e 0x34c0e7c5130446 0x14c02683b7037e)) (q (w 0x255c0ca87a481a7 0xce406381d4832b 0x144c1058194837f 0x13402980d3024a) (w 0x34e1db81bf0366 0x2a410582110329 0x156c2c8878283ab 0x8961db82350eee))))) (q (q (q (q (w 0x93e371891b0db1 0x9c638c891b0df5 0x6be36384fd035d 0x2362168c4c30d05) (w 0xfcc37c84c5004a 0xb5612b87bf093a 0x13c436f83cd10d5 0xfb43f7803102fe)) (q (w 0x84433682948663 0x14b429b87510b5e 0x1ddc07982210446 0x1b9c069c3b701a6) (w 0x1b7437081b30662 0xc441b82d50d4e 0xa5646e844307da 0x1374167830510c9))) (q (q (w 0x1d441db866d0386 0x3cc29b85af0a5a 0xe2c265433180b6 0x1c74257829707be) (w 0x16bc10883311062 0x1c2c02d80f30a6e 0x110c25e86cf0d6e 0x26642a0429791ba)) (q (w 0x34a198c1b3107a 0xcc441240d38366 0xa5614a8837052e 0x93e1f682d5049d) (w 0x9c214bc2651119 0x93c0d78837094e 0x1fd20d7c031052a 0x6bc393424f867a)))) (q (q (q (w 0x32402a81ce835f 0x1d4407680f309ba 0x6fc2d785a30a6e 0xd84343859507c6) (w 0x259a0e7c67f0ce6 0x259a138c3a10752 0x10f421d8179049e 0x5fc2788271098e)) (q (w 0xc440e784af0132 0x19dc41b84430d02 0x19e416882d50072 0xc40d786830c7a) (w 0xcc434d41af87da 0x246c34688370d26 0x1a74347867105aa 0x6be1f68031035e))) (q (q (w 0xebc1db88970c31 0x16ac11a83e3043e 0x11bc2e885cf0aca 0x6cc20d83110886) (w 0x20dc306861311ba 0x182416a891b0c0e 0xfb40d786150bfe 0x20b41f141af8062)) (q (w 0x804012835e839f 0x145c35a424f84c2 0x83e10783e284e3 0x8ee11d823d0fd5) (w 0x8d211ec2eb06d5 0x1efa054c9570152 0x1e9c393429587da 0xea431242d1835e))))))) (q (q (q (q (q (q (w 0x1e9c34e42eb8742 0x14ca0d7c1af05a2 0x14c402c831312f6 0x104c3a1884c80b3) (w 0x1cd426b821f0886 0x1cec1db80ad090a 0xe9431440ad8ea2 0x83410b87a485a3)) (q (w 0x2a40b489688627 0x9020b4c5130153 0x974164800f0026 0x1340b4433184c2) (w 0x5a21a8c0970146 0x5a604b80a30192 0x1cda1b3c09f0c69 0x16ba136c04f04da))) (q (q (w 0x6ba1b4c07d0a4e 0x13411e436786ce 0x3c41b6876f00b6 0x9d60648274847b) (w 0x1a72136c0c904d9 0xdb63d3836b86ce 0x15440e6c1cd02a9 0x1eaa1c2c0f10a66)) (q (w 0xef61b581af1236 0x1dba1c2c1b30709 0x1d4439d83b711de 0x5a4188876a878f) (w 0xedc33986810cee 0x16bc2b281688827 0xc4444083e30472 0x189c20d80eb076e)))) (q (q (q (w 0xedc3a88549013e 0x1524209809f0c66 0x3ae1e383b70ea2 0x255c3f0812501ed) (w 0x5a4112855f0442 0x32405185130366 0x187c11d851d012e 0x128c05681df03c6)) (q (w 0x15241e380eb0522 0xedc04f873b0ea2 0x1b2c3518350812f 0xb2412140a38cee) (w 0x964129833f067a 0xac41ac82790502 0x28c36740ad855e 0x20ac1c58303015a))) (q (q (w 0x3c41ef83e30096 0x168c296855b0126 0x5a2051c097076e 0x912075c6cb0d46) (w 0xcfc2088813023a 0xd7c00f82a3092a 0x3aa00fc0ad06b2 0xc0c00f86330622)) (q (w 0x28c1ef83e30716 0x24c04b855b0b46 0xdac0d783b7013e 0xdac41b83bd06da) (w 0x6bc04f80310c52 0x85c1068194812f 0x1e9c2aa86710366 0xf8c2d183c70192))))) (q (q (q (q (w 0xedc34486970622 0x28e48d86930c42 0xcfc15089650489 0xd6400f8259092a) (w 0x3242aa401f86be 0x1cec3a88195047a 0x168c10b820d0a6e 0x7c1c583df0b5e)) (q (w 0x1a343d386710366 0x188404a809d0146 0x1904344869707fa 0x1a3c48d8693076e) (w 0x1a6a00fc0930062 0xdac00f80a3906e 0x18e400fc097035e 0xe1204bc1af013e))) (q (q (w 0x732056c05b0836 0xd941f140eb8a8a 0x3ac2bd85af1046 0x16c18881b3015a) (w 0x227407840ad8836 0x11641ea864c81e3 0xd9c2e9809681ef 0x4961d481ee812f)) (q (w 0x8ac1e6843b03dd 0x190425e875706de 0xe8409241698d42 0x3dc1198169024b) (w 0x1a3c1b586a109e2 0x3de018801f012e 0xb3c1f1852910dd 0x3de07b87c882d3)))) (q (q (q (w 0x10c412b89230f5d 0xe8419e8356832b 0x736227829c835f 0x2f20f7c2ff08fd) (w 0xb241224225810e 0x1b3c20b86c88457 0xe5c1f2423389d2 0x8d211dc30b0473)) (q (w 0xbc20d5c2230356 0x190211ec471090a 0x9ec15642539136 0x2e605c810c8543) (w 0x250a086c30f0471 0x14c35f423980a6 0x1d4439d820e8547 0xabe2848568841f))) (q (q (w 0xe6a178c49507f1 0xe3c35a4351872e 0x9121acc3e307be 0x4843df43658012) (w 0x9ac41343678236 0xdb62aa831286d7 0xdbe158803f054d 0x4ea19cc3390c35)) (q (w 0x17ea09dc26b0b7a 0xe16222879b0ea2 0x1d2a1c7c15d0561 0x1e6c09d4397836a) (w 0x13c02a85a30e76 0x13e13587d507c6 0x1ec2056c0ad1079 0x14d42a885630326)))))) (q (q (q (q (q (w 0x1c4a09dc1b30a66 0xe6e2788193842a 0x12721dec33b0f65 0x128c387439b8736) (w 0x7dc1cd8696878f 0xf361cc86308737 0x1c541e3839b0e1d 0xf1e19d83728737)) (q (w 0x1d4a1fec5df0e1d 0x246c387441381ca 0x10f62298852886f 0x128c0fb82150d2d) (w 0x10de21b870f0e26 0x1c3a226c33106ad 0x3941bb444f8f8e 0xd4a238c33b08b3))) (q (q (w 0xa4c3b1877d0716 0x227c389852f0e16 0x107449780f30596 0x1a5c33f80a700b6) (w 0x21843be42cb8e1e 0x1c4c297870b0ec6 0xcbc10a80f30276 0xebc072837b0932)) (q (w 0x11c436e80a70596 0x1c3c34b867f00b6 0x1c4a09dc70f0f4e 0x107449783df0952) (w 0xe4c3be87128597 0xdec197834f0716 0x1c2c16583af01ca 0x1d8c2bb85af1046)))) (q (q (q (w 0x3cc29785330a6e 0x16c23886dd014e 0x1a5c09d87a70cfe 0x50c381413b8e1e) (w 0x19fc20a81f90f1e 0x15d42e5882302fa 0xad440385a70b52 0x1acc20f82b70566)) (q (w 0x50e385831109a2 0x4540a183950c61 0x163c36e82150e26 0x1b2c34b83af01ca) (w 0x1604385414384ca 0xace33f877d00b6 0x1e9c159838b0ebd 0xace132841f0846))) (q (q (w 0xacc38983cd0e7d 0x1b2c0a18423083a 0x4ee38786cb0276 0x50e0d984170ef5) (w 0x127438584fb0325 0x128c0fc867f0286 0x994210841f083a 0x23aa0a1c27d0e06)) (q (w 0x179436e873d097e 0x3141d785490e5e 0x1e341bb83730afe 0x50c3f68423083a) (w 0x29c1c988048327 0x64c197833b0dba 0x24e20c9c423083a 0x200446642b3875e))))) (q (q (q (q (w 0xcbc19d86dd014e 0x17943b185ed0a6e 0x3b215ac5eb0b56 0xbd43fb42b7814e) (w 0x9640d7800906b6 0x31415b86dd1216 0x1e341bb83730afe 0x15242f68537056a)) (q (w 0xacc3f681930e26 0x1a5c387813b0286 0x184421b86f7089e 0x4ee375839b07fa) (w 0xaec19084651031 0x1ad41f0414382da 0x1bfc280871a8327 0xad620d88588567))) (q (q (w 0xcaa15bc1c103d9 0x162c15f82c305d2 0x40449042cb873e 0x4061cf83e90712) (w 0xb2e371833d0595 0xb2c01881010de1 0xe7c1f4810f07ce 0x48424d4101893a)) (q (w 0x1240f8410f823e 0x1a3c01886908597 0xcae17d847e85d3 0x258a1c4c8a50489) (w 0x24386824110f6 0x1b7a1cdc00f0026 0xa321e6c6ed0062 0x4021f0c2f3001e)))) (q (q (q (w 0x112c26e4101877e 0x95c1fd43e98772 0x107e1e1871087fb 0x133c26684af0a09) (w 0xbc00b834a8843 0x3b40798353069e 0x15342df842e802f 0xd2e1358408805f)) (q (w 0x1042204c4f9093d 0x9f4211c11d0242 0x177c333442f8ca6 0x44e2788112886f) (w 0x17f2225c1b30b05 0xcec0874437886e 0x4740068950889f 0x12bc22744718242))) (q (q (w 0x48408d83f4889f 0xf241e782c888ff 0xbf4180894a890f 0xebc45944a7820e) (w 0x12fe179828c8953 0x1e2a261c21504a5 0x2162263c1210236 0x131c22044cf903a)) (q (w 0x1c35e44d587ea 0x133a26bc00d0022 0x3943d481f90896 0x340038011082a) (w 0x19bc278886a899f 0xfda274c3af076e 0xaec13181210236 0x19bc278844f115e)))))))) (q (q (q (q (q (q (q (w 0x17041d7829108ce 0x1c008866709d2 0x11142674501801a 0x13a42e085cd0a02) (w 0x3400880070cce 0x48408e840e899f 0x108c2e9842689d3 0x5d423384cf09d2)) (q (w 0x174c33744cf8cce 0x1376274844309ba 0x11a415d842d02f5 0x46c233844308c2) (w 0x105414881750242 0x3400380110b9a 0x1934061848682f7 0x1c942e0844f02f6))) (q (q (w 0x19bc257810f065e 0x172c26e85cd0216 0x168c2d4873b0ea2 0x1c00884cf07c6) (w 0x43e3338311001a 0x440fe844b0469 0x1904261800d000e 0x199c2d78565042a)) (q (w 0x18720bdc10f0cd6 0x19ac0bd88070732 0x47c43b410f821e 0x43c08fc21f023a) (w 0x5ee148865b08e2 0x7f632081f704a5 0x2b431e81f902a1 0x87c21b826b03fa)))) (q (q (q (w 0x2b60bd810f09ae 0x1c056811f0b81 0x2b6087800d0022 0x48408d816f09a9) (w 0x9ca090c467021f 0x5ee32e864510fa 0x7f620188b50801 0x58c0af80690379)) (q (w 0x58e3e384d682bf 0x47408d816f02bd 0x6cc43a415f82ea 0x6f607b842e82df) (w 0x6dc0b080690bdd 0x3400380110352 0x6cc31e811d0236 0x6f2034c0ad0c96))) (q (q (w 0x3a4056864b02c6 0x6de2e984d682c7 0x100c187803702f5 0x120c431846f0802) (w 0x1ac41f48745088a 0x173405681b70cde 0x1d443cd812102c6 0x8d42b085cb0ab6)) (q (w 0x34003801100d2 0x34c04f861c806f 0x160c08f84450ca6 0x7dc0fc866f0bc6) (w 0xdc10f81510226 0x119c09081630b9a 0x5d400680070022 0x10dc26b865d0c8a))))) (q (q (q (q (w 0x135c0fc815e806f 0x1a623380ad0c96 0x105c32d8163021d 0x1c00880690b06) (w 0xdc2338437001a 0x103c47d8426806f 0x246c09040698f96 0x1c35e80370cae)) (q (w 0x249a01bc00d0022 0x91c3ee40ad81ca 0xdc1208467057a 0x914121845881a7) (w 0x68c231410f806e 0x1f72089c411081a 0x47e120824708ce 0x1f72090c05b1051))) (q (q (w 0xaf41238467097a 0x16220a8c0370482 0x91c0afc1510df2 0xdc0a581cb0482) (w 0x2f403582ac82c7 0x914121824106b6 0x58c2c181cb0b0a 0xdc16382bd0582)) (q (w 0x58c1e6811e82c7 0xb0415e82c7021e 0x1ee424f411f806e 0xf3431283570382) (w 0x90412381510b12 0xb04163810f048a 0x47c2f18037057a 0x178c10e896c823f)))) (q (q (q (w 0x1bb401885890f8e 0xb1c15e82c1021e 0x1a6407b4163806e 0x17644c685a082eb) (w 0x173420a88bf0f2a 0x43c37687c702ea 0xdc16382bd0582 0x5442c481f9023e)) (q (w 0x5ee49685d882a3 0xd2c2448363009d 0x7fc27385d5075e 0x151c2d084af09e2) (w 0x52c11b84670622 0x5d42e6841502a2 0x43c37687c701a6 0xdc16382bd0582))) (q (q (w 0xb1c069817b023e 0x91415e82c10482 0x57c0b18587006e 0xdc12082470f8e) (w 0xf04480404f8d7a 0x5461df890081a7 0xd6a0afc3230555 0x3542e04163816e)) (q (w 0x1b340aa40cd819a 0x3c602d80f081ab 0x24920bac2830879 0x10cc1f9417b84ae) (w 0x5ee0bd87ae836f 0xcec014802506b5 0x103417f83728053 0xbec17f8378837b)))))) (q (q (q (q (q (w 0x1fc081808083ff 0x40e19f88a68103 0x248211bc2cd04a1 0xf2c1984251877e) (w 0xc8e13e896284e7 0x1e920b1c25902c5 0x19c212cc1ab111e 0x9dc004434b8f4e)) (q (w 0x2341c4427790f6 0x7fc0de82f7008a 0x23741f687cb0226 0x119c320804584fa) (w 0x105c1a543638d3a 0x13f434983630d2a 0xba434e849d0ba6 0xe26043894686c7))) (q (q (w 0x23fa1ccc1b3039d 0x33c2f143bf84ba 0x174c34f40cf81ae 0xfa627887fa81af) (w 0xfa2217c1b3088d 0x99440143e98462 0x1e6c3a883790e8a 0x8d43bb855b075e)) (q (w 0x10de25587c08867 0x15ac2b385111122 0xfac04d802e887b 0xc24216843d03fa) (w 0x172c45b846b061e 0x156c2b0879b0ea2 0xd8c01886970d12 0x20dc34d81b30296)))) (q (q (q (w 0x1a8434f868d0692 0x1fbc13b409b81ae 0x1f041d783791242 0x1a84320848307d6) (w 0x1a7c41b869b01ae 0x9943cb81f083fb 0x100e2018401026a 0x6043c08259086d)) (q (w 0x22dc235830f0612 0x7f4201879b0b8a 0x88410f86970d12 0x1a841b184330446) (w 0x20dc34d81b301ae 0xba0fec69f05d2 0x22dc235830f0302 0x26c0fe85e90b96))) (q (q (w 0x193c21982210446 0xd8c35086970d2a 0x35c072869b0366 0xd24174868d106e) (w 0x35c32080450d3e 0x1a341a482e9106e 0x1a7c0c3834b0d3e 0xc0c33485f0808b)) (q (w 0x16641cc881504ca 0x36c348811f076e 0x1a3406280e501c2 0x9dc1bb409b882e) (w 0xcec485858f0796 0x12c005898081c3 0x48c0128875017a 0x24c26280e107f6))))) (q (q (q (q (w 0x1a4c3d783570136 0x127448d849507d6 0x6cc20b825705aa 0x1a7c320869b0c9e) (w 0x1a3c34680d70d42 0x1a543008671008a 0x1a4407280e08137 0x1a84320809b003e)) (q (w 0x11434788370c02 0x7ec06b869f0d1a 0x28a00fc7a70946 0x1a7c06b86a10a8e) (w 0x7ec07b4045803e 0x128c34f80450d2a 0x26e02d8716808b 0x7c14881150d3d))) (q (q (w 0x176c34d40a38692 0x3a440b83950146 0x1e9c338801f00b6 0x9940e640a38c42) (w 0xcec2c78373018a 0x3c433a87d481c3 0x106c18880e1075e 0xcec00f805b0d36)) (q (w 0x11434887a70ce2 0x3a600180bc81c3 0x28c347883701c1 0x2dc1de40a38d3e) (w 0x1a440518601019e 0x9cc1ab40a3808a 0x28c2c788f9024a 0x114348869f0676)))) (q (q (q (w 0x28e41b869e808b 0x1a6c3278311085d 0x19c434a84190146 0x7c06b86a10f4e) (w 0x1884022868f072a 0x6cc47784468147 0x20dc34d841b0622 0x11434783950146)) (q (w 0x19c400f869f0c42 0x257c349401f8f4e 0x116404801f803e 0xa32051c3d104e5) (w 0xeb205bc8a11232 0x9a44cd40cf85ae 0x11434e40d784de 0x386224816a808b))) (q (q (w 0x256208ac4950fb9 0x47e222879b0ea2 0x49626684730995 0x242c12b8277054d) (w 0xdcc132840082d7 0x1eea0c3c32f0912 0x7ee22f846304fa 0x7b2033c067118d)) (q (w 0x1f520fec1c901be 0xddc1ba8265075e 0x163c043824284d3 0x3a2139c3c7120a) (w 0x8dc14d40e98016 0x13cc3a74237853a 0x23ac13987708537 0x38c14242738676))))))) (q (q (q (q (q (q (w 0x6960d2846281c7 0x8e01182df04c5 0x21da107c3b7041d 0xde424c826512b6) (w 0x2592142c0e506ea 0x20fc38f42df8502 0x69420742e9825e 0x6b40eb81e30452)) (q (w 0x79c28c432f8382 0xcba1a5c1c103ae 0xbec009828b10a2 0x4400583ed0822) (w 0xd0c19f849102e2 0x75a197c3450116 0x4a0ebc1c103c6 0x6b21b1c44111e6))) (q (q (w 0xd0c19f849107da 0x75c197840e835b 0x6b61f6808b035a 0x37c00988510515) (w 0x103c0f882fb084e 0x80c25c800b0822 0x7040d6849b096e 0x5c40bb801107da)) (q (w 0xfd416e836283af 0x1cc40e9884707ee 0x75c1a580b3010e 0x81425984b90406) (w 0xfb40b881ad0936 0x1ef417441ad8382 0x5e40978945107e 0x6b400883ed028a)))) (q (q (q (w 0xfd421a81a483af 0x126c0bc81d309ca 0x22c11681f103da 0x6b400881c1010e) (w 0x75c207841105f6 0x4bc0ed408b87da 0x5e406d822c834b 0x440d6808b034a)) (q (w 0x211c0ed408b8382 0x6b6098899f01b7 0x115c09282db07e5 0xa1c11684630862) (w 0x51c208840f008e 0xfb44a281c105be 0x161c01885c0824b 0x198a092c08b024a))) (q (q (w 0x75e08d80371282 0x1b8c37e83b70809 0x19aa102c7210de2 0x6b409241d783ae) (w 0x1c7c092c1c107da 0x90a0ebc20503ae 0x103408e8147035a 0x22c0e083ed081e)) (q (w 0x8a40478970840b 0x49430184af08b6 0x8140e083ed128a 0x21cc16f8262824b) (w 0x11043ee83f50262 0x12dc24d8347057e 0x49404581c107da 0x902092c20508a2))))) (q (q (q (q (w 0xfdc013884705be 0x7041f6812f034a 0x11d41f342878116 0xafc13183f308e6) (w 0x126c1a3838306fe 0x7dc0f881d70406 0x10442ee8047084e 0x7041f682df028e)) (q (w 0x75e10284430116 0xb6e239849f0d79 0x90408982e987e6 0xfb40eb82430582) (w 0x4940bc82050116 0x7041f681ad050e 0x90c4cf828a824b 0x11741168411008e))) (q (q (w 0x7041f68125028a 0x199a092c2050116 0xfd40a2c473093e 0x49408d80370cc6) (w 0x11c2092c3ed040a 0x6dc00741ad86ce 0x80c24d833d0662 0x102c145804703e2)) (q (w 0x115446781790382 0x114c09281ad07da 0x51c09886bc836f 0xfdc100824083af) (w 0x11cc24f81d68403 0x6dc20881470402 0x4940d683ed0116 0x51c100887307e6)))) (q (q (q (w 0x22c1f681b70822 0x8020dbc125035a 0x10340a382430262 0x6b404583ed081e) (w 0x13c2d641d7824a 0x80e1008131009f 0x4bc0d2835507ed 0x109c27282290936)) (q (w 0x1044023822d03e2 0x7041f68203028e 0x75c09281ad0116 0x267c12b82e8835b) (w 0x75c0d681b705be 0x49604583ed024a 0x90c1f982db0819 0x804101813110e6))) (q (q (w 0x103a0d6c3ed0116 0xdc331847f028a 0x4761f681ad023a 0x76a0a2c28912c9) (w 0x9e120802710e6 0x4c408782db0b59 0x108c01383f707e6 0x51404581c1081a)) (q (w 0x36a013c3ed024a 0x22c0e082430262 0x9f41f68145023a 0x2422045c125004e) (w 0x22c003811b098e 0x51408e802704fa 0x198a013c3ed024a 0xd043fe408b806e)))))) (q (q (q (q (q (w 0x4c412f83f881b7 0x10ac16184628237 0x1824018860a823b 0x19e4018867a824b) (w 0x6de19883f2835b 0x75e19e80e906b5 0x80615182750f39 0x189201bc03705a5)) (q (w 0x332102c39d0746 0xf143e640cd81b2 0x5461a08150845b 0xba120c3d5094d) (w 0xa0c0de402f883a 0xa1e20c836a837b 0x1a2144c4150709 0xb241cd406987da))) (q (q (w 0xb4e004804e8593 0x5d433282550591 0x254a164c4670646 0xfb43b442db8616) (w 0xdcc18f828c85d3 0x124415d83e7121e 0xcbe3d386848647 0x12721a5c2e111a5)) (q (w 0x14f43d842b38566 0x7b410f81350512 0x8b4379898b0e62 0x9c39188d50e12) (w 0x185c20481f70382 0xcbc0d986d30bbe 0xabc11b422d9076 0x21d40fb8866846f)))) (q (q (q (w 0x18dc2f980a1003e 0xcbc0d9841b00b6 0x185c369822d0dca 0xa2c08940a18bbe) (w 0xf5c05082b2845b 0xa2620b877e8143 0x162a00fc7c7003d 0x83a157c33d073a)) (q (w 0x83e29685370b5e 0x57a159c8450e3d 0x25bc1f9415f84aa 0x142c1ac432f84aa) (w 0x43ce851706ab 0xccc19a899a8003 0x1b921b1c353069e 0x16c396436b8fe2))) (q (q (w 0x3b411c80f286ef 0x1f2c14b89148473 0x54c49f81350246 0xa5e02d85750fc2) (w 0x17221bfc53f072d 0x237422188b7052e 0xa5e20d81b30622 0x99e18282670fa9)) (q (w 0xcde1d883370ff1 0xe0e0bc84b70fe9 0x20ca1c2c30507c5 0x15414f418b8316) (w 0xa7e17e85e680ab 0x73a1ccc0490559 0x34c007439b888a 0x9c02240d382a2))))) (q (q (q (q (w 0xf5613d82a68797 0x202a1f1c3d11275 0x9dc1bd43938726 0x100600d82c087f3) (w 0x70a202c57306a5 0x6ac12c8781060a 0x84416d87e30416 0x14d429b85630b5e)) (q (w 0x70e02d80a701e6 0x11410a80271075 0xa5c33d420b804e 0x1f9c130834a84b3) (w 0x13c16dc3ed049e 0x23a21a5c3ed0b86 0x4fa204c4b5068a 0x8a41c18133011a))) (q (q (w 0x9544698915087e 0x5fc04c84090026 0x2360e4802707da 0x1c6a09fc4411261) (w 0x2641c1417f842a 0x9c10c80448813 0x96c476801d11ee 0x9c1f6820b01ee)) (q (w 0x11407b82188817 0x102c02788c1004e 0xb7e1f682df0416 0x44c205c1e703fd) (w 0xfb425180390822 0x36c0f0891e883b 0x24c421d82ed0012 0x1074141842702da)))) (q (q (q (w 0x1e9c10583ed0072 0x1b120f0c4a3004e 0x4960d68125052e 0x1e9c09285d303c1) (w 0x9c10580f705be 0x1b3c0e18680824b 0x9c02286b70f4e 0xba420581fa835b)) (q (w 0x174c38e81ad0946 0x49437786130dc2 0xe401380f70276 0x4962ef820b07da) (w 0x6b63d382590d89 0x13a0e1c7a705a9 0x130426285c3049e 0x6f4231816d1262))) (q (q (w 0x1e9c24e81450676 0x1bba0dec3ed004e 0x82c07b860b035a 0x174c0de41ad804e) (w 0x4942ef81c3035a 0x82c1f68039004e 0x23a201cc20b106e 0x51443981c90686)) (q (w 0xc116412587da 0x1f740c481330576 0x6b61f688d3122a 0x127428182150141) (w 0x4cc00e88f7008a 0x245401388d30312 0x40627e81008143 0x1fc02cc0590be9)))))))))) (q (q (w 0x1b1c19480a70836 0x19f437d860d0db2 0x26843ff81a70202 0x12c41a087f502f2) (w 0x22c1f6843b0012 0xa401080450bbe 0x624099801d11ee 0x99448a802711a6)) (w 0x218506 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32154296157679423409392996117591471140535823024132),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496796),(11,6896712543703496560642099014475796),(15,16711122996),(16,5132066196407509277658693080776800),(17,116561655931021),(19,1892533),(20,118211795525765),(23,4575283464424686731308),(24,16979255381),(26,13208337187768711176199),(27,2072739),(28,16711999585),(34,1474612),(39,131951194325124),(42,99135754491495030840303621),(44,4543616312105280123749662107836436),(46,101165338599559),(51,7785431311701242953865),(52,9187559539626619551910),(58,539804728798110070748749037703),(60,113260906021007),(64,8228184702363708260488),(66,12544200348019135275027),(69,1966243),(70,77078208519423342958239876),(71,117661972979867),(75,76473081297118850762317849),(76,17114652847),(77,1535767607859421204),(80,628949711471168440912710238376),(81,122609976647877),(84,14906410433264648798261),(85,954878033323925636),(86,140202162405542),(88,117111478493331),(90,12147957893),(91,77077507502626044510847176),(92,14295670937),(96,116560313385109),(97,140204713124045),(101,83568588398613),(102,84122774044758),(103,1135030266232520913),(104,13208377720165357969481),(105,1013428127752880263),(106,31433842382078812268707848),(107,262474421489152474352848510994),(109,1139534965237276850),(112,311995046149974565101863649324),(113,999917328870793351),(116,98966248267911),(117,130870057134768111030018056),(120,29319919473868719998050326),(123,1139537711398584407),(124,124809201172684),(129,117111143178387),(133,14093884491596093440062),(134,1585329197751574557),(135,968354193227153521),(137,9372026980363782439110),(138,1135039061654339780),(139,1139534415213011092),(140,548888),(141,1062973770632175749),(142,76776087835077566113726638),(143,124826276857169123924820030),(144,84627943648308485461057558),(146,1126026914865651877),(148,1315079681447600132),(149,117110136447109),(153,810742502202318980),(157,876630),(158,1324114368627269638),(159,76171182090802696644034728),(161,76775681912113108325081253),(162,127008761372807),(164,1035923583082487942),(167,3300654586388159899674493626128887334977028100),(168,123709756727431),(175,923348437818286216),(177,959382182840967301),(179,1139511872942579848),(180,8032705751221024315005589015511069),(181,76472601839432464497975458),(183,34155991511547983381561352),(185,9408965508355497230498),(186,132506655056079),(188,102266259734690),(189,7859218297892692459652),(190,61147003104704681136571173945312116802),(191,138554572144693),(193,1062973768954421416),(195,108207052178212438181470291),(197,15905955972),(199,1720444884831576111),(201,8276094662233603991441755194736706),(202,1139543211171717268),(210,99517749108884),(213,175930383654953),(214,5152356033651396655861239855349928),(215,139102919499972),(219,1062973771504853198),(223,423386195406520339),(230,31435023117833409453539336),(231,34156213156237184156172336),(234,14905541230839515037749),(235,8080633278769633886343),(236,10957874945921974403120),(247,77380144848951916751347888),(249,12416524340),(254,118209849376915),(255,131406069620886),(256,983009019209995691254937231378),(257,72543888064565304504762502),(258,1117016417478811854),(259,13221855373),(260,1148538315932745878),(263,1265581320789745743),(268,14362001461),(274,810731505945059460),(275,12819202210),(276,140200551743650),(277,65894242622850078675615876),(279,101167217893526),(281,1080990367828746281),(283,54500457405776322641773450942004379652),(284,123622995624126564679229460),(285,1585320400316342301),(286,4685981958111276752969),(287,38387564205356126455750709),(288,9408807865323961450646),(289,896305396087570564),(290,950348591616016516),(291,124804368744580),(295,124259579633797),(296,123709756727446),(297,12349366324),(305,954875284611965060),(307,31435650401716857226207240),(308,532377691032734936044090761224),(310,423386198627786759),(312,2292174757820739162940198124306436),(313,999920077985456290),(314,1261055727171215367),(315,8043748802220925706402),(322,108207052178256419049242727),(323,99135717629532080812924953),(324,111225861386506744732450857),(325,963883583378350214),(326,1035941177416278150),(327,1035945575865442438),(330,127007888842916),(333,1148557009375371469),(335,126457260597391),(336,932355636938735751),(337,1261030437598470149),(343,123709756711113),(345,2064508),(346,111225344864155832655675433),(347,101167217819798),(348,15053020595190753755202),(350,923326993851793540),(352,932334193106534532),(354,140204511707358),(355,986377388634980484),(356,1085494518890553545),(357,896320791397974151),(359,193520556818509),(360,1139534415614607388),(361,8855419053362740609158),(365,1135039062996590725),(369,138554573168781),(371,1139543211977023664),(373,1139547059999383758),(375,7933005284632488460420),(376,129756533653668),(393,222108462727197),(401,633901168695811224612172914893),(405,77380144848943670346965168),(407,1017926229218082952),(408,119861063303365),(411,436899747497435206),(412,1540282755445891091),(419,981902380739747986),(421,9298285045013355864198),(424,1382790498151249048521751127997607798269591556),(426,67798660490777699302040510613112242205),(428,1010265461698437987236542169117),(433,841831266642862133021270769670),(434,65894242622850079749456006),(435,14295834787),(436,13023761630398553096200),(437,1135023662652203101),(438,32038969397186930246066182),(439,114362699776135),(443,29319919527911915526496276),(447,106691873013548586677510161),(449,9408857406568056324258),(450,1585320401457242185),(452,968391031363133587),(455,7674750865952830988453),(457,116556621946973),(459,89464680084040120937947153),(460,905331288449286279),(461,314470925970277394524391735344),(469,76473782525634822069190860),(478,118211795386501),(479,123709353992340),(483,122060220833990),(485,1892404),(486,9335034403677772824780),(490,936862535437025415),(496,8486484173537817460935),(497,118211594543302),(500,140204713124055),(508,549711271832923659125763883158),(510,129756667912356),(512,7637681711578803675270),(513,886430054901574911579768283234),(514,1481734860644581396),(516,9408879933364702118050),(517,1076478522334584999),(521,123709488226505),(527,1148557008301646014),(528,9335169525961855860956),(530,1139534415213011140),(531,1144046262788087982),(532,1139534415213011077),(533,1144052860663316666),(540,1153061709319962828),(544,1135039063399170220),(547,34156213156237184021954608),(550,990911779084845262),(560,1080995317645164718),(561,1144046262788145326),(562,1144045712428351662),(572,1035946125218201747),(576,38387564205347329960124424),(582,1860053722890649650),(585,138001461330070),(591,17181909173),(592,140204444491960),(596,118211593625671),(598,63473212927221098099327446318045315116),(605,1144045712428294318),(607,1035942826683719814),(621,139104395755684),(624,1157563659545428159),(643,16912449589),(646,17046683701),(647,139104932053020),(649,1823994134176776196),(650,3449113),(653,2629913),(654,1080925486777049109),(655,9150490364358582894632),(656,554660008236449400930075508872),(657,117111948648584),(658,3481873),(659,3547409),(660,1585336894333083677),(666,3514649),(667,3547417),(672,34154847844943360432480276),(674,3547433),(675,4685981958111478079561),(677,14227767349),(678,1842030525603495980),(679,37480722203628425615786028),(680,3481897),(681,138553499295951),(682,14942159953224739758086),(683,136901345706132),(684,3837202016899514548232),(690,3547457),(694,14942340130748496445506),(698,3449161),(699,3481929),(700,2941257),(702,32039854985043498058162180),(708,1134987379439861884),(709,120960574963913),(711,122060220833942),(715,3449175),(719,1071983720075550921),(725,3514721),(728,2941225),(734,12618036865012607426579),(741,3481969),(745,17114833145),(748,1008926177124515936),(749,34155733486834873408847880),(751,2039961),(761,2064437),(769,1148557008368713906),(770,1085491219550249096),(797,7859209291242790887558),(799,66498779337645340180627590),(801,136349710737540),(803,1013429776953188487),(808,14093884491595489370191),(812,122060220211335),(815,279807093712985176152765308945),(852,3394583752915957219336),(860,138003139313814),(862,136349240836228),(915,2031669),(917,2892057),(920,104465954152598),(924,1148536116574019782),(925,3383639),(928,1121523314164293758),(931,1153061708313116883),(936,3383679),(937,1013428127551529110),(938,959382182841196677),(941,140204713124060),(943,4686022494356415168604),(945,3416405),(947,139104396001476),(950,1022438075987951764),(951,115465033918161135642271766),(952,120960709206164),(953,1139527817807634633),(955,572017632124321840),(956,140204712927445),(957,279807698323500495343442247728),(964,1153060609002799309),(966,118211594494087),(968,25703202864),(969,3579082728199984545812),(973,3383655),(975,1139543212849635536),(976,116010826121366),(977,572010485097603134),(979,2039977),(982,89464347903039054343880729),(983,117112082866324),(984,89464679944432381115809817),(986,13208364209916567248966),(987,138548666081304),(990,2031741),(991,124259109773476),(994,14508622639546173006970888),(995,2039989),(997,15503769766),(998,14899929301),(999,10200981528),(1000,2892105),(1001,34155991763780352061521928),(1002,31435650401713008532832264),(1003,1153061709319880926),(1005,12581147876616525348872),(1006,1135039062660972740),(1007,76171182140342292813521032),(1008,3449129),(1010,123709756727494),(1012,12148088980),(1017,12349513876),(1027,1585329197751697481),(1030,140754468946161),(1031,7379269648765816537155),(1032,34155733401264832295256072),(1036,1085498366040055973),(1037,959382182505652377),(1039,1261048030589820948),(1040,12349513892),(1041,99136086609449551411879961),(1042,13422362677),(1047,34156139369260889183748144),(1051,16980582641),(1054,34155733401264832295149588),(1055,16711590052),(1056,154487894016080),(1057,3579082725447514095624),(1058,16913473660),(1061,9408668239440653861014),(1063,116558434312327),(1064,132506319429833),(1066,138004548583588),(1067,7674777890300112208007),(1069,136354408882380),(1070,1117010919182401686),(1076,136353871487108),(1078,140754603188439),(1080,99135754491495030974652441),(1081,108312969494662),(1083,118210252128422),(1084,118207567093831),(1087,257520848090887012944982867976),(1089,108202698242201285109817351),(1090,1117025213370474697),(1092,140754468872379),(1093,77380587633869974691758242),(1095,122408425186410819356295234),(1097,17114800369),(1098,8523395679379461947524),(1100,1585335794821480477),(1105,14899929235),(1106,114362699792517),(1109,3579091739247865643028),(1110,1080995317645164735),(1112,116551789518869),(1115,13577312605488242360361),(1116,631424986754742959875395158166),(1117,1148554810150936802),(1118,1076486768202145926),(1121,1139534415078654100),(1122,140754468946093),(1124,69521167673658758919274630),(1125,99517547618454),(1129,15839584452),(1130,959367887847833733),(1131,118211795796118),(1133,15503769735),(1135,130857387704455),(1136,120960709206212),(1139,118211795796103),(1140,137454457340082),(1141,120960574963845),(1146,1017921280006226052),(1148,118211594543254),(1149,17114800353),(1150,16712081633),(1152,122060220809351),(1153,122060220784775),(1154,122060220833927),(1155,139104396001444),(1157,1139528917520589001),(1158,1040442027995627655),(1159,138003609215111),(1160,999908529421893767),(1161,954875284611965077),(1162,15503753380),(1163,1085485721992159433),(1165,16980582625),(1166,120960709206217),(1167,14698602646),(1172,139104395993308),(1173,140204713058524),(1174,1139534415078768836),(1176,1062973768954380456),(1178,224857241853998),(1179,2576128492272046993798198600974340),(1181,122060220809414),(1182,1261030437329993745),(1183,89464347903039054343864345),(1185,15089828501747556081668),(1187,118211795820692),(1188,76171182090807096301387908),(1190,14094316844858177626215),(1194,990909030104375444),(1198,13208422760010325221414),(1200,13577312604388730732585),(1205,8264952076524132671509),(1209,136349643087893),(1210,1384500),(1211,15033172021),(1212,136345952165973),(1215,132504910110884),(1216,8486466154740724072582),(1217,16913465397),(1219,7342632901535245418628),(1223,1585329197751697425),(1227,128452537793668148296753200),(1229,262470492295739760873408970758),(1231,124258304303237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610358,get4 s2610358 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610358 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1d0424c837103e1 0x134404c83830452 0x22c1f680210142 0x8646989150312) (w 0x128c27181e706f1 0xfb42068411093a 0x44c20584a28133 0x84208840d0132)) (q (w 0x5b409f402187da 0x36c12885028133 0x40612f80088143 0x29c20d808100b1) (w 0x1bec30686d90d8e 0x5c421584fd0cfa 0xb7424d81831262 0x1bc05588950686))) (q (q (w 0x8c080804f04c6 0x128c0ef80a10662 0x177c0a2808b093a 0x3940108027008a) (w 0x99445d840f0b3e 0x8e1f6840d0506 0x5b435c84df084d 0xfb41fa8931024a)) (q (w 0x176202cc49d004e 0x5b42134081923e 0x13f447d813f0226 0x7fc02c82dd0102) (w 0x840728023093a 0x8601c802707da 0xd2c24d808f0211 0x77c0f182ff0602)))) (q (q (q (w 0x1a4231811d11b6 0x8e0b68171084e 0x128c1f684fd027e 0x140a02cc49d004e) (w 0x162034c6e901ee 0x8c498405985ba 0xfb403484fd00b2 0x9c2ef84a3093a)) (q (w 0x1bfc10d862c8047 0x127401185d309f2 0x109c27e80988047 0x96c121808d00d2) (w 0xbec023828b04aa 0xfb401181e70f96 0x12742ef808b004e 0x10240d640238946))) (q (q (w 0xafc16c83470562 0x22c1f687dd05b6 0x624099801d000a 0x16648a802711a6) (w 0x1a607b84fd0dd1 0x23a41c380c10121 0x9e41218013068a 0x22c12b825504b6)) (q (w 0xd1c00289488103 0x5c4215849b0696 0xa2c15d82c3027e 0x51c0f381df0102) (w 0x8c207840d1176 0x1274251806900b2 0x8401383ed0bbe 0x25dc02240058072))))) (q (q (q (q (w 0x2112010c8fd004e 0x840024023842a 0x2a2002c7a70072 0x7641cb4021911e) (w 0xce41004027836a 0x3c425481cc8073 0x16602d8269018a 0x1a60e280b303b5)) (q (w 0x3c009810f0799 0x2061d383a50012 0x23625883a10999 0xc7c18b864706c9) (w 0x246004822a811f 0xf1a04cc00f05a5 0x4c04c40a1875e 0x24600780908133))) (q (q (w 0x2a61d083a90131 0x263a055c31f0131 0x23a060c93d0e56 0xabc2c582b1067e) (w 0xe3c4bf408f84ae 0xa3a078c32104aa 0x28c13940f79222 0x2a419888e08203)) (q (w 0x43e242875e8213 0xf3c39c82fb0fad 0x10c419888d28227 0x4963e38044823b) (w 0x2de16183c9016d 0x4fe0b081d302c9 0x1120a2c7310089 0x76c022414783ee)))) (q (q (q (w 0x5960ee804482c3 0x11205ec1cb0179 0x2cc02240af815e 0x2ee05d80448167) (w 0x1120b8c1d30089 0x704022418383ea 0x6b60e88044834f 0x112096c12d0089)) (q (w 0x4c4022412f825e 0x4ce0e581328263 0x1120dec8210089 0x1fcc02241c1907e) (w 0x7162ab80448387 0x1120e8c49f0089 0x212c02241d39036 0x76e117804483b3))) (q (q (w 0x1120eec7550089 0x18fc02241df8fd2 0x78e31d804483c3 0x112095c12b0089) (w 0x2d402241e79196 0x7d60e5896a816b 0x1120b3c1670089 0x72c04b41f7933e)) (q (w 0x2e605c8044812f 0x8920fdc1cb11e9 0x40c022420b8396 0x46e08d80448207) (w 0x112101c2030089 0x72c0eb41a5834a 0x3a60e580e883af 0x112112c8d50089)))))) (q (q (q (q (q (w 0x1a4022422b856e 0x5ee0e5817a80d3 0x1b6a022c13f0089 0x8209fc6e3000a) (w 0x4543d741cb8aca 0x2ae18b80aa822b 0x78c10184950f5d 0x40c15382b1007e)) (q (w 0xd6c17182f0807f 0x1af409880bb0056 0x207c368402b8206 0x5160c18144845b) (w 0x157c39d85150071 0xb3c25640398ab6 0x83c3a885af0a52 0x6ac10b852d0a6e))) (q (q (w 0x8be04a81be841f 0x1c1a12cc92b0e31 0x11ac20b825f8796 0x13342a6842d032e) (w 0xd6411a8213041a 0xf7c1c582590366 0x226438f84af042e 0x83c2e585af0e42)) (q (w 0xe410085330a6e 0xe611786bb0e1e 0xe7400983890ea5 0x10020cbc91d0746) (w 0x95c3d782a90cb2 0x2ac13b83c10676 0xe8c1ce808b0132 0x245c045c197123a)))) (q (q (q (w 0x247404588fd040a 0xc601882b28117 0xfea0cbc2190249 0x19c291420f825a) (w 0x24210cc0b106ce 0xfcc15682d905e6 0x19c19e849504ae 0x19e10c80b106ce)) (q (w 0xe8c32388570131 0x1842c58257055e 0x19c0b180b1009e 0x8be18d88568433) (w 0xe0402e80f50209 0x10c196809906fa 0x8643d782f3008e 0xb5c0b180b1009e))) (q (q (w 0x18415680670b16 0x19c0b180b1009e 0x13c03082b104ae 0x19c0b182570162) (w 0xa9c03082428087 0x1ac0fd405d8562 0xd9c1218247055a 0x58c12b81d30162)) (q (w 0x3d407b406b80ce 0xdf448687af0946 0xc6416b800f0702 0xd9c058816300ba) (w 0xab413f80670b16 0x1c9c12b804300c2 0x95c03381d300d6 0x3e421881b68087))))) (q (q (q (q (w 0x12744c1405d875a 0x5640f6406188ee 0x18603083fd02ba 0x182033c1970de1) (w 0x2f4036820b0112 0xcf41d087af0036 0xc94193831900ba 0x95c15682a705ae)) (q (w 0x6bc02e40618086 0x1ae48b82571216 0x4ca036c15b0265 0x224c251814301e2) (w 0xac400e898312fe 0xdf41d680cf12fe 0x22c13e806b0f9a 0x11f2035c06104ae))) (q (q (w 0xbec4c0881900da 0xbac04b8885004a 0x260c0d781950862 0x10c30a806104ae) (w 0x260a012c06b0de2 0x9612b802509b6 0x154c21884fb08f5 0xa3c15282fb11fa)) (q (w 0x1ac01280051302 0xeb2012c25700c2 0x125403188510c0a 0x75c3d7819502f6) (w 0x95c012800301d2 0x93c05e40258086 0xd5c1af8495067e 0x960218257004a)))) (q (q (q (w 0x186007831907a9 0xa9c1ab832500b9 0x90c15e82c1048a 0x95c012810306ce) (w 0x184190836e80bb 0x7dc24a81dc80c3 0x95c030805c80d7 0x3da02ec02500d6)) (q (w 0xabc16180430222 0xfb41b783270702 0xd9c03582c71202 0x941ab837d0206) (w 0x18602e833d04ae 0x128c23b817107f5 0x210449e406d893a 0x185437e85f70113))) (q (q (w 0x1b403082ad0a3e 0x1ebc04982af0086 0xc0c19e83570716 0x174163836f064e) (w 0x94081836700d6 0x22430a406184ae 0x129437e85f70d06 0xfcc096817108ee)) (q (w 0xc0c19380610f7e 0xd5c049838b06de 0xabc19e82c70f5e 0x94081806b00ba) (w 0x96021825706ce 0x17619f833d0121 0xaac01e803b03e1 0x18602382ca8077))))))) (q (q (q (q (q (q (w 0x2cc35e403b8076 0x1dba035c1df0256 0x1aa036c73b0ea2 0x263a031c68300c6) (w 0xc5407e80fb06d2 0x3fc292807c80d7 0x1ac07980c10a66 0x2035c1b3062a)) (q (w 0x150c06485ab021a 0x5bc0aa80d5013a 0x48c1e58707082e 0x1c3c35d834900d2) (w 0x1f604181b30c2a 0x17dc032805f0d7a 0x18d4025806300d6 0x9438c80430c2a))) (q (q (w 0x87438f405f8e4e 0x21c47c82eb00c7 0x247431a82570206 0x17c37889470676) (w 0x1943c6804e80cb 0x1bc44a3833b0036 0xfa02fc02500be 0x95c1b3801b017a)) (q (w 0x9415780ab0086 0x45200dc05f0dfa 0x95c00d83bf1186 0x6e02f86fd004a) (w 0x18d419f892d00c5 0x1bf412b801b0206 0x254000401b80be 0x81413d802a8003)))) (q (q (q (w 0xabc05582a9074a 0xae00d8257004a 0xd9c15780ab007d 0xd5a01fc02504ae) (w 0x95c02380490f42 0x1db419f8202808f 0xd9c02381e303c2 0xd52023c02504ae)) (q (w 0x11c1564049821a 0x1c7a023c01b04ae 0x17dc11780a90436 0x2cc06086350d7a) (w 0x95c0e180930176 0xe2c01f86fd0036 0x1c640218615008e 0xb843ef403f804a))) (q (q (w 0xfc341820f02ce 0x6c0128257008e 0x2ec1cc86bc807f 0x6140b08069008a) (w 0x1af2022c2e10882 0x58403480bb0542 0x125c022804785d6 0x95c096820f0f7e)) (q (w 0x1c7a022c01b004a 0x95c023805f8f7a 0x14ec09e40478036 0x15540a6846d0332) (w 0x149c2e5807b082e 0x6d401380c10a8a 0x17dc2d785a900ae 0xaac181831b07ca))))) (q (q (q (q (w 0x9e35d802d04f6 0xc6c2fb805700f9 0x10c30a80450d06 0x9438c802b0dfa) (w 0x134029827080c7 0x1fc0d4807d105e 0x1c1c20b865f0bee 0x99413c82fd066e)) (q (w 0x80c04180630556 0x1bc431a818b004e 0xfbc220894705d6 0x48c098812f02e2) (w 0x1c6412b8367008e 0x10c30a86bb004a 0xe2c01f801b0e1e 0x114341802b0dfa))) (q (q (w 0x1efa013c2e1085a 0x1412023c497035a 0x13617c82fb02e6 0xc6c1f2837f0bed) (w 0x132402682ab0606 0x1bf420b838b05d6 0x4bc383805f0e32 0xfec24783ed0246)) (q (w 0xd9c023802707e6 0x10c30a802504ae 0x1a0c015803f0036 0xa240704027808a) (w 0x834210842d08d6 0x86c11a82170e3e 0x14cc29a85cb0ac6 0x6cc20b83d70e1e)))) (q (q (q (w 0x8340a7402b8e32 0x105c2a182170252 0x16ac02440458366 0x8042898539008a) (w 0xa8c0768239018e 0x1c1c0f986830056 0x18d435e8295005a 0x24c05d80b302e2)) (q (w 0x185401f870f0d76 0x9c48e86f10086 0xd52016c0250e32 0xa8c06389430402) (w 0x4076403f821a 0xa8c13a810d007e 0x1af4181803a8003 0x584216813112c2))) (q (q (w 0x8d438f821f0842 0x16a42b285cb0436 0x12641eb82570b5e 0x9c0168955067e) (w 0xee01287190366 0xd2401d802b0001 0x1c3c02186150d76 0x105c013891d0de2)) (q (w 0x1a0c01287190e0e 0xbdc02e40018c6a 0xa0446f82ab065e 0x9412b83670406) (w 0x4b43df4025867e 0x25543b680250002 0x9c00d8257005a 0x404786fc8003)))))) (q (q (q (q (q (w 0x600d8367004e 0x6e1db844500d9 0xa32012c1130211 0xf82013c7e502a2) (w 0x12441b983e70646 0x63c0c6895c8057 0xee187888e805b 0x1244258885107f1)) (q (w 0x21cc1fa403f891e 0x11610d80308087 0x9e00282c3004d 0x11e1a180df06f5) (w 0x1a0c30f82130249 0xb34052857c8093 0x61a026c34d069e 0x1762228485129a))) (q (q (w 0x1e2202fc39f0101 0x32c3044063874e 0x25d402440659162 0x7943a3837480d3) (w 0x1ae27c84a10786 0x1ac0f281ff1159 0xdaa035c0050942 0x4b4024406d8726)) (q (w 0x73c0e585d080f7 0x75203ec1b3116e 0x1f418483d90ada 0x111420b8391071a) (w 0x20608788aa80fb 0x157c3b18515002d 0xc2404080210aba 0x14ca041c447061e)))) (q (q (q (w 0x150407983ff132e 0x6cc20b805b107a 0x22606c81e6810f 0x22e06c818303b1) (w 0x18a047c1ab1269 0xf3c04c406389fe 0x10c3b340918792 0x10e123804f0862)) (q (w 0x2aa04ac0bd06b5 0xf444814097864a 0x29600284788133 0x99a055c36702d5) (w 0x64401640b1876a 0xde01b803e805b 0x12201fc1f90091 0x55c02440bd83e6))) (q (q (w 0x1260a080488183 0x4ca063c14b0291 0x52c0dd40cb8296 0x1be0a5806e819f) (w 0x32a021c0430b11 0x32e1f983f70312 0x30635e80c10945 0x128a00ac2130029)) (q (w 0x540e8403f807e 0x70406380c081ab 0x138421581e902ee 0x94c12282c70936) (w 0x69c0a380d509ee 0x10c25e8247009e 0x10e00a86bd000a 0x21a41fd825510b9))))) (q (q (q (q (w 0x1b5a027c3fb04b6 0x1cc06340c1878a 0x4e400c823680e7 0x1f842de87ad02aa) (w 0xa1c02d826b0b2e 0xcec01240198aea 0x35646488d6804b 0x1e6c3a8805d0919)) (q (w 0x28613280a080bb 0x1d440858879023d 0x261c473804281c3 0x2ec01481c481d3) (w 0x2ee3c884d88053 0x32a070c0e10ab5 0xcec06a40cb892a 0x7ac0cf80c681ab))) (q (q (w 0x37e0e480df03fa 0x153a078c08f0571 0x1064144846f061a 0x1ec0b240f5888a) (w 0x3de179832a80f7 0x3de07b81ef06f5 0x2400780130085 0x3e1d3839f0013)) (q (w 0x18ba009c07700e5 0x2bc0e14073872a 0xf4c11888b880ef 0x124073822a815f) (w 0x22f41b94049817a 0x13ac2768491121e 0x1c006804281cf 0x4c03c40078022)))) (q (q (q (w 0x2bc12081070926 0x31a006c23101ca 0x18427781f10346 0x4e0d080c68023) (w 0x4a017c30f005d 0x13cc43640138082 0x1e606c81448083 0x22028c0511335)) (q (w 0xc2c07840af8742 0x14414e40d98766 0x203c35740518532 0x5606e801481e3) (w 0x37630784150c0d 0x21a448f88f90661 0x1b8c19d88eb06ae 0xfc1c58635072a))) (q (q (w 0x3ee08088e081f3 0x4061c580ff800e 0x7aa081c0ff00d9 0x1c1138179038e) (w 0xe2c25e8102820b 0x3ae07585ae8207 0x10640d983110735 0x3fc039813e8213)) (q (w 0x1ce39380050716 0x17e207fc1010a95 0x1f431c41018bbe 0x188c31886330eb6) (w 0x3fc1a4839500da 0x1cc39380f90716 0x20dc07d86e480e7 0x1c9c081838b000e)))))))) (q (q (q (q (q (q (q (w 0x20dc036407d80e6 0x1c9c039807d0692 0x25c01584ca80db 0x2c06f402b87ce) (w 0xf4c006400b800a 0x1ce060802a801b 0x3941ba84910995 0xe2c42284fd078a)) (q (w 0x211203ec21512ee 0x1b403e40979236 0x8d428d822c80db 0x1b6036872680fb) (w 0x1dea02ac24d00a9 0xfec1fb842d07d6 0x22941588265003a 0xccc06b401d84b6))) (q (q (w 0x101402a40c1866a 0x4c0f84055849a 0x4e14f893b0932 0x263a982510011) (w 0xb0206bc0070451 0x1c44540df800e 0x3ee003827681f3 0x261a07fc007044d)) (q (w 0x1c1774103800e 0x22e003808a8217 0x1192003c00701d1 0xb243cf819d0826) (w 0x1132074c32505ce 0xcec47c891f0152 0x41e0098106821b 0xd3c00b80210ca1)))) (q (q (q (w 0x1114068817c802f 0xccc00b860f01ba 0x172c1a7813b0912 0x14dc3b1879b0ea2) (w 0x16942d185a90aca 0x1e4c1f2824b0b5e 0x18ca00bc31101e2 0x209400b80218426)) (q (w 0x5e4bb80650a96 0x16c30480650bb5 0x19630486e10d86 0x5e00284bd002d) (w 0x20e05381b30105 0x54a068c0e5020d 0x362016c137005a 0xddc07983050a36))) (q (q (w 0xcd4137893681b3 0x16bc1a7887107ba 0x14cc29b87630aee 0x1aa4079824b0a5e) (w 0x220a02ac05500b6 0x1e6c1a783630912 0x14bc29683050ec6 0x1aa407980550526)) (q (w 0x1f6c1a9405580b6 0x1e6c3da834e81bb 0xa4c297852d0ec6 0x21c2078c6a901e6) (w 0x1d8c2bb834f0182 0x16c06e852f0a66 0xd42bc80508183 0xd8c244833304de))))) (q (q (q (q (w 0x1ec201ac34f010a 0xa4c09c84070b62 0x146183835306c6 0x201c04381b301d5) (w 0x21602d86db0dc2 0x30206ec5db0e09 0x1f5c221813b01e2 0xd8407980c30122)) (q (w 0x246053805b09e2 0x16c04280a701ba 0x1c9a042c0050466 0x2841ed40c3807e) (w 0x14dc2bb85af1046 0x37a050c3110a66 0x2a405188a30132 0x24c1de835b0ee2))) (q (q (w 0x28408680c501de 0x210a04cc33b00b6 0x194053831100b6 0x9204cc09900cb) (w 0x36402c402589e2 0xcec38586b700b6 0x9202cc51d0e3a 0x141198059016e)) (q (w 0x1402a870480b3 0x156053870b0d6e 0x1b8402a80850e39 0x264002823300b2) (w 0x208c3e883da80ab 0x235c2c78265075e 0x241400a40598622 0xd6c124887f075e)))) (q (q (q (w 0x3140778093077a 0xc4402d80a100b2 0x19400282330676 0x43200ac05502fe) (w 0x15600a87b701ca 0x1541eb8361002d 0x5c1f48618802f 0x30c00a87b7002a)) (q (w 0x56412872700da 0x35400180a30129 0x14072858f014a 0x171200bc7270676) (w 0x121424488b700ba 0x26c1a780510916 0x1c0437d84450366 0x1bd436c81f50dee))) (q (q (w 0x18ba028c0050466 0x1ca02ac0050426 0x13f4002836105a2 0xb943b1803480b3) (w 0x30402f85c70242 0x16c078802b116e 0x141098059078a 0x11141b0813b09fa)) (q (w 0x27c02c402b80aa 0x1c9c036802b014e 0x1411980210a1a 0x30c00b8051004e) (w 0x8c393806d002a 0x5e41287cf0e4e 0x8cc01280910db1 0x183400286f5016e)))))) (q (q (q (q (q (w 0x54393806d0046 0x39a012c0170186 0x141e184f900d6 0x9c01286c6804f) (w 0x563938015002e 0x5200bc0e10469 0xf1a00ac7270bbe 0x2a405580fb05ea)) (q (w 0x1dcc12b891d035e 0x253414240258676 0x9e222879b0ea2 0x84445b802f08d5) (w 0x88411180270b8a 0x105c0d980bb043e 0x23c0c9402b888a 0x16ec2dc85650b56))) (q (q (w 0x87c017c4d30806 0xac24184ab002e 0x111420b86a701ca 0x8fc04140358366) (w 0x12f401a8445082e 0x120c255802e806b 0x105c00b821f088a 0x464072802b0366)) (q (w 0x9425e8055006a 0xd8409d849d0a06 0x30c036802107ae 0x562868727002a) (w 0x8c24e84fd12ed 0x17ca00ac0150e4e 0x1c9c00a849d09e2 0x85441b8506802b)))) (q (q (q (w 0x10e200ac727002a 0x8639084f30536 0x9613584190fa9 0x18bc31c85470c4d) (w 0x65c00282130c66 0xae4bb8727002a 0x17cc01585d30e4d 0x3b400d852c8057)) (q (w 0x14c093816e8037 0x6fc06481d50a26 0x6e1db84170036 0x95c3d7801d0195) (w 0x73c181801b0126 0x18c431183b7088a 0x18a401f84170366 0x143c002862f0062))) (q (q (w 0x40410a86330c6e 0x54315802b0e4e 0x1c9a002c9770426 0x1610a8005012e) (w 0x8c00288370e4d 0xe142b640058e4e 0x5611d8529111e 0x2ba00dc1750239)) (q (w 0x3fc43b401d8752 0x2607280088047 0x2e200ac0150625 0x2cc021402b800a) (w 0x2f4024807b044a 0x6a017c005034e 0x148200dc431011a 0x1bc063819b040e))))) (q (q (q (q (w 0x3440098061097e 0xcec13080a31276 0x69c01180ff01ca 0x2c0034031800a) (w 0x1e0d381470052 0x2e002871f007e 0x2cc35e825d01a5 0x1bf408b8429084a)) (q (w 0xd600281248053 0x1fa01fc02b0c2a 0x1bc06381110372 0x38c0688013097e) (w 0x7442d807107c6 0x8c07f835d0752 0x69409888690062 0xbc19d802b02c2))) (q (q (w 0x2c00d83d70002 0x52009c005034e 0x1d442a885af005a 0x14b429985370f36) (w 0x24c00940158832 0x1c1c31a801501e6 0x2c020801b0e42 0xbc02d86bb0e1e)) (q (w 0x1400086d1007e 0x111407e84468027 0xc4420d81b3010e 0x1b4438c863504be) (w 0x201a00dc0050002 0xd742a1838b0b56 0x6cc09183f1127e 0x69c30181610836)))) (q (q (q (w 0xcec38380870126 0xf2c00280010da2 0x4c38c801b0e42 0x1401f802f0016) (w 0x14005833b0052 0x1e002802f000e 0x3ca005c00500d1 0x159429b81ab06da)) (q (w 0x9b401c81690b5e 0x16c35d870f076e 0x436886350042 0xcc1a84013800a) (w 0x1f4c0e683b1013a 0x9ac01280871022 0x16c20d80b10622 0x4c38c863504be))) (q (q (w 0x436886bb0e1e 0x1c378802b0c2a 0x4e002800b0e3e 0x4c37e83a51251) (w 0x60407a401b8e3e 0x11141dd85c908d6 0xf2c383823d0032 0x16c24081b30d76)) (q (w 0x1bc41a480050836 0x185400086d1000e 0x2c00d87190056 0x1de43904001800a) (w 0x1c7c00986fd0002 0x4943de8005003e 0x25e41f24001800a 0x4e0228634800f))))))) (q (q (q (q (q (w 0x10c44838495009d 0x6e00281a68033 0x6f200ec005025d 0x140e1401f800a) (w 0x9600281da8043 0x46a014c0050169 0x140d2402b800a 0xbe00283ca805b)) (q (w 0x60a018c0050455 0x140a34033800a 0xfe002808a8073 0x1da021c0050111) (w 0x1403c4045800a 0x12600086e2800b 0x10c00f801d0209 0xa401980cd009f))) (q (q (w 0x1ae407c405186c2 0x33402280430206 0xd8400d80290066 0x5a021c4ff1112) (w 0xa40668005043e 0x2c20b81b306c2 0x5e01a8048800b 0x1d200fc01d003d)) (q (w 0xf40af82c3005a 0x31c25d8465109e 0x17dc193847d0346 0x6c00081a90362) (w 0x116218800b005e 0x216c06d80370755 0x4155815f07e2 0x64072801b0862)))) (q (q (q (w 0x68c23e4037864e 0xdc13f80c70372 0x12c02b85f7064e 0x8c218800b005e) (w 0x1f1400d8019003a 0x8c09a804512e6 0x6c00c8123003a 0x14430a84d10016)) (q (w 0x541164019802e 0x16c35d89730c6a 0x8a00ac6150da2 0x1f409a8093005a) (w 0x106402d801b0ab2 0x2c01787070da2 0x2c00c8014803b 0xbc38383610276))) (q (q (w 0x5c38f80510dfa 0x10439040158e32 0x5400cc7190e3e 0x124418e80f6802b) (w 0x13fc494880d001e 0xac085400f8862 0xde4451843b092a 0xf14072800906ea)) (q (w 0xae48988548013 0x3e07281a9001d 0xb407c80630055 0x4d4091802302da) (w 0x154400787ad127e 0x1b4411684190a66 0x3a44b988890c2a 0x1c7c27f84310086))))) (q (q (q (q (w 0x426887190e0e 0x5400b802f0036 0x13a007c0190016 0x5601480330c86) (w 0x16ac00383d90099 0x158c24283b90ec6 0x2ec3bb87a30aba 0x5c1b0813b046a)) (q (w 0xbc38384450366 0x1bf400a86150016 0x111c01d8080800f 0x25cc31a83950626) (w 0x1aec00b83610276 0x6cc37e8015082e 0xbc38384450016 0x3c14880070446))) (q (q (w 0x17142698026800f 0x7415a8109043e 0x5430a80070da2 0x2c20b81b30dfa) (w 0x3c0178707088a 0x4d44b98540800f 0x1b4400e821f10ee 0x1c00286150012)) (q (w 0xbc00d87070e3e 0x2c00781b3002e 0xcc00f803e800b 0xb40678074800f) (w 0xaec17b80bf0222 0x31c2308003007a 0x440d18209008e 0x2b41e9800d058a)))) (q (q (w 0x6c00080e50462 0x3c233800b005e 0x143908007095e 0x231406b40038e3e) (w 0x12bc00184f5083e 0x1ef4002871f0e42 0x177c000884e8007 0x840188025018e)) (w 0xe4005802f01ca 0x122000c0670006 0x1a80010026 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h30 h32 h44 h58 h59 h64 h78 h79 h91 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610358 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1484 85),(R Z2615 u59 59),Z3923⟩,⟨Z405,Z1801,(R Z2911 u116 116),Z4030⟩,⟨(R u79 Z751 79),(R u101 Z2000 101),Z3307,Z4140⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u101 Z2311 101),Z3665,(R u30 (R u21 Z1085 21) 30)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1557 32),(R u37 (R u21 Z2719 21) 37),(R Z3944 u78 78)⟩,⟨Z472,Z1845,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4049⟩,⟨(R u85 (R u65 Z875 65) 85),Z2049,Z3341,(R Z4166 u60 60)⟩,⟨(R u85 Z1167 85),Z2361,Z3756,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1692 65) 101),Z2803,Z3984⟩,⟨(R Z508 u78 78),(R u101 Z1894 101),Z3186,Z4102⟩,⟨(R u91 Z970 91),(R u121 Z2102 121),Z3512,(R u91 Z970 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2413,Z3823,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z176,(R u114 Z1758 114),Z2855,Z4009⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1939 101),Z3241,Z4120⟩,⟨(R Z1038 u116 116),Z2170,Z3617,(R Z1038 u116 116)⟩,⟨(R u91 Z1370 91),(R (R Z2459 u16 16) u64 64),Z3880,(R u91 Z1370 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1496 u94 94),Z2636,Z3929⟩,⟨(R u65 Z440 65),Z1811,(R u57 Z2926 57),Z4036⟩,⟨(R u79 Z776 79),Z2019,Z3318,Z4152⟩,⟨(R u85 Z1109 85),Z2325,Z3680,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1592 91),(R u101 (R u85 Z2745 85) 101),(R Z3950 u78 78)⟩,⟨Z478,(R Z1866 u108 108),(R u57 Z3106 57),Z4082⟩,⟨(R Z908 u50 50),Z2058,Z3417,(R Z908 u50 50)⟩,⟨Z1182,Z2372,Z3761,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1712,Z2813,Z3993⟩,⟨Z521,(R u101 (R Z1904 u69 69) 101),(R (R Z3206 u94 94) u122 122),Z4107⟩,⟨Z985,Z2117,Z3522,Z985⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2420,Z3828,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z186,Z1771,(R Z2880 u64 64),Z4013⟩,⟨Z565,(R u37 Z1961 37),(R Z3259 u123 123),Z4124⟩,⟨(R u21 Z1044 21),(R (R Z2193 u44 44) u59 59),Z3632,(R u21 Z1044 21)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z2484 u108 108),Z3884,(R (R u91 Z1389 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R u30 Z1511 30) 32),(R (R Z2644 u116 116) u123 123),Z3934⟩,⟨Z455,Z1818,(R u121 Z2940 121),Z4040⟩,⟨(R (R Z829 u78 78) u96 96),Z2028,Z3323,(R Z4157 u60 60)⟩,⟨(R u21 Z1133 21),Z2340,Z3713,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 (R u79 Z1598 79) 91),(R u114 Z2790 114),(R Z3955 u78 78)⟩,⟨Z489,(R (R Z1870 u108 108) u116 116),(R u121 Z3137 121),Z4090⟩,⟨(R u114 Z929 114),(R u57 Z2067 57),Z3434,(R u114 Z929 114)⟩,⟨(R u32 Z1199 32),Z2383,Z3784,(R u32 Z1199 32)⟩⟩,⟨⟨Z151,(R Z1737 u50 50),Z2837,Z3997⟩,⟨(R u79 Z543 79),(R u37 Z1908 37),Z3211,(R Z4111 u60 60)⟩,⟨(R Z1013 u28 28),(R (R Z2141 u44 44) u58 58),Z3564,(R Z1013 u28 28)⟩,⟨Z1316,(R u79 Z2426 79),Z3832,Z1316⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1785,(R Z2885 u64 64),Z4017⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1983,Z3291,(R Z4130 u60 60)⟩,⟨(R u85 Z1062 85),Z2211,Z3652,(R u85 Z1062 85)⟩,⟨(R (R u91 Z1393 91) u123 123),(R u114 Z2577 114),Z3901,(R (R u91 Z1393 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 (R u30 Z1515 30) 32),Z2657,Z3939⟩,⟨Z463,(R Z1839 u44 44),(R u121 Z2944 121),Z4045⟩,⟨(R u21 (R u1 Z847 1) 21),Z2043,Z3328,(R Z4162 u60 60)⟩,⟨(R u21 Z1145 21),Z2345,Z3721,(R u21 Z1145 21)⟩⟩,⟨⟨Z113,(R u37 (R u1 Z1666 1) 37),Z2794,(R Z3960 u78 78)⟩,⟨Z501,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z4096⟩,⟨Z946,(R u57 Z2080 57),Z3495,Z946⟩,⟨Z1218,Z2390,Z3791,Z1218⟩⟩,⟨⟨Z159,Z1753,Z2849,Z4003⟩,⟨(R u91 Z548 91),(R u101 Z1934 101),(R (R Z3233 u59 59) u64 64),Z4115⟩,⟨Z1018,(R (R Z2166 u108 108) u122 122),Z3610,Z1018⟩,⟨(R Z1338 u122 122),Z2437,Z3868,(R Z1338 u122 122)⟩⟩,⟨⟨(R Z349 u69 69),Z1797,Z2900,Z4023⟩,⟨(R Z616 u108 108),(R u101 Z1995 101),Z3296,Z4136⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2221 u108 108) u123 123),Z3658,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u91 Z1429 91),(R (R u114 Z2592 114) u122 122),(R Z3918 u78 78),(R u91 Z1429 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1488 85),(R Z2616 u59 59),Z3926⟩,⟨Z406,Z1808,(R u57 Z2923 57),(R Z4031 u60 60)⟩,⟨(R u79 Z759 79),Z2011,(R Z3314 u96 96),Z4148⟩,⟨(R u85 Z1103 85),(R u101 Z2313 101),Z3666,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1562 32),(R u37 (R u21 Z2720 21) 37),(R Z3947 u78 78)⟩,⟨Z473,Z1848,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4079⟩,⟨Z883,Z2050,Z3342,Z4167⟩,⟨(R u85 Z1168 85),Z2366,Z3758,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1698 65) 101),Z2806,Z3990⟩,⟨(R Z511 u78 78),(R u101 Z1895 101),Z3187,Z4103⟩,⟨(R u91 Z971 91),(R u121 Z2106 121),Z3514,(R u91 Z971 91)⟩,⟨(R u121 Z1268 121),Z2414,Z3825,(R u121 Z1268 121)⟩⟩,⟨⟨Z177,Z1760,Z2856,Z4010⟩,⟨(R u79 Z556 79),(R u101 Z1941 101),Z3245,(R Z4121 u60 60)⟩,⟨(R Z1039 u116 116),Z2183,Z3618,(R Z1039 u116 116)⟩,⟨(R u91 Z1372 91),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3881,(R u91 Z1372 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u30 Z1501 30) 32),Z2639,Z3930⟩,⟨(R u65 Z441 65),Z1813,(R u57 Z2928 57),Z4037⟩,⟨(R u79 Z808 79),Z2022,Z3319,Z4154⟩,⟨(R u85 Z1112 85),Z2329,Z3707,(R u85 Z1112 85)⟩⟩,⟨⟨Z87,(R u79 Z1595 79),(R u101 (R u85 Z2746 85) 101),(R Z3951 u78 78)⟩,⟨Z479,(R Z1867 u116 116),(R u57 Z3117 57),Z4084⟩,⟨Z923,Z2060,Z3424,Z923⟩,⟨(R u32 Z1187 32),(R Z2377 u78 78),Z3762,(R u32 Z1187 32)⟩⟩,⟨⟨Z141,Z1723,Z2814,Z3994⟩,⟨(R (R Z533 u15 15) u27 27),Z1905,(R (R Z3207 u94 94) u122 122),Z4108⟩,⟨Z989,Z2135,Z3524,Z989⟩,⟨Z1288,(R u79 Z2421 79),Z3829,Z1288⟩⟩,⟨⟨Z187,Z1773,(R Z2881 u64 64),Z4014⟩,⟨Z567,(R u37 Z1970 37),(R Z3260 u123 123),Z4127⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2194 u44 44) u59 59),Z3644,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u91 Z1390 91) u123 123),Z2488,Z3885,(R (R u91 Z1390 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u30 Z1512 30) 32),(R (R Z2645 u116 116) u123 123),Z3936⟩,⟨Z459,Z1819,(R u121 Z2941 121),Z4041⟩,⟨Z830,Z2030,Z3325,Z4158⟩,⟨(R u21 Z1142 21),Z2341,Z3715,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u79 Z1599 79),(R u114 Z2791 114),(R Z3957 u78 78)⟩,⟨Z495,(R u37 Z1876 37),(R u121 Z3138 121),Z4091⟩,⟨Z930,(R u57 Z2070 57),Z3436,Z930⟩,⟨(R u32 Z1200 32),Z2385,Z3786,(R u32 Z1200 32)⟩⟩,⟨⟨Z155,Z1749,Z2838,Z3998⟩,⟨(R u91 (R u79 Z544 79) 91),(R u37 Z1910 37),Z3227,Z4112⟩,⟨(R Z1014 u28 28),(R (R Z2143 u44 44) u58 58),Z3568,(R Z1014 u28 28)⟩,⟨Z1328,(R u79 Z2427 79),Z3833,Z1328⟩⟩,⟨⟨(R u79 Z331 79),Z1787,Z2887,Z4020⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1985 101),Z3292,Z4131⟩,⟨(R u85 Z1064 85),(R (R Z2217 u108 108) u123 123),Z3653,(R u85 Z1064 85)⟩,⟨(R u91 Z1422 91),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3905,(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R u30 Z1516 30) 32),Z2666,(R Z3941 u78 78)⟩,⟨Z469,(R Z1842 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4046⟩,⟨(R u85 (R u65 Z862 65) 85),Z2044,Z3331,Z4163⟩,⟨(R u85 Z1156 85),Z2354,Z3722,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 (R u1 Z1672 1) 37),(R u114 Z2796 114),Z3981⟩,⟨Z505,(R u101 Z1889 101),Z3155,(R Z4097 u60 60)⟩,⟨(R Z957 u27 27),(R u121 Z2093 121),Z3505,(R Z957 u27 27)⟩,⟨(R Z1230 u96 96),Z2394,Z3792,(R Z1230 u96 96)⟩⟩,⟨⟨Z161,(R u114 Z1754 114),Z2850,Z4004⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1936 101),(R (R Z3234 u59 59) u64 64),Z4117⟩,⟨Z1027,(R (R Z2167 u108 108) u122 122),Z3614,Z1027⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z2456 u44 44) u64 64),Z3874,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R Z378 u16 16),Z1798,(R Z2906 u116 116),Z4024⟩,⟨(R u30 Z688 30),(R u101 Z1996 101),Z3301,Z4137⟩,⟨Z1076,(R Z2222 u123 123),Z3660,Z1076⟩,⟨(R u91 Z1430 91),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3920,(R u91 Z1430 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1490 85),(R Z2618 u59 59),Z3927⟩,⟨(R u1 Z421 1),Z1809,(R u57 Z2924 57),Z4032⟩,⟨(R u79 Z772 79),Z2016,(R Z3315 u96 96),Z4150⟩,⟨(R u85 Z1106 85),(R u101 Z2320 101),Z3668,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1579 u15 15) u27 27),(R u101 (R u85 Z2736 85) 101),(R Z3948 u78 78)⟩,⟨Z474,Z1851,(R (R (R Z3103 u108 108) u116 116) u123 123),Z4080⟩,⟨Z894,Z2054,Z3395,Z894⟩,⟨(R u85 Z1170 85),Z2367,Z3759,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1703 65) 101),Z2811,Z3991⟩,⟨Z512,(R u101 Z1896 101),Z3198,Z4104⟩,⟨(R u91 Z980 91),(R u121 Z2109 121),Z3515,(R u91 Z980 91)⟩,⟨(R u121 Z1271 121),(R u79 Z2415 79),Z3826,(R u121 Z1271 121)⟩⟩,⟨⟨Z180,Z1765,Z2858,(R Z4011 u60 60)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1958,Z3252,Z4122⟩,⟨(R Z1040 u116 116),Z2188,Z3619,(R Z1040 u116 116)⟩,⟨(R u91 Z1373 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3882,(R u91 Z1373 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 (R u30 Z1503 30) 32),(R (R Z2641 u116 116) u123 123),Z3931⟩,⟨(R u65 Z447 65),Z1814,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4038⟩,⟨(R u79 Z810 79),Z2023,Z3321,Z4155⟩,⟨(R u21 Z1130 21),Z2330,Z3708,(R u21 Z1130 21)⟩⟩,⟨⟨Z88,(R u91 (R u79 Z1596 79) 91),Z2753,(R Z3952 u78 78)⟩,⟨Z484,(R (R Z1868 u108 108) u116 116),(R u57 Z3118 57),Z4086⟩,⟨(R u114 Z924 114),Z2061,Z3432,(R u114 Z924 114)⟩,⟨(R u32 Z1191 32),(R Z2379 u78 78),Z3763,(R u32 Z1191 32)⟩⟩,⟨⟨Z149,Z1727,Z2815,Z3995⟩,⟨(R u91 Z541 91),(R u37 Z1906 37),(R (R Z3209 u94 94) u122 122),Z4109⟩,⟨(R Z1010 u28 28),(R (R Z2138 u44 44) u58 58),Z3525,(R Z1010 u28 28)⟩,⟨(R u30 Z1305 30),(R u79 Z2424 79),Z3830,(R u30 Z1305 30)⟩⟩,⟨⟨Z188,Z1774,(R Z2883 u64 64),Z4015⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1971 37),(R Z3262 u123 123),Z4128⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3645,(R u85 Z1060 85)⟩,⟨(R (R u91 Z1391 91) u123 123),(R u121 (R u114 Z2516 114) 121),Z3886,(R (R u91 Z1391 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 (R u30 Z1513 30) 32),Z2653,(R Z3937 u60 60)⟩,⟨Z460,Z1822,(R u121 Z2942 121),Z4043⟩,⟨(R u21 (R u1 Z836 1) 21),Z2031,Z3326,Z4160⟩,⟨(R u21 Z1143 21),Z2342,Z3716,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u114 Z2792 114),(R (R Z3958 u60 60) u78 78)⟩,⟨Z499,(R u37 Z1880 37),(R u121 Z3143 121),Z4093⟩,⟨Z936,(R u57 Z2074 57),Z3437,Z936⟩,⟨Z1201,Z2387,Z3787,Z1201⟩⟩,⟨⟨Z156,(R u114 Z1750 114),Z2839,Z3999⟩,⟨(R u91 Z546 91),(R u101 Z1932 101),Z3231,Z4113⟩,⟨(R Z1015 u28 28),Z2152,Z3569,(R Z1015 u28 28)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u79 Z2428 79),Z3854,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨Z333,Z1788,Z2888,Z4021⟩,⟨Z603,(R u101 Z1986 101),Z3293,Z4134⟩,⟨(R u85 Z1065 85),(R (R Z2219 u108 108) u123 123),Z3654,(R u85 Z1065 85)⟩,⟨(R u91 Z1423 91),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3909,(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u30 Z1519 30),(R u37 (R u21 Z2710 21) 37),(R Z3942 u78 78)⟩,⟨Z470,(R Z1843 u44 44),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),(R Z4047 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2045,Z3333,Z4164⟩,⟨(R u85 Z1159 85),Z2356,Z3724,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1677 1) 37),(R u114 Z2797 114),Z3982⟩,⟨(R Z506 u78 78),(R u101 Z1890 101),Z3158,(R Z4098 u60 60)⟩,⟨(R Z962 u27 27),(R u121 Z2096 121),Z3508,(R Z962 u27 27)⟩,⟨(R Z1232 u96 96),Z2399,Z3816,(R Z1232 u96 96)⟩⟩,⟨⟨Z172,(R u114 Z1755 114),Z2851,Z4007⟩,⟨(R u79 Z551 79),(R u101 Z1937 101),(R (R Z3236 u59 59) u64 64),Z4118⟩,⟨Z1029,(R Z2168 u122 122),Z3615,Z1029⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z2457 u16 16) u44 44),Z3875,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R Z379 u16 16),Z1799,(R Z2908 u116 116),Z4025⟩,⟨(R u30 Z690 30),(R u101 Z1997 101),Z3302,(R Z4138 u60 60)⟩,⟨(R u21 Z1080 21),(R u101 Z2304 101),Z3661,(R u21 Z1080 21)⟩,⟨Z1435,Z2594,Z3921,Z1435⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1493 85),(R Z2619 u59 59),Z3928⟩,⟨(R u65 Z434 65),Z1810,(R u57 Z2925 57),Z4033⟩,⟨(R u79 Z775 79),Z2017,Z3317,(R Z4151 u60 60)⟩,⟨(R u85 Z1108 85),(R u101 Z2322 101),Z3670,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u79 Z1591 79) 91),(R u101 (R u85 Z2742 85) 101),(R Z3949 u78 78)⟩,⟨Z475,(R (R Z1865 u108 108) u116 116),Z3105,Z4081⟩,⟨Z897,Z2056,Z3399,Z897⟩,⟨(R u85 Z1171 85),Z2369,Z3760,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1704 65) 101),Z2812,Z3992⟩,⟨Z516,(R u101 Z1898 101),(R Z3205 u122 122),Z4105⟩,⟨(R u91 Z982 91),Z2112,Z3521,(R u91 Z982 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u79 Z2418 79),Z3827,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z182,Z1770,Z2859,(R Z4012 u60 60)⟩,⟨(R u91 Z558 91),(R u37 Z1959 37),(R Z3258 u123 123),Z4123⟩,⟨(R Z1041 u116 116),(R (R Z2191 u44 44) u59 59),Z3620,(R Z1041 u116 116)⟩,⟨(R u91 Z1375 91),(R Z2482 u108 108),Z3883,(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 (R u30 Z1504 30) 32),(R (R Z2642 u116 116) u123 123),Z3933⟩,⟨(R u65 Z450 65),Z1817,(R u121 Z2939 121),Z4039⟩,⟨(R u79 Z812 79),Z2025,Z3322,(R Z4156 u60 60)⟩,⟨(R u21 Z1131 21),Z2333,Z3710,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1597 91),(R Z2778 u50 50),(R Z3954 u78 78)⟩,⟨Z488,(R (R Z1869 u108 108) u116 116),(R u121 Z3132 121),Z4089⟩,⟨(R u114 Z927 114),Z2064,Z3433,(R u114 Z927 114)⟩,⟨(R u32 Z1193 32),Z2382,Z3764,(R u32 Z1193 32)⟩⟩,⟨⟨Z150,(R Z1735 u50 50),Z2829,Z3996⟩,⟨Z542,(R u37 Z1907 37),(R (R Z3210 u94 94) u122 122),Z4110⟩,⟨(R Z1011 u28 28),(R (R Z2140 u44 44) u58 58),Z3563,(R Z1011 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2425,Z3831,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z191,Z1775,(R Z2884 u64 64),Z4016⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1974 37),(R Z3263 u123 123),Z4129⟩,⟨(R u85 Z1061 85),Z2207,Z3651,(R u85 Z1061 85)⟩,⟨(R (R u91 Z1392 91) u123 123),(R u114 Z2574 114),Z3899,(R (R u91 Z1392 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u30 Z1514 30) 32),Z2654,Z3938⟩,⟨Z462,Z1831,(R u121 Z2943 121),Z4044⟩,⟨(R u21 (R u1 Z842 1) 21),Z2042,Z3327,Z4161⟩,⟨(R u21 Z1144 21),Z2344,Z3719,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1659,Z2793,(R Z3959 u78 78)⟩,⟨Z500,(R u37 Z1885 37),(R u121 Z3144 121),Z4095⟩,⟨Z943,(R u57 Z2076 57),Z3439,Z943⟩,⟨(R u32 Z1202 32),Z2388,Z3789,(R u32 Z1202 32)⟩⟩,⟨⟨Z158,(R u114 Z1752 114),Z2840,Z4000⟩,⟨Z547,(R u101 Z1933 101),(R (R Z3232 u59 59) u64 64),Z4114⟩,⟨Z1017,(R (R Z2164 u108 108) u122 122),Z3570,Z1017⟩,⟨(R (R Z1337 u94 94) u122 122),Z2435,Z3861,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),Z1796,Z2899,Z4022⟩,⟨(R Z614 u108 108),(R u101 Z1987 101),Z3295,Z4135⟩,⟨(R u85 Z1066 85),(R (R Z2220 u108 108) u123 123),Z3656,(R u85 Z1066 85)⟩,⟨(R u91 Z1424 91),(R (R (R u114 Z2591 114) u116 116) u122 122),(R Z3915 u60 60),(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1553,(R u37 (R u21 Z2716 21) 37),(R Z3943 u78 78)⟩,⟨Z471,(R Z1844 u44 44),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4048⟩,⟨(R u85 (R u65 Z873 65) 85),Z2048,Z3339,(R Z4165 u60 60)⟩,⟨(R u85 Z1166 85),Z2358,Z3746,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1678 1) 37),(R u114 Z2798 114),Z3983⟩,⟨(R Z507 u78 78),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z4100⟩,⟨(R u91 Z967 91),(R u121 Z2100 121),Z3510,(R u91 Z967 91)⟩,⟨(R u57 Z1245 57),Z2409,Z3817,(R u57 Z1245 57)⟩⟩,⟨⟨Z174,(R u114 Z1757 114),Z2853,Z4008⟩,⟨(R u91 Z554 91),(R u101 Z1938 101),Z3239,Z4119⟩,⟨(R Z1037 u116 116),(R (R Z2169 u108 108) u122 122),Z3616,(R Z1037 u116 116)⟩,⟨(R u91 Z1369 91),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3876,(R u91 Z1369 91)⟩⟩,⟨⟨Z402,Z1800,Z2909,Z4028⟩,⟨(R u30 Z691 30),(R u101 Z1998 101),Z3304,Z4139⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u101 Z2307 101),Z3663,(R u30 (R u21 Z1081 21) 30)⟩,⟨Z1440,Z2613,Z3922,Z1440⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
