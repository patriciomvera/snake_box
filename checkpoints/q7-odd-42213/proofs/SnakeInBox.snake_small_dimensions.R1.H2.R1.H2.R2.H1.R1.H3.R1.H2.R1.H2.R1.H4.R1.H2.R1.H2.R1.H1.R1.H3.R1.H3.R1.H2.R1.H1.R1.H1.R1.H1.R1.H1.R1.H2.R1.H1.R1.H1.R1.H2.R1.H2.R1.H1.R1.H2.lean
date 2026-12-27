import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2611072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422649416) (lf 57349) (lf 57349)) (lf 7583703057) (lf 14698602707) (lf 3490073)) (node (lf 113809185431687) (lf 136901614297257) (lf 1008928926708973774) (lf 3391821)) (node (lf 1279055281468424212) (lf 1630403) (lf 139104396091565) (lf 3441023)) (node (lf 97318121824421) (lf 1679437) (lf 8389615707) (lf 13087604776))) (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (lf 3959873587) (lf 14430134471) (lf 3424553)) (node (lf 14161207443) (lf 16845889723) (lf 13060772241828601151522) (lf 3211615)) (node (lf 811043) (lf 47833655336967) (lf 132507192058063) (lf 1335324)) (node (lf 1925293) (lf 5436465223) (lf 141304224768189) (lf 12080283700))) (node (node (node (lf 2617434119) (lf 131956831289446) (lf 2617434119) (lf 2617434119)) (lf 1387141674136010772) (lf 6376087579) (lf 3522869)) (node (lf 83418980840616371454885892) (lf 68723570745373) (lf 13208364209916567142438) (lf 3506535)) (node (lf 11611185285) (lf 40136939708425) (lf 13577312604388730732592) (lf 1032220)) (node (lf 12685025453) (lf 8781650092566125265038) (lf 1720444884831944766) (lf 126456051843126))) (node (node (node (lf 2751602697) (lf 2031742) (lf 2751602697) (lf 2751602697)) (lf 1396149973036613654) (lf 1826911) (lf 3522881)) (node (lf 14429642887) (lf 11732696719070832541742) (lf 876643) (lf 3539313)) (node (lf 127004935774343) (lf 936859236700815496) (lf 1007667) (lf 15033720928)) (node (lf 11879702695) (lf 132506252353743) (lf 3350935) (lf 15436636262)))) (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 132503030849681) (lf 186922681647172) (lf 3293467)) (node (lf 6493974569610265067656) (lf 136351858458792) (lf 23623114846) (lf 3391829)) (node (lf 12819062927) (lf 46734412161093) (lf 139104127393965) (lf 92368640737296)) (node (lf 828759099802173604) (lf 7315497029) (lf 16980599003) (lf 123156577386536))) (node (node (node (lf 10000343173) (lf 16644751446) (lf 10000343173) (lf 10000343173)) (lf 12148170899) (lf 999917328870719638) (lf 3162411)) (node (lf 1220629) (lf 1548349) (lf 15839543460) (lf 3408225)) (node (lf 1859747) (lf 118211393167559) (lf 1080995317913600174) (lf 548892)) (node (lf 1053944579064430754) (lf 5302181903) (lf 141304224653533) (lf 12080472116))) (node (node (node (lf 11208302727) (lf 16107044971) (lf 11208302727) (lf 11208302727)) (lf 101716973625493) (lf 14832853203) (lf 3473719)) (node (lf 3691175955) (lf 103916332548268) (lf 130857387704518) (lf 3309933)) (node (lf 56628003282983) (lf 57729259970569) (lf 141303419363505) (lf 12080930868)) (node (lf 15906218149) (lf 62128917192783) (lf 141304224686305) (lf 16644489270))) (node (node (lf 79791760605864921497911300) (lf 105015777091751) (lf 69825498701911) (lf 3342661)) (node (lf 1543675913) (lf 175926021685296) (lf 1925347) (lf 3449251)) (node (lf 6715398561535624495238) (lf 876635) (lf 1666398938913718322) (lf 1335403)) (node (lf 11745419407) (lf 132505178579089) (lf 3514795) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 15435874388) (lf 1335431) (lf 1335431)) (lf 132503030800529) (lf 186922681532436) (lf 3178789)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 17248821471) (lf 3539285)) (node (lf 999903581619536014) (lf 13758963909) (lf 62129856897103) (lf 109960827043856)) (node (lf 828759099802157192) (lf 14832771277) (lf 2072701) (lf 131952670539816))) (node (node (node (lf 13221601413) (lf 15033262176) (lf 13221601413) (lf 13221601413)) (lf 6863008549520194945170) (lf 16711950537) (lf 3326251)) (node (lf 1946329093) (lf 4094074925) (lf 1892455) (lf 3514795)) (node (lf 10773096719422698307588) (lf 127007083520135) (lf 62129856913457) (lf 14362001436)) (node (lf 3288702989) (lf 14027448519) (lf 1153060609606910172) (lf 138550545711156))) (node (node (node (lf 11208417415) (lf 16912449643) (lf 11208417415) (lf 11208417415)) (lf 828761849185206420) (lf 16846119067) (lf 3277117)) (node (lf 5838921751) (lf 1564735) (lf 1071983720075411622) (lf 3309935)) (node (lf 56628540137479) (lf 12101532530700077023240) (lf 1153054011731837136) (lf 1335363)) (node (lf 4228259887) (lf 62128917192781) (lf 3162371) (lf 13423370312))) (node (node (lf 900812293645844612) (lf 105015642742935) (lf 12913153249393756520526) (lf 3457353)) (node (lf 18790645768) (lf 21475344432) (lf 68727060930605) (lf 3391869)) (node (lf 1384489) (lf 1794253) (lf 1859795) (lf 2031779)) (node (lf 1450033) (lf 8855446076609906966728) (lf 3178761) (lf 16912449603)))) (node (node (node (node (lf 873787397950718084) (lf 2031700) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466419) (lf 1540282755446358086) (lf 3227943)) (node (lf 5570224147) (lf 12685107379) (lf 15101206689) (lf 3473751)) (node (lf 1335331) (lf 1630279) (lf 69826438291535) (lf 131951059927056)) (node (lf 10994736881380318609442) (lf 13758931085) (lf 1711436586065690684) (lf 100067638165556))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 11363464594523139899412) (lf 16644833480) (lf 3391797)) (node (lf 5704425477) (lf 8389107757) (lf 61029808136231) (lf 3359079)) (node (lf 99517145063557) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 1925148)) (node (lf 7315234853) (lf 13893165199) (lf 1153060608667254972) (lf 109963377180726))) (node (node (node (lf 2751537159) (lf 16644964464) (lf 2751537159) (lf 2751537159)) (lf 34638307581975) (lf 123160135155916) (lf 3408193)) (node (lf 12282159251) (lf 8523341879) (lf 62129453998121) (lf 3441009)) (node (lf 100617059377319) (lf 14027399367) (lf 1153054011731607728) (lf 1335380)) (node (lf 7449468967) (lf 62127843385361) (lf 3252619) (lf 14362894422))) (node (node (lf 42333143932933) (lf 855785096552431766) (lf 15101321431) (lf 3195211)) (node (lf 12550627475) (lf 581699) (lf 16980517101) (lf 3539325)) (node (lf 10920940892388331929636) (lf 1925327) (lf 17249018041) (lf 1335422)) (node (lf 7583703085) (lf 6107603027) (lf 3375385) (lf 13422461000))))) (node (node (node (node (node (lf 155655) (lf 15772221512) (lf 155655) (lf 155655)) (lf 91882494582086001678942224) (lf 14430134419) (lf 3522841)) (node (lf 11745239183) (lf 136901614280873) (lf 1843297) (lf 3359055)) (node (lf 1279055281468375052) (lf 1728707) (lf 132507057627309) (lf 3473791)) (node (lf 101716168335525) (lf 5436448837) (lf 8389615675) (lf 109962437656616))) (node (node (node (lf 4630585349) (lf 14362173526) (lf 4630585349) (lf 4630585349)) (lf 3691405331) (lf 14430134423) (lf 3457321)) (node (lf 12013756563) (lf 12550824091) (lf 1892579) (lf 3277151)) (node (lf 1351843) (lf 56629748359175) (lf 132507192058031) (lf 11274616860)) (node (lf 1433763) (lf 6376005711) (lf 139105067180253) (lf 117659824472116))) (node (node (node (lf 4765048839) (lf 16644882534) (lf 4765048839) (lf 4765048839)) (lf 101716973740197) (lf 8255135771) (lf 3359031)) (node (lf 10000416900) (lf 95509714816837451367415836) (lf 13208364209366475784230) (lf 3539303)) (node (lf 12148056197) (lf 57729259986953) (lf 141303419363565) (lf 11274616867)) (node (lf 15906250925) (lf 1712209) (lf 1720444884026638398) (lf 12214689846))) (node (node (node (lf 4899086345) (lf 16912466044) (lf 4899086345) (lf 4899086345)) (lf 11437260579116744491030) (lf 53332690034775) (lf 3547567)) (node (lf 14429905047) (lf 12819325111) (lf 1007723) (lf 3359091)) (node (lf 127005875364007) (lf 647245) (lf 811091) (lf 15435874339)) (node (lf 12819243183) (lf 132505178595473) (lf 3416479) (lf 876611)))) (node (node (node (node (lf 1335429) (lf 13422805064) (lf 1335429) (lf 1335429)) (lf 97318390276241) (lf 186922681647124) (lf 3440925)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 193520556818512) (lf 3424597)) (node (lf 855771900466610318) (lf 46734143692805) (lf 9298240007368015970476) (lf 98965710602256)) (node (lf 792726454291169416) (lf 5167947789) (lf 16980598971) (lf 126455112319016))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 12550856883) (lf 15101255881) (lf 3244331)) (node (lf 1946329107) (lf 4094124085) (lf 15168209060) (lf 3440993)) (node (lf 1351717) (lf 127007486189767) (lf 1076488969238724782) (lf 1597468)) (node (lf 1417261) (lf 7449862223) (lf 141304224653501) (lf 15772057652))) (node (node (node (lf 13355786375) (lf 16108052592) (lf 13355786375) (lf 13355786375)) (lf 103915996881045) (lf 14832853147) (lf 3506487)) (node (lf 5838659603) (lf 138551150198964) (lf 130857387704486) (lf 3342701)) (node (lf 56628540153895) (lf 12101532530700077023300) (lf 141303419347153) (lf 12214255651)) (node (lf 15906349229) (lf 53331750412305) (lf 141303956250849) (lf 138550679928886))) (node (node (lf 110512261111943) (lf 101717107859607) (lf 69825498701903) (lf 3375433)) (node (lf 18790662164) (lf 175926021685296) (lf 2056427) (lf 3187075)) (node (lf 8486322024707362447522) (lf 12175328519692063703106) (lf 2056419) (lf 16107044899)) (node (lf 16040452263) (lf 132506252353737) (lf 3547567) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 876628) (lf 1597575) (lf 1597575)) (lf 797232803100295312) (lf 1761367) (lf 3227941)) (node (lf 1204243) (lf 4228341787) (lf 15101321377) (lf 3359063)) (node (lf 999903581216882830) (lf 13490495621) (lf 62129856897071) (lf 9664364560)) (node (lf 385069) (lf 15906513101) (lf 208915598884972) (lf 16644374568))) (node (node (node (lf 11074183301) (lf 15772418144) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 15034138824) (lf 3457327)) (node (lf 3557007381) (lf 4094074909) (lf 61029942616135) (lf 3539297)) (node (lf 10773132750418740527108) (lf 127008023109831) (lf 62129856716849) (lf 15033171996)) (node (lf 7315267629) (lf 16040730831) (lf 1153060609606910140) (lf 12080627764))) (node (node (node (lf 13355901063) (lf 16913358972) (lf 13355901063) (lf 13355901063)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3277119)) (node (lf 47832446984211) (lf 4228341815) (lf 62129454243913) (lf 3342703)) (node (lf 88858040197222780681601030) (lf 12101532530700077006856) (lf 1153054011731837104) (lf 13422362659)) (node (lf 7449485359) (lf 53331750395921) (lf 3187075) (lf 688195))) (node (node (lf 1155085) (lf 855785096552530086) (lf 12913288357932669026382) (lf 3490121)) (node (lf 1269787) (lf 21475328048) (lf 13429788193594314407980) (lf 3416479)) (node (lf 22542605918217) (lf 1925325) (lf 1859763) (lf 16912449571)) (node (lf 3288719401) (lf 8855446076609906933904) (lf 3178765) (lf 16913031292)))) (node (node (node (node (lf 1089541) (lf 16912449620) (lf 1089541) (lf 1089541)) (lf 3691421747) (lf 1540282755446358038) (lf 3309863)) (node (lf 10134659219) (lf 12685107355) (lf 17248821409) (lf 3490135)) (node (lf 303139) (lf 47834058006599) (lf 69826438291503) (lf 16644177936)) (node (lf 1433773) (lf 15906480269) (lf 208915598770236) (lf 12080144436))) (node (node (node (lf 1543577607) (lf 15033417824) (lf 1543577607) (lf 1543577607)) (lf 1387141674136125476) (lf 1794139) (lf 3424565)) (node (lf 5704687637) (lf 8389107741) (lf 13208364209916567371846) (lf 3408231)) (node (lf 12148088997) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 16107044892)) (node (lf 7315365933) (lf 16040845519) (lf 69826438225983) (lf 12214501430))) (node (node (node (lf 4899020807) (lf 138554572243056) (lf 4899020807) (lf 4899020807)) (lf 1396149973036711974) (lf 138553499295962) (lf 3440961)) (node (lf 14429642899) (lf 8523341871) (lf 13282160193960348811304) (lf 3457393)) (node (lf 127005338443943) (lf 13490512009) (lf 1153054011597390000) (lf 14362001443)) (node (lf 4228243471) (lf 62128917192721) (lf 3260675) (lf 15033172035))) (node (node (lf 9887797121270329483268) (lf 855784546461073558) (lf 15101321423) (lf 3244363)) (node (lf 14698111123) (lf 680003) (lf 16175177933) (lf 3359103)) (node (lf 10920940888539839889416) (lf 1794243) (lf 17181909176) (lf 98967321215016)) (node (lf 3288670225) (lf 5704933395) (lf 3408153) (lf 117661166649416))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131954818023496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318524493969) (lf 14698569875) (lf 3244315)) (node (lf 13892722831) (lf 101717040857256) (lf 193520556818512) (lf 3178833)) (node (lf 12819112091) (lf 1859779) (lf 16980484301) (lf 3506559)) (node (lf 101716705222823) (lf 7315529805) (lf 8523833435) (lf 11274977320))) (node (node (node (lf 2483200005) (lf 15772336214) (lf 2483200005) (lf 2483200005)) (lf 12282405043) (lf 14967038151) (lf 3506473)) (node (lf 14161240211) (lf 16845856923) (lf 15235326117) (lf 3318163)) (node (lf 1368227) (lf 56630687948871) (lf 132507191861423) (lf 12080021532)) (node (lf 1532079) (lf 7449747535) (lf 139105067180221) (lf 123157382692916))) (node (node (node (lf 79187223900077411688054791) (lf 138553901154406) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 103915996995733) (lf 12765696389844703002650) (lf 3408183)) (node (lf 12080816260) (lf 139100906021045) (lf 127008828350631) (lf 3309929)) (node (lf 6641602578041397330052) (lf 57729796874309) (lf 132507192107217) (lf 11275624488)) (node (lf 12684992677) (lf 53331750412361) (lf 141304224751857) (lf 15772074038))) (node (node (lf 40134926016521) (lf 101717107957927) (lf 69825498701915) (lf 3178821)) (node (lf 118209782145159) (lf 12819292335) (lf 1941739) (lf 3391859)) (node (lf 127005338427527) (lf 876621) (lf 811059) (lf 15436374118)) (node (lf 16040468655) (lf 114912724066449) (lf 3449251) (lf 1597547)))) (node (node (node (node (lf 1597573) (lf 14362001492) (lf 1597573) (lf 1597573)) (lf 132503030833321) (lf 1531270608053633044) (lf 3490077)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 23623114832) (lf 3473749)) (node (lf 999887088542466190) (lf 46734412128261) (lf 1957999) (lf 100065222246416)) (node (lf 828755251310133384) (lf 12249124497688531337228) (lf 16846119099) (lf 11275165736))) (node (node (node (lf 13221568645) (lf 14362329174) (lf 13221568645) (lf 13221568645)) (lf 12282388627) (lf 16711950551) (lf 3260715)) (node (lf 3556941843) (lf 4094124061) (lf 129757540286628) (lf 3473761)) (node (lf 29140078370853) (lf 127008023060679) (lf 1974385) (lf 13422362652)) (node (lf 3288703013) (lf 7449731087) (lf 141304224522429) (lf 131953475846196))) (node (node (node (lf 11208351879) (lf 2031723) (lf 11208351879) (lf 11208351879)) (lf 846777897163571364) (lf 14967070931) (lf 3522871)) (node (lf 3691175943) (lf 138551150198956) (lf 127008761233574) (lf 3211631)) (node (lf 56627600613383) (lf 12101424440460528091144) (lf 141303419347121) (lf 12215148598)) (node (lf 1433647) (lf 53331750395977) (lf 141304157634784) (lf 12214845494))) (node (node (lf 110512261111941) (lf 105015642841255) (lf 69825364451415) (lf 3408201)) (node (lf 153933104447496) (lf 21475344444) (lf 1941613) (lf 3219847)) (node (lf 8486285992611741450374) (lf 1695949) (lf 2056403) (lf 16107462768)) (node (lf 16040583343) (lf 132505178546321) (lf 3358983) (lf 2031683)))) (node (node (node (node (lf 1335443) (lf 1925204) (lf 1335443) (lf 1335443)) (lf 1080961229026328744) (lf 52232641470535) (lf 3309861)) (node (lf 1812111379) (lf 8254873627) (lf 15101305041) (lf 3408215)) (node (lf 15100813457) (lf 13758931077) (lf 69826572574799) (lf 117657408552976)) (node (lf 483373) (lf 14832738501) (lf 1711436586065690684) (lf 138549740404776))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 29140480991253) (lf 16644833494) (lf 3178801)) (node (lf 5704491029) (lf 8389107765) (lf 61029942616103) (lf 3309923)) (node (lf 99517413531813) (lf 127008023044231) (lf 62129722695729) (lf 15435874332)) (node (lf 4094009381) (lf 14966972615) (lf 1153060609606779068) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 1032299) (lf 13356032135) (lf 13356032135)) (lf 846777897163456660) (lf 139103322218715) (lf 3350935)) (node (lf 47832446984199) (lf 8523341883) (lf 62129454243881) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 114912455614661) (lf 1085498367919390896) (lf 13423108168)) (node (lf 4228243495) (lf 62128917192777) (lf 3195139) (lf 1597524))) (node (node (lf 15944059559941) (lf 855785096552530070) (lf 12913288357382577635406) (lf 3539273)) (node (lf 1270046982634954770) (lf 1597507) (lf 13429734148749316948012) (lf 3441021)) (node (lf 57727112224777) (lf 1695939) (lf 1728691) (lf 16912769148)) (node (lf 7583703087) (lf 1728595) (lf 3277077) (lf 1032259)))) (node (node (node (node (lf 872488965) (lf 1032276) (lf 872488965) (lf 872488965)) (lf 3959857203) (lf 1540278906820018198) (lf 3375401)) (node (lf 10403094675) (lf 16845873339) (lf 9445746397716005126304) (lf 3539287)) (node (lf 319523) (lf 56630151028807) (lf 69826438094895) (lf 9664708624)) (node (lf 1417379) (lf 8707854109071898083468) (lf 141304224768237) (lf 13087703092))) (node (node (node (lf 2617319431) (lf 15435915366) (lf 2617319431) (lf 2617319431)) (lf 1387141674136125460) (lf 6376087635) (lf 3473717)) (node (lf 46731190509573) (lf 33538661785629) (lf 13208364209916567371814) (lf 3424615)) (node (lf 11342749829) (lf 1646665) (lf 13577312605488510795824) (lf 2031644)) (node (lf 7315234829) (lf 14966972559) (lf 1720444884832075870) (lf 117659958689846))) (node (node (node (lf 2751537157) (lf 16107159664) (lf 2751537157) (lf 2751537157)) (lf 1396149973036711958) (lf 138553297944780) (lf 3473729)) (node (lf 118209782145171) (lf 69823216705591) (lf 893035) (lf 3482023)) (node (lf 100616656707719) (lf 14027399365) (lf 1007715) (lf 14362632278)) (node (lf 7449600047) (lf 101553901283135817486237712) (lf 3293443) (lf 15033983072))) (node (node (lf 112161729912964) (lf 101717107974313) (lf 14967070935) (lf 3293515)) (node (lf 33537050976269) (lf 811075) (lf 16175177901) (lf 3383707)) (node (lf 10920940892388331929608) (lf 1925339) (lf 2056315) (lf 100066832859176)) (node (lf 7583703081) (lf 6107619411) (lf 3424537) (lf 123158724870216))))) (node (node (node (node (node (lf 1106053) (lf 16644636744) (lf 1106053) (lf 1106053)) (lf 132503030849705) (lf 981902380672499858) (lf 3277083)) (node (lf 13892968591) (lf 136351858475176) (lf 193520556818512) (lf 3375445)) (node (lf 12819112079) (lf 1613893) (lf 16980484269) (lf 3539327)) (node (lf 6789194545579406164104) (lf 5436448781) (lf 8523833403) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 131955757547606) (lf 4630683653) (lf 4630683653)) (lf 12550840499) (lf 14430036119) (lf 3522857)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 15839543492) (lf 3375457)) (node (lf 1466531) (lf 56630687883271) (lf 131407143362735) (lf 12214255644)) (node (lf 1925295) (lf 6375989319) (lf 139105067049149) (lf 126455917625396))) (node (node (node (lf 10134560903) (lf 15436071014) (lf 10134560903) (lf 10134560903)) (lf 103916265447589) (lf 14967087323) (lf 3424567)) (node (lf 1237015) (lf 139100905971885) (lf 131407143297191) (lf 3178861)) (node (lf 1368103) (lf 44535120437257) (lf 132507192107185) (lf 12080021539)) (node (lf 11611185293) (lf 62127843434569) (lf 141304224751841) (lf 131953610063926))) (node (node (lf 4899282953) (lf 101717107957911) (lf 53332690001999) (lf 3293509)) (node (lf 963870385950048390) (lf 4228358193) (lf 1958123) (lf 3252619)) (node (lf 127005875298439) (lf 876623) (lf 679987) (lf 1925155)) (node (lf 12819226791) (lf 132506252353741) (lf 3482023) (lf 1925315)))) (node (node (node (node (lf 1204359) (lf 15033172052) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 1531270608053633044) (lf 3522845)) (node (lf 7674638256168252850312) (lf 4094124059) (lf 15101321437) (lf 3490133)) (node (lf 999903581619568790) (lf 11953832472922519257092) (lf 69826572574823) (lf 9664225296)) (node (lf 828759099802173576) (lf 14027432133) (lf 1135045110511911098) (lf 15771959336))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 16711868617) (lf 3309867)) (node (lf 5704425491) (lf 8389107771) (lf 15839297700) (lf 3490145)) (node (lf 29139809902597) (lf 118210990497927) (lf 62129856946257) (lf 688156)) (node (lf 4094042157) (lf 100949364644900102929432590) (lf 139104127525053) (lf 16644472884))) (node (node (node (lf 13355835527) (lf 2031851) (lf 13355835527) (lf 13355835527)) (lf 846777897163571348) (lf 14698569883) (lf 3178813)) (node (lf 5838659591) (lf 138551150149804) (lf 130857387475110) (lf 3285391)) (node (lf 56628540203047) (lf 12101532526851584983048) (lf 141303419117745) (lf 1597475)) (node (lf 3288719399) (lf 62127843418185) (lf 141304157569248) (lf 13422362691))) (node (node (lf 110512261177481) (lf 100617327796375) (lf 69825364418639) (lf 3424585)) (node (lf 18790662152) (lf 175926021685296) (lf 68727060930637) (lf 3375485)) (node (lf 8486322024707295297670) (lf 1679555) (lf 2056371) (lf 2031651)) (node (lf 16040452239) (lf 132506252353681) (lf 3383707) (lf 2031811)))) (node (node (node (node (lf 1597587) (lf 16107044948) (lf 1597587) (lf 1597587)) (lf 1080961229026328720) (lf 52232641372183) (lf 3326245)) (node (lf 1812127763) (lf 12819341499) (lf 15101304993) (lf 3424599)) (node (lf 15033704592) (lf 918844288368394372) (lf 69826572574767) (lf 123154966773776)) (node (lf 876591) (lf 15906480325) (lf 208915598884924) (lf 11275321384))) (node (node (node (lf 13221798021) (lf 16644833376) (lf 13221798021) (lf 13221798021)) (lf 33538661720085) (lf 16644751560) (lf 3375413)) (node (lf 3556941829) (lf 4094009373) (lf 57731273252903) (lf 3342691)) (node (lf 11611218085) (lf 7896134315035445444742) (lf 62129454063665) (lf 876572)) (node (lf 3020201997) (lf 16040714439) (lf 1139548160517701820) (lf 13087719478))) (node (node (node (lf 1122313) (lf 1925246) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 139103322218701) (lf 3375425)) (node (lf 10256777044238822162438) (lf 4228309039) (lf 57731273269289) (lf 3408241)) (node (lf 88859811120685952352403462) (lf 13490512069) (lf 9445818464107209818288) (lf 688163)) (node (lf 3154436111) (lf 53331750363153) (lf 3227907) (lf 14362001475))) (node (node (lf 42333143965709) (lf 828762948696850582) (lf 15101321435) (lf 3162443)) (node (lf 1270064576834265106) (lf 565315) (lf 13429788191944845393964) (lf 3506557)) (node (lf 10920688686960707141640) (lf 1794255) (lf 137454121795762) (lf 1032227)) (node (lf 3288703017) (lf 5839167571) (lf 3277079) (lf 1597566)))) (node (node (node (node (lf 1409359877) (lf 123159664394326) (lf 1409359877) (lf 1409359877)) (lf 3557187603) (lf 1540282755446259734) (lf 3408169)) (node (lf 14161191059) (lf 12819325107) (lf 1859683) (lf 3391835)) (node (lf 417827) (lf 56630687899719) (lf 110620845065368920025317422) (lf 286748)) (node (lf 1532077) (lf 1695823) (lf 141304224768221) (lf 109963242962996))) (node (node (node (lf 4764803079) (lf 15772467302) (lf 4764803079) (lf 4764803079)) (lf 1387137825643986964) (lf 8255168603) (lf 3506485)) (node (lf 46732801187861) (lf 68723570810909) (lf 13208337187768711561254) (lf 3457383)) (node (lf 12148121765) (lf 44535120453701) (lf 13577312605488242360368) (lf 16912449564)) (node (lf 11879686309) (lf 16040714383) (lf 1720444884832075838) (lf 123157516910646))) (node (node (node (lf 4899020805) (lf 16913465468) (lf 4899020805) (lf 4899020805)) (lf 1396146124410372118) (lf 138553499295948) (lf 3506497)) (node (lf 12282159239) (lf 69823216672815) (lf 909419) (lf 3506545)) (node (lf 127005875314855) (lf 13490495625) (lf 1007699) (lf 15033172003)) (node (lf 91277957943850287122137102) (lf 114912858284177) (lf 3326211) (lf 15435874371))) (node (node (lf 9731956871) (lf 136901614297269) (lf 14967038159) (lf 3342667)) (node (lf 1279038238836817932) (lf 1614019) (lf 139104396091597) (lf 3408255)) (node (lf 10920940892388331913224) (lf 1053962173398220994) (lf 8523849851) (lf 11274838056)) (node (lf 62125695639569) (lf 5839151123) (lf 3473689) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf2432c31f0831 0x1ba435548678566 0x1224435c5fd10d3 0x21be112827490db) (w 0x106a438c57f0b81 0x157c204487387ee 0x157c2e048758b26 0x17bc349841e90ef)) (q (w 0x8f243cc0ef0bf2 0x21f610d887b8176 0x19ac43fc6fd0d25 0x220e37e86429103) (w 0x3ac12e88858bf2 0x1bc2443c0bb0436 0x222e35488898de6 0x12446c4890b26))) (q (q (w 0x132a447c05900ba 0x34407548918ae6 0x225628785be9127 0xdfc03e80810119) (w 0x225e27c85b08103 0x106c44cc87f0bf1 0x17042b0825c9137 0x17a4380864b113b)) (q (w 0x227e34b869b0bca 0x102a450c5670835 0x1bf437d48a387ee 0x8f2453c6ef114b) (w 0x159c15988a98166 0x1eb427c87b09157 0x205c27c881a915b 0x1a4c37e8686915f)))) (q (q (q (w 0x18ec374860a9163 0x8e611c81031167 0x19e245ac6f30cb1 0x1bf435348b78dda) (w 0x122c45dc6fb1173 0x17bc3718568917b 0x22fe374863a8dc7 0x230635f86dd0d31)) (q (w 0x1aa4461c6f30d11 0x231e27c84a6918b 0x1aba45cc8b90d25 0x232e32f88c98d62) (w 0x3da466c8b50c71 0x1a2a14ac443052a 0x103c30584438dd2 0x157c2de440f8206))) (q (q (w 0x1702468c419119f 0x1bf432b48d385b2 0x235e37e86ee91ab 0x96c46cc8830cad) (w 0x110424348db85e2 0x76c0eb825a8883 0x237610d823e83af 0x1ae446fc6fd0da9)) (q (w 0x238e27c85b891c3 0x1b5a306c5e90c19 0x4ec0c848e58de6 0x18bc352867c91cf) (w 0x2342474c19906d6 0x10421d4c3a9075a 0x3fc30585e50d16 0x6642f08630875b))))) (q (q (q (q (w 0x234643b84188c63 0x18e2475c2d105e1 0x1fbc00c48ed8de6 0x13fc2dc47ef8ee2) (w 0x23c6358863e91df 0x1b7434648f38d1e 0x23de462848c91eb 0x9e247cc15f099d)) (q (w 0x235437d48fb82b2 0xbca47fc2f111fb 0x23dc2084901919a 0x2416358868e9207) (w 0x632483c2830af5 0x1ae2484c123024a 0x16142e0490b8dfa 0x243e27c8550921b))) (q (q (w 0x114a488c57504ed 0x13e42a949138b12 0x245e2b3840c922b 0x1bea317c62f0331) (w 0xedc29548df91be 0x246e10681909233 0x2476280820d0ab5 0x106a48fc8fd1129)) (q (w 0xcac3fd492190ee 0x69411849238666 0x249e16c8260924b 0x1bd2494c8d905d9) (w 0x165c11e892b917e 0x165a496c0b3057e 0x15542e7492f9256 0x24ce16c882c9263)))) (q (q (q (w 0x7f446d493585da 0x1714416882705b2 0x24e627684a8926f 0x8ec2cd893b8256) (w 0x19642f186390de2 0x24dc41582b5126a 0x220c37749358436 0x15fc16c859704b6)) (q (w 0xe3c1c984a6926f 0xb6412d493d87e2 0xb64494825a927f 0x250645a86f09253) (w 0xad449b494385da 0x18e4379861e926f 0x1884374865a928b 0x25261cb850a928f))) (q (q (w 0x8ea4a5c58d0aed 0x24a24a6c2bf125e 0x159c11e494f8566 0x254e134811292a3) (w 0x23424aac2650509 0x17942f487010d36 0x11a412d86470c96 0x4ac25448d185b2)) (q (w 0x256615d82f292af 0x1c0434bc6e90d2d 0x234c4aec41912b7 0x11a446885610ace) (w 0x257e15982f291a3 0x1aac4b0c6e90cdd 0x122c4b2c35112c7 0x191e374864692cf)))))) (q (q (q (q (q (w 0x170412d89698e02 0x25b637385d692d7 0x129a4b7c0050c56 0x7242854971860e) (w 0x6424b9c4a70956 0x25d628581c30392 0x18824bbc2c70351 0xb144bb49798dd2)) (q (w 0x144b6867a92ef 0xa842c7496d86d6 0x25ee116857704ea 0x29c4bec2a50b1d) (w 0x165a4bfc2290aee 0x165a4c0c5e30de2 0x261624689839116 0x9424c3c6f10b29))) (q (q (w 0x11a420c4989844a 0x263627684a69317 0x263e34486f30cd9 0x120c4c8c4130865) (w 0xa7c0894993867a 0xb6446d49958546 0x265e28284a691b7 0x15da4ccc5050951)) (q (w 0x2676117899b8b16 0xc5409b80190352 0x267e28284a70952 0x96a4d0c2a9049d) (w 0x4ec25449a38436 0x269e45d85c0934b 0x29a2efc5e10bbd 0xaa412a45e18452)))) (q (q (q (w 0x70c2a689489353 0x4ec25481910956 0x120c2e749498506 0x24e649c85929357) (w 0x93c17181c50351 0x26b6112886f04a2 0x1bba4d7c22b0aed 0x1ac434d49b190fe)) (q (w 0xc3a4dac64b1367 0x19dc332c5d30cca 0x90c4aa49b786d6 0x26e6234848892ab) (w 0x12224ddc22b0351 0x26fe2f789bd8d4e 0x11a44e0c4190d26 0x27061fb89c09387))) (q (q (w 0x268a04ac09501e9 0x4ac25540f585b2 0x271e2c48576938b 0x164a4e4c0bf0815) (w 0xc1c25549cb931a 0x273e2bf8596939b 0x12324e8c3d50915 0x232c17649d39116)) (q (w 0x10224ebc48913ab 0x1bd42c949d98ace 0x276e205868b0bca 0xbb24eec9430b2d) (w 0x277e11e88cd919a 0x1bbc2f786431345 0x278e1ea848c93c3 0x27843d1832d0f3e))))) (q (q (q (q (w 0x24e437885e30d52 0xec4281837e9273 0x140e18085590aa6 0x15424c1c9830911) (w 0x1c924f0c5590386 0x7f417849e58576 0xd642ac881693cf 0x7840c2816893d3)) (q (w 0x27b64a0859493d7 0x27c615a89ef85e6 0x97a49bc21b126d 0x17ac33a49f3936a) (w 0x27d646887ba8ceb 0x122a4fbc1470632 0x1abc2de85950a5e 0x178c2f486fb0de2))) (q (q (w 0x195c32c865f0bde 0x7f43c249f98afe 0x1e8415a89f905e6 0x25f42bb49f988d2) (w 0x17bc349841907ea 0xde41da8113137a 0xc0419e833706ee 0x27ba4bec5910632)) (q (w 0x15642a881f109da 0x131c1d8832b100a 0x13b42f1898693df 0x205c17985510cb2) (w 0xcdc1ac89e903e2 0xc043d082b513de 0x25f24c3c4c700aa 0x261c19e83370772)))) (q (q (q (w 0x9ac132827f13f2 0x15fc23489f704d2 0x203426280550602 0x19ce358867292fb) (w 0xf540be83510c4a 0x20724c3c1fd09b2 0x2cc3a0497d92fa 0x17bc2fc80eb13df)) (q (w 0x34410d825f0c86 0xa0c4fa87cd0f66 0xc64406897d02be 0x24dc3d0497d828e) (w 0x51c0af82830f76 0xaec10c892893eb 0x44c228872f0aee 0x15642a9839306fe))) (q (q (w 0x1eec0f481e703c2 0x20540a3812502d2 0x18e44ab823a93f3 0xbcc27686590bc6) (w 0x1cba4fdc2b513e2 0x17ac30149fd925a 0x1be44ffc0f10c07 0x13b439785950166)) (q (w 0x280615a857f0aa6 0x1884078823502ed 0xbcc32d85e50bfa 0xad44fe8a0103e2) (w 0x205c4fc827f0f42 0x51c18c8301130e 0x15fc26284c700aa 0x1fe44fa878500ce))))))) (q (q (q (q (q (q (w 0x10842128427103a 0x15ec4be832d0666 0x25f605a8724846b 0x1aa44fac3c30919) (w 0x1bc43d685e30ab2 0xb6427685931272 0x60c0c284a911a2 0x1e643d9857f0af6)) (q (w 0x131426381470632 0x110c37a493982be 0xc1c2c9841113f3 0x27f625484ab09da) (w 0x157c2054a018afe 0x1a3c502c5971407 0x18fc2f285e90dea 0xad443e863b8c76))) (q (q (w 0x281e48389390176 0x60c5038a010f99 0x2ec0af84c50af6 0x1249cc9071272) (w 0x28262ec8a078bae 0x9042b0812b13f9 0x282e15a863b047a 0x159c2f2868b0815)) (q (w 0x18ec2cb823d0dea 0x10444c7834c941b 0x28462fd80f0941f 0x13145054a138bc6) (w 0x285611a8a0b8176 0xfdc20588b11315 0x286615a8a0c942f 0x13f41bf858d0351)))) (q (q (q (w 0xe4e2ac85530726 0x102a50dc0670e59 0x18e4344823f0ace 0x287e43680f0943b) (w 0x28862c78451014d 0x5a42bb8019034a 0x9fc12182490286 0x288e092878f0ef6)) (q (w 0x50c2bb8a210031 0x69c0d282430492 0x4940b482851443 0x5da512c57b0b22) (w 0xe4c2f381f10c46 0x261c07887ad0bfe 0x99413f85770f56 0x288c0338a2502c6))) (q (q (w 0x10cc21084270666 0xc6418089fd0af6 0x1540a381250906 0x24e42c884c5098e) (w 0x15fc19e8a15046a 0xc1c1e18a0e8727 0x288442e84ab0ab2 0x9fc0b481e1130e)) (q (w 0x15ec2198421084e 0xe4c3cb87b300ce 0x49424183190602 0x13142638055028e) (w 0x285411a89390b22 0x19c0784393867a 0x17ec50087971447 0xc1c20886890bc6))))) (q (q (q (q (w 0x13141c9812b0956 0x163a1c9c2351272 0x1eac0a28371033e 0x99413f83170aee) (w 0x12a42538a25006e 0x4942bf859309da 0xc1c43a4a018b22 0x288425484ab09da)) (q (w 0x28043d9827f02d2 0x164409286890de2 0x142c1e18558944f 0x12ac1838397069a) (w 0x66c0d381e10952 0xc641808169144a 0x28962c88055024a 0x19c512827f0e49))) (q (q (w 0x178c3368393016a 0x10cc2108427144e 0x24e450a833d0906 0x15426384c5046a) (w 0x3a41304a298602 0x9fc3be8a2505b2 0x19b4514877b0f2e 0x109c51385e30c8a)) (q (w 0x120c18084330842 0xe4c19e84c5028e 0x131c11a8939142a 0x285a1c9c57b00aa) (w 0x1e7c19687a312fa 0xb644f34a258632 0x28a63c187b9100a 0x234416c89e70f0d)))) (q (q (q (w 0x1c7403080ee93cf 0xe6c2f7808d0bf2 0x156420e850b0d26 0x7a40f083f701a2) (w 0x1f3441684a70336 0xd5c1ad835902d2 0x1ecc405827f065a 0x49418c879710ae)) (q (w 0x15ec26284c700aa 0x28405281129457 0xdc4240858f0aee 0x90c0a1850b0032) (w 0xd6425384ab0ab2 0xc04219832b06ae 0x96a240c5910906 0xc1c4ecc68b13b2))) (q (q (w 0x178c25585e50c8a 0x289c51082d90dea 0x109c21087b91402 0x79c0f08481065a) (w 0x66c0d281a703d2 0x28ac512827f02d2 0x24e450a83930af6 0x51c0928301046a)) (q (w 0x164426284c700aa 0x179432189d8846b 0xe4e37786f50bde 0x120601b838f062d) (w 0x252a49cc4a90aaa 0x6a41bf89d98802 0x280627284fd09f6 0x286250ac939094d)))))) (q (q (q (q (q (w 0x18c43694a198176 0xf0c27685549443 0x289e2468593144b 0x178c2f286a90dea) (w 0x289a345c6890d16 0x1752515c6a70dde 0x147c00286cd0dda 0x47c066846b09be)) (q (w 0x96c13088d30b7e 0x1b362bc82348bab 0x1bc4516c3890b25 0x196433d85e306d6) (w 0x175c23282f10bb2 0x17040cb81d30a3a 0x1bec2ea80050b7e 0x28ac20585ef0172))) (q (q (w 0xbdc296857f0d16 0x47c13080c9019a 0x26820cbc25b0ace 0x604257451d8152) (w 0x7842a681691343 0x173c0a38125032e 0x95c18384830b22 0x28ac0f882f0832f)) (q (w 0x1b1c27a4a2b8cae 0x28be1b586770ba6 0x13741c4846508d6 0x165c2c984890572) (w 0x178c2f486f10d5e 0x15fc17886590cbe 0x1abc5134a3185ee 0x197c2f185e90de2)))) (q (q (q (w 0x286c39146af8cb2 0x89412780a901e2 0x1dea50dc13b0e4e 0x57c1a2834702f6) (w 0x4ac50d87990f3e 0x187c354848d0956 0x164c37885e30bf6 0xaa415d897109da)) (q (w 0x28c40f886af05da 0x28ac2f78643032e 0x173c29681470962 0x286418384830b22) (w 0x26ec13a41978afe 0x1df2357c12502c6 0x4ec1a2834702f6 0x123435787990f72))) (q (q (w 0x1bc42f1861f0d52 0x13b4213812b0b26 0x129c27e84ab09ca 0xc1c19684c5028e) (w 0x28640cb82d105b2 0x15fc26284c700aa 0x120c2c885cf065a 0x1abc1368a00832f)) (q (w 0x139427e812502c6 0x289e05d87989437 0x1a2c0d48411044e 0x1f142a684fd1402) (w 0x12a40c089389463 0x4940ad8a31094e 0x28c605a87269273 0x5a40f0868b0822))))) (q (q (q (q (w 0x15409283011272 0xcb42bf84c5098e 0x6040b4468b8666 0x13b42548a1503c2) (w 0x1a2c16c83930b26 0x1540a381250602 0xcb42bf84c5098e 0xe4e24185910b9e)) (q (w 0xc5c1b8837312f5 0x129c25480370032 0xe4c49cca1b0d17 0x49418084270842) (w 0xccc19684c500aa 0x65c24185910b9e 0xe4e0548410832f 0x18824bdc2250499))) (q (q (w 0x15da434c48d10d2 0x6a4357822b0542 0x189a519c163024a 0x17ac3264a358bd6) (w 0xd3251bc25b0c9b 0x6251cc48d12c6 0x56c0d44a3b8452 0x8d43668196947b)) (q (w 0x109c210868a832f 0x13641a8468b8602 0x28fe03386cd87aa 0x190246ec0bb11b9) (w 0xf5450745eb8bd6 0x25be4b781988c83 0x164a520c0b501e1 0x4fc4bd4a4389da)))) (q (q (q (w 0xb41cb8316948b 0x4ec4a484a90956 0x5a413f868a948f 0xdc42bb858f034a) (w 0x6418b84030452 0xc0425384a9006e 0x2622345c055024a 0x21a40bb4a4984fe)) (q (w 0x1c640fd83d710d3 0x21a2525c067130e 0x1c440fe806107b6 0x1a2a434ca4b100a) (w 0xdc09d831706e6 0x1a2e18084a70952 0x3bc05480c7014d 0x13ec1bf845101e2))) (q (q (w 0x1e5c03386cd10ba 0x178c2fd866d1016 0x15dc2be85930de2 0x50c00c84030452) (w 0x15409283190602 0x28e2228c4ed09ca 0x234033871d07ae 0x142c2a5880b0f2e)) (q (w 0x5a40cd81e903c2 0xb401a80311492 0x12ac1838397062e 0x1a2c2728a4708a2) (w 0x15409283190602 0x2ec50e44518b22 0x19c4c387ac8a97 0x28e609589cc8d17)))))))) (q (q (q (q (q (q (q (w 0x2ec344854b0822 0x18ee31d823c8a97 0xad405d8a4b8ac2 0x29363bd8a199432) (w 0x1eca4e5c55f1395 0x13140cb84511432 0x65e11a8333065a 0x96a228c62b0331)) (q (w 0x157c2c94a4f8aca 0x294634386ef0816 0x276e2b0856713b5 0xdaa529c067069d) (w 0x4e451d4a558cf6 0x166a51dc255049e 0x157c2cb4a579282 0x178c34486f10812))) (q (q (w 0x1b6e36e86da94b3 0x258c1a54a5b8d5a 0x218c2e2885c92c7 0x5a42c589ae94bb) (w 0x27840f081850352 0x1e524f0c1250ab2 0x2ec03387b10506 0x261a52fc0eb01de)) (q (w 0xa0c51d498780ce 0x298605480bb0f66 0x640d484031339 0x240a4cec13d026e) (w 0x12ac2d5830714c2 0x1e5c0ad899d0952 0x215c40583d5130e 0x49418c830114ba)))) (q (q (q (w 0xcb42628055028e 0xf544814a6190c6 0x2ec27c830710ba 0x60c3d984a90956) (w 0x2172531c57b120e 0xc6425484f9130e 0x1bcc2fd4a65828e 0x29a60788a678c72)) (q (w 0x278427c8481094d 0x1e5c532898710ba 0x15ec210885714c6 0xc044318a611016) (w 0x131c02a81470632 0x512240c32d098a 0xe542dc8247038a 0x29862538037062e))) (q (q (w 0x29824aac18312a9 0x15da530c183024a 0x14141bf858912aa 0x15ec1808a6109ca) (w 0xccc19684c50842 0x1a2448b823e92ab 0x17ec2f18a618c72 0x19c34580bb01e2)) (q (w 0x298e159872c8d17 0xe3c1cc80710119 0x15e44aa4a65806e 0x29b605a872c94d7) (w 0x28a432d8647127d 0x28cc10c8a6f8f72 0x51c2ce81c90aee 0x50400c4a719006))))) (q (q (q (q (w 0x8645378a33045a 0x29ce4018147024a 0xe3c53281070121 0x15c0308711094e) (w 0x196c2f2862102ee 0x6fc0e382d105e2 0x4ac0a38a3304ea 0x41e3c181fd1006)) (q (w 0x93c05489710819 0x86c2f1879f0d12 0x28a453786590ace 0x16241bf81070f72) (w 0x29c453985770b42 0x41e2e281471006 0x93a514ca65022d 0x28a42534a718066))) (q (q (w 0x16742c4837f0222 0x28a63c784830aee 0x17bc539c6a70919 0x86412d8a758c86) (w 0x79c0f082d91452 0x4940b4877d03d2 0xac0384a29828e 0xc1c05a864094ef)) (q (w 0x16241bf839d0e46 0x6411685770b3e 0xfcc38480630282 0x120c18c83010112) (w 0x7240e381bf0f1e 0x29c09f80c48113 0x8b413a8105014f 0x29a062c3010032)))) (q (q (q (w 0x8b404482750212 0x28cc0a08019018a 0xc644c3878f1452 0x10942e28147024a) (w 0x108408383d514ee 0x12044aa8a6b084e 0x13141968333032e 0x93a044c30100aa)) (q (w 0x4fc51940a7838a 0x5a44928576818b 0x129c0a18a330b3a 0x49400480370282) (w 0x1a2c0e48970820b 0x21a2083c12b028a 0xdfc0f481e114ca 0x16742c48169094e))) (q (q (w 0x8a409f85771466 0x212c0828019020e 0xc0404488050f22 0x1540a381250632) (w 0x4ac199832d098a 0x108421389550b8a 0x266c0d4408994d6 0x129a082c1350452)) (q (w 0x26741b984e5062e 0x131402a81250602 0x22409e815b065a 0x41e05d823e8113) (w 0x17142bd81851229 0x15e42ac873a8213 0x4c20a0c48d0786 0x142e885d30c22)))))) (q (q (q (q (q (w 0x7c40a08190830b 0x1a9c07882f100ae 0x190c2f785f90cae 0x86c494893f0566) (w 0x1f1a0a0c0bb05b2 0x2240a381410212 0x131c0cb848102be 0x50408487ac8283)) (q (w 0xaa41264109898e 0x196c49f82ed0432 0x17f42f785e50c86 0x1cea0a0c2d90bf2) (w 0x89c2bb43f3816a 0x1c6410581a90b16 0x3c402b80630322 0x1f1c210814107e6))) (q (q (w 0xa0c2e288051096 0x51c0928109120e 0x65c240832d098a 0x4260ad815f0112) (w 0x168612685a10aed 0xb1c49487c50351 0x19060a381250552 0x190451d80350955)) (q (w 0x6402a81250602 0x168410c8229044e 0x190602a81250602 0x17fc345c6dd0ce1) (w 0x249605d897c90d3 0x25562c589950aed 0x6a2051c0a30461 0x141c22985770546)))) (q (q (q (w 0x12a41bf85a90b3a 0xc0402a8453933e 0x25c609284c502b6 0x86c49482b30e71) (w 0x51c4b887c50f56 0x13140af815b0c82 0x21a643480f08c83 0xccc21284210c81)) (q (w 0x12a427284528c83 0xbdc0c244538602 0x1a1c083840d0236 0x190c0fc85ef0c6e) (w 0x268c46d80c9019a 0xb6405d821b110e 0x25c64cc837e830b 0x6c0a381850f56))) (q (q (w 0xc0402a81250032 0x25f64c7840c830b 0x10040c287c512e1 0xc0422983f50806) (w 0xccc2628055024a 0x6160ad815f02e2 0x1bec49f856111a5 0x26562f784538c86)) (q (w 0x266e1ea83db0e21 0x2664272847d06fd 0x190414181850952 0x22419984c50602) (w 0x6160cb84810212 0x1e7c10d894f0e59 0x240a320c1470f72 0xf54492894f939a))))) (q (q (q (q (w 0x4240c289070c82 0x120419684c502be 0x1042084c089032e 0x253a0c2c5e30d12) (w 0xf544c38723016a 0x253e13f897a8c83 0x25c24cec65b05e1 0x51c320499f8802)) (q (w 0x42404484c50632 0x19c43486cc8c83 0x21a6435848c8d9b 0x16244b84a2981e2) (w 0x29bc10c85771477 0x21ba532c8030a5a 0x141c2544a6b84fe 0x58c53bc1a914df))) (q (q (w 0x51c092895514ca 0x1314180899f1006 0x42440180890666 0x190419681970902) (w 0x2996379854a92ab 0x1cb415982f30cb2 0x7a40b48a6b0f3e 0x131402a812512aa)) (q (w 0xcb4320878303fa 0xb8c53b49558212 0x15409281e702d2 0x11f44b84a779006) (w 0xc042138a7712aa 0x200c0448333098a 0x1906084832d0c82 0x255625583070819)))) (q (q (q (w 0x15dc10c8a75127d 0x13fc4b8c37f0b12 0x5a43dc81e10aa6 0x27841e18147024a) (w 0x29d640185c50af6 0xe4428181c10b71 0xdfc0d484ff0723 0x9942bb85890b16)) (q (w 0x10844f08a7502c6 0x200c40285c50af6 0x131c02a81250602 0x140e199832d098a) (w 0x142402a839113c1 0x15dc2758a3a8723 0x28ca51dc30104ca 0x15ec2e2884b14de))) (q (q (w 0x109c19984c51476 0x22140784a3b8842 0x24a253ac0bb1346 0x3c410c80a91352) (w 0x29d43d681410b42 0x1f1c3c882d900ce 0x5060a3857b0b8a 0x88c206830b0ba9)) (q (w 0x1a2449f85610ace 0x17bc2f186430df6 0xfcc07885f90bf6 0x19c3e387e905b2) (w 0x12c42bc89150f22 0x7840e684c7028e 0x50402a812502d2 0x42432085031476))))))) (q (q (q (q (q (q (w 0x13140cb84810112 0xfce2b085c08283 0x140e130888501dd 0x5a40d3899f0281) (w 0x22408486411476 0x131402a81250602 0x2744bf40898666 0x6c00c840301f6)) (q (w 0x7a40f385d50226 0x88c2b08125039a 0x51c13080c7127e 0x230c2fd40fb85b2) (w 0x506078840d0213 0x5a22eac0b900be 0x11843d880fb148e 0x190c37d84531346))) (q (q (w 0x214c0a381250962 0x19063e582d90fe2 0x22162e985d10009 0xb0c52f864f019a) (w 0x1dcc05480b5049e 0x88410c82a90fe2 0x193e10d87b10446 0x3c40338a470f29)) (q (w 0x202410d87b10c9e 0xd14246464f90a6 0x291c3ca806702f6 0x12ac09581070f62) (w 0xd164298809060e 0x104448ac0b50e7d 0xd160a38301068a 0x159c327830b0ba9)))) (q (q (q (w 0xbc417681af068a 0x18dc32b86870d4e 0x19042f785f90c3a 0x202426280550602) (w 0x12043e582d9065a 0x7c44fa8558868b 0xb6432b86a705e2 0x241c07d81688bab)) (q (w 0x114c4d184610f62 0x17542f786430df6 0xc043e582d9068a 0x1540a381250962) (w 0x1fc442984c5098e 0x12a207dc48110b6 0xc04530812b1402 0x280425343458176))) (q (q (w 0x17ec2f18345060e 0x9943d880bb01e2 0x19c092830104fe 0x10840928938868b) (w 0x1e541a28453884e 0xc0407d815f02c6 0x202419984c500aa 0x25ba07dc85b065a)) (q (w 0x32415882ab03ea 0x24a446d805b00be 0x1ec410d8a75110e 0xb642bd87950506) (w 0x120c18c85cf130e 0x21441968809028e 0x3ec29687f10ee6 0x1e521a2c4810f96))))) (q (q (q (q (w 0x3ec1a2815f130e 0xcb40cb80891012 0x102a044c1470632 0x3aa07dc5e30d12) (w 0x1a4c2f785f9122a 0xc643e580d1083a 0x26c062419787ee 0x93c0198019013e)) (q (w 0x9fc11284c5129e 0xc04092805510a6 0x29ac0508576818b 0x640d48297053a) (w 0x3142558143027e 0x58c112843306ae 0x15409284830602 0x65c4298089098a))) (q (q (w 0x18da062c0891056 0x1b74311419790fe 0x5dc240c5ff068b 0x19942e845d581e2) (w 0x226420e45d1800a 0xfdc06888930c83 0xfdc4c588628c9f 0x178c50e46658632)) (q (w 0xd5c4e286650d2a 0x3143d880bb0866 0x22441584c50906 0x19964f9841c818b) (w 0x270249cc0d10436 0x6ec474497f88d2 0xb5c2c9859709ba 0xe0c08f85610442)))) (q (q (q (w 0x98417b846708c6 0x1024244848d04be 0x1a1c35386ef0c96 0x1a4c34d85ef0bd2) (w 0x17a61fb80d1083a 0x29aa4cfc2bb0e4d 0xbb44d4c0c705a2 0x178c2fd865901d6)) (q (w 0x2d415d840b0d12 0x17a43d987cd0e82 0x17a61fb81470632 0x2706205810901d5) (w 0x42420549c5818e 0xc644bf85e893e7 0x46c08f81068bd3 0x17a650c85e893eb))) (q (q (w 0x28aa51dc2b30e61 0x173c16c893f1106 0x20b2515c483105a 0x26344ed4a478afe) (w 0x10cc1ab8a471456 0x131426381470906 0x22406282350bd2 0x22406285e90f7a)) (q (w 0xb4415d82ec931b 0x196407580c714d6 0x272c20549db8bf6 0x276c2f186890de2) (w 0x2634398843306ae 0x282c3d184c50906 0x263604480c50bd2 0x1cc24e5c0cd01dd)))))) (q (q (q (q (q (w 0x2242f4898d016a 0x28ec17940c5818a 0x7f42a585e30cb2 0x13140af854b8f0e) (w 0x1a22f4c5c5104e 0x842e983d50be2 0x1a9c50e8629091a 0x7d42f785e30332)) (q (w 0x33415582b10402 0x24a446d86430c8a 0x24d449f8a75110e 0x17a43de82d90436) (w 0x285c3ad8823104e 0x171426281470632 0xacc3a045d38176 0x1e5c32c81fd05e6))) (q (q (w 0x1f34344815f0bc6 0x29741fb864f0816 0x164418c85d3105a 0x8450345d38176) (w 0x18dc31588dd0bb2 0xac40fa85ef0332 0x190c06480cd0556 0x29d4443892911b6)) (q (w 0x17a616c821b127e 0x196c46dc6e90bf9 0x1eca4c6c0eb126b 0xc643d189db92fe) (w 0x31c05480ea940f 0xb441548a6b049e 0x17e432b82f105e6 0x7f44c586930bde)))) (q (q (q (w 0x9fc39187410e76 0x282e18c815f044a 0x285e39388d10e81 0x281c0a383191416) (w 0x22406285c50ba6 0x26a41784a0b87ee 0x28762fc865701d6 0x253a515c3f70839)) (q (w 0xb8c0d482c7027e 0x1a4c51580c714d6 0x1e5c0fe8a1d0bde 0x215c3e6815f02c6) (w 0x2d432789c314ba 0x49418c83f71416 0x3142e98a070b22 0x3ec32c49c38112))) (q (q (w 0xb440fe82f11417 0x281c0af8a6b0f0e 0x2244e188270ba6 0x287605a80c50b8a) (w 0x1aa417885330919 0x16fc34485e30cb2 0xb6449f85610816 0x20b40a38a1d0f7a)) (q (w 0x171404489c3104e 0x1bec32180b5018a 0x248c1ce837e943b 0x71c219835906ae) (w 0x261c2c4859d0b3e 0x28cc3c385770b42 0x1ef40af822504fe 0x28741fa8567127e))))) (q (q (q (q (w 0x51c24183190602 0x20942e98a07098a 0x2244e18827105a 0xe7632180c50b8a) (w 0x7f4447812b02ed 0x89413f87870b42 0xfec12f87bd02be 0x1f5c0a383f50ace)) (q (w 0x102c2e288270eb6 0xdac33d85d90bae 0x1234235846507a2 0x1a2435586230912) (w 0x17fc2f185e50bce 0x31c07585fb0bfa 0x281c2628643073a 0x20b441187d70ba6))) (q (q (w 0x171404489c3104e 0x26da1cec0b5018a 0xd1c235846507a2 0x1044244848d0046) (w 0x17e434386a701e2 0x1f5c05a839d0bde 0x270c413882d1046 0x1cc406285c50112)) (q (w 0x282a1cec0891386 0x20b449f89e70ace 0xc644838731016a 0x17a4416459f828e) (w 0x1d6c411859f0f46 0xe740a380d10fae 0x262c3e6459f8112 0xc642cf87bd07ee)))) (q (q (q (w 0x167e34986430112 0x1f1a2e9c12513d5 0x174c2ac882701a2 0x15ec26380550b3e) (w 0x2241ce843306b2 0xfdc4c5459f8906 0x19ee413885d0bcf 0xbcc45ac8b50d11)) (q (w 0x1d044e1c2b31392 0xfdc2f3879703fa 0xc6433d8a070a96 0x57c13f890f098a) (w 0xd642bd84c70b3e 0x224062839d0866 0x17ea062c6930906 0x1e8c49280eb14ca))) (q (q (w 0x1ef22a5c57b04fe 0xc642f3854b124e 0x20b22a5c4c5028e 0x1a4c062854b1456) (w 0x2241ce83190c86 0xfdc4e48740818b 0x1f3413f882d0f66 0x25fc3de454b8af6)) (q (w 0x25fc398459f8632 0x19ee45589c88bcf 0x179c24484690f46 0xc642a5859f04fe) (w 0x18dc044839d0af6 0x3142f786a70d0e 0x279c14187a28a97 0x1d6c41188270bd2))))))))) (q (q (q (q (q (q (q (q (w 0x285a2cfc8d10fae 0x17e44168893016a 0x95c2e985590b3e 0x120c219835900aa) (w 0x17bc32b854b098e 0x2241ce857b018a 0x209a044c319028e 0x248c2ac8787130e)) (q (w 0x31618c83b10666 0x154c27f83c312e1 0x1eec4c388170ab2 0x10843fc881d0f0a) (w 0xc04062880d065a 0x131426381470632 0x27dc40e40c58112 0x7840ad8163018a))) (q (q (w 0xb22062c089034e 0xb54510439d8396 0x16f42e081dd0a3e 0x120c4f484328a97) (w 0x167e26384130112 0x7f42f3c95f0e5d 0x17a632b87a10f0a 0x154092816904fe)) (q (w 0x142425349238af6 0xc0419b837f06ae 0x13ac2c581a90b12 0x3c4533823e8a13) (w 0x1444780b7025e 0x66431585d90bae 0x249e4c387a10ea6 0x2dc4afc05f01e1)))) (q (q (q (w 0x179400285fd12e3 0x122c2ec86ab0bae 0x1e0c0cc83d50c56 0xcac49387430ef6) (w 0x137c0d481ab0a12 0xb5416d84eb0b16 0x21dc06785770b7a 0xfd42af856707fe)) (q (w 0x1bec20c841f05f6 0x11a449185ef0d26 0x22426281470632 0x5a4132827f0826) (w 0x20742bd8055024a 0x142606280890b3e 0x167e10a81bf14dd 0x142406284c50a5a))) (q (q (w 0xec4487859e9247 0x1542098301066e 0xbcc46a86928b3f 0x1cbc1fa82b31316) (w 0x205440e881713c2 0xc642cf83590f42 0x5a413f8089098a 0x15ec02a8125018a)) (q (w 0x248c28481f1098e 0x18dc455874086b3 0x86c12f86430bde 0x2072284c0d11272) (w 0xd640af87bb11a2 0xd6604481470632 0x1cba2cfc32d1019 0x207446ac9290566))))) (q (q (q (q (w 0x51c3dd87a10436 0xa0c0af89238112 0x86c46a49278af6 0xdfc1c881a891ab) (w 0x15dc40b85890b16 0x1fe41998421130e 0xc0440a87850866 0x131c0a384830632)) (q (w 0x4940b48265098a 0xd642cf892700aa 0x3162bd8089018a 0x22aa1acc8d50f75) (w 0x262c39782b31202 0x195c2f343918632 0x20341c886930bde 0x261c0fe87f9065a))) (q (q (w 0x1e84491815f0f0a 0x205c40e81470632 0xe4604480c50b8a 0x261c406832d0ff1) (w 0xa0c3dd878511a2 0x51c18c839104fe 0x3142e28817103a 0x4e400c43918112)) (q (w 0x24fc10c85a1020a 0x56c53985ef0c86 0x10844c383d50f0a 0x23442cf880d0ff2) (w 0x51c09283190602 0x207440a84c500aa 0x22406285c5102e 0x26a443b41058722)))) (q (q (q (w 0x1a4c37d898b083e 0x11a4210c9bf08d2 0x1e144c387f90b3e 0xc6408287bb02be) (w 0x171440b881d028e 0x2822082c089018a 0x66400c862b0036 0x28cc13a81ab045a)) (q (w 0x33c16882d505b6 0x21dc1fa83ff018e 0x1a4c37d898b083e 0x167c23485e90bde) (w 0x57c3c289870ff2 0x51c09283190602 0x1f4c3ab84c500aa 0x205c40e88151026))) (q (q (w 0x31408283910b8a 0x4143d083590112 0x3160448147103a 0x41620e856704bd) (w 0x4121acc5670839 0x1eea1c8c6430d26 0x207446884690842 0xc0413f84528843)) (q (w 0xccc19684c500aa 0x167e16c89dc88a7 0x20742bf84530f76 0xcb43fc8987102e) (w 0x51c18c8421101a 0x314044881b0576 0x114e2bf859e8843 0x1e140af87bb103a)))))) (q (q (q (q (q (w 0x22440d82bb0842 0x1086044872f018a 0x1bbc2ca893b0475 0xe442f782b50c6e) (w 0x86c49c80d10abe 0x206c4d582348b3f 0x8d62968089018a 0x3c22d0c57f1039)) (q (w 0x223c2fe85e7816e 0x1aac2eb85e5000a 0xe94315848b0bb2 0x27ec0fb854b0332) (w 0x21c42de82d505b6 0x204c3e987570962 0x28922a5c81d0afe 0xbcc245859503e2))) (q (q (w 0x175e32b86a70dde 0x159c1ff80cf0a95 0x1a4c37d8419083e 0x15fc23485d70bde) (w 0x8d440b881d056a 0x167c3dd815f0f0a 0x131426381470632 0x22440d84210f42)) (q (w 0xc644c34235818a 0xc0450a454b8ff2 0x286c1328a008b3f 0x178c2fd80ef018e) (w 0x49427685950de2 0x20742bf82b500ce 0x255c0bb45d782c6 0xbcc32d85e50c42)))) (q (q (q (w 0x1eec2eb859f03e2 0x205c40e82b5126e 0x51c18080670a96 0x10843d084c5098e) (w 0x1fe419980c51036 0x22411a880d065a 0x1eec49b881c846b 0x1e140af81471036)) (q (w 0x31404487a1046a 0x15842cb40898842 0x18e437880c5847a 0x23c411e42358bc6) (w 0x60425444218c02 0x152e10c82748303 0x167e3c384690f2d 0x3122ebc9ff0d65))) (q (q (w 0x1232062c6f70c7e 0x1bf430e45d99196 0x17962e285588bc7 0x17a61fb88f71391) (w 0x17be15f80bf0c75 0x15da2fec8cd0475 0x312152c2a50546 0x272405f868f0d62)) (q (w 0xdac45b86a08c43 0xfdc310447588ea 0x26d420e4621856a 0xb32131c2630c57) (w 0x50c1284639838a 0x66c0d282cc8c77 0x190e29685ce859b 0xb3a347c0a1080d))))) (q (q (q (q (w 0x20b2165c2cb033e 0xb3e18c842d0a12 0x18740fe84d902f9 0xe442ac86fd10ba) (w 0x20b419b80d10762 0x1e5c0f08067085a 0xb3c3d9890702d2 0x202c1808319024a)) (q (w 0x15441d87cd0862 0xb3e2638089028e 0x1a221c8c27f0af5 0xc1c0a045099426) (w 0x9044a281768283 0xad40a084ab0256 0x15440f884f910c6 0x19c40e80bb0ab2))) (q (q (w 0x3c20a0c7971016 0x188e31186dd0bfe 0x7f4378c4d902fa 0x2ec033814110ba) (w 0x207440583f70762 0x10b4218882d066e 0x57c3cb83910f66 0xc040a3883b059e)) (q (w 0x22426384c500aa 0xc1c1b689728283 0xc64216834f066e 0x27bc11e42cf8602) (w 0xe5c25446fb856a 0xb3a45bc4ab111f 0x13640be86270cea 0x217442b81fd00ce)))) (q (q (q (w 0x193a167c4311016 0x1f343a08627816a 0x2074167879702be 0xc640a3842d105a) (w 0x172c2e384c500aa 0x5060a080891076 0x44a167c98d05e5 0x3e617180d901f2)) (q (w 0x228c262c9f90b2d 0x1bc233ac2bf017e 0xcac21946f180ce 0x19c0be48cd8666) (w 0x15da46ac4d911a3 0xdf427487e70d1e 0x158c25d468f89d6 0x2d445147e7883a))) (q (q (w 0x15bc0df824c91e3 0x102a0e1c1c30b66 0x23de2bf84c5898a 0x14fa491c50f0b79) (w 0x1ba438048df91be 0x24de2e5857a924f 0xd4a49cc4a30999 0x29c44a7493b931e)) (q (w 0x3743f74945844a 0x178e2f18692930f 0x1a4e43988b10815 0x1c4603380610e21) (w 0x107235cc8d70d71 0x1aea46bc4c11182 0x1ae425d498d8de6 0x14c02a82768d73))))))) (q (q (q (q (q (q (w 0x26ae1db85289353 0x26d628c851b11d1 0x238629d88e10975 0x132a4dfc881069d) (w 0x1ba436c49e18946 0x27a635e853b13cf 0x12f24f5c6d50a7d 0x22c420e49e993d2)) (q (w 0x27be1fb831f1146 0x159435886c1097d 0x157425d469b8d36 0x107434d826293ef) (w 0x1a6e4fc859884c7 0x1afa493c9270d79 0x263434446bf8dba 0xa5c31c498d897e))) (q (q (w 0x19ba31cc251049e 0xf641a9854113ce 0x31c13a406580ca 0xc64266466f85a2) (w 0x58c13949e7828e 0xa4015825493f3 0x27fe27c85b293f7 0x280640b850f1021)) (q (w 0x942503c5730499 0x177c0024a138ae6 0x19c447a84088bbf 0x23d618f82628ce3) (w 0x130250ac6bb0979 0x79c13b4a17863e 0x170a0f3c22510de 0x79c0d44a1b91fa)))) (q (q (q (w 0x23943444a1d8b16 0x29c12846898a76 0x51c1688278814f 0x7f40fd871891cb) (w 0x28ae14e85769443 0x852330c6630cc1 0x79c4d64a33837e 0x143c18f88d6935b)) (q (w 0x2d41fb88f691af 0x297e00380c2948f 0x1441394a61801e 0x29c649385c294cb) (w 0x29ce18f850f0982 0x129a35ec6e90d79 0x1322374c4fb0622 0xfdc3494a758946))) (q (q (w 0x29de2bf85be8d27 0x1cb24cfc99f0f95 0x12b253cc8090576 0x4940b54a7b8ad6) (w 0x8c6093823082d7 0x14aa2c7c4eb0b1d 0xc0419d452b89ce 0xce618083388677)) (q (w 0x101a19bc301066d 0xbfc18b44078606 0x5a60928168862f 0x5b20b7c12502dd) (w 0x139c294416d824a 0x142e272850a8a53 0x24620a2c1230289 0xa8c051491989ce))))) (q (q (q (q (w 0xa8e27389aa8147 0x13d227bc4dd09ed 0x137427944f589ba 0x54e08e815289e7) (w 0x5520abc11d02ad 0xbdc1874155823a 0x147e26f851e861f 0x4c2250c4e10941)) (q (w 0x46c09941318236 0x251613f89448267 0x25d20e1c2c70385 0x11bc1d4497589ca) (w 0x1960ff80648753 0x235a4d5c4d314e5 0x137c4da48d789a6 0x2060098080936b))) (q (q (w 0x122eec5dd0009 0x17b402240058bb6 0x176e3148198808b 0x77a0ccc62d0331) (w 0x19dc1b541df8c66 0x18a633c836a8bdb 0xdaa316c67d06d5 0x1a041c6436b8cfe)) (q (w 0xebe34183ae871b 0x1282222c69f0889 0x1ad425046338d6e 0x15a637285688943) (w 0xeba022c6fd0089 0x1bcc1c643af8dfa 0x11163798444871b 0x77a2b4c6f30ad1)))) (q (q (q (w 0x1ac430041df8dba 0x183e331860e8c03 0x17b22edc6eb0bb5 0x1bb431445ed8dd6) (w 0x184e37386128c53 0x1230cc6e70c31 0x1b3c0cc40058d9e 0x182635286088333)) (q (w 0x1772331c6a50ccd 0x1a9431645dd8d4a 0x185e32a86168c5b 0x621bac3750031) (w 0xbfc00c43038606 0x19563a7801885ff 0x62333c7e50031 0xc0400c42f585ea))) (q (q (w 0xc1618280188603 0x621b7c36f0031 0x1e0400c437b86f6 0x19e63e880188cef) (w 0x6233ec7d50031 0x1fdc00c467f8fe6 0x1a0e3f580188d03 0x6234fc7d90031)) (q (w 0x1f8400c46a58f6e 0x1ad63ee80188d63 0x6235bc79d0031 0x5c1bf40198e56) (w 0x36006837e802f 0x28a009c01306fd 0x46432a40a3824e 0x19563b4866686ff)))))) (q (q (q (q (q (w 0xc1217ac75105e9 0x48431943058252 0x128609084a08c67 0x19e2333c7450ced) (w 0x1d6433e46778eaa 0x19f63ba867e8cf3 0x1a0a33fc7790d01 0x1d7434f46818eda)) (q (w 0x1a7e3a686a48d07 0x1ad2352c7650d61 0x1d2435b46b18ec2 0x6639080188d6b) (w 0x192357c6af04f1 0x1c040406589b2 0xacc15a873e8103 0x87c10e896e8d6f))) (q (q (w 0x90411e812f0d9f 0x4c00b87ee8dbb 0x1332372c84f001a 0x193412e46e782be) (w 0x83416446eb8e0e 0x16e42d8855b0b16 0x8a412846ed89f2 0xc7c3d346f38276)) (q (w 0x143c3d346fd8f3e 0xad44f2472b8f5a 0x1e0644f88728e9f 0x9323cec15f0995) (w 0xfe44b647b78066 0xf541a947d187f6 0x1f6605a89028fab 0x3c43eec1090821)))) (q (q (q (w 0x8f23f2c0b50fc3 0x1fae47688c3122e 0x25ba3f9ca4b1419 0x14ea3fbc149029a) (w 0x282248bc4ed0a1a 0x1194486496d8192 0xf241e8836a921b 0x283605880f093cb)) (q (w 0x292e077825902f9 0x29ce29f85bb0915 0x14ea53ec1fd05e5 0x1b8253fc4dd09be) (w 0x180c5254a818c06 0x1b845394a4b946a 0x142fb4a738d66 0x1b2427b40d781ae))) (q (q (w 0x22ec24445f78c5a 0x2a16232890d1507 0x324543c22304b9 0x2a2e23284889513) (w 0x230c45288770815 0x21de24486a90d4e 0x16d2546c56704b9 0x6643284a8f8b16)) (q (w 0x52c25f42c38586 0x11fc23e86e48ca3 0x2a4605585dc88ff 0x19fa549c56104b5) (w 0x2a5642b800d0026 0x123254bc4ed0a71 0x3344b64a9987a2 0x2a6e03380ee92db))))) (q (q (q (q (w 0x164a44ec8a51139 0x160c2cb4a9d89c6 0x36c07087ee953f 0x386072898681b7) (w 0x261e0e881d30b7d 0x2a8617d82f70811 0x7440e78a93130d 0xf742f686849527)) (q (w 0x139c0f5897687bb 0x137454e45ed824a 0x6be0d7859a8d0b 0x3c254ec2af153d) (w 0x17e254fc05d0172 0xeac25d4045808a 0x137c2de4aa3874e 0x19c1a84aa589c6))) (q (q (w 0x122c1d285bc954f 0xb541764aa988d6 0x2ab601b82fe9557 0x5ea4e5c0591395) (w 0x2642054aaf804a 0x13d42c94099815e 0x6be0d981ae9563 0x2ace2ff834502f9)) (q (w 0x2ad6078848102fd 0x2ab255bc55d1551 0x38c13d4aad8246 0x2aee2c385be9573) (w 0x147a55ec0170601 0xae44b74abf8da6 0x2aae1578aaa92df 0x2b060f981f70c5d)))) (q (q (q (w 0x2b0e29181630995 0x5c00680130d05 0x194c1704ac5904a 0xbc44a3817c85c3) (w 0x2b1e15489ce8ca7 0x1232564c66105d9 0x53425f496592ca 0x236c32d82ec9597)) (q (w 0x2b3e17181a8959b 0x3c207fc38701fd 0x22942e14ad1926a 0x286e50d82f095a7) (w 0x227256ac603153d 0x52c0bd489d9106 0x2b6635d84be95af 0x16ca4a1c943139d))) (q (q (w 0x2a0c4384adb8b16 0x2b7656882f09507 0x6a44bb85010b65 0x2b86183834e95bf) (w 0x2ab2571c57f1305 0x19343614ae58026 0x277615d89dc95cf 0x18b24f6c9ed05d9)) (q (w 0x2952574c46b08ca 0x21da575c46b08ca 0x230c2064aed816a 0x215c00b8a9495df) (w 0x2b4e56986a6952b 0x3ba465c8cb0911 0x122a240c17d0902 0x2af2578c0f110d6)))))))) (q (q (q (q (q (q (q (w 0x97255ec329065e 0xbca579c6571106 0x295e15c84f114ae 0x227257ac94105e5) (w 0x7ac0b4489d85b2 0x267257bc4cd0992 0x195c178499d91b6 0x227616c889d15f3)) (q (w 0x102a57dc14b0ca5 0x2bfe2448afd918a 0x3ea3dbc7b7049d 0x22942df4b01816a) (w 0x15fc48f82f09607 0x122445d85bc923f 0x2c162bf85bc9177 0x14a24fcc2e513f1))) (q (q (w 0x2d42054b078766 0x2c2e18c834c9613 0x1b22551caa30915 0x198e27a830f0cc6) (w 0x2c3616b814f04b5 0x17744b6815104bd 0x12ea587c62f08a2 0xe8655183a50742)) (q (w 0x1f3a1d2c2190a39 0x147617c82f70696 0x132a551c50d0979 0x16520a0c4c90282) (w 0xdc422d4b11856a 0x31c13c445b88be 0x2c4e2e485b088bf 0x2c564d987050b7d)))) (q (q (q (w 0x106a58bc55f0835 0x1bfa45cc4891172 0x5b258cc57f1302 0x131e02a81eb098e) (w 0x2c6e288831d0975 0x123258ec50f0b85 0x2c8629f8b1f94b6 0x2c8e4c1855f1171)) (q (w 0x166a592ca130955 0x4fc25449d393a6 0x2242654b2789fa 0x128c25440898992) (w 0x2cae25184a69653 0x2cbe1838b2d89da 0x24e2598c3191271 0x29945354b3382ce))) (q (q (w 0x17142bd4a65844a 0x2cde028816c966b 0x2224d3c9a70911 0x14542de4b398946) (w 0xc6c1d483ae9677 0xea6452887f0a2a 0x12fa1d7c8c10975 0x3cc08048c19182)) (q (w 0x21fc48587e6967b 0x2cfe0f0816c8fcf 0x235a335c66b06a1 0xff445c4b4187ee) (w 0x222c2cd4b4388c6 0xbca445c4ef13c6 0x2d1615c81af835e 0x96a21ec43d0815))))) (q (q (q (q (w 0x10725a3c11d023e 0x128c2bb4b4981a2 0x2d3610d823c9697 0x1ca25a7c3130955) (w 0x1f740754b518fca 0xaec22947dd816a 0x2d563ee872896a7 0x2d5e4f188c51541)) (q (w 0x227a5acc0b50821 0x2ce25adc46905b2 0x23cc11e4b5d8a1a 0x2d8605f872896bf) (w 0x1272394c2b30e51 0x13225b1c5c907de 0x2fc11e4b658656 0x2da60e4814496cf))) (q (q (w 0xbdc17d8b610819 0x2dae33082f296c3 0x4025b6c8c516b1 0x8f25b7c23d1166) (w 0x2d625b8c6e30c6e 0xb6417686591186 0x2bce57982ec96e7 0x101c5a54b75856a)) (q (w 0x234e2bf88d296ef 0x12a25bcc9b30e0a 0xc5c2554b7b89f2 0x22c64588aa096fb) (w 0x2d225bfc50d099d 0x9725c0c34f1102 0x2e1610d8b8385b2 0x3ba5c3c2470951)))) (q (q (q (w 0x193449f4b8980c6 0xb642e14b8b8d86 0x2d565aa87d2971b 0x12aa56dc4f915b5) (w 0x2d7c2064b8f8946 0x2e460cb823c96bf 0x2e125c9c2b313bd 0xf6429f4b9581a2)) (q (w 0x72c2854b978402 0x1b04339851c9733 0x2d2228ec4d30976 0x1f5c17c82fb1162) (w 0x1fb43e987b5085a 0x34417b8b549163 0x7f429f4b558f6a 0x2e7615a823a9737))) (q (q (w 0x1f4a5cfc2d1021d 0x1f3c45887db16ae 0x2d5421787d69163 0x1472458c8b116ab) (w 0x1f3c17e82f90a1e 0x16ac01a82548a3b 0x12ac2548999062e 0x170a5abc2830276)) (q (w 0x262c3fa4ba1917a 0xbdc5a887d29747 0x2d465aa87cf00ce 0x1a4430180bb01e1) (w 0x1b8a5d2c7d31542 0x15fc17680f1074a 0x17143f887f505b2 0x2e943cd89070506)))))) (q (q (q (q (q (w 0x1a1c3da82fd05f6 0x2a8434886030cc2 0x1fa45a8877f0fa6 0xa0c47343a59162) (w 0x18c387821100ae 0x1e6c394887c8dc7 0x1a442f583a50dc6 0x2d443bf87d31542)) (q (w 0x22c43f48b550f9e 0x118424543a58f6a 0x1c3e29285528dc7 0x129a1d2c3a50fd9) (w 0x15c4394c4ab16d2 0x22c60af818c8f6b 0x238a473c8eb04f5 0xbe45d148eb8b92))) (q (q (w 0x57c13b4aa185f6 0x2d5610c823c96a3 0x93a0e3c1c70289 0x4ec4c44b6984fa) (w 0xad41764ba384fa 0x2e9e05d8892974b 0x19e25d4c8a104bd 0x2054009800d002e)) (q (w 0x2eb60f285289757 0x2ebe09d82270499 0x512446c57f1119 0x129c0e28bb1806e) (w 0x16c42b584a91767 0x2ed62e284f911c6 0x12ec25f81d902a5 0x2ee625186e6976f)))) (q (q (q (w 0x2c6a5ddc57f1175 0x228412e4b1b89a6 0x2ef643f888301a2 0xce0198029030d) (w 0x2482367c6cf0479 0x2e725dfc2d908d2 0x2be25cec11b023e 0x2e8c3a14af99106)) (q (w 0x2f0e35389b89783 0x2f16234887310fe 0x29ac1688aed0e3d 0x260a576c469018e) (w 0x2bb45e24bc78576 0x26c1bf4aed8eae 0x5644bb8945049e 0x4645358a6504e6))) (q (q (w 0x2f2613f82250ece 0x934567c13f159d 0x1d9c08c82e512ee 0xb3a5e5c27f044a) (w 0xdfc4a282a903fa 0x31c53280a90136 0x2cd43b58bc90e86 0x2f2613f8bcb14d6)) (q (w 0x2f2431d80d906fd 0x2f2c535822514ca 0x2b340754bc984fe 0xce0e08032959b) (w 0x2f2e46188891409 0x1d5c15d80eb0bf6 0x2f243b980a90e3e 0x15a430f4bcd818e))))) (q (q (q (q (w 0x1d5c3ad88d507ee 0x2e8c3a1842d03fa 0x1dac090811f023a 0x1dcc3bb857f0b96) (w 0xe4421887531792 0x28414e89ae91ab 0x128c0b1837f0352 0x1d8c53282730286)) (q (w 0x5ec17684d705a2 0x17fc30083450cbe 0x46408e806701de 0xaa4053811b0ece) (w 0x9fc5248225049e 0x2f345e080c7179a 0x1d6c5768776814f 0x1d7c0538753085e))) (q (q (w 0x642053cbcd11aa 0xc1c257437f8052 0x1dcc4a1877691ab 0x2f2453582a905a2) (w 0x7ec56e4aed814e 0x4645674add80c2 0x894576824d0ece 0x29c535827f03ce)) (q (w 0xa40c640a78ede 0x58c4f041198272 0x243e2e4890e8ecf 0x106a4f0c0e30851) (w 0x18407848cf919e 0x2bb627c8b28959f 0xc5a5e0c5c70edd 0x12a425384570286)))) (q (q (q (w 0x1dac25188e309f2 0x1d4c26b84d90ec6 0x2f042bd82830e86 0x2f263b784310ede) (w 0x1daa5e6c4310edd 0x135c26c876315da 0x2f241238bcd0ea6 0x2f042bd82830e86)) (q (w 0x29043ab4bc98ede 0x5ec31286010e3e 0x1d0c5e4811b023a 0x1dbc5e0857b0506) (w 0x19c21887528237 0x15ec14187430236 0x1c7a08dc76f1782 0x3ac3ab871f816a))) (q (q (w 0x34412f864b0c02 0x2f06217875a9483 0x3c25e4c93f0eed 0x1d5c32586010e3e) (w 0x29ba38fc75300ce 0x1c7c5e44bcd827e 0x47c08e875b085e 0x29c3a589070e86)) (q (w 0x1d2c08f811d1482 0x1daa38fc76f014e 0x12f4287876f0b8a 0x47449f86490d7e) (w 0x1d4a520c121023e 0x1d6c2178bc993c6 0x232438385c308d2 0x47449f864b0c9a))))))) (q (q (q (q (q (w 0x1dac08d875f023e 0x1d2c38f82d90b8a 0x46c3af8b5d014e 0x1ddc52087630ede) (w 0x290638f80a70e96 0x236617888d9168d 0x1d4c2e184691781 0x46c3af84d30a1e)) (q (w 0x2d1e38f85c50ed6 0x10bc5aec4a316ad 0x3445df4bc18e3e 0x1d7c5e0875b177f) (w 0x1d8c32589b30236 0x24fc3268707168e 0x1d2c16c811d023e 0x236208dca41014e))) (q (q (w 0x1dac08d874303fa 0xb6438f876f0b8a 0x46e3bb80a70e96 0x16fa38fca710979) (w 0x15fc49f82d912d2 0x29c3a5811f023a 0xc5a3b1c11b0ee6 0x29c60168a41872e)) (q (w 0x164c0f88a250ed5 0x1d4c46c89e3091a 0x143416c857f085e 0x222408d87730ec6) (w 0x24fc32588c90c8a 0x47c053874b0eee 0x10b43af4763823a 0x2a44fe47638ec6)))) (q (q (q (w 0x47c1fb856891b3 0x1dcc2bf87570242 0x34412f86450236 0x29c3a587630eb6) (w 0x29e3bb811f023a 0x46e2bf84690b79 0x10a2053c0a70edd 0xedc19b411f818e)) (q (w 0x1d1a2b4c4cb0243 0x1d1a3b1c0a7173a 0x225a512c0a713ea 0x3d43bb4b478b92) (w 0x2f06140857a973b 0x27d431f89050815 0x29c3a383f70176 0xc1c5954bcf8eae))) (q (q (w 0x1be42f5876297a3 0x1ddc15a857f0b2e 0x29c3a385c50ee6 0x18dc4418b9c8ec7) (w 0x15ec14089f50e96 0x29c3a3811d0ec6 0x1d2e05d8a22823b 0x2f3c3ad842f0ea6)) (q (w 0x18fc30080a70e8e 0x1d1c4fa811d0e86 0x1d7a053c757014e 0x1d6c216842f1792) (w 0x2324053876b179e 0x28943ab40a78c7e 0xecc29540a7814e 0xc5a08ec5530ab6))))) (q (q (q (q (w 0xf9c2ad4743806e 0x29c3b7474789fe 0x128617e84a0814f 0x2992319c2fd0c65) (w 0x13742fb475384fe 0x1d5e0fc8a568bef 0xea61e3846f0751 0x1d6e3c9806f0e35)) (q (w 0x1d7e3c9806b0fdd 0x2c605380b11521 0x10223b1c01715c9 0x29c2e8476b9276) (w 0x1404107855a8ba3 0x14064798240841f 0x1dbe2d982a90816 0x2ea23b9c3970b71))) (q (q (w 0x2d223bbc88310fe 0x19c18f80ed1132 0xe543a149f581a2 0x107252bc4a9144b) (w 0x299618f83ff0196 0x2a462b085670989 0xa2e145828d04b5 0x744146ca4f0979)) (q (w 0xc7c25d4a4f83a6 0x2e7606880ec95cb 0x143c20e80410981 0x18b42ef84a10642) (w 0x21fc2b183a906d6 0x11ca250c0a71216 0x1072239c6290d42 0x17442044629863e)))) (q (q (q (w 0x34c111825e8d43 0x230c51684089753 0x9c4b74bc99112 0x230c20584090b2e) (w 0x4ca4b7c0a71112 0x76429f4bcf835a 0x157c59d4bd3839e 0x14fc0d985f69677)) (q (w 0x22f44914bd58a72 0x2da61128b6897af 0x170a5ecc2b90b2d 0x11b42de48df91be) (w 0x4540864bdb8b0a 0x11b423788e897bb 0x87443d4bdf814e 0x26d605389b490f7))) (q (w 0x1fda36ec0a70db9 0x29c44247f7814e 0x160538004910b 0x177a3e8c0a70fa1) (w 0x29c50445df814e 0x177605385dc9413 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,80273342496796),(25,57128534157826009028796549),(34,84929621543246900267909127),(50,4169450589554852831249),(64,4746623651983288989274405549965447),(68,1121527164602957921),(74,1270046982634954773),(76,186922681163795),(81,100067639189659),(83,35),(88,1823994134915096582),(98,1927609364018274324),(107,212945636025510543657585917956),(109,136353871487108),(112,1117010917370028164),(122,1396185707164639270),(124,999901933895573646),(125,229253879316500),(127,10478115467769986367508),(130,103374594950228148538884118),(131,1387155418031472676),(132,2793753),(140,6789217063577542893701),(141,14093884498193632993367),(142,9445818463007295275182),(143,999917328870719511),(144,1076477972109123718),(152,1315075283132653572),(153,1315079681447600132),(160,1121527164602957950),(162,810742502202318980),(169,10846928735012546469894),(170,10847144907794660253702),(171,10847144912193109417990),(180,819750800968704134),(181,1035927981531660455),(182,1035923583082487942),(183,1035927981531652230),(192,1062973768753029287),(194,229253879201812),(203,2810165),(204,14794766160564486242338),(215,1711543788650332205),(225,9445872477612233072813),(227,810740302977540228),(235,1396146124410445839),(239,128452426897000134244352014),(243,828762948898250902),(263,9445872508950126370961),(280,837769598330101906),(282,1878069768117198868),(284,18135842874291025357209612),(305,2109625640725028670359478737354774),(325,1396149423549374502),(326,886458763938104537795170590758),(330,155039394127890),(337,131957435981998),(338,124258908332187),(353,2515281252579394438835855339831324),(357,16912982196),(358,16912982191),(359,32988570238996),(368,14757962747159199006766),(378,80273342496835),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(391,1459208065542299652),(395,112163609419908),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(418,3481897),(428,1540278906014556182),(437,15053020595190753755202),(439,923326993851793540),(442,932334193106534532),(445,986377388634980484),(447,6789194545579271823493),(454,15385070990219155111948),(456,140754199961781),(457,186926976639044),(462,130304812990644),(464,108211847831768195333365839),(466,1491011),(468,15237582624165011775561),(470,3136252753249948565516),(471,12654961887705280823366),(494,2271892346101135253292025345753104),(505,1720444882952634419),(515,119861130453138),(519,25692699239116720285319180),(528,1265544484197122068),(542,1531276106215890964),(544,1585320401255923739),(545,3449173),(546,15385134048311459332122),(552,14610298719827390726178),(553,69827377463351),(557,16913268957),(559,855785096552431639),(569,311992929976338370547801489474),(570,311992929939422362203222278210),(575,136354408882380),(576,3837138962656239206408),(592,37726427264749282499526175994953913115166671781892),(610,4612235504316674703380),(611,131404995559591),(633,1639378441600868396),(634,1639371844329504812),(635,1639378441399271468),(640,1535760461839237140),(641,279253416017051656),(644,22884286472),(645,1135039063399170220),(654,7379269648765816537155),(655,13503521126143398363182),(660,131957436039342),(661,131407076245678),(677,855785096552300595),(692,69823804974946436332699782),(711,138555311210682),(719,963862685744357416),(720,8389615700),(744,22972247214609227875139588),(745,833265998501306502),(746,1771072099553976156168),(747,23689592840),(748,21542740048),(749,14352044302795457003554),(750,1823994134176776196),(751,1842008532686258180),(752,7748447747163028619411),(753,2810153),(754,9335174030111373131952),(755,153935184723973),(756,3579060210201847570461),(757,3547445),(758,1139542110049312935),(759,562996686222671901),(763,37480722203628425615786028),(766,279256165802983460),(768,3514649),(769,3547417),(772,3318043),(774,3514653),(775,3547421),(777,3252517),(779,3350821),(780,3252519),(784,562997787881807901),(785,19931496456),(787,391859901523484701),(788,12618036865013211799574),(789,1400667318371532822),(790,14942340130748496445506),(791,14905446625006743552034),(792,15089914065743839068194),(793,27381252195),(796,9298019301845659697300),(797,828761849185075333),(800,1265559329550417942),(801,141304157438065),(803,3449143),(806,3547447),(807,391859901523484692),(808,108202698242201285109932073),(809,3837202016899514548232),(810,80273342496875),(816,3547457),(817,33853944681730844303654916),(818,26297162157928486757777430),(819,756685010740740136),(821,15200585535083281694728),(823,828762948696006679),(824,180875367694404),(825,3514697),(826,4612235505416387600413),(827,900800198816596040),(828,80273342496852),(829,1531393203801333789),(830,1134987379439861884),(831,80273342496894),(832,1080944183911415920),(833,963850593599782998),(834,25502392427),(836,12581188425508195205168),(837,3481929),(839,129206979018903),(841,423386199433068564),(843,3449175),(845,1535796200598241340),(847,819735405523927094),(848,6896229739834029990283358484086788),(850,1035908187637710950),(855,70730683699002957085638806),(856,1008886589873487968),(858,810728206269186100),(859,16911933493),(860,14056914437307206746182),(862,3449191),(863,3481959),(870,4169401049959085973524),(871,419245489656327939787882393938688118669316),(877,3481969),(878,51177427936563469212387987541813526534),(881,193529012559952),(882,136354073264332),(883,1040455772025577641),(884,132506319429833),(885,1724912745834758166),(886,77380587593326034649776297),(888,4169292949822187552788),(889,828761848581095571),(893,1387177962851704882),(894,8486403092793753395252),(903,9445818463005751771311),(904,109960826789897),(911,314470019275912684102266372134),(916,1017921280006226052),(917,8855473082259450224692),(929,112163609419941),(931,9445872508951267483824),(933,1261054629807300649),(935,12080619581),(937,1121500773102297223),(939,8389533741),(941,1117003217700716560),(943,9150490364358582894632),(945,8634058124478226407589),(947,130857387352239),(949,31435207625812043975131144),(951,5192923331761277002917761473871892),(953,9445872497405053149372),(955,15237433991081509568534),(960,38386863152510234679238678),(974,1071983720075288745),(986,950367285595668612),(987,846777897163571333),(1000,262468981064678267941168398340),(1002,99136086640987943144554504),(1004,436895898468384797),(1006,46733807820822),(1008,46733807747080),(1010,46733807820808),(1011,124825649627337670324174870),(1013,15384967400829514850324),(1015,136349240836228),(1017,562996686692458516),(1019,2150190453584585897409895756611588),(1074,12618036868861838114889),(1075,16643498037),(1076,18858385488),(1077,2892057),(1078,18858385502),(1079,855785096552554646),(1080,1720444885033271358),(1081,1540282755446382614),(1082,14021056788619290386500),(1083,4685909895568832315412),(1084,423386198426435592),(1085,1387155418501308469),(1086,1387155418501275701),(1087,3383639),(1088,2810185),(1089,3383607),(1090,1751936540138848260),(1091,382840056878374934),(1092,3416445),(1093,4612194978516762697788),(1094,572025879401341022),(1095,124258572869796),(1096,130857387319462),(1097,153937466810388),(1098,14093884496544566927422),(1099,1153060609606951132),(1100,2810137),(1101,1265563178176757782),(1102,572008833413939222),(1103,12655038443398636167190),(1104,1540282755446104086),(1105,186922815889428),(1106,3383679),(1107,3137917),(1108,1387141674136125469),(1109,169330361147421),(1110,1067452076055724084),(1111,130300450308180),(1112,8523224525001905701000),(1113,2531613),(1114,2793793),(1115,15168282788),(1116,436900846740586518),(1117,572024230268117086),(1118,210562987049040),(1119,3449141),(1120,12654934865557425012774),(1121,3416405),(1122,2892117),(1123,139104396001476),(1124,3514721),(1125,21542740062),(1126,127008627089607),(1127,115465033918161135642271766),(1128,10920940906132697063462),(1129,1720444885033271351),(1130,15839035461),(1131,314470925933311840535187865622),(1132,8338666993577611968597),(1133,3449113),(1134,1387155418165714980),(1135,314470926191642825358326612016),(1136,279807698323500495343442247728),(1137,1153060609002799292),(1138,828762946816958503),(1139,11806740463773598007344),(1140,2150158270771006118241827568320546),(1141,1139543211977179324),(1142,3416373),(1143,9445872508950931939516),(1144,186922815889437),(1145,2793781),(1146,2109625640725028683870277619466262),(1147,4686035991410395021332),(1148,1071983718196240553),(1149,7010591510958125162646),(1150,3137857),(1151,25703202864),(1152,20737130544),(1153,436895898468384788),(1154,3514709),(1155,140754199945385),(1156,101166412488840),(1157,3383655),(1158,1720444883154198590),(1159,1139543212849635536),(1160,950360688727212182),(1161,9335052421375286984858),(1162,138546787295253),(1163,13577880128860883583024),(1164,131407076188334),(1165,8892159400978538594440),(1166,9445872508950126370985),(1167,4686036006804967112752),(1168,115465033918152339079282710),(1169,14093884496544566927454),(1170,12080291861),(1171,3137895),(1172,571990141716283430),(1173,3121461),(1174,563017027187785757),(1175,169882936098876),(1176,77682782141239542809231536),(1177,117653516050487),(1178,2629913),(1179,136905372737720),(1180,15503769766),(1181,12581147876616525348872),(1182,8855455092055700259016),(1183,1396185707164614694),(1184,3121473),(1185,69827377479740),(1186,1121499673590669445),(1187,2629929),(1188,636377351706853698213279768712),(1189,1017933926403367090),(1190,4612235486722340978717),(1191,1121499673590669476),(1192,1387154318989631508),(1193,67102209108169743096004750),(1194,12544803873803939233812),(1195,15839543333),(1196,175930249445405),(1197,3137879),(1198,1724930340168548422),(1199,153936526999557),(1200,3449161),(1201,13023869734385554604100),(1202,3837359660480806305800),(1203,31435650401713008532832264),(1204,3137847),(1205,38387896201690914952200230),(1206,14647012062339642089476),(1207,567611759686275936993954489629772188106758),(1208,153936527269893),(1209,9298240005718211657924),(1210,76171182140342292813521032),(1211,9335106447525834768546),(1212,3449129),(1213,846777897297813668),(1214,1481731012152557588),(1215,572010484829167686),(1216,229256563998780),(1217,563017030140936252),(1218,563017030140821564),(1219,1720444884831576111),(1220,828762948898160788),(1221,12618144956902162448454),(1222,12581147889262586806310),(1223,2793801),(1224,15034024023),(1225,6510272585),(1226,1860056471401062438),(1227,139103389196484),(1228,139103389196452),(1229,900799097895395409),(1230,18858098736),(1231,138550679412790),(1232,1062957276078612647),(1233,1396149973036736550),(1234,129757540163753),(1235,572024229395677246),(1236,896317493198864519),(1237,314470925933343368481358725158),(1238,70728949673533180319285396),(1239,1126024165750956215),(1240,3121495),(1241,3514711),(1242,314470321470415540720478142508),(1243,262470492037476336092465086468),(1244,193522570109015),(1245,8633900483645847994530),(1246,27649646686),(1247,12654934849062871531528),(1248,46734747287572),(1249,382851051860394013),(1250,83018832822292),(1251,1139534965237235890),(1252,1531270608053510173),(1253,153935319212039),(1254,15167946821),(1255,208915733127228),(1256,1585329197751713865),(1257,563009333559427132),(1258,23689936956),(1259,53332622688316),(1260,1017933926738911410),(1261,6641264763533754155060),(1262,68727664525341),(1263,279256165802983444),(1264,999917328870719671),(1265,193521630584905),(1266,123314603042287727034376258),(1267,127008760193063),(1268,279807698323500495343442067494),(1269,15200626083974682902576),(1270,563017030878871612),(1271,3800421139085892173844),(1272,563017030878797872),(1273,154487088627732),(1274,31133049957880832020783124),(1275,13208422760010325221446),(1276,1040432681274720431),(1277,846777897163235461),(1278,8338666980383270805524),(1279,1153060609606951100),(1280,1080990362929848404),(1281,186925231808532),(1282,14021056788617746677780),(1283,1022420481855627428),(1284,1787965337157812228),(1285,176477321183252),(1286,153933574111237),(1287,25692625474663923759349768),(1288,27917451272),(1289,1022418282630906004),(1290,15348186522466875359270),(1291,108202919607636519171989542),(1292,8389304373),(1293,572017632124321840),(1294,5132071146352543551689834926194838),(1295,53332622344200),(1296,131951059410985),(1297,153936527171604),(1298,121509458256037),(1299,819754093932625941),(1300,53331682820104),(1301,1017928977191755954),(1302,1711436586065436741),(1303,277331515939624790701357154348),(1304,100061262823445),(1305,1080961229026295973),(1306,3547433),(1307,1950092727203282982),(1308,15167168549),(1309,117653516034101),(1310,70730683680981960566825122),(1311,12101573072442572193833),(1312,130305551278212),(1313,208923115102330),(1314,846777897297813677),(1315,4686035992510107975709),(1316,1121496924677243028),(1317,130870057179807956064346120),(1318,810740300292726824),(1319,886458763716739078921877053478),(1320,1855551773201834004),(1321,12101532526851584983081),(1322,14610298737421724516418),(1323,1062973771706073285),(1324,1878069769795043388),(1325,3023201),(1326,1157562001888608368),(1327,10000416903),(1328,1220743),(1329,109955995115573),(1330,1540287703248609299),(1331,2531609),(1332,20736802824),(1333,1121500773102297238),(1334,109956867620885),(1335,139103388934308),(1336,130305551278217),(1337,1069618581506773910340428619824),(1338,15973802182),(1339,1720444885033402430),(1340,138551887462461),(1341,138004548583588),(1342,175929444237353),(1343,1657386792460812336),(1344,3023129),(1345,572025878663118910),(1346,69825498669118),(1347,1396149973036482579),(1348,170428463505427),(1349,193522570109019),(1350,1396161518378606614),(1351,1153060607593251003),(1352,562996686692442132),(1353,14094708658021262041135),(1354,119860593524862),(1355,13577871053491706593360),(1356,193521630584909),(1357,153936527171606),(1358,25502392379),(1359,153937332477957),(1360,188022998622275),(1361,13208945174268498165798),(1362,210015244607582),(1363,12101532530700077023273),(1364,14094897809210108289103),(1365,175930384293947),(1366,108312969494662),(1367,89464347758918367367462917),(1368,114861382656092463298084908),(1369,10367538570177045381128),(1370,3837138962656104972296),(1371,14094897809208564785231),(1372,968378385771675814),(1373,1720444884026376251),(1374,579421832775745762476176982148),(1375,15053047628335000698926),(1376,14905446625006944854050),(1377,1085494518957400239),(1378,981902380337037398),(1379,208919893893245),(1380,29058646076),(1381,108202698242201285109817351),(1382,34088887173140),(1383,153934379515921),(1384,21542109192),(1385,1589840494832894014),(1386,238049972002821),(1387,89464348038150891455676424),(1388,15348159500319019548710),(1389,1153060609002537147),(1390,34087612088337),(1391,5192923331761462141452026243301538),(1392,12101951378659562012680),(1393,572025878663118908),(1394,108202919607636519910301769),(1395,2941239),(1396,122408425186410819356295234),(1397,119688342092277903713206338),(1398,139104396042404),(1399,1878047779361161236),(1400,436900846270316552),(1401,279256165937201174),(1402,25568968752),(1403,8523413684433464918150),(1404,20871364656),(1405,31435871618512959398289416),(1406,194069507227668),(1407,436900846606368788),(1408,229253879316509),(1409,1860056473280561214),(1410,1720444885033402462),(1411,131957436063918),(1412,186922681647133),(1413,12101960372664677203976),(1414,1396172513025081391),(1415,3456759802610970293228846808983953707645419524),(1416,1711436586065690677),(1417,9335178533710866424028),(1418,1544804499364626494),(1419,1540298698834763798),(1420,210565000568892),(1421,13208377720165357969481),(1422,14093884491596093440062),(1423,24763965520),(1424,4169459613798484279344),(1425,4612122919274128310294),(1426,882806694182420628),(1427,132506319233197),(1428,15839584420),(1429,15839584452),(1430,15503753325),(1431,15503040581),(1432,15503507527),(1433,127006882062471),(1434,139104932995256),(1435,1035923583082487959),(1436,136905171460193),(1437,14093884491595489370191),(1438,1279107510351142932),(1439,1035925232349929606),(1440,314470925933311842184455307286),(1441,53332421566486),(1442,208928685137965),(1443,1139548160853287132),(1444,1540278906820018231),(1445,137454457340082),(1446,1387141674270367764),(1447,124258304163973),(1448,8523224525002509721750),(1449,69827377422365),(1450,1387207095547764756),(1451,77682819084261786960437417),(1452,186922681532445),(1453,12655038445049581330454),(1454,77682819084264535739506857),(1455,25692699239116721896177684),(1456,186922681524277),(1457,76473450434700800018350225),(1458,1071983720075485385),(1459,11363577188362316300317),(1460,846777347407683732),(1461,29058629680),(1462,194069507112989),(1463,2213848007115133894676),(1464,36875853429412795251048468),(1465,4685855838077974929437),(1466,4611965271844411818006),(1467,9224412488229828575378),(1468,1544804499565822007),(1469,139104396001444),(1470,1017925679394881668),(1471,127006881923183),(1472,257517825333530544712203034632),(1473,1396185707164614678),(1474,1396185707164639254),(1475,1062973769558466741),(1476,153936527015953),(1477,1616862088905768998),(1478,1720444884026638391),(1479,15503753380),(1480,1544767661094092820),(1481,279252317310787604),(1482,1396185709312139317),(1483,13577312605488242302993),(1484,1135039063399170237),(1485,13577312605488242360361),(1486,1261055728110698504),(1487,999887088542466111),(1488,4685968444013859700798),(1489,100617462030484),(1490,175930249560117),(1491,1261055730124251189),(1492,1396163716931960851),(1493,119860593524820),(1494,131957436039345),(1495,846779546632364201),(1496,887308094182588581),(1497,8707881120222623891621),(1498,9335174030110164943016),(1499,7261830578286269596025549368918022),(1500,127006882062505),(1501,572025879535558750),(1502,1860038328989499447),(1503,14094852773212156780599),(1504,140754199961769),(1505,226507918942295),(1506,572010484829167638),(1507,563017030140936221),(1508,15385147574503101579341),(1509,1878069769794977812),(1510,139103388999853),(1511,1315079681783144452),(1512,15839584325),(1513,13577312602188096593959),(1514,61147003104704681136571173945312116802),(1515,38387896287281850679541840),(1516,208915598884909),(1517,1720444884026613847),(1518,8302034716959037333646),(1519,2576128491667288936085707345477676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611072,get4 s2611072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c2317c0a70c5d 0x29c2284631814e 0x176e05385da88a3 0x35a0ccc0a70331) (w 0x29c47440d7814e 0x2b060538ac091d3 0x25b2161c0a70585 0x29c587496d814e)) (q (w 0x29e05386ce961f 0x1b3e40d85c5102d 0x5525f0c5c51781 0x18ba5f1c5dd0c36) (w 0xc8c25f4be58bba 0x2fa6448827697cf 0x1e725f5c0bb13bd 0x14ac2aa479d8946))) (q (q (w 0x2b26564870697db 0x1a603488850be1 0x17c609885dd0c29 0x54a5f7cbc10f95) (w 0x14fa0a9c4510c32 0x11a443b4bf187aa 0x2fd6068869297e7 0x5c00680130d61)) (q (w 0x177c1b54bf79066 0xbcc1698ac097f3 0x159425e4bfb85da 0x19345fec90b04be) (w 0x300627c855a97ff 0x11623b9c3950ee5 0x300e2d985b90b12 0x30160c7802b0311)))) (q (q (q (w 0x1cba603c56f0b61 0x302e05d8c098166 0xb2251ec1251479 0xb82606c19b034a) (w 0x9f44bd42e18332 0x58419a84cc981f 0x119c2318a549823 0x30560e9851e9827)) (q (w 0x9e413a81591375 0xacc5b349bb8502 0x305e1848bf896cf 0x306610d80d104b9) (w 0x306e27284eb0b65 0x129c60ec7430951 0xdce27484e506e6 0x132a60fc14709a1))) (q (q (w 0x12c19b4c21828e 0x132c02a84c88097 0x309627484e71847 0x5e2613c57f1129) (w 0x30a627484e512ae 0x3b2615c0bb01d9 0x13c44744c2d8c06 0x30c62b28ae4985f)) (q (w 0x2cde1398b3704e9 0xdca619c31f0695 0x3443bb4c35885e 0x30e6068841e986f) (w 0xc5a61dc06102f9 0x2ec42534c3d806a 0x13940d08c3f8952 0x11642db4c4189d2))))) (q (q (q (q (w 0x172c1f785508b6f 0x139446a4c439066 0x11a4068889c91ab 0x11a45ad841e913b) (w 0x13a427289a4988b 0x20cc044884e934b 0x2d22623c4e909ce 0x10c419b4c49951a)) (q (w 0x30942648c4b885a 0x13a41bc84e7109e 0x153c1b04379988e 0x89434782768a9f) (w 0x213c21883728d1f 0x313661a8824988f 0x313e41981f1113a 0x314615582b10c61))) (q (q (w 0x31c13c82d110ed 0x11a43d580bb0d26 0xdcc21788250d1e 0x1f1414088151066) (w 0x213c42b8c47189e 0x311e13f8c4090ef 0x194a627ca0915d5 0x1f140a582d900ce)) (q (w 0xfb440184d7188e 0x139427385790aa2 0x1e3c1bc883f03e2 0x69c0d082150426) (w 0x1a3c50c87aa988f 0x22742e287c510a6 0xfb440a88250aa2 0x13942738373085e)))) (q (q (q (w 0x68410a821303e2 0x310c43b8c47034e 0x85410984e509ce 0x21de0d381a110ee) (w 0x310e15782b911d1 0x9ea43bc877109d 0x215a623c2d1018e 0x2444214487790ee)) (q (w 0x19c0bf491181c6 0x117e168845e98a7 0x21dc27484e50301 0x315628988e88303) (w 0xfbc41988d51205 0x139427385510786 0x8cc0a282150426 0x21dc0d3816d000e))) (q (q (w 0x2ec0d0818106f2 0x171450c885291ab 0x60410a884f11aa 0x101a0d0c1a70342) (w 0x1eac1128577186a 0x13a41be84eb0342 0x6040b5816d001e 0x213c1bc8877034e)) (q (w 0x1394254416b902a 0xa04620418189d2 0x30940b441a18722 0x10bc41243798996) (w 0x200c28785c308d2 0x13a404489e3107e 0x139c0b585531096 0x10b4412480389ca)))))) (q (q (q (q (q (w 0x205439c80b51126 0x236c46488031066 0x195c32d865f114a 0xb6460d82a905da) (w 0x214c42b81a10f8a 0x69c27383788e73 0xb6442b437989d2 0x200c5f588149007)) (q (w 0x1eac15a87c50436 0x1ce60d087390506 0xbc432d89791851 0x20fc0a584d503fa) (w 0x200c39c878f06f2 0x139c0b585531096 0x15ec0d087c509ca 0x15744858ae48343))) (q (q (w 0x134c2458bd70d4e 0xde6234850f07aa 0x2d6c45086eb0b85 0x1ce623480d105b2) (w 0x101c00789a502d9 0x13ac112868f0aee 0x20cc044837d034e 0x13a427381a10b8e)) (q (w 0x41c2b08922834f 0x1a4434385eb114a 0x604183812b081a 0x69c3d580bb094e) (w 0x1ce43e2881507ee 0x143c272841308d2 0x13a42738089107e 0x20cc42b85c51096)))) (q (q (q (w 0x15e462681a10b8e 0xd7449841818342 0x139c25383730862 0x6840b584e909ca) (w 0x12e44b5416b8302 0x11a45ad8c451142 0x60606882d90e72 0x6861ea84690909)) (q (w 0xbca0d3c0bb0fd5 0x86412d43739196 0x13964e585dc86fb 0x1baa273cad105e5) (w 0x344469889f1142 0x257449144e985b2 0x1a3e35e8ae489d7 0x248c27587010ac6))) (q (q (w 0x5fa275c31f0a1e 0x278a375c2f3128e 0x296c5f845d78bae 0x309c47e82ea8e73) (w 0x1eae02783388f1f 0x3aa3e2c4691871 0x88412d48038192 0x11ac28c85bc902b)) (q (w 0x20ce2ed86c6904b 0x2b0241fc7f7097d 0xf34246484b8bba 0x215e16a8aba90a7) (w 0x35a0ecc1d90c61 0x19c1a948778132 0x32c06785de913f 0x23562bf892291a7))))) (q (q (q (q (w 0x24c615c81f905d5 0x3da4a3c9e50915 0xf4082496b812e 0x2e8a082c0d1007e) (w 0xb5431749a58152 0x27dc44a49e585b6 0x30961fb8bc89837 0x12f2614c14704c1)) (q (w 0x143c4918c358aba 0x310601683169873 0x19ee2f588c30cf5 0x3b20b5c16b109d) (w 0x14fa427c059019e 0x10721d5c3ab0746 0x311646985df064e 0x5f2626c04302f5))) (q (q (w 0xb642df4c5783fa 0x5ec5e7817c98b3 0x316e05a8722979f 0x3176185831b17f1) (w 0x2c7262fc14911d1 0x2872630cc3911ca 0x59c2664a1d82d6 0x2abe00f8aae98c7)) (q (w 0x319609682b10481 0x1cca633c58506d5 0x177c3194c69817e 0x31ae27c84ae8c67) (w 0x3176184832118b9 0x5ea626c03f1899 0x313420e80410076 0xbe01781c68083)))) (q (q (q (w 0x71e09682bd0481 0x2a1a15ec56b094d 0x141c0a240d381a6 0x15060fe8540950f) (w 0x31363d388ad1655 0x2020d4c16b0351 0x5ac357408182d6 0x26b60b589ac8d5f)) (q (w 0x25ca4a4c16b1291 0x5ac4bb497382d6 0x360b5800c92ef 0x5a009c16b0025) (w 0x5ac56f401782d6 0x2af60b58abc95bf 0x26ea3b1c16b0ec5 0x5ac51e49bb82d6))) (q (q (w 0x28f61c1848c82d7 0x1ad2636c1bb09e9 0xe9c2394c6f801a 0xb5c3174473883a) (w 0x3400b869e98e3 0x1a8e0cc86a298e7 0x3400b80130d49 0x31de05a873298eb)) (q (w 0x31ba63cc0b50e81 0x12a2637c0170026 0x1c8a63dc13709fa 0x13f42574c7d817e) (w 0x2fc3a04c7f826e 0x3400b86669903 0x32161c485389907 0x1072643c2b50b35))))))) (q (q (q (q (q (q (w 0x4ec5924c89807e 0x322e15a8596964b 0x323615582b10c5d 0x1e92647c2bb0e45) (w 0xc8420e4c918176 0x49c09182509927 0x35606a8c9284a3 0x303a649c1f10321)) (q (w 0x4ec5c74c958276 0x81c10681a8992f 0xb9417181a89933 0x5c009801885c7) (w 0x7142dc4019801a 0x11162c084449937 0x31ca641c0131905 0x8945a84c9d8026))) (q (q (w 0x2d442b986e6993f 0x34c0ea81549943 0xa9c0d441559752 0x25dc17188fa9753) (w 0x32640c74ca3858e 0x329e2c581a8994b 0x1ac260bc30b182d 0x177a654c0d901be)) (q (w 0x26da655c0af0172 0x145c2df49b785ee 0x32be17288fa995b 0x1e72658c9771929) (w 0x3292659cbb90546 0x32845a8835b0456 0x2d443b24ca582be 0x13e415e4cb5824e)))) (q (q (q (w 0x20f265bc897057b 0x12f441e4cb99772 0x138426f814702be 0x272415f869a9977) (w 0x1d2452487708d37 0x3643f74a498246 0x10c43cf4cbd81be 0x15a62b484cc997f)) (q (w 0x1cf2660c2a30995 0x171c5e04cc3816a 0x14fa663c7b1198b 0x7b41514a5b94b6) (w 0x32845a8889104f2 0x23244dc4b5182be 0x26964d289249943 0xfdc57ecafd1371))) (q (q (w 0x15fc15d84c49993 0x25dc0ac8118898b 0x1dc41128cbd0f6e 0x332e1fb84c510be) (w 0xb8c50e88fb1751 0x303c0618135013a 0x8946658ca30f6e 0x1cf4262885f0ee2)) (q (w 0x21844d28ba307ee 0x9c401982e2826b 0x1cec28789e88067 0x13b40f8854d093e) (w 0x12bc1c881910956 0x1ede1fb84c50e6a 0x2d0442d85cb17dd 0x332441c84311012))))) (q (q (q (q (w 0x57c4bb87b7108a 0xcc139814702b2 0x251409c8029006a 0x95c5d1809b0186) (w 0x31c09a8225134a 0x2c06182508273 0x2f0209cc139002a 0x249c26047b78b96)) (q (w 0x1cec47dc50f184e 0x10c4396831f0f6e 0x131439a8bf30e66 0x305c2064a1d87ee) (w 0x130435d88c30196 0x143c067846d08de 0x216c18f88d71356 0x20e421887b71012))) (q (q (w 0xfdc3f888451992 0x51c0928cb1143a 0x29ac0f3827705a2 0x8944d28139193e) (w 0xcc0614139826a 0x251433f40338136 0x26c11282730066 0x173c18c854e8067)) (q (w 0x10c420e857b0322 0x27bc343880b10fe 0xd41fb88470816 0x92c4bb80c30052) (w 0x57c0ac809b018e 0x4e44d28ba30066 0x25140614033826a 0x4d45d1809b0066)))) (q (q (q (w 0x153e04d8a5e8067 0x153c019800b0185 0x18e2019cba30136 0x66231cc24f12ee) (w 0x157430384bd03a6 0x4042cb8a9d052a 0x183c48586f705de 0x1a4434389050cc2)) (q (w 0x1d0443188470816 0x24c0d582d107ee 0xc1417f84ac8f6f 0xdfc13b815d024a) (w 0x6a40e081cb0f6e 0xaa4125829712ee 0x49431c8147193e 0x89453581e704ee))) (q (q (w 0x4d409c8033192a 0x12c0c74033934a 0xedc0d4820d194a 0x224437381ed0546) (w 0x9dc115857304f2 0x131466387a48097 0x1c943d983f71992 0xce01987af134a)) (q (w 0x78c3af809b04f1 0x5c408c8189031a 0x4d60ac813b1746 0x4e61c885c710c5) (w 0xdb41f2833b06c1 0x25dc0e082170a16 0x5640af81911342 0x2c08c806d006a)))))) (q (q (q (q (q (w 0x14b4219854f0186 0x32541c8809b14ba 0x46609c8ba30276 0x49464a897710c5) (w 0x89408c81e704ee 0x325409a89768233 0x4d63b8885f100e 0x1eba09cc13714dd)) (q (w 0xcc0aec28104fa 0x11a45bc88728067 0x92e29184ca842f 0x103419dc1091125) (w 0x23045a4437f87ee 0xcee19d840a8a9f 0x1b9231cc3f71986 0x14942ab475f88f6))) (q (q (w 0x1ede4bb85af040e 0x21ca448ccc31381 0x228a460c46916b6 0x269632289a19186) (w 0xcc4d5c6390f91 0xea418d866a943b 0x27de28789f68cd7 0x6a252fc3f71121)) (q (w 0x25dc5d78a0714de 0x2de60c6819103c2 0x142a5d4c2d91599 0x2ebe25584a9072e) (w 0x304a5f7ca410951 0x19843704bf39412 0x16fc28684ca981f 0x68646281a0993f)))) (q (q (q (w 0x231609d890916f1 0x2426314895b1129 0xdfa4adcc2d0d39 0x29c42544b79816a) (w 0x128c64b857b1292 0x24dc2854a718276 0x12ac25481cb072e 0x30b609d8a1304aa)) (q (w 0x12ac25480351481 0x211447b88469483 0x1f32651c0a907ee 0x2a41fb87cb11ee) (w 0x63402b80ec91ef 0x1afc25f8147031b 0x2d2434e86990c06 0x328c18f88f701a2))) (q (q (w 0x23de054813b07ee 0x1e3c0a381f10311 0xb6406889a504c2 0x20143dc88091016) (w 0x24dc15488f70ffe 0x2a4520849f140e 0x171c538813b185a 0xcc20989070866)) (q (w 0x267444948f7943a 0xc9c0a88262933b 0x9742b085be84c7 0xb6c4384a71914a) (w 0x32c15788a512de 0x260c35486a7019e 0x15fc1fb84891172 0x414077496f88d2))))) (q (q (q (q (w 0x12a41888b98820b 0x328e1af8948985b 0x241c09d8b251426 0x30be2778c2e994b) (w 0x2a41fb833b0f7d 0x1f2c4b787cc9963 0x10c46528cb1074a 0x329405483f70676)) (q (w 0x25be50e88f70066 0x93405482a91751 0x1ac406882290de6 0x2ea609d87bf1076) (w 0x94459286f305fd 0x3444608740994b 0x1d42e84cb18e4e 0x230c081841100ee))) (q (q (w 0x1acc35480cf0c1e 0x1c3423489b91172 0x1de1d283f70f9a 0x22e45668461173d) (w 0x934154807701a2 0x24c114809d0136 0xfdc65880c3022e 0x10c45d48ca50152)) (q (w 0x2314035806d00de 0x23dc19e813b12de 0x1c92036ca1d0066 0x1b4019879916f2) (w 0x305c3268a8880ef 0xfdc31482630d3a 0x14a4264409381a2 0x2762b4833702b6)))) (q (q (q (w 0x305c65589a502a9 0x25cc1b6809d0072 0x24c3d389370946 0xc2452a836b0c32) (w 0x11bc2368077060e 0x5c420982d909d2 0x1e643cf87b1074a 0x1b43d787b30066)) (q (w 0xbc203bc4130866 0x10c43d74093981e 0x1eca03bc06d00ee 0x34403b87a5042e) (w 0xcc03687990f62 0x45e2e3857a80ef 0x1de03687af00ee 0x2ce4595850d152d))) (q (q (w 0x85e06888c082ab 0x1dc3d287b30f32 0x164a036c03300da 0xa0c4d540778dee) (w 0x9360fa82f08453 0x1b603680330451 0x8a606a8321137d 0x32ac1b5831b1701)) (q (w 0x25ca114c3f70452 0x1a2c1a84263862e 0xc6449c86fc8c33 0x21fc1308b49028e) (w 0x34434886870c9a 0xfdc49289c091ef 0x1b4019879901a2 0x1b61f087b68067)))))))) (q (q (q (q (q (q (q (w 0x92a3dbc44708b1 0x15ac2c581a902d6 0x1afc618825c82d7 0x18a434e86990c9a) (w 0x115422b8c6e92df 0x26e650c80329357 0x12a4dfc05b01d9 0x234c1b54a1d82be)) (q (w 0xb644d28c1894ab 0x15fc33a873c952f 0x4dc1af891a8ceb 0x19d4019491b98fe) (w 0xc4c257467590be 0x19d44304acd827a 0x2286450823c8ceb 0x1b625bcc46f182d))) (q (q (w 0x24144514b81917e 0x21f45d4c63f173f 0x30c60af85689833 0x2ee40298ca58946) (w 0x1fce05d87f2998f 0x1c02665c0bb0065 0xb8c4dd468f8d1e 0x306605d8c189377)) (q (w 0x1f9c0a385f90319 0x2114287831f1682 0x37c33e8ca5027a 0x10c440480bb01b2) (w 0x31c43184130502 0x23b45b3873e831b 0x86c16c825d0c8a 0xcc063818d0f96)))) (q (q (q (w 0x1574484418d90c6 0x1afc13c8ae505a2 0x18a45a08699028e 0x128234cc50f07ee) (w 0xd2c572805f079e 0x19b435d8687069e 0x11b460b81a7081a 0x143c05d83f708de)) (q (w 0x15845c844a1863e 0xfdc25084eb0832 0x54a250c31f0176 0x2294260889505b6) (w 0x305c20686871216 0xfdc275846f08da 0x242618f850f02e2 0x26cc2068b790831))) (q (q (w 0x2b9435d86c11186 0xaac484855d0b0a 0x32c06784a10562 0x2024287831f0d32) (w 0xa0450e8431108a 0x1dd41fb841304ae 0x218c0c680bb0fe2 0x2a5c3e5418d8066)) (q (w 0x218c42d80bb031a 0xcc33a85cb1372 0x2632250c5cd031b 0x299c0754699828e) (w 0x263605f8cc89213 0x2b964e488f316cd 0x246c4dd4b418436 0x9dc34c840c9237))))) (q (q (q (q (w 0x12bc2b9849f060e 0x2ea411e46998952 0x2ea60a3825e9723 0x329605d83f71389) (w 0xa043ba891b0b9d 0xcc2098433194a 0x6360c689b90942 0x6343e58b410e7d)) (q (w 0x6364dc83f70066 0x14e2250c83309e9 0x15741d744f5965e 0xebe275831f10ca) (w 0xc5a419c3db0919 0x2d0439e491b87ce 0x80427349b98f92 0xb9413d4ca580c6))) (q (q (w 0x2b4656882ec999b 0x19d2618c0df1861 0x1ee2667c18d1782 0x3ec3224cd18862) (w 0x3064310872699a7 0x30666678033056a 0x30645e0833b0f95 0x63401983f70176)) (q (w 0x4940c4418d8cea 0xd6c0c746758246 0x1efa0c7c15f0dce 0xc945fc435b99a2) (w 0xc645bf4c19864e 0x333e4c6873c96ff 0x1cf2668c20105e1 0x86c1fb8cd595ca)))) (q (q (q (w 0x8fc158813099af 0x334c12e4131847a 0x6a2669c21b07ee 0x3b2102c20b040a) (w 0x33c2fd86951912 0x32262ee89e48417 0xd3c1e7805f14a9 0x1034346868b0696)) (q (w 0x295606583f7182e 0x1a4a5f9ca9917e5 0x115c3724cd98176 0xb4c6384cdb88aa) (w 0x334e16c8cd298e3 0x154417183bf0221 0x337627c83e1123a 0x2d1c66fc56b16f5))) (q (q (w 0x2dae5b586e099c3 0x16241f083e70ec5 0x2d1c67086ed196e 0x282e50582f28ec7) (w 0x7407b8a090c09 0x183c07881030202 0x102c10e86910c06 0x297c06580cf19aa)) (q (w 0x2ec3f683f708da 0x218439e80330566 0x840db85f0996f 0x183c07882410206) (w 0x102c34886030bd6 0x32dc34980cb019e 0x2ec3f6817107ee 0x6de39e80330566)))))) (q (q (q (q (q (w 0x2e9a2f8c0bb17e9 0x2e9e10d8b6714ce 0x1a625fac33d0865 0x20bc34cc1370a0e) (w 0x31c20b8a1d1376 0xa043b083f70826 0x6dc2e382331922 0x270265bc033031a)) (q (w 0x8cc6488ce387ee 0xcc0c681b70b8e 0x31a40194cb7996e 0x33960db818d0b8e) (w 0x86c6728b930e65 0x32dc3df82d90066 0x6dc0c685c71076 0xb440a3871e9727))) (q (q (w 0x15cc24f827504ee 0x20bc09b850f14de 0x33640638a1d1376 0x1d8401984130502) (w 0x171c41d85c5106a 0x32de5c981b7031a 0x32dc3df85f10065 0x6340db85c71726)) (q (w 0xf542f487409727 0xcc05d8ce28bd3 0x26ec34c8846996f 0x32dc0638417143a) (w 0xa043bc841307ee 0x2e4c05d84690f9a 0x1a66019818d036e 0x1a645a0cb410e81)))) (q (q (q (w 0x2e4c23483f70066 0x28761408a1c8d33 0x3c265bc98d0e75 0xfdc57f49f393e6) (w 0x1a64672c0bb19b3 0xeba34cc0331726 0x2f043e043af8a1e 0x339e5f087269727)) (q (w 0x31ca674c41317e9 0x1d1c22a852100fe 0x8445b185e5011e 0x15c031870d022a) (w 0x305c1a5834f0786 0x82c07580cb082e 0x1efc07d85fb0cda 0x2e4c5e083a50f8e))) (q (q (w 0x1a640c681b707ee 0x11b423784611996 0x2edc2b28130811f 0x17c2ee86150c36) (w 0x17ac485868b069e 0x103434886870d1a 0x2f843f44131982e 0x33c098434b874a)) (q (w 0x23c18f89ef0196 0x332c019817107ee 0x11bc0c681b70696 0x332c0198a9708da) (w 0x2dc41858632811f 0x1cc207413196be 0x8441f780910682 0x15c031870d022a))))) (q (q (q (q (w 0x106439382b301e2 0x1efc07d85fb0d2a 0x17c41fb8bc10f8e 0x1a640db8033011e) (w 0x10c440240739996 0xd6c047cbe1106a 0x332c0198073152e 0x339a039c18d036e)) (q (w 0x1cc0c681b7131a 0x2f043e340918066 0x24634c81b70122 0x1cc04884690be1) (w 0x2f040db40738066 0x105c07540918d32 0x63452a841c831b 0x230c301887f0416))) (q (q (w 0xe941fb86910d0e 0x11bc1fb80910816 0x636665807308da 0xb4438681150221) (w 0x170c5cb847b077e 0x13240b0850d013a 0x106406383191272 0x21fc45286db10e6)) (q (w 0x128c45186870d1a 0xebc04887bf0f82 0x332c1fb8413031a 0x264c19e80730a5a) (w 0x1f9c2fc80ea80e7 0xd6a04ec0cf064e 0x2bf403981b70122 0xca039cccb07ee)))) (q (q (q (w 0x1ce0398ccb152e 0x1a640398bc10f99 0x2f041ad4091836e 0x6365d3874082c3) (w 0x1ce01980730122 0x2460918b7b0ed9 0x1efa1a0c6990af5 0x4ac4aa434b9782)) (q (w 0xed41d8849c88f7 0x106c0638c608bcb 0x17c643f890b114a 0x6861fb81a10815) (w 0x24e2090c12115ed 0x18ce294833703d6 0x21ca34cc6db17e1 0x51c49c487392b6))) (q (q (w 0x5ec5b1c3191327 0x18f443f83450832 0x256c314417b8c6e 0x2dc617b8c168c7b) (w 0x2220e3c1c70db9 0x25dc5224b938a1a 0x29ac0f38a4585c6 0x6a260bc27f176f)) (q (w 0x2a1c2554c618a4e 0x50c2554a87894e 0x1442664c738626 0xc4c09e8b8e80a3) (w 0x242c4528c389997 0x339e0f287669873 0x3002660ccc10999 0x4c33b4c0187d6))))))) (q (q (q (q (q (q (w 0x902675c017001a 0x134c4214ced94ce 0x33c6108855a99df 0x265a679c0c70225) (w 0x13fc2ad49978622 0x33d62908a9489ff 0x1cb420582b30a01 0x2d962908b6499ef)) (q (w 0x20ea67cc3f3047d 0x20ba67dc80b0862 0x2ec57f4cfd8862 0x16bc492876e99ff) (w 0x1ffa680c5b107ee 0x14942a84cfd99fa 0xfce47e83f29a07 0xd7447ec1bf0ab5))) (q (q (w 0x2cac682cc3f0952 0x10cc4238d078946 0x34262e284f90826 0x342668484311015) (w 0xfdc67fc46919fd 0x12a40958cf69a17 0x342c67e84a31a0e 0x171427c83f71a12)) (q (w 0x341c52b4cf78176 0x30fa52bc4a31656 0x1c742b583ed041e 0x83e2e284f90b66) (w 0x12f41ae850d0aa1 0x5cc0ba8565095e 0x169c680823d0256 0x2b3c078820f0552)))) (q (q (q (w 0x1a442f5860309f2 0xfdc20586871216 0x104c2418433176a 0x83e1fb8cff0b8a) (w 0xba267ecd05094d 0xaa436e81f305b6 0x20c467e856b13fe 0x171427c84310fb6)) (q (w 0x2f7438842e998ca 0x73429583bf018e 0x154407580f101e6 0x123c1598101038e) (w 0x1f3c3fe872d092a 0x213c67d82e91002 0x180c2f5860f041e 0xfdc20586910cc2))) (q (q (w 0x171427c8bb514ae 0x1eca079c92519ee 0x24943d283f715fa 0x3ce079879f0862) (w 0x83e61f88fd0951 0x1ebc174cccf10c1 0x30fc0df84a88dbb 0xa5c1448b3691fb)) (q (w 0x128c4ff81c10592 0x79447e856b0ae6 0x20dc60083eb0aa2 0x3cc36e880709f2) (w 0x3cc3d783f71372 0x1b760a38b7e8513 0x1724174c2e9106d 0x3ce07987af0512))))) (q (q (q (q (w 0x230c354859f0911 0x1e2405d840b0513 0x1e4c3c1877b0862 0x3ce1fb841301e6) (w 0x15ac2c58ac30351 0x10640678b788b3f 0x26e662e83f7083a 0x129c25487730e85)) (q (w 0x13e42e289ff0ad6 0x2de62418432966f 0xb400683bf0115 0x4ac25783170062) (w 0x156c3b781c10426 0x125c4928c0d0aa2 0x10cc22b8455092a 0x171427c83f70826))) (q (q (w 0x22e5da8b370b4e 0xb8c0884213867a 0x18f41df81c1018e 0x19c49285510ab6) (w 0x26ac24a8497091e 0xcf41fb84130866 0x1e9c14287490b8a 0x15ec52b8b370426)) (q (w 0x3cc19e84f9176a 0x22c3bd42138b8a 0x22e079833d0426 0x22c109c2e90f5d) (w 0x17ac4ab824085d3 0x2fc159840b0d22 0xfdc4ff856b0e7a 0x20fa4abc5c909f2)))) (q (q (q (w 0x2ca442184d7063e 0x4ac096812f1216 0x87c10e876f0d0e 0x33542d3840b0aca) (w 0x13e43f6884d07ee 0x12a22d3c9570b92 0x15ac2c582c9038a 0x172427c85a7112e)) (q (w 0x1ebc39e80bf12ae 0x3cc045879305d2 0x3ce17186ae8117 0x2fca0e2c0611569) (w 0x32c30186a9153e 0x270434888c3019e 0x1fd442a83f70816 0x22c67d885d19ca))) (q (q (w 0x169e1fb8a0a85d3 0xba63cb80bb05d1 0x20d23b7c62d13c9 0x2a7c644483f8862) (w 0x180c33081fd05e2 0x33c02c887292af 0x2dfe10f8b909357 0x10c42d382b30e65)) (q (w 0x20fe664883f03fa 0x20140fe8a630b4d 0x20fe04582e9107e 0x1e0c5eec4310f11) (w 0x24941748cc9107e 0x7f42878a1a85d3 0x251e3188946907f 0x2e6c29d83850bed)))))) (q (q (q (q (q (w 0x143c59c87c097e7 0xba43d94c898a1a 0x335621887a4999f 0x20fa672c05901dd) (w 0x13540ab483f85b2 0x27940da817702fe 0xbcc2ee82db0c36 0x189406780e905e2)) (q (w 0x2bc05c8bc50cbe 0x33240fe8ca1113a 0x33543d6879b0f52 0x1dec045879f199e) (w 0x19c578415785d2 0x186e003812085d3 0x69a44ec21d11d1 0x2ad42fd812b139a))) (q (q (w 0x7f426c82b301e2 0x2ec251874100ce 0x23b40e349cd90ba 0x3c406781490bf6) (w 0x7f4033863d0de2 0x1fd41fb87410566 0x21744e6884710aa 0xba20e3c7971902)) (q (w 0x31945f949cd87aa 0x1a4434685eb0db6 0x11b44518bf383fa 0x20bc28783af08de) (w 0x33360b18ccc9903 0x9ec29380df0c65 0x18ce0b182e50ece 0x1c667c317150d)))) (q (q (q (w 0x139e03384e699ab 0x19c07889a10bf5 0x1a443018a229343 0x13240b3833699ef) (w 0x333a67dc5290996 0x33ec1bb84070012 0x141460682c9135e 0x128c2d885b50a0e)) (q (w 0x141c64d8a6e8593 0x29560678a549937 0x16ec1754cfb88da 0x7f43488bf30cc2) (w 0x340605d89a099ff 0x2143078b3d0219 0x123c4518c830d22 0x21608a845508ae))) (q (q (w 0x15bc2c586330351 0x43625182c91936 0x1c2408689c50109 0xacc5d38ca50efa) (w 0xfdc2098ce90e46 0x34043c88745067a 0x11b452a89ee810b 0xc7c26983af08de)) (q (w 0x1e341fb80850f16 0x71c68087910efe 0x20ea042cd0118fa 0x171c2c88a5d0bd2) (w 0x171c65b8834821b 0x23a20e3c085021a 0xea4632830917b6 0xb6c2f587eb114a))))) (q (q (q (q (w 0x1b8436b86d505aa 0x7f426c853f11be 0x4ac0bd82408593 0x128c18383470956) (w 0x2fcc37f8bda82f7 0xf1c0bd840d0fd6 0xfdc26c85910592 0x14ec5c0824082f7)) (q (w 0x2cac25584ed0256 0x11b45f9840d060e 0x1ccc159817b08de 0x1f6c0fe84d90b22) (w 0xfdc0d084a31062 0x230c23d817882f7 0xb2634e8695146a 0x1ccc1598cff1145))) (q (q (w 0x51c164841908da 0x145426484cb0632 0x1644251817b0a1a 0x6843ed81fd09b2) (w 0x32041fb85c7021a 0x16441fb81a10fb6 0x43626c810d0b8e 0xf1c1d4851513d5)) (q (w 0x71c05d810c82f7 0x7d4646410d810a 0x1e244c687228343 0x43404287970b8e) (w 0x22c0ab87b3010b 0x2ad451c87e0821b 0x128c3bd87ad03fa 0x1dec3d684d900ce)))) (q (q (q (w 0x18f20e3c925010a 0x1ea41fb806714aa 0x1e9c3d684d90f36 0x11b4492833d0dfa) (w 0x5ec0e387a7075e 0x1dec26c81fd021a 0xfdc0ab80850f5a 0x270c39e40858116)) (q (w 0x1e4c045885903fa 0x22e04283f70f5e 0x277a086c51118a9 0x113c20341c787e6) (w 0x71c17542c9814a 0x26bc16482a6838f 0x17243a343a98456 0x246094809087e7))) (q (q (w 0x1f42227c5c91801 0xbdc2e8447b85f6 0x14fe2c88c4c8a23 0x31722e8c2511359) (w 0x9f409a45e985f2 0x18ce26e8c2e826b 0x43236bc2f91831 0x53c527410d89be)) (q (w 0x13ae26984ea8e8f 0x19aa1d7c4d3075d 0x1724036466b878e 0x1a8623d86a080db) (w 0x2ad23e8c9a91665 0x1ce424648df80ce 0x7f459c83d50a1a 0x19c5ce473989b2))))))))) (q (q (q (q (q (q (q (q (w 0xb8c04d827493d7 0x2514127813f0186 0x27be112827f12f6 0x25dc16780c703cd) (w 0x27be0fe89ef0552 0x1de43cb8b3510ba 0x31c5db4a3984fe 0x28e651c8084949f)) (q (w 0x1f3452ac3f70675 0x2e0621887be967b 0x291251cca391679 0x79c13b8a6b024a) (w 0x89413f8693018e 0x27bc41a4a4588d2 0x2cf613f8b350ec2 0x10c43aa89ef1009))) (q (q (w 0x291413f8b35167a 0x27fa4f7ca39010a 0x2e02522c4f9170e 0x267259ec7b91992) (w 0x295459e4b8183fa 0x28da4f7ca3913de 0x2c7438f87070aca 0x293c349471f8a1e)) (q (w 0x9fc218878908d2 0x220c5384a378e8a 0x3444608bdc949f 0x27bc3c18a370efa) (w 0x1f824f7ca39010a 0x91c2578a37860e 0xcf459a84f9166e 0x171c1c84a7180ce)))) (q (q (q (w 0x245c2654b3d99d2 0x17fc0a384a90db6 0x237c07886f10256 0x7f426c80670946) (w 0xebc67d863c91bf 0x19ac46f87c1063e 0xe943e187c709b2 0x19c1fb8a71167a)) (q (w 0x17a449c883c8c7b 0x2d240a3840d0632 0x220c43f826101a6 0x17ec2fc846d1186) (w 0x3444f589f510e6 0xfdc033863d05b2 0x34c0208b708bd3 0x1b543268a3510fe))) (q (q (w 0x2dc2020c3f70dc2 0x220c43f80d301aa 0x15041a3817f0c3a 0x12ac276812b0082) (w 0x13641fb8307094e 0x2bbc32c404183fa 0x136426b884081a7 0xfdc57e878881ab)) (q (w 0x17a43be827f022e 0x24e44418c288a83 0x189c44983190bf2 0x150416c80d10e46) (w 0x193c2a0463d8bd2 0x17a431e878b063e 0x15060428a3913de 0x63a2f4c2810f99))))) (q (q (q (q (w 0x1e742518cb303ca 0xd7c64989c28c7b 0x4dc28384af0e82 0x202c3e689c51376) (w 0x17a41fb87790f66 0x171c24181608bd3 0x17a62f4854082c3 0x1eca0c6c18d0f65)) (q (w 0x17a61fb85e91682 0x1e641ad898d0e4d 0x32a44dd464f8502 0x1bc0c8813d026e) (w 0x169c0f882010e2e 0x1d8404787330566 0x23e68587bf0ffa 0xfdc0478afd0f49))) (q (q (w 0x17a42a0864f02c2 0x2a5c65f87a4811f 0x17a404780d11182 0x164408c87cc811f) (w 0x12ba08cc2830826 0x231409d85ab06be 0x33243df834b192a 0x58420981190866)) (q (w 0x29542a0808f0506 0x4662e38906811f 0x1f340b0ccc50865 0x23c0c6833d0826) (w 0x18c078418d8a82 0x169e2e384328697 0x1c341f7c3ef19e1 0x3ec27c85fb0696)))) (q (q (q (w 0xb6c0fc80a68bd3 0x3c417682f300be 0x17ac10587270566 0x1a4446186610c06) (w 0x171c2f487c71146 0xe943cc8cc90f7e 0x10ca105c3f70502 0xcf4209820b022e)) (q (w 0x45c0b087c2822f 0x228a08bc33d0826 0x45c54b82d911ee 0x23c0c6833d07ee) (w 0x169c48341178a82 0x23c19e811702c3 0x219c047c4130a82 0x23c2098434822f))) (q (q (w 0x2b6c14d8112831b 0x1b9465e83bf0776 0x115c56685511932 0x1d8c27c844f08aa) (w 0xfac48e877105c6 0x6342e48cd70f92 0x82e04787af0116 0x32f4666822d0601)) (q (w 0x2ee46658cb30662 0x1dc44308a970f92 0x82c04787af0116 0x10d62b7827a8537) (w 0x2e4223bc4770ebd 0x3ec37f89230ac2 0x150604783f710ce 0x17741868079081d)))))) (q (q (q (q (q (w 0x7d416a89e517be 0x1cf450582ed03f2 0xfdc06780fb0cb2 0x297c047884d0fda) (w 0x21842a0811716fe 0xa6c421808f10b2 0x1e6047820b0f5e 0x26e207dc08f0425)) (q (w 0x2d7c11e8585032e 0x9ec5bf82190262 0xb8c01c80df10ce 0x128c1db8139066e) (w 0x12c40af8bb90f3a 0x1dc43f683f70826 0x23c4308807109a 0x4541a5871a8073))) (q (q (w 0x31c3488cdd0c06 0x224445184770dca 0x17243b1845508ae 0xe442184d310b2) (w 0x1ebc3b883f701f6 0x201c426808b036e 0x335a01cc08f00f2 0xe43e44079811e)) (q (w 0xe604787af00f2 0x167c17183a90351 0x128c6668bcd12ee 0x22e4218079844a) (w 0x2f3207dccc910c1 0x2b6c4ff81a90ad6 0x13e42a881e512ee 0x23c3b883eb089e)))) (q (q (q (w 0x45e0c685c90072 0x22a098ca230f25 0x104c20d8865018e 0xd3a045c77107ee) (w 0xc7c26b8a651372 0x32f403c420b80ce 0x82c4218b290286 0x21fc345808b08da)) (q (w 0x1e4c09885f90bfe 0x1dc43f6884d0826 0x201c3e488610072 0x1e604784f9022e) (w 0x3254670806d19b5 0xe403c87710276 0x1b60c6808f0f92 0xb8c0d4858b0751))) (q (q (w 0x128c6668bcd12ee 0x1a242054079844a 0x19844ab82f30376 0x22e26a850f03fa) (w 0x22e04586910815 0x31c06580791086 0x21341fb84130d26 0x1b442c87710fda)) (q (w 0x4d43c989ab10c2 0xe43e48591067a 0x32c045418d811e 0x1354287809d07ee) (w 0xe140dd876e8117 0x197c5cd853b05e2 0xb3c2ff86010db6 0x143c26a808b01d6))))) (q (q (q (q (w 0x22e236846f03fa 0x128c03c8c731979 0x1e4c0c6808b1086 0x1644209833d026a) (w 0xe43b887ed109a 0x1b442c87c910c2 0x51c4734079811e 0x180437880c70cbe)) (q (w 0x1e4c09881fd0d26 0x4ec5208ba28117 0xebc42184a30116 0x201c430822507ee) (w 0x2e6c1e78bde8117 0xb5416d85bb036a 0x1b6c32f82f105e6 0x13642ff8601156a))) (q (q (w 0x1e4c09881fd00ce 0x210a04ec7ed109a 0x3254269897713f2 0x22c04e81b704fa) (w 0x8944308771109a 0x1b442c80390f92 0xe60478079100e 0x218406882d90f01)) (q (w 0x1e4a036c08f0072 0x45c42c82d91702 0x1e601c808f10c2 0x26742fc8531149d) (w 0x6dc06882d91126 0x213408b885900f2 0x1e604788610072 0x21fc54489b906fd)))) (q (q (q (w 0x11b444985f91106 0xb643f6884d00da 0x1e440388610072 0x148c4bb4039811e) (w 0xc5c1f387730aa2 0x128c59484a70286 0x12fa036c4f90b92 0x13540bc407995ce)) (q (w 0x22944768cf88117 0x31e2047c6570cb2 0x26b40638c77178a 0xe40548a4904fe) (w 0x27619e81570466 0x6a208bc0b51961 0x45c63b41318a4a 0x153c2b28664822f))) (q (q (w 0x27408b413581a2 0x19c444f409d8072 0x1060208229079e 0xe204ec09d1321) (w 0x27604e81179986 0x1c820abc3830a21 0x1764668418d816a 0x31c417841b587b6)) (q (w 0x171c1c88a30836f 0x52c26b88f48417 0x19ac23680408427 0x128c39d84d90f02) (w 0x19c109873500da 0x34439b843114da 0x95c1d283f7016a 0x31e462d82d9031a))))))) (q (q (q (q (q (q (w 0x21404e80390416 0x1b628b8a1a8083 0x2252020c041022d 0x236c0824085986a) (w 0x195c32d888310fe 0x4164928038813b 0x25dc0ac82e504e5 0xa0c1288b69044a)) (q (w 0x10408280390152 0xbfa0c6c0391462 0x1bcc462831300d6 0x2a41418251164a) (w 0xe602081050072 0xe43fe82171015 0xcf40b04039831a 0x10408284130072))) (q (q (w 0x45c02081050232 0x7e40fa86308073 0x1ae1c783168083 0x15cc13a410586aa) (w 0x128c5d98b28822f 0x25dc54781a88233 0x6360f68cb282c3 0xbc2105c89b01d5)) (q (w 0x242411f408f811e 0x3192109c21f0196 0xb6c4f28c8d1202 0x11a4109808f0bba) (w 0x18ba047c05d00b2 0x82a036c9e500da 0x71a105c3ff0196 0x17744f2806d0556)))) (q (q (q (w 0x16402e808f025a 0x23e234820b03fa 0x20640e3c431101d 0x171427c8cfc8427) (w 0x2f6c4a342298946 0x23b445286b318ca 0xb6c2fd85f90c06 0x23c50d80f105aa)) (q (w 0x205c0fe881d08d2 0xe411487d31026 0x120c2198b390a1a 0x295c5da408f8826) (w 0x9f62e2825189f2 0x205a14dc31915c1 0x84c3fc827d11be 0x2062047c039011e))) (q (q (w 0xe43c2808f0072 0x122a047c0390f42 0x21ac075421394b6 0x49c092827684fb) (w 0xc36168854a85cb 0xbee17c82fb1315 0x279417681a105e1 0x3ce17280f28343)) (q (w 0xd5622a84571755 0x11a4063886d01d5 0x2f84140881d16a2 0xdfe01c8819101e) (w 0x12c41408cb50095 0x78c0d4404b82be 0xdfe1bf808e83c7 0xdfc1f3c0390f75))))) (q (q (q (q (w 0xe4662881886ff 0xf6430c85fe87ff 0x1eea031c34b00c6 0x23c01c837f07fe) (w 0x3ac62382ec811f 0xf660fc89e486ff 0xdfe1598b5506fd 0xffe18283010dcd)) (q (w 0x18ba0c6c18d0f39 0xbca20dc2ad056e 0x32321ecc2ed07b2 0x64e0d083d90326) (w 0x1f143bb86dd119d 0x11de42988e88343 0xac412081ad05e5 0x21fc45281a0835b))) (q (q (w 0x20720d0c46901a2 0x3ac2fc8883170a 0x23e01c808f01a2 0x1e8225fc86b13c5) (w 0x23e04785178072 0x327a298cb63083d 0x9e22a0c56b0afa 0xc8443c454b80a6)) (q (w 0x33c672454f80b6 0x153e067854e8adf 0x2e145ad89691241 0x1cba2cfc46905b2) (w 0x23e04780b30072 0xbcc17682d51581 0x176604785168b4f 0x5fa2f4c05b17c5)))) (q (q (q (w 0x8043844237846e 0x8ac1ce420183fa 0x10d413d85b50b62 0x10d63188abe873b) (w 0x18660758a671699 0x1086059842101d5 0x2282327c21b01a2 0x17ec2fc88ed10fe)) (q (w 0x13e408c466b81d6 0x19ae059866a8233 0x27fa338c5671315 0x33b407846898ad6) (w 0x1bce15980b30dbb 0x108610d82b30841 0x199412f856300f1 0x19965d484cc80f3))) (q (q (w 0x1e609a856700f1 0x6a209ac3bb0aad 0x162c09c8c990e1e 0x2f92384c4f90ad6) (w 0x34403c470f8442 0x2e1a03cc14b063e 0x2cd44718bb50ad6 0x1ffa390c4f9112e)) (q (w 0x35606a880509aa 0x1e443c184d30f15 0xc64624475f81aa 0x17e4267888310fe) (w 0x34428180ef028e 0x1e626b8078899f 0xbc23b1c41b17f5 0x1d8c16b876f83e6)))))) (q (q (q (q (q (w 0x1dbe16d876e8ec7 0x17c6491855f0be1 0xebe275855f075d 0xbcc17681f918e1) (w 0x1dce02e8a0c89d7 0xbca2f3c05d0bcd 0x147a3bbc2b703ee 0xdaa0eec5bd03ba)) (q (w 0xb5c126451f879a 0x1e06275841b05af 0x106c27547c58c5a 0xc6420b866490cf) (w 0x21ae54c87c48ccb 0x21b605b80ad0bbd 0x10562b184150975 0xdfa2f8c8a50be1))) (q (q (w 0xc7c529437f8166 0x224628d85be90e7 0x1772056c0ad0415 0x18d244dc0b112be) (w 0x21e2101c2030bb6 0x18d60678059064e 0x159c20a8ae704b9 0x6045ad8b16882b)) (q (w 0x23a20c0c46901a2 0xb643be489f85aa 0x10bc40048a18f2e 0x208c216884c9183) (w 0x239e2908a7491bf 0xb4447ac0e304e9 0x137c27185bf11ef 0x1da460b884c9203)))) (q (q (q (w 0x249c480490981c6 0x24264848822922f 0x204c05488a514a1 0x137413f89ad1202) (w 0x38c42682250ed2 0x2406411890910a2 0x2bc42fd833f0309 0x1e3405d806701e2)) (q (w 0xfd44f949098f52 0x242423080e30852 0x1e3403388130176 0xd0c65d49098f52) (w 0x2ec30186bd01e2 0x16fc40987070e02 0x138c13a827705a2 0x20f21a1c28109be))) (q (q (w 0x21241ea8bd70dce 0x204c50c885117c2 0x15cc2ba842908c2 0x242407184e30686) (w 0x32e21a1c84d0f52 0x2f8442483d517ae 0x138c26e888d10a2 0x20f448b84c28dcf)) (q (w 0x10a40a3815f0aea 0x137c23080e31222 0x1b9e14086e709c2 0x38c21483f50815) (w 0x230c359848908c2 0x2ec07885fb0c06 0x1b9c3c680671026 0xd0e42687a90686))))) (q (q (q (q (w 0xaa41fac9510815 0x17ec59b88ed1186 0x1e34373c06701e2 0x204c05d880117c2) (w 0x32cc41e49098f52 0x1e342698281195e 0x258436d8a3f17aa 0xd9c4f186ab0d5a)) (q (w 0x1f8c26f836906ca 0x2144484884907aa 0x1ea407188131432 0x20041a183191002) (w 0x13544704343909a 0x2ec075436583fa 0x2134217834286cf 0x215446f88311202))) (q (q (w 0x216a1a1c7c31046 0x12a21b4c8390b96 0x5e425e812b093e 0x9da35fc3450d7e) (w 0x26a419b47e3844a 0x133413b8521084e 0x1540b448df8996 0x16620b4c4cb0992)) (q (w 0xafc05f823d1256 0x2386607853c8b33 0x24063d080390f45 0x155a484c0b30e61) (w 0xe45d54911876e 0xe44144917958a 0x11ac28a85c2923b 0x3c401184109243)))) (q (q (q (w 0x230c35986030172 0x134c61949478d52 0x257e15f864e92af 0x7e077801f01d5) (w 0x1bae0fb82b90dd5 0x25a615c82af17bd 0x236c544801f0bbd 0x262e32b865b1106)) (q (w 0x26765a28a9d08a1 0x102c01d802308f5 0x26ae07580f10822 0x13da1f3c3e70f79) (w 0x2fa227bc6310d96 0x66c0b186af03da 0x26b65c98b048d5f 0x26e62c185810c65))) (q (q (w 0x21924e1c2b50479 0x17421fec3fd08da 0x3bc07880c70152 0x22c614088b0938b) (w 0x2fb24bac02d12e9 0x18a21c7c36d071e 0x17e4476887f1156 0x22ae05980eb0bf6)) (q (w 0x27be09281290999 0x48c0ce8591175d 0x7f433349f38252 0x494008856893eb) (w 0x48c25445698252 0x13e425649f98252 0x1302256c1290246 0x102a505c1510646)))))))) (q (q (q (q (q (q (q (w 0xec419c4a0d87f6 0x309c22f87e69473 0x22da22fc8a50a1e 0x35a3f3c1290246) (w 0x232437148b78086 0x2c6c49389208dc7 0xb0c4b88b0e924f 0x309c0fc856110d6)) (q (w 0x2a2444a890d1576 0x1c0c35682f105da 0x1d4432e86490bfe 0x27e23a8c2d90ed2) (w 0x1d4436d853909da 0x1d4626983d50a1e 0x2f5a049c09317e1 0x1d4423589270aba))) (q (q (w 0xb64287809303ea 0x142a3a8c4d307aa 0x27923b4c4a90fce 0x2c3f7492795d2) (w 0x24a4b8c011002a 0x38c172828113ea 0x5426987510d3e 0x1de2172c0110016)) (q (w 0x48c255475188d2 0x1de428782e493eb 0x1dc43a886830d4a 0xb9600880150016) (w 0x1d4609481250995 0xb943a882a313dd 0x1de20d1c1a30a5a 0xb963a8850d0b86)))) (q (q (q (w 0xb943528b1d0ef1 0x68c24586a7114a 0xf54008800b002a 0xb6455c869e8347) (w 0x440058127002a 0x49e3bc82d1024a 0xcf43b285690346 0xb941bc877885cb)) (q (w 0xde650c867885cb 0x2c17281270d05 0x49e0d18011002a 0x4a4091819d0ed1) (w 0xb7455d41298a5a 0xc242778874833b 0xb7629689f28347 0x1d6401c842f0d05))) (q (q (w 0x1d54008800b002a 0xb744b88775024e 0xb760fe8652824f 0x2d22172caf904b9) (w 0x10b43414197832e 0x5409487590072 0x49c3b080110016 0x4400a800b0fde)) (q (w 0x4a62f28336824f 0x1a922f2c0670ced 0x31c2268c14709a2 0x1d5627587518572) (w 0x30e23b2c21b16e9 0x1a9458e84d311ca 0x2294093828107fe 0x3bc05788b687ff))))) (q (q (q (q (w 0x273426c8a3f11a2 0x199c0fe8a9f00ce 0x180c51a896107fe 0x122c35986a70d56) (w 0x2fdc33b867907aa 0x10a42168461085e 0xdec17a825701c6 0xc0c1b783750602)) (q (w 0xffe33f8413024e 0x265458e850d09a1 0x49c18083051436 0xb641788657114a) (w 0x10bc2f280ee89a3 0x13442308429018e 0x7f4178865b11b6 0xb6409383030602))) (q (q (w 0x13461ff869f0cfe 0x984077801f0bd1 0x229446d8895195a 0x196c2b082231106) (w 0xb6417882e50cae 0x97402d870e8447 0x191c077801f1512 0x21ac00c401f91b6)) (q (w 0x7d400f865b0d56 0x11ac33b822303f2 0x2fdc063842f08ca 0x1954230842d0852) (w 0xdd4180837b05ea 0xb64093830306de 0x13441ff869f0cfe 0x143426486a48033)))) (q (q (q (w 0xc0418285c3163a 0x27445fb4223824e 0x10bc67542e5885a 0x88c38288c905ca) (w 0xffc34f82d90032 0x49c1b7837506f6 0x177200cc7ef0cfe 0x14a2111c0af0172)) (q (w 0xb9626684c903d6 0xbfc182852d12e5 0xffe0338c2a85eb 0xdec00c891705e9) (w 0xbd6093837506de 0x6da1f2c3e506c1 0x65c43e41b79582 0x250453e419787ee))) (q (q (w 0x219a268c2bb0b36 0xaec2cb45e59136 0x191e19988e68bd3 0x66c0df81c90239) (w 0x199e03c880a823b 0x22a387c4fb094d 0xad42fe408b83fa 0x7f426c80928bfb)) (q (w 0x219e0338ad68ed3 0x166a028c05115ed 0x1d8a160c2c109e2 0x159c34d40b18162) (w 0x19ec354469b8ac2 0xe2c288467b8d66 0x26402c8067116f 0x1dcc07881030822)))))) (q (q (q (q (q (w 0x1804306890501d6 0x128c0a04773816a 0x86c05989de8283 0x2bc288840891cb) (w 0x25c646183f70816 0x25c45e4857f0f65 0xcf43d183f70ade 0x2ba43174971953e)) (q (w 0x11a457149958ede 0x2af4194800c939b 0x2e8429b8a1a8653 0x30dc4f3841e8a6f) (w 0x1e3a20fc0d110fe 0xcc3d049d185b2 0x27ce03387e493cf 0x1e7a4fcc2850af5))) (q (q (w 0x28fe3d88901085e 0x25aa28bc5170f61 0x30e408080eb08ca 0x1a9c17386030c1e) (w 0x24944f18b210d66 0xf5426982d50e4a 0x6ac0a389e50c12 0x1eb439589bb04f2)) (q (w 0x1e641408be101c6 0x1ea43a482d105b2 0x12c428b87a30f62 0x145e3d98a3f0f42) (w 0x23a44b5c3090811 0x229444a8abb0abe 0x7d435486a71186 0x134c590848d03f2)))) (q (q (q (w 0x143c5d0846b150a 0x1ea43cd8a4987aa 0x145c51f87a10f66 0x293e1548b368a2f) (w 0xdb41f184590dd9 0xfa427f43e38906 0xfa41f18c6e87d3 0x303429543e38422)) (q (w 0xddc601855309ff 0x120c10883e907c6 0x21a41a543e38962 0xf8c38583e987ae) (w 0x1eb42e28925115a 0x28fc3d087b10a2e 0xc1c1a4815487c7 0x1b6c0788b5902ab))) (q (q (w 0x1aa435686031186 0x1e9c49289e30d66 0x1c9451f83d507c6 0x2fa21a4c7ad0f42) (w 0x109e21386af0546 0x145e5ac83070a7d 0x12245498ae90835 0x1aa417882ed10a6)) (q (w 0x230c330864d114a 0x1c9428b86910d0e 0x2f843cc87a105b2 0x1e6c1f183490a5a) (w 0x28fc3d987b10f52 0x1ec428485168693 0xd243bd8a3f00ce 0xd2467b877a87c7))))) (q (q (q (q (w 0xecc27f4517947e 0x2ad40f885530ab6 0xc1c59b84af0256 0x135c456851716b2) (w 0x14b42e283e30962 0x28fc033833d0f62 0x1c9449283490ef6 0xf8c2eb87ac87c7)) (q (w 0x1dec51f8067124a 0xa321a4c7a10692 0x1ec2146c64d0d7a 0xd243d2842d1202) (w 0xf8e4ac87248693 0x1ea421689e70f45 0x12ac1cb897489ff 0x1bba28bc13d0952))) (q (q (w 0xa9229fc6f917fe 0x7fc61d45538592 0x1c1c146870083ff 0x154094428d8b7e) (w 0x10c42518a750996 0x132c02a85d28baf 0x4244f545d38992 0x13ec59546af91e2)) (q (w 0x9f613e848c8ddb 0x1c2e02f805b1411 0x21a6191831d16e1 0x9744da85671791) (w 0x22b62bf82d918b2 0x143c48588a51835 0x15d4137842892eb 0xc2c012840c93cf)))) (q (q (q (w 0x7742e040258266 0x11ac1e2848483bb 0x2e423d8408890b 0x8b406e827693d7) (w 0x29465758488947f 0x2fc4a8c9511391 0x1aa446186b30bd6 0xa342ae89e894a7)) (q (w 0x14a24f4c2d90a1e 0xb6417841ed83da 0x4e6251813894ab 0x295e0188399062d) (w 0x26c01480470cf1 0xa5c0e081e2808f 0x307a0f1c1870383 0x7f45cd817d0a1a))) (q (q (w 0x176c36384f294b7 0xcc61988c6289e7 0x12a40e5894f10bd 0x252a2edc4a3027e) (w 0x7b4265494b880a 0x8941d4824f04d2 0x93c13585e094bf 0x1ba452f45e1844a)) (q (w 0xedc14b8017066e 0x89425184cd04f6 0x27c201856d001e 0x93a52fc4050142) (w 0x299e112829704d2 0x29b62858b65002d 0x12ac2548397062e 0xea443782c5048e))))))) (q (q (q (q (q (w 0x15b40cf80090946 0x101620280a10806 0x10145338a5f0995 0xcda04fc4a3013e) (w 0xa8c06e80170dd2 0x1334265827b076e 0x15dc150858d001e 0x6942518225013e)) (q (w 0x12a41cb8a6c880b 0x21bc1248a410956 0xa8420285e10136 0xa942c5829d0b1a) (w 0x128c0cf809f0aee 0xaec397409f844a 0x1e4c2688858854b 0x13f44a785db0e7a))) (q (q (w 0x2f3425484ed0396 0x57c0b181a9027e 0x101604f80150946 0x92425484fd03d9) (w 0x333413d82770352 0x27c00a82250136 0x101426584cd076e 0x72c129409b8946)) (q (w 0x33320e5c13f0952 0x26c0e581a901b2 0x8942518015013e 0x31cc520863a8137) (w 0x101c515409f8286 0x13f41bb82530352 0x31cc25483371482 0x1db2124c0070286)))) (q (q (q (w 0x1016091812715da 0x1dd2268c4691775 0xb140d445db880a 0xc540e582530a16) (w 0x92425584a91482 0x59c180814318e6 0x132c2648767024a 0x49604d82250946)) (q (w 0xd4520833105fd 0x128c09f81cb0956 0x10da0e5c09b044a 0x13344d4824984fe) (w 0x894251833102ce 0x150c1c887ee886f 0xbfc17284a70bc3 0x128c21b830106ea))) (q (q (w 0x27a21bc1250136 0x128c21b8c730492 0xe443b8409f844a 0x49c3b684a90a86) (w 0x128c092809f0246 0x49617a8680813f 0x142a124c33518c5 0x12a400682c50a42)) (q (w 0xd4556831504a6 0x1a0217ac4a305fe 0x129c0a180190bc2 0x6a44ec82f50956) (w 0x13244f781630396 0x92404d8225099a 0x142a00cc4a3013e 0x15dc0b1824b0b4a))))) (q (w 0x344ec84010352 0x12a4520831504a6 0x72c18081430956 0x128c124809b044a) (w 0x27c00c8333065a 0x137 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,127006882062517),(15,8539156908491013206538200059052054),(18,841887481435206282696890613797),(23,98967322140813),(25,6235476935654773530676),(28,16979255381),(32,1842034377115516977),(34,84929621543246900267909127),(35,83023128240212),(37,9187518997881305768086),(40,8523413684433464918167),(49,4169432575156477394961),(50,4169450589554852831249),(52,178283314408939000453610389508),(53,114912388489348),(54,1000293939306801620494588444716),(57,761166618121920597),(59,235303877951596),(60,463918595274367017),(64,539804728798110070748749037703),(66,7748766872050630666602952947908646),(68,1121527164602957921),(69,10920981455021548027940),(71,1139537711398051893),(72,16979878000),(73,34156213156237182746738736),(74,1270046982634954773),(76,186922681163795),(77,127005875413154),(78,1445703312832905223),(79,127007955804341),(81,100067639189659),(83,51177427936563469212387987540404125700),(86,51682885410835),(88,792313664112081101859670106118),(98,1927609364018274324),(105,1445702215133593620),(106,1080990367828746281),(107,25994340335139282386731012),(109,136353871487108),(112,1117010917370028164),(121,1040432681274671254),(122,1396185707164639270),(124,999901933895573646),(125,1116946039740997652),(127,10478115467769986367508),(130,114912321380484),(131,1387155418031472676),(132,2793753),(134,279808000370424893023302664236),(139,1022421581367271574),(140,9335137995813507465384),(141,14093884498193632993367),(142,1153054011194450085),(143,999917328870719511),(144,591805162583386717836973244550),(146,131951194325124),(147,1335409),(148,633893310308999296356407574662),(152,8892407117650882560162),(153,1315079681447600132),(154,77380144848951916751347888),(156,139103724478633),(160,136905171460222),(162,810742502202318980),(169,262460819745340580137078677510),(170,7464543298103014319188130654625801),(171,2988696837048477204484),(174,101717107875892),(176,77380587498728999716487330),(180,8781690634856698331304),(181,76473819441644812828483746),(182,1035923583082487942),(183,1035927981531652230),(189,38387564205347329960124464),(192,572013784035156023),(194,229253879201812),(198,1080990916981219497),(199,69823804916390844010201257),(201,14906410433264648798261),(203,3210116313280722427957),(204,1806001728584532012),(206,1720444884026351671),(208,15238051006223510855735),(209,114860497212371975625351241),(211,1878047778421571637),(212,102266259734690),(214,1441321209106374676),(215,1711543788650332205),(218,62128917037073),(219,122113314174698170788184105),(224,105016045478050),(225,9445872477612233072813),(226,3837138962656104972305),(227,136902687326292),(235,1396146124410445839),(236,15089936610131060293671),(238,945896811412547764048678862926),(239,128452426897000134244352014),(241,472950223541155074972583215240),(243,828762948898250902),(246,131957436039359),(255,10920981455571303841809),(256,92368641335345),(257,277330607474187983474303238160),(258,837766848812695697),(261,51682885140499),(263,77380144848953566018568360),(265,34156213156237184156172336),(267,572010484829167671),(273,1824004582758588422),(276,76473745654668519936524456),(280,837769598330101906),(282,1878069768117198868),(283,732891937578996597262670536712),(284,18135842874291025357209612),(292,1040455773166428295),(294,175929444253743),(296,77380587629366378084335784),(305,9298240001318688718980),(318,53331682836500),(324,1535845131952594984),(325,1396149423549374502),(326,314473646274736963220564008998),(330,155039394127890),(333,12101960436988187844616),(337,131957435981998),(338,8389296189),(350,139105067212996),(352,1711436585461194781),(353,307041168527758110209454997532),(356,14363025563),(357,16912982196),(358,16912982191),(359,32988570238996),(363,175929444196399),(366,4169432569107217432584),(368,38085074311363111413989420),(369,105015642783906),(370,1080990919330218182),(372,3579091732649990234132),(381,1540300898059345987),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(390,828762946816958515),(391,1459208065542299652),(395,112163609419908),(404,8043748802220925706402),(408,1040455772226904199),(411,963883583378350214),(412,1035941177416278150),(413,391859902328791060),(416,75262421433996409362374741),(417,7181353014),(418,3481897),(420,136901278269492),(421,153936526999569),(426,1139534415615606868),(428,1540278906014556182),(429,1121496369216421942),(434,34156213174254881468891177),(435,153937332576278),(436,9482761497890326970464),(437,15053020595190753755202),(439,923326993851793540),(441,53332622671920),(442,932334193106534532),(444,657599221734547509),(445,986377388634980484),(446,1396214294936739878),(447,96725430024628251178475549),(454,15385070990219155111948),(455,72846488530924826143359150),(456,140754199961781),(457,186926976639044),(462,633901772789628503022449770646),(464,108211847831768195333365839),(466,1491011),(468,75566202618110426616389815),(469,13577312602189103489072),(470,3136252753249948565516),(471,4685981958111276752969),(492,14906410433264648798268),(494,2271892346101135253292025345753104),(497,1441250845194092592),(498,7564070402610823307400),(499,139102583701558),(500,53331213058065),(503,9445818463006959673489),(505,1139543211977056432),(506,12545173125540996358164),(510,12618144960200965808201),(511,10330559527381406916630),(514,16980435107),(515,119861130453138),(519,25692699239116720285319180),(522,2231322579063200234040884197777430),(525,1819512527667970077),(527,15238051060649135104055),(528,30240126771222),(531,72544072541023137936367782),(538,277332120402588641210264829996),(542,1531276106215890964),(544,1585320401255923739),(545,3449173),(546,15385147559110341443610),(551,1139543211977023664),(552,1783483730447679532),(553,69827377463351),(557,16913268957),(559,562177046109385386655877040620124123095110),(569,465527215438950561632823577518010874216470),(570,311992929939422362203222278210),(571,58488181990141856815158426107096973356),(573,32039670540121858879045636),(575,136354408882380),(576,3837138962656239206408),(578,1585336894332985417),(592,33853944816841031409844268),(598,139104395755683),(607,154488967798857),(610,4686035991410394767380),(611,131404995559591),(615,8781690558432586162184),(616,572025879535558743),(626,122414069709930296015732740),(627,328795761368440852),(628,572025878461734967),(629,14906410425567597264951),(633,37480832969676652747800620),(634,111229698309275175898185797),(635,37480722275684918933962796),(639,9187491957590903816244),(640,1535760461839237140),(641,279253416017051656),(644,22884286472),(645,1135039063399170220),(648,2804229396311381688324),(651,9298240001317346287749),(654,7379269648765816537155),(655,1010191112170163810792387452994),(660,131957436039342),(661,131407076245678),(664,12618613329614141186070),(667,38387564232378824537129022),(671,115154243070420634778779670),(672,14094443002825301549118),(677,7342659926432953974919),(679,51682885574663),(681,124259176767643),(692,127007955943587),(695,153937466695687),(711,138555311210682),(716,37783433354946639397535773),(719,4685909891718528278550),(720,8389615700),(723,14906410433264178659369),(731,76473782525634822069125308),(744,828762948898046100),(745,8781690634856899723441),(746,1771072099553976156168),(747,633900564528076345723970044064),(748,139103724535895),(749,15503483004),(750,1823994134176776196),(751,1842008532686258180),(753,2810153),(754,435607954930828455854969815192073450700806),(755,153935184994309),(756,208915598884893),(757,3547445),(758,1139542110049312935),(759,562996686222671901),(760,8377090783555639134359324038250583),(763,37480722203628425615786028),(766,562984041838952484),(768,3514649),(769,3547417),(772,3318043),(774,3514653),(775,3547421),(777,3252517),(779,3350821),(780,270246217768943636),(781,591805162583386717836973244549),(784,562997787881807901),(785,19931496456),(787,391859901523484701),(788,12618036865013211799574),(789,1400667318371532822),(790,14942340130748496445506),(791,1819512527466643500),(792,1842030525603495980),(793,309519165997544756919495245870),(794,463922444504473607),(796,136345281011767),(797,828761849185075333),(798,8855477597407775482025),(800,1265559329550417942),(801,141304157438065),(803,132506655056079),(806,3547447),(807,391846156621488157),(808,108202698242201285109932073),(809,3837202016899514548232),(810,80273342496875),(816,3547457),(817,33853944681730844303654916),(818,767592648161374726387134816306),(819,7379265139667557081129),(821,3468379732013882777622),(823,828762948696006679),(824,12618144956902162350131),(825,3514697),(826,101166882300067),(827,900800198816596040),(828,80273342496852),(829,194069506990109),(830,1134987379439861884),(831,80273342496894),(833,963850593599782998),(834,25502392427),(836,1153060609002856636),(837,3481929),(839,115758705980227952252215369),(841,423386199433068564),(843,3449175),(844,128452537793668148296753200),(845,4612172453919945285661),(847,819735405523927094),(848,56494339966750295211703265134423097348),(849,1580821747216007212),(850,1035908187637710950),(855,26297272851903727293145108),(856,1008886589873487968),(858,810728206269186100),(859,16911933493),(860,14056914437307206746182),(862,3449191),(863,1052320364074682623990981533734),(870,4169401049959085973524),(871,1157562001754292308),(875,262474421489161483201370275844),(877,3481969),(878,270245117116448776),(881,235860210229328),(882,136354073264332),(883,5132066196708596448892549993930772),(884,132506319429833),(885,4612154417530397818888),(886,132506654974148),(888,4169292949822187552788),(889,29139474292744),(893,1387177962851704882),(894,8486403092793753395252),(900,77380587638373575728373922),(901,1787969188669833225),(903,132506319429828),(904,109960826789897),(911,314470925970277392872976605222),(912,9445872513350387859624),(916,1017921280006226052),(917,8855473082259450224692),(924,9187518942350196416553),(929,112163609419941),(931,108210298305266000844955695),(933,1261054629807300649),(935,12080619581),(936,14905532219789083648055),(937,1121500773102297223),(938,122113314260296803700695095),(939,8389533741),(941,1117003217700716560),(943,1080990367829262441),(945,14906410421715883859997),(946,562984041973194774),(947,130857387352239),(948,4169459609948582821929),(949,31435207625812043975131144),(951,175930383654953),(953,1932090973412991005),(955,175924880678941),(960,14906410425567597223965),(967,38388006967746290587762736),(974,130857387352233),(981,1035941177416278159),(986,950367285595668612),(987,123160269398220),(994,6490650879657268016648745268994077),(1000,1040432681274720391),(1002,99136086640987943144554504),(1004,436895898468384797),(1006,46733807820822),(1008,46733807747080),(1009,828762948898177174),(1010,46733807820808),(1011,1679523),(1013,15384967400829514850324),(1015,136349240836228),(1017,68725181481013),(1019,2150190453584585897409895756611588),(1025,153935319040019),(1034,1396149973305188390),(1042,14093884496543895789647),(1049,193521630584849),(1055,4685981958111276490793),(1061,262463237744567271133242507268),(1063,1261055727171174407),(1065,193520556679241),(1067,210015244632123),(1074,12618036868861838114889),(1075,89464348038160787999891492),(1076,262474421489152474352848510994),(1077,58492522465415955934092620724577951773),(1078,1842008535035191302),(1080,1720444885033271358),(1081,99135754595085519187116073),(1082,14021056788619290386500),(1083,841825221755424061253048385540),(1084,423386198426435592),(1085,1387155418501308469),(1086,1387155418501275701),(1087,3383639),(1088,2810185),(1089,3383607),(1090,1751936540138848260),(1091,382840056878374934),(1092,3416445),(1093,4612194978516762697788),(1094,572025879401341022),(1095,124258572869796),(1096,14093884496543895502895),(1097,153937466810388),(1098,14093884496544566927422),(1099,1153060609606951132),(1100,2810137),(1101,122414069741461539915972614),(1102,2150158270771006118239079124811820),(1103,2576128490155799620174094440710188),(1104,100066832932904),(1105,186922815889428),(1106,3383679),(1107,3137917),(1108,1387141674136125469),(1109,3800421132487480287254),(1110,38094646287240815666656592817443839610492536848406),(1111,130300450308180),(1112,9187518980837935972488),(1113,2531613),(1114,2793793),(1115,2656641904884941111300),(1116,436900846740586518),(1117,572024230268117086),(1118,210562987049040),(1119,3449141),(1120,136903626940488),(1121,3416405),(1122,1139511872942579848),(1123,139104396001476),(1124,3514721),(1125,21542740062),(1126,127008627089607),(1127,115465033918161135642271766),(1128,10920940906132697063462),(1129,1842020080779714564),(1130,14093884498193834369118),(1131,314470925933311840535187865622),(1132,8338666993577611968597),(1133,3449113),(1134,1387155418165714980),(1135,596756922740465179745760723110),(1136,11843318662559812943920),(1137,1153060609002799292),(1138,279256165937225757),(1139,132506654990534),(1140,262470492037476332793191841836),(1141,1139543211977179324),(1142,3416373),(1143,9445872508950931939516),(1144,186922815889437),(1145,2793781),(1146,968378385838825650),(1147,968375087236792383),(1148,1071983718196240553),(1149,314474553079782138635239276582),(1150,1062973768954421416),(1151,25703202864),(1152,139102583685172),(1153,436895898468384788),(1154,3514709),(1155,140754199945385),(1156,117653515968533),(1157,3383655),(1158,1720444883154198590),(1159,1139543212849635536),(1160,77380144848943670346965168),(1161,9335052421375286984858),(1162,138546787295253),(1163,1139530566855147724),(1164,131407076188334),(1165,8892344068356550729860),(1166,139104865665109),(1167,4686036006804967112752),(1168,14093884491595690663998),(1169,14093884496544566927454),(1170,12080291861),(1171,314468810091802611547632033836),(1172,571990141716283430),(1173,3121461),(1174,563017027187785757),(1175,169882936098876),(1176,1441220607819104301),(1177,117653516050487),(1178,2629913),(1179,136905372737720),(1180,15503769766),(1181,12581147876616525348872),(1182,8855455092055700259016),(1183,1396185707164614694),(1184,3121473),(1185,69827377479740),(1186,1121499673590669445),(1187,23690125317),(1188,77682782190773638266167432),(1189,1017933924859789459),(1190,4612235486722340978717),(1192,102770058244431842166153236),(1193,67102209108169743096004750),(1194,12544803873803939233812),(1195,99136086636478846428848196),(1196,175930249445405),(1197,188567720722440),(1198,1724930340168548422),(1199,562997785868541981),(1200,3449161),(1201,13023869734385554604100),(1202,3837359660480806305800),(1203,31435650401713008532832264),(1204,2576175536713622981926657091674158),(1205,1531270608053706825),(1206,1787965339640979460),(1207,2231322579062905063612209149960214),(1208,8458458115829694130956897490468905),(1209,1135039062660972740),(1210,124826276857169123924820030),(1211,1139514621721690274),(1212,3449129),(1213,846777897297813668),(1214,1481731012152557588),(1215,572010484829167686),(1216,229256563998780),(1217,563017030140936252),(1218,563017030140821564),(1219,1720444884831576111),(1220,828762948898160788),(1221,123624508162562818603925510),(1222,4685909891720541544477),(1223,2793801),(1224,15034024023),(1225,15503769639),(1226,53171695959888906963146080612499423273),(1227,139103389196489),(1228,139103389196452),(1229,900799097895395409),(1230,14611532850166615588910),(1231,138550679412790),(1232,391859901724696596),(1233,1396149973036736550),(1234,170979897286676),(1235,572024229395677246),(1237,102769025321353052179496980),(1238,945861454169715186086032711774),(1239,1126024165750956215),(1240,3121495),(1241,3514711),(1242,314470321470415540720478142508),(1243,32039854985043498058162180),(1244,37783470270965980770877486),(1245,9187302802008508219542),(1246,27649646686),(1247,1261048029314711559),(1248,46734747287572),(1249,1387177408264028180),(1250,1261109063015899144),(1251,1139534965237235890),(1252,1531270608053510173),(1253,153935319212039),(1254,572025878663061564),(1255,208915733127228),(1256,38388006967746290453504048),(1257,563009333559427132),(1258,23689936956),(1259,53332622688316),(1260,1017933926738911410),(1261,6641264763533754155060),(1262,68727664525341),(1263,279256165802983444),(1264,999917328870719671),(1265,193521630584905),(1266,1819524075560099884),(1267,8191322751510859112615),(1268,314470926117855854009612894246),(1269,841831266384576189692098289670),(1270,563017030878871612),(1272,563017030878797872),(1273,382846105064644637),(1274,15168209059),(1275,108203546882508916916019270),(1276,1153058406019793064),(1277,846777897163235461),(1278,8338666980383270805524),(1279,1153060609606951100),(1280,1080990362929848404),(1281,186925231808532),(1282,14021056788617746677780),(1283,1022420481855627428),(1284,1787965337157812228),(1285,108202919607636518232317959),(1286,186922681139219),(1287,25692625474663923759349768),(1288,27917451272),(1289,1022418282630906004),(1290,15348186522466875359270),(1291,108202919607636519171989542),(1292,8389304373),(1293,572017632124321840),(1294,75264155630643656852258966),(1295,53332622344200),(1296,131951059410985),(1297,153936527171604),(1298,121509458256037),(1299,819754093932625941),(1300,53331682820104),(1302,1711436586065436741),(1303,277331515939624790701357154348),(1304,100061262823445),(1305,1080961229026295973),(1306,3547433),(1307,108307599753224),(1308,1035942826683719814),(1309,117653516034101),(1310,193520556679237),(1311,968375087236694163),(1312,124258237055125),(1313,208923115102330),(1314,77380587633869977376202933),(1315,4686035992510107975709),(1316,2576145826152975325746183411351614),(1317,130870057179807956064346120),(1318,810740300292726824),(1319,1139547611097268285),(1320,119696643221691613122756674),(1321,1589817401732931613),(1322,175930383720496),(1323,13423386765),(1324,1878069769795043388),(1325,61150491971345420812094143837891797000),(1326,1157562001888608368),(1328,1220743),(1329,109955995115573),(1330,1540287703248609299),(1332,20736802824),(1333,1121500773102297238),(1335,139103388934308),(1337,1069618581506773910340428619824),(1338,15973802182),(1339,1720444885033402430),(1340,138551887462461),(1341,138004548583588),(1342,175929444237353),(1343,1657386792460812336),(1344,3023129),(1345,572025878663118910),(1346,69825498669118),(1347,9335070422577039343748),(1348,170428463505427),(1349,193522570109019),(1350,1396161518378606614),(1352,562996686692442132),(1353,14094708658021262041135),(1354,119860593524862),(1356,193521630584909),(1357,153936527171606),(1358,25502392379),(1359,153937332477957),(1360,188022998622275),(1361,13208945174268498165798),(1362,210015244607582),(1363,12101532530700077023273),(1364,14094897809210108289103),(1365,175930384293947),(1366,108312969494662),(1367,10920940888539839766533),(1368,114861382656092463298084908),(1369,10367538570177045381128),(1370,3837138962656104972296),(1371,14094897809208564785231),(1372,968378385771675814),(1376,1819512527466668073),(1377,1085494518957400239),(1378,981902380337037398),(1379,208919893893245),(1380,25703202876),(1381,108202698242201285109817351),(1383,153934379515921),(1384,34088887156744),(1385,1589840494832894014),(1386,238049972002821),(1388,15348159500319019548710),(1389,1153060609002537147),(1390,34087612088337),(1391,633901773896662832675353378978),(1394,382851051860410397),(1396,122408425186410819356295234),(1397,119688342092277903713206338),(1398,139104396042404),(1401,279256165937201174),(1402,25568968752),(1403,8523413684433464918150),(1405,31435871618512959398289416),(1407,436900846606368788),(1408,229253879316509),(1409,1860056473280561214),(1411,131957436063918),(1412,186922681647133),(1413,12101960372664677203976),(1414,1396172513025081391),(1416,1711436586065690677),(1417,9335178533710866424028),(1418,1544804499364626494),(1420,210565000568892),(1421,13208377720165357969481),(1422,14093884491596093440062),(1423,24763965520),(1424,4169459613798484279344),(1425,4612122919274128310294),(1427,132506319233197),(1428,15839584420),(1429,15839584452),(1430,15503753325),(1431,15503040581),(1432,15503507527),(1433,127006882062471),(1434,139104932995256),(1435,1139547611097268412),(1436,136905171460193),(1437,14093884491595489370191),(1439,1035925232349929606),(1441,53332421566486),(1442,208928685137965),(1443,1139548160853287132),(1444,1540278906820018231),(1445,137454457340082),(1446,1387141674270367764),(1447,124258304163973),(1449,69827377422365),(1451,77682819084261786960437417),(1452,186922681532445),(1454,77682819084264535739506857),(1456,186922681524277),(1457,15502729255),(1459,1387155418031472669),(1461,24763662384),(1462,194069507112989),(1463,2213848007115133894676),(1464,262470492295739760873408970758),(1465,4685855838077974929437),(1467,9224412488229828575378),(1468,14362935393),(1469,139104396001444),(1470,1017925679394881668),(1473,1396185707164614678),(1476,153936527015953),(1477,1616862088905768998),(1478,1720444884026638391),(1479,15503753380),(1482,1396185709312139317),(1483,13577312605488242302993),(1484,1135039063399170237),(1485,13577312605488242360361),(1487,235851083325460),(1488,4685968444013859700798),(1490,175930249560117),(1494,131957436039345),(1496,887308094182588581),(1500,127006882062505),(1501,572025879535558750),(1502,1860038328989499447),(1503,14094852773212156780599),(1504,140754199961769),(1505,226507918942295),(1507,563017030140936221),(1509,1878069769794977812),(1510,139103388999853),(1511,732948758678933967724783665156),(1512,15839584325),(1513,13577312602188096593959),(1514,61147003104704681136571173945312116802),(1515,38387896287281850679541840),(1516,208915598884909),(1519,2576128491667288936085707345477676),(1520,1139547611097129129),(1522,262463237744553761983627837444),(1523,108202698242201285311119367),(1525,382840057213919282),(1527,1017923480170299524),(1528,111225344864159682557190192),(1530,15034138697),(1531,1008926177124515936),(1532,262470492037476332790507159556),(1533,14906410421716219519017),(1534,1022632168259496368033604354070),(1538,828759099802173573),(1539,1153060608667254963),(1540,5637578773),(1541,434197),(1544,1040455773166313607),(1545,119687567288493311217205314),(1546,13503521126143398363185),(1550,1062973770565222597),(1552,130857387704359),(1553,130857387704455),(1554,15385147574503235821645),(1555,14093884498193834369086),(1558,76171182090801048517583012),(1560,69823804974946435258982551),(1562,13208422760010325221414),(1564,124826276857169123925016614),(1566,112163609419925),(1567,1062973768954380456),(1568,112163609419913),(1569,309517049676330112222436499502),(1570,1012738319093439253098075930628),(1572,103374594950228149008785430),(1573,1121520016099434630),(1575,2576128492272046993798198600974340),(1576,1842030525804879918),(1577,10920940906132697063460),(1579,10920981455571303841800),(1580,1720444884832075831),(1581,92364681314325),(1583,17614360255192095367082413534394785831),(1584,8818584112559025389730),(1586,1387137825308483604),(1587,123315119627687931564097602),(1588,1008859098793811989),(1589,139104395755684),(1590,1639371844329504829),(1591,981897982156111924),(1592,1819512527802261548),(1594,1035947774888738918),(1595,123151745458197),(1596,8456413205),(1597,132506319167657),(1599,132504305901737),(1602,111225344864159681416372293),(1603,208915598770229),(1604,75262347457872778935148598),(1605,208915598884917),(1606,1819512527668027438),(1607,92367365840936),(1608,1008905279020638229),(1610,103366375415977),(1611,127006747828393),(1612,1085469776657326242),(1613,1153060607996166317),(1614,981897982156128310),(1616,235853767778391),(1617,636377351706817655673439297705),(1619,1139548706112372898),(1621,1842018981268070406),(1622,14093884496544566591535),(1623,828762948495548566),(1631,1121520014353563700),(1632,1080990919329956006),(1633,16643694613),(1635,8523359642337515217047),(1636,572010484829167636),(1637,127007083274373),(1638,1040432131183337622),(1639,76472896937790899244826756),(1641,38386604889069510212108308),(1642,76472896937790899244826759),(1644,436900846740611092),(1645,1139547060267884750),(1647,139105067212964),(1648,1139543211977179300),(1649,47834460241940),(1651,127005875380399),(1655,1117019159009239113),(1657,999903581216817175),(1658,8892407130847169839230),(1662,77380144848953565548806312),(1665,9445818463005819134127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c09187e716f9 0x27c00c832d0136 0x49c3b640198946 0x27e20089c68137) (w 0x94a0e5c1fd09cd 0x14a2125c13f058e 0x209a17ac58f06ee 0x1e1a196c78718ae)) (q (w 0x2a4219ac7850072 0x206221bc5ef017e 0xe6459545a5923a 0x6942c743998736) (w 0xfe4222439b8546 0x7441c288e8888b 0x2a7417982ed0b36 0x289457645e1968a))) (q (q (w 0x2422f7c4f91656 0x128c52d4091824e 0x2e6c18c84b90f4e 0x7f4468806706a2) (w 0xd464f58410824f 0xae417581b30b29 0x1406280840c8367 0xbac340c941139d)) (q (w 0x9823b6c2d90576 0x18ae1fb80d10c56 0x1c22256c4ad0135 0x137427b47098122) (w 0x21be26b887289ef 0x10da279c4dd09e5 0x137c21a4437857e 0xe3e1cb838e886b)))) (q (q (q (w 0x712433c4d710cd 0x2d467141c583f6 0x2476342899c90e7 0x1ec22f0c6850bc1) (w 0x332c09249418176 0x10dc393494f845a 0x132c0f08168933b 0x4ec5f741e18aaa)) (q (w 0x7724d4c4a3192e 0x319c369836b08da 0x1b4e2c0859683bb 0x271e234850f1175) (w 0x19842bf81b31561 0x27ae37f88890e0e 0x3c407780cd1955 0x2bac1b5870b13df))) (q (q (w 0x32ac4014a2588d6 0x27bc02f805b0bbe 0x22a615f88a893df 0x28ae16c8ac918b1) (w 0x50c09d810503c1 0x2cac59484a30992 0x12d458a8b48820b 0x1d4417841e1896e)) (q (w 0x224c1118ac117f6 0x12d630186610ade 0x6a225bc70b08a1 0x1d462b9822b18f6) (w 0x202440d84d300e5 0x2f04218884506d2 0x214406887cb143a 0x20ac3ca84830eea))))) (q (q (q (q (w 0x1ec44a08cd280e7 0x224e09588dc8eeb 0x202442884d30681 0x145c4d487748683) (w 0x12c3e588630946 0x1e542968341108a 0x20ac039881b0862 0x1cc49b885a80e7)) (q (w 0xb6420a896e80e7 0x26a43ba87ca882b 0x211425185171862 0x31c3ca881b0682) (w 0x172c241836900e6 0x10c4415857b10c6 0x1adc5794073885a 0x34414187b10436))) (q (q (w 0xa043e5842d1056 0x1f2c16c879500e6 0x218c3ca80730502 0xd065b1841880e7) (w 0x9742b38b311691 0x17e40a3888310fe 0x19c06880ef0a06 0x1cc16c8079108a)) (q (w 0x2dc41a7436990c6 0x27a427686be8833 0x1354287814b03fa 0xa342b0893f0c92) (w 0x52c324c50f09aa 0x10b441546b785b2 0xda6218880906d2 0x9dc0b68a610ba1)))) (q (q (q (w 0x6411280c703ce 0x17e448a80ec8d7f 0x211435f862910fe 0x5c41a4827f0032) (w 0x202403383690f96 0x10b441583f700e6 0x22641ff40ed9036 0x2dc21b4c3f70c52)) (q (w 0x2194553843d0746 0x230c43f868b081a 0xfdc2fd85f90bfe 0x21ba1ffc31f09ae) (w 0x3c235fc3f712fa 0xda406580cf07fe 0x1cc0338851108a 0x206c05d842d1056))) (q (q (w 0x4ac461895486d3 0xffe0788ab50bf6 0x4ac3bac6f30e7d 0x230c2068307171e) (w 0x19c1b480f10bf6 0x20ac1fb80731012 0x206c07680bb085a 0x3b613f85d080e7)) (q (w 0xb921b4c0a91282 0x10c403947b1866e 0x241b8840680e7 0x1ed62b887b512e6) (w 0x63e0af818f11bd 0x217a44cccc910c5 0xe0c4db48df80e6 0x20e44a08cc8922b)))))) (q (q (q (q (q (w 0x2b54348493f91be 0x85c41c494191a6 0x98a4aac86311be 0xb9457b836d000e) (w 0xc441f2496f8946 0x1f2c1c8834887cb 0x22624bec85f12aa 0xfdc45c80c706d2)) (q (w 0x20e44aa87cb10be 0x25f452e846911be 0x14b442f88df1072 0x20e44c6873e86d3) (w 0xda6431836911be 0xda42e78391127d 0x217c4aa87cb11be 0x2a644db436990c6))) (q (q (w 0x10a44f080509133 0x1222028c40108fa 0x2dc223eca091826 0x104420583f907f6) (w 0x24fe0338a1e91bf 0x234c02c80450add 0x2702022c0b91956 0x76c022840b1282)) (q (w 0x23a456082f103aa 0x119c1fb836b0c5a 0x11a43d9404588c6 0x230c35481db8912) (w 0x1aa430189709283 0xe0c3cf848d0d66 0xfdc4a0840912d6 0x1e843d1890106d2)))) (q (q (q (w 0x19c01281769283 0x2b0417881d5061e 0x88c33486150c5e 0x28d45a2856f1956) (w 0x1e6c3d486610c06 0x102c05c84091282 0x1e841b48a9d07ee 0x76a012c7a31202)) (q (w 0x963d180250d66 0x180c464856f08f9 0x2e401286f90dee 0x1e6c3d4840b015e) (w 0x25043d087a307ee 0xdac65580ea804b 0x1142338463082e 0x2d142b78489153a))) (q (q (w 0x198430186a90dee 0x9434888c3120a 0x1e8448083691282 0x963d1879b0f52) (w 0x1164448a2f0b25 0x75628981490979 0x10bc21880250f49 0x2d4c39241db8f3e)) (q (w 0xc3e3cc83490f66 0x2bca20bc46909d1 0x27225ec2af0442 0x18ac060409d81a2) (w 0x3bc075803d007e 0x6000800301a2 0x98412e804306b1 0x42fc888310fe))))) (q (q (q (q (w 0x7d415d81990bea 0x27449882f105da 0x3122000c0d1097a 0xd22001c88310fe) (w 0x1b4c1b5403d8e9e 0xc44484ef074e 0x19644c589ed177a 0x2bcc17685610cae)) (q (w 0x1e6c3d48001007a 0x63cc80d10692 0x11b40be81a318bd 0xae4377861d0d0e) (w 0x1e3c4ba83af055e 0x1e6c3d487a70dfa 0x13641a481fd02f6 0xd040be403d8f3e))) (q (q (w 0x1c1c3808a350d2e 0x14bc093409d90e2 0x25e436d85bf0b2a 0x1974452888912c2) (w 0xbac32b86590cb6 0xd242bf84d903fa 0x24e414d8b8e8183 0x5f462981470256)) (q (w 0x49e033896112f2 0x25a41e783090ed5 0x3040938701195a 0x1ea42bf803d013a) (w 0x1e841fb83490f36 0x1e7c03384d903fa 0xc64172403d8f66 0xf6218803c813b)))) (q (q (q (w 0x1d2450e8431198d 0x1e9c2698cbe8183 0xf43bd80330182 0x104c3d480010f42) (w 0x13fc269879e8003 0x1eca01ec7a70862 0xf4060879905b2 0xf8a01ec0010826)) (q (w 0x13640fe81270cb6 0xf43bd834903b6 0x7f449283fe8183 0x1dec0ed806709b2) (w 0x5ee3d083f7007a 0xd24492874f09cd 0xd942788bde8333 0xb6c16a872b075e))) (q (q (w 0xd24296879b0f52 0x13bc1b241a38f4e 0x127c3d9872b0346 0xd240ed80010a5a) (w 0x10c437e803d0ef6 0x60bd80c10f4e 0x1934259870718b1 0xfdc0f082610c56)) (q (w 0x2e7a01ec2d901a2 0x1b1426d83211956 0x309438381dd0c5a 0x15fc322864b0c9a) (w 0x3044c982608183 0x3440b8879b0632 0x13a4236846f05b2 0xd242bf803d0f4e))))))) (q (q (q (q (q (q (w 0x3063d480330f32 0x77462c822103b1 0x309438281b304ba 0x26cc32b86ef0c9a) (w 0xc315869d0d2a 0x11bc01e80c1083a 0x1e6c2bf84e905b2 0xcc1fb83490002)) (q (w 0x1e6406887a90f42 0x1eb42e58bc10f66 0x142447840018002 0x19c3d08725124a) (w 0x665f80010ef6 0x6000842d0f45 0x1a9c32688a51159 0x93201ec6b30d52))) (q (q (w 0x1c2c2ee891d0eaa 0x3ac07780af00b6 0x1aa433086031112 0x2bfa060c9e30d66) (w 0x18241fc8445012a 0xabc15c89e5136a 0x2f1c4d38bbb0d52 0x2562bf84891306)) (q (w 0xbb2077c3f70811 0x28c2bb417b85b2 0x1ce43bd41a38592 0x76600084328367) (w 0x122435388a51359 0x76e1a480010f4a 0x1ad20eecb2f0b25 0x26ec51f820d180a)))) (q (q (q (w 0x1d24071828102be 0x22245ec89e483c3 0x1b242bf86ff13d6 0x215c56081988443) (w 0x1e6c3d48ae90442 0x43d283490f42 0x258458541998ef6 0x214c63786ab00a2)) (q (w 0x1e941c083cd0612 0x19c0cc87a10002 0x2ce428681db0ef6 0x191c29680010f4a) (w 0x2a244298a2480a3 0x1c1432686031192 0x1e6416c8c590e0e 0xd242bf879b0f52))) (q (q (w 0x93600087a508ca 0x93412481e100a1 0x43d28b390a1a 0x6ca028c7a103b6) (w 0x1443d685cf1782 0x76c59c850d049a 0x43d285910f66 0x7643d0879f0692)) (q (w 0x25b416b845080a3 0x19843ab89470182 0x1aa44448a9d0d66 0xc6c4b340c193c6) (w 0x128c02841b3878a 0x766000899080a3 0x8341c78c410321 0x32bc4dd813718fe))))) (q (q (q (q (w 0xa045e080e30b9e 0xf442989b483b7 0xf616c8a85097a 0xf341848223141d) (w 0x114431780cd0e16 0xf406482af136a 0x269c15c824d0a36 0x1e6416c8453150a)) (q (w 0x1d243d9857f03b6 0x1e7c2c8879b0f52 0x1443d380010f4a 0xd240ec87a30f42) (w 0xabc15c89b4807b 0x11940cc85bb1286 0xf341ea87b3012a 0x1dec03384d712ca))) (q (q (w 0x1e7c3cd87a9007a 0x1443d380010f4a 0x28ba01ec3490f42 0x241437b859317b2) (w 0xcfc04a835108ca 0x15fc18e8323079a 0x2794448862e8333 0x230c45288df0446)) (q (w 0x1aa435382af0572 0x7662bf848d130a 0xc8c0ec83d50331 0x1e843d98199863a) (w 0x1e6c1a480010f4a 0x1443d3803d0f52 0x12cc5dd403d8f3e 0xcc3d9846912fe)))) (q (q (q (w 0x1e941a480250ef6 0x10bc3d187a10002 0x1e82019c7a9007a 0xf421787a313b6) (w 0x1eca028c0010f4a 0xc3c47c850d09a2 0xcc3d380510632 0x10bc3d180250ef6)) (q (w 0xd2400087a5007a 0xaec2f0848c8003 0xce024816e804b 0x26fa01ec05f06a5) (w 0x43d74051819a 0x5be1dc87aa8003 0x2b120edc57f1299 0x2c9a0f0c45508ae))) (q (q (w 0x27544f1424d8946 0x57c0c682728537 0xb2600c8000831b 0x206a16bc9f71245) (w 0x23f2187c82b06d2 0x26d421a431b8a8e 0xd0643987408643 0x11a445c855f134d)) (q (w 0x53c3a381de8693 0x75e16f81d70a36 0x2a320efc3890cc5 0xfec0ab42df8c9a) (w 0x43c1de810a82af 0x39406e81248217 0x44928c0881cb 0xd4e21b8730821f)))))) (q (q (q (q (q (w 0x10a21accadf0001 0x3c62543298652 0x2c44495824086cb 0xe9e3ec87268703) (w 0x8fc48986e30c7d 0x32742bb82190146 0x4282859d0b52 0xef64ce87ba8147)) (q (w 0x1c9a1f1c7730cbd 0x1ce43be43ff93e6 0x10d6118809e883b 0x23341518c9d034a) (w 0x333c004800715ee 0x30fa222c3e70946 0xdb428285290336 0x225a222c4a3088a))) (q (q (w 0x5ae09c816b0bde 0x1f1c4f1867b0e4d 0x43a689f902d6 0x3182259c7b90f76) (w 0x100c2bb80a3045e 0x1674095813d0d3e 0x289c3a68b2b171e 0x4e43e383d50f76)) (q (w 0x12cc2e284451822 0xf9c25184830112 0xc1c1d340a38f72 0x17143e383d50146) (w 0x28e3dc87bb0966 0x17145ab841d0f8d 0x4e605187b90946 0x1c82117c7390f8d)))) (q (q (q (w 0x1df411783a78bde 0x1ee40518139120e 0x4e621783e68147 0x28c3df842d07cd) (w 0x28c44d040a38272 0x10b43de877d06b6 0x156220ec7bf0f76 0xdc48d44458ba6)) (q (w 0x136e24c84448967 0xc5c2548143187d 0xcdc1b689730a16 0x132c264819b02ca) (w 0x4420b2c4a302d2 0x7b462581ef00a6 0x219bc3b70546 0x145c4d484e9933a))) (q (q (w 0x28c3e584a30af2 0x10743df87bb0862 0x13a648384e889ff 0x1eec05187cb09fe) (w 0x172c27444ff883a 0x1efc3dd841d09fe 0x220ec0a30f96 0x1f2c48384e99432)) (q (w 0x4ec27444ff8146 0x28c3e585430952 0x13fc251841d0112 0x325c65189a88a13) (w 0x28643e545138946 0x15e428b85130002 0x1eec27f84a30a12 0x238417944ff8146))))) (q (q (q (q (w 0x1a5c338823a8a13 0x46c38387010bd6 0x1f2c1de80008477 0x263c20843bd8146) (w 0x10bc11787b88a5f 0x8be27f877d083a 0x1bb41ffc30707fd 0x6a411389d9193a)) (q (w 0x8bc2908523164e 0x1d3421787b90f76 0x1df4251841d0112 0x1f32117c3bd09fe) (w 0x143405187cb09a2 0x1ef4251841d0112 0x13d43ea40a3845e 0x22428683d509b2))) (q (q (w 0xf14174422f8946 0xba63b7899511d2 0x2a2c17482ab10f5 0x197c3598c6510a6) (w 0x17ec300860311da 0x19c155c0bb01e2 0x1dbc64685a685d3 0x1fc4174881a877b)) (q (w 0xc3a268c851083b 0x13fe40484f5885e 0x45e0879509a2 0x1dd2268c8630032) (w 0x13d4404812b00ce 0x22426885430952 0x1e5400c80010946 0x63e3a8818e89eb)))) (q (q (q (w 0x13442a484f50502 0x128c56180890bb6 0x152433a818e89a3 0x128c56182811782) (w 0x59c2a58b32831f 0x8b42fe8aad05a2 0x4ac00c80010432 0x2e94581865689eb)) (q (w 0xbfc06c827505a2 0x20742bf84f50fa2 0x15e425384a9006e 0x128c044850d0a86) (w 0x13d600c80011432 0x33f42ad803700d5 0x640c7831b0952 0x5a01bc4a30112))) (q (q (w 0x2764219406b9296 0x1ac17f8313001a 0xdc27e84fb0352 0x2242908ac30906) (w 0x92421940378946 0x128c24180370662 0x46c406403789ea 0x276458886ef114a)) (q (w 0x207400681a90afe 0x1ca438784ed09fa 0x2b0c28680371656 0x128c044818f0a42) (w 0xde00c80011432 0x92411d81db0e61 0x12a4556812b103a 0x24e427e8319094e)))))))) (q (q (q (q (q (q (q (w 0x8b411582650352 0x13d42bd80370432 0x22415a8ac30a1a 0x640008a190946) (w 0x640008a190eb2 0x1bcc398403789a2 0xf540fe850880d7 0xc4c3c288170ff2)) (q (w 0x12e618804a83b7 0x254a10cc50b187d 0x14a426683bb077e 0x2943da8ccd06ae) (w 0x8b425180890142 0xdc2e78bc10af6 0x862050c0190906 0xe6c0cf82e506da))) (q (q (w 0x6405085770b1e 0x2f0411684a30112 0x28624180370b9e 0xdc4172835712e5) (w 0xcc409280a106ee 0x28601b84a316f2 0x3334131836d0a51 0x9240728125045a)) (q (w 0x128c04480a1085e 0x286440b40a1806e 0x16844f840a590b6 0x1ce440440e59432) (w 0x804072823b8f2a 0x2eb40f7808d014a 0x24f41cc80890a52 0xdc251848306da)))) (q (q (q (w 0x4f40158b2b09da 0x40508315171e 0xdb43d8413d8032 0xefc294431b800e) (w 0xfc21ccc4a30112 0xe6404643b38766 0x120c25180890766 0xad450c81da8733)) (q (w 0x22428680a50476 0xb445884a909da 0x128c09e8973155a 0x2840038009006e) (w 0x39209ec0190002 0x13b4274878503fa 0xc4c052830f1656 0x28409e8ccb085e))) (q (q (w 0xde00c8001006e 0x14f2050ca3b0a11 0x7f41ed8acf1502 0x2860fe80a0814b) (w 0x180c2f5837f0e61 0x16453440e58cc2 0x10342b3847b020e 0xf244db80e50d22)) (q (w 0x3421d80a107a2 0xcf424188cd098e 0x143440680bb0036 0x58c1ef85288037) (w 0x1c5400d84cd06c2 0xcd440680bb014a 0x4ac01584ed085e 0x14341898b4f1656))))) (q (q (q (q (w 0xdc4cb85d90112 0x6e00c80010946 0x286046805700d5 0x28438a83db1205) (w 0x29bc095802f037e 0xeec1df80f90352 0x3646668529160e 0x1014251880d0176)) (q (w 0x8b400c80010bb2 0x2a1c0928307085e 0xdc04480190036 0x18f200dc4a30662) (w 0x12a00dc01b0502 0xa040af8bb9084e 0x131c213404b8946 0x2d2c21180f28143))) (q (q (w 0x12a453780a58b3a 0x10cc124857b155a 0x6466780090906 0x39625180370096) (w 0x39459585070149 0xb941b683bb13ce 0x15ec21980a1099a 0xdc25180890906)) (q (w 0x2c7c29e40a18096 0x2961cc82011336 0x13b4017802b1466 0x2242868b2b171e) (w 0xdc0258019199e 0x85405240e58946 0xc42548a6f09da 0x100c0728aad005a)))) (q (q (q (w 0xdb41dd8429199e 0x1334172816304d6 0x12c01b80890a1a 0x128c12480a10032) (w 0x44c225839c8063 0x27c1338579084a 0x30fc2828ccf001a 0xa8c0f6819b03de)) (q (w 0x2240188333098e 0x6402580370946 0x1ce43fd40318142 0x6c0258031066a) (w 0x6e00c80370bb2 0x12c40282e90f21 0x10bc00c80010fd2 0x6c413881710ba))) (q (q (w 0xdc00c85d90686 0x2f84128401b8146 0x6401b801b0b8a 0x46459b401b8146) (w 0x1fe2018c01917c2 0x1e1440b871300ca 0x72418d8144806f 0x128c5958b8f12e6)) (q (w 0x203c21b87328113 0x136409386f48143 0x20e42bf81fd1622 0x20ec3c488350ffa) (w 0x15fc1c040a5885a 0x13b4052800081cb 0x29600c8b2b085e 0x136404680630e2d)))))) (q (q (q (q (q (w 0x203c3fe893d0176 0x7bc2168789106a 0x26bc0d48ce70ece 0x141400685890802) (w 0xbc000809b0946 0x7240a2802b085e 0xc645c780191656 0x712031c0a50666)) (q (w 0x1ff438b80bb09b2 0x10b43c48835101e 0xb9458383bf011a 0x133426481631466) (w 0x514015842f00c6 0x2e3c095802f0392 0x6400084a31656 0xbe18a800c8057))) (q (q (w 0x1bc2031c0bb0a5d 0xd3c18c84cd028e 0x2ec03384d900c6 0x20d440787fd03fa) (w 0x128c216842f0f12 0x64000802b060e 0x2c42015c0a30036 0x12a411e84ed0ac2)) (q (w 0x241409585eb0dee 0xfdc20685010d22 0x1cca031c2b50176 0x26e093865b12b2) (w 0x9b42bd849b0221 0x15dc052c26504de 0x240cf84070b1e 0xee41da83170432)))) (q (q (q (w 0x312c044836d06ee 0x59c26480190862 0x405084a30996 0x1cc41c40f38032) (w 0x101c0528b4a81f3 0x98c0cf800905ea 0xddc1dd83bf0432 0x1334172816306da)) (q (w 0x29621880190946 0x66c61f83970431 0x10c404480a50546 0x27c2052c0190946) (w 0xa8c0cd8c3f09da 0x1e240fe80010946 0x3e441d857f106a 0xc1c031880e8233))) (q (q (w 0x464172836d12e6 0x3e425180f3014a 0x6c01580190002 0x2d8c1a740638146) (w 0x69c30f866d065a 0x209c3c384d900ce 0x2941838088814b 0xad4218880d0ff6)) (q (w 0x640008063103e 0x6c07c80a30056 0x22601c881e80c7 0x20341838a3b0149) (w 0x4ac03540a58ff6 0x1fec03380a5171e 0x17643c3881f0862 0x64000802b00c6))))) (q (q (q (q (w 0xc2015c0a30036 0x902018c0190452 0x2c4437c85eb1922 0x20ec40782b50afe) (w 0x16341d440638002 0x1d0449280e480d7 0x1662052c001056a 0x29600080a50d36)) (q (w 0x1e143fc80670de5 0xea42be80a50e5e 0x10c421682e30596 0x48c09581a900c6) (w 0x2cac5c784ed09fa 0x128c56180190002 0x83a031c03101f2 0x175a052c4a90966))) (q (q (w 0x10b424a84990a8a 0x9a403540e58b96 0xb2c1dd84cd001a 0x128c24e85d70252) (w 0x44a035c0070032 0x14841dc84cb04d6 0x1634150802f11ce 0x24e2017c4a30aa6)) (q (w 0x101c13483771896 0xb2c0178b4b054e 0x24dc018806b0926 0xc5c00380090456) (w 0x6a42a980e509f6 0x642e580a509fa 0x10b421885691586 0x11245a5402f8946)))) (q (q (q (w 0x8ac017845d0b1a 0x29427e84fb0352 0x10c421685cb0ad2 0xc42518ac30032) (w 0x6400080630142 0x28c015803101f2 0xcc44a740198036 0x1e740c7804b031a)) (q (w 0x128c05180190502 0x6e57481928033 0xae39780390e61 0x2ba2017c0c706cd) (w 0x1fea018c48910a6 0xd02025c8090bb2 0x1ae00c806381a2 0x28e01c8a1906d1))) (q (q (w 0x502035c06b1059 0x29618386ed19ea 0x1bea072c21b1385 0x202a079c0190436) (w 0x3cc31f86010e96 0x2a54004843481e7 0x149c61f8505199e 0x466251819b034a)) (q (w 0x14a457b836d19a9 0xe9a091c4a30546 0x46409181298b8a 0x1ac00c82570282) (w 0x8cc0b880f310c6 0x17ac4498b8e81e7 0x278c48186b3060e 0x2ec40583d50032))))))) (q (q (q (q (q (q (w 0x464216883a8233 0x29740b5411980d6 0x21743bc8a1910c6 0x3ce07987970232) (w 0x217208cc42d00d5 0x252209ec83b0e72 0x26a464b8b57005a 0x21720afc4a3120e)) (q (w 0x58e0a08543045e 0x148c05289d90351 0x58c2bd8243027a 0x2e3c0e4868b0db6) (w 0x3c41838bd10bfe 0x57c3cb80670fca 0x1ac3bc84a30282 0x31e440580f30002))) (q (q (w 0x10bc08c883b0e82 0x12a2035c81d00d6 0x197c0d740a58a86 0xae42fd86011112) (w 0x46616984bc81e7 0x4f625185170a25 0x58e0008283120e 0x95c22284950bad)) (q (w 0x59e2bd84a30032 0x1cca044c089101d 0x149c091418d8576 0x2e3a091c01904ae) (w 0xaec523418f911e 0x6964398732833f 0xd220d3c2bb1455 0x323c3ca41af85b2)))) (q (q (q (w 0x6860d08bc2837f 0x69e2bf81a70e61 0x3445c480030bf1 0xe40288270e32) (w 0x98a0d7c0d1035d 0x71625181650c36 0x2fe20e4c5151741 0x76e54f89cb1532)) (q (w 0x236c464846b1512 0x196c32f8a1b1106 0x2a14178850d0cae 0x1ff416c81fd1672) (w 0x20043c188050ff2 0x80600c8257074a 0x28941b583c51741 0x2a1412b83a513de))) (q (q (w 0xbc40fb8994841f 0x229432f819d0b86 0x95c1d285f90c02 0x324107421585b2) (w 0x83e16c82151536 0x85618387e50e65 0x69210ccbf70dda 0x2d8c5a4422d81a2)) (q (w 0x1c04326869704c2 0x34416c8c590e0e 0xb7c383422f8032 0x34416c8c59045e) (w 0x2d4357422f8032 0x143411781a68477 0x69e035857f0032 0x6412b84db02cd))))) (q (q (q (q (w 0x3e40d385cb0946 0x24dc2e58283074e 0x63a0b3c4330002 0xe6c4b7418f8946) (w 0x101c0c782431696 0x48400781c506e2 0x6412b84a30506 0x115c12385b8834f)) (q (w 0x245a0e2c9990a0a 0x5842da85270b12 0x11542d18b7682c3 0x2cac121824702c2) (w 0x2f340e28317171e 0x4840078007034e 0x15a4251801904ae 0x13643fd400f8506))) (q (q (w 0x288400184cf0ca6 0xb6403e808d0e22 0xcd42e9814100e2 0x51c18c81c5179a) (w 0xec40b484cb03d2 0x29d42518c231896 0x10cc2bc800f02ca 0x400c82570506)) (q (w 0x1fec03287148007 0x23401b8039104e 0x13b41838a57005a 0xc0a184a9171e) (w 0xcd462581e90762 0x308c0b484cb0ba6 0x15e4007816514ea 0x400c82570506)))) (q (q (q (w 0x592001c4330946 0x124409e896f066e 0xc2bd85c70936 0x6412b843302ce) (w 0x8b400c40038002 0x207c218880f0862 0x27b2001c0030862 0x3e08284ed031a)) (q (w 0x3c41a84d905b9 0x132c2bf82d9028e 0x128c00c82570282 0x57c3c487fd00ce) (w 0x3e216842f0002 0x20d426c81fd0135 0xde07c87890ffa 0x6a411389d90431))) (q (q (w 0xdc12686470a46 0x1d8425180f9001e 0x1e243fe8067101e 0x10b4217800102be) (w 0x19cc04e834e801f 0x5fc18b862506da 0x12a4183812b0286 0x19c25180011656)) (q (w 0x143452a8140806f 0x1b6401b84ed0a76 0x13640fe81270cb6 0x1e240078129106a) (w 0x10b4217815f0ffa 0xe00080190006 0x2f92007c11f0a05 0x1dbc54489cb153e)))))) (q (q (q (q (q (w 0x198432686031556 0xde16c8257074a 0x19612b83a50181 0x128c09d80a51671) (w 0x1c600089070006 0xa941e68737041d 0x2324176848d0576 0x316438387050cc2)) (q (w 0x83a03ec2d90afe 0x214440d87e50612 0x1ac033807d0e7e 0xc59c850d0032) (w 0xc24107806a80fb 0x205c424873b0fca 0x19c19e807d0252 0x6439c8b390a1a))) (q (q (w 0x15fc515407d8006 0x14343ca81bf00d6 0xcf400c8b390252 0x1042046c07d0006) (w 0x230c36d80f102aa 0x1acc35486ad0c06 0x2343c883d513c6 0x1e1439180b50006)) (q (w 0x236038807d80fa 0x7c20d80cd1135 0x173a00fc257074a 0xcf4001848316ba) (w 0x23403e8001120e 0x23620b880c80fb 0x64001841700d5 0x20340d0806a8137)))) (q (q (q (w 0x6404ec7f9085e 0x209a052c07d0006 0x47e40280c1885e 0x9345228523194d) (w 0x17142518b390bb6 0x164401c811f166a 0x29403e80030002 0xae401b87068243)) (q (w 0xb642bf84530b7e 0x1c4286878700d6 0x48427f80191672 0x1f408f8003014a) (w 0x1aa038c42f1046 0xc0528019042e 0x1ac53c8452814b 0x13fc00c80a500e2))) (q (q (w 0x58a038c07d0242 0x29603885910a5a 0x29e4090c3e312b1 0x1e0c39687f903fa) (w 0x1f405280710b22 0x7f415d8120824f 0x10bc40687310f0e 0x26c0528071024e)) (q (w 0x29646088228137 0x4863c1842f0f0d 0x49e05780b90d41 0x1fe4094c42f1019) (w 0x14cc0ce88e8827b 0x295449081f903ea 0xb645458a99091a 0x1aa432c8257074a))))) (q (q (q (q (w 0x80403541418dfe 0x1c429680030906 0x12220aac42f00fa 0x57c0aa416195a6) (w 0xd420aac42f0002 0x272c54f8a990a22 0x220c46d88c91512 0x195c32d865f08d6)) (q (w 0x7f42868a551436 0x230c16c81211672 0x13fc01c80a50282 0xc038807d0136) (w 0x1bc462415f8032 0xb640da871502be 0x1c43fd857900d6 0x13fc01c80010032))) (q (q (w 0xc0aa807d0136 0x241c0af806a80df 0x6404e800100de 0x2faa001c07d0006) (w 0x10c440f406f94c6 0x8cc04785910096 0xb6403740718006 0x8cc047813d0436)) (q (w 0x10bc03580190006 0x18dc4528b8c80df 0xd5c5c7812b11ba 0x1ac09e801905ca) (w 0x2ce41dd84610a1a 0x12c251808f00e2 0xc119859100de 0x1f42e2889680fb)))) (q (q (q (w 0xeec5628589088e 0x265c0388b39011e 0x1644037804b0946 0x24e203ec0030466) (w 0x2bb4595818306ae 0x8cc59a822909f2 0xbc089409b8006 0x4ac46e863f0c02)) (q (w 0x7b41ab81ef171e 0x16240d182e50a52 0x4f400c8257158a 0x265c0388b39011e) (w 0x12c04d807d0946 0xc119859100de 0x232454c89aa805f 0x2ec31f8601120a))) (q (q (w 0x97c1688cf2813b 0x19120aac21b1346 0x6a42a98155030a 0x4ac5c78a6f060e) (w 0x24e40a3809d020e 0xe7c19583bf0a4e 0x1f404d811f005e 0x29410d84a31672)) (q (w 0x1d7400c813d0176 0x1bc0258071011e 0xbe00182330b22 0x8c2025c2b311c9) (w 0x2d2c172829906ca 0x16242268b470b6a 0x124c2eb83bb122e 0x171c251801904ae))))))))) (q (q (q (q (q (q (q (q (w 0x8cc017833d0866 0x7b4089406f8006 0x312c0298c23009e 0x16245a381a305ca) (w 0x128c00c8257122e 0x8cc017833d0866 0x552027c06f0006 0x14e1dc83b71842)) (q (w 0x13240a383bf02a9 0x18dc44180531272 0x68c2da82a910fa 0x2034251801904ae) (w 0x1c60018233011e 0x149c265815b0509 0x13c038858b0352 0x1d7400c825700de))) (q (q (w 0x128c2e38c9b0af6 0x23c017833d0866 0x1502027c0030466 0xaa43f582d90dfe) (w 0x16e42d88183060e 0x14140c78c3f1656 0x6464d806b009e 0x23c40680bb0946)) (q (w 0x171c2bd80030466 0x13e017833d0866 0x1be2518c1d1655 0x24e426481830245) (w 0x237431b888300a6 0x203425180190256 0x14e0018233011e 0x2d2c118829f0215)))) (q (q (q (w 0x24003840701ce 0x68c0298b8f062e 0x784247806f0b46 0x115422b84970bde) (w 0x10cc2e3857b009e 0x8cc047801904ae 0x128c017833d0006 0x50446188de8013)) (q (w 0x12c06687370e76 0xa6a027c2d9110e 0x13c40b872f0566 0x1ac16c816108d6) (w 0x2ce4286802f0032 0x13e0018233021e 0xcf42e2816b074d 0x1cca017c405005e))) (q (q (w 0x6403582d90096 0x24216802f009e 0xb6402540098006 0x199420f402f8e62) (w 0x65c43e86371106 0x14c412f404b8436 0x1c1c380864d0d2e 0x1ac28684690236)) (q (w 0xc10d880f1672 0xcf400484ff0862 0x12a027c01901a2 0x6402784a3056a) (w 0xc19e800909fe 0x13e21787310097 0x241437c81dd0821 0x4ac11f863f0bd6))))) (q (q (q (q (w 0x2ec00c821b13fa 0x10bc001880d0946 0x280c19e800909fe 0x18fc482804b101a) (w 0x13fc02780b31152 0xc10d833d085e 0x24b2025c0090032 0x740028607052a)) (q (w 0x40c08080c9019a 0x180430680f101d6 0xe9445482bf0c7e 0x2cc00c821b04ae) (w 0xd1c246404f8006 0x2324029c0f10822 0x12c4048601120a 0x18fc5b3404b8012))) (q (q (w 0x86c027881b0096 0xc05980090032 0xc1c59685988097 0x2cc57284110abe) (w 0x86c454863f120a 0x2032027c0190006 0x3e4027880f085a 0x1cfa025c0090096)) (q (w 0x2864001404f8012 0x12e025872f009e 0xc07c859f00d5 0x6402580d10012) (w 0xc16c87648013 0x1ac004801901a2 0xa0c00040038096 0x1fe40cf872c8013)))) (q (q (q (w 0x1fe401c80731016 0x277a00cc42d0ff6 0x62025c21b05b2 0x15fc4e340198862) (w 0x1ae0a5808a809f 0x22ea037c8bd11a9 0x28f44d540718abe 0x1e343918c5b16b2)) (q (w 0x1f6001879280e7 0x10c43c9408b8f16 0x16440df8452811f 0x26d411085be8137) (w 0x15fc4a182b9055e 0x2924493806e813b 0x4843ab879707aa 0xc3c5878d0efe))) (q (q (w 0x1be3c287910826 0x2963c382891145 0x1e12073ca6b0001 0x5b2052c0a9014a) (w 0x9fc3f181e714c2 0x31c3c28a4d0006 0x1df404d8796820f 0x11204dc795020e)) (q (w 0xfe41e285fb01e6 0x270413e80eb0abe 0x1dfc037852d0136 0x104c09080a90f1a) (w 0x1163ca80a50f0a 0x11418483cd1205 0x29420981210f0a 0x7643cb40458152)))))) (q (q (q (q (q (w 0x1e2c3c6877f00b6 0x6643cb406f8006 0x1aac4b0806f069a 0x4841848853079a) (w 0xc3c5878d0efe 0x1be3ca83630826 0x27204dc0e301d9 0x2284542809515d2)) (q (w 0xc3c5877f0f2e 0x26c3c6877d00ca 0x1bc3ca8783149a 0x1162178785008a) (w 0x1d7c4f183d512c5 0x1be3c180030f22 0x7440d6889d0479 0x260a04ac2ed05e6))) (q (q (w 0x27343cb409b8b02 0x1e5402281bf0f0e 0x2964a28000813b 0xacc4ee856113bd) (w 0x3ce05981ac81db 0x334064801d0bb9 0x13ac07580f10206 0x41e33086030c1e)) (q (w 0x42e34886f91409 0xbb40fa829305c1 0x19843ab810712b2 0x41e15d860f0202) (w 0x43e085860f0205 0x2089c24f0001 0x94c000411b84fe 0x48e12a8000823f)))) (q (q (q (w 0x20a0c2250001 0x89c0004155848a 0x586162800082bf 0x209dc13b0001) (w 0x50c000413f827e 0x58e11982848287 0x20a2c2330289 0xb1c0004165848e)) (q (w 0x5a6483800082cf 0x29320b5c97b0001 0x1744000417f8466 0x6361c880008307) (w 0x20c7c9fb0001 0x25dc00041978386 0x6860f380008333 0x20d1c63b0001))) (q (q (w 0x284c00041a7940e 0x7162f680008387 0x20ecc7530001 0x8cc5d841dd9312) (w 0x7b664a800083cf 0x20f7c8c50001 0x92c0004201938a 0x4160828000841f)) (q (w 0x210cc7e30001 0xc4084001849a 0x1a0a112c8190443 0x27fa113c0df01b2) (w 0xe44104229857a 0x70c255422f844a 0x8ce51188068463 0x2c8a055c0ab0415))))) (q (q (q (q (w 0x157c5e3420b8576 0x96c2b286508487 0xe41b442459216 0x23b446183f4848f) (w 0x92e44489ce8493 0x322c37b88c90061 0xad42bf8681077a 0x20840018828849b)) (q (w 0x15845c58c34849f 0xb641464251851a 0xb6452442538296 0x1dbc3bb889e84ab) (w 0x754053425b85da 0x8f4096812f0aca 0xafc11a412d8482 0x97e068861883ab))) (q (q (w 0x98e27e813f095d 0x9962d68d030331 0x99e43f88a5119d 0x99a043c0870781) (w 0x1b2133c4690a1e 0xadc156841b03ea 0x122c1e4862d07b2 0x1c82036c6570d4e)) (q (w 0x2c6446a42698b8a 0x84a136c591037e 0x54c3c483d503f2 0xb5c021842d0242) (w 0x1e4c3c6890b1872 0x170c16c82db10ae 0x1c8a109c7870a1e 0x39c109863716ce)))) (q (q (q (w 0x158416888a101c6 0x1e4c28789230b86 0x9be3c282470f0e 0x54c3c483d517a5) (w 0x12ec021842d0242 0x1e342ae8587186a 0x10e12b87870a1e 0x4843c483d517ad)) (q (w 0x10c3c38793085a 0x1b6c38086bd0f26 0x1e14123826f0e06 0x2ec120404384da) (w 0xbac16880e301ce 0x7e429d81b90376 0x1e1c3c9850f0086 0x1b6c38385eb0cc2))) (q (q (w 0x1e14123826f0e06 0x6ec175404384da 0x1c8a0a9c1f90a76 0x1e345458a9900da) (w 0x7c176406d8efe 0x1e3421887830e46 0x2a240a986030e02 0x228438f814f0c9a)) (q (w 0x143c3c987030db6 0x1c1c33080430efa 0x1e2200fc26d04de 0x2294464801f00da) (w 0x7e136826f0e0a 0x14b4258842f0ebd 0x9b412387870f26 0x1e2200fc01f0f0a))))))) (q (q (q (q (q (q (w 0x1e0a021c42d008a 0x1e241fb88650862 0x9a4021809d0f0e 0x1e443c286970f26) (w 0x5fc0c64045803e 0x228404e87890b96 0xcd412388710f26 0x273a036c7850f0e)) (q (w 0x11437a8795037e 0x1143558488829f 0x28e459f855682ff 0x9ec215842900aa) (w 0x2284286847901c6 0x15f42e085bd05a2 0x17245898c070ada 0x53c27c817f0f12))) (q (q (w 0x12c4022870100da 0x7e3cb801f0f22 0x1e24022c42d0f25 0x1b605d834a80ab) (w 0x95200fc01f0115 0x1df43c2877f0f1a 0xac4284408b8f16 0x6ac0fc82e301ce)) (q (w 0x232423b80e30e8a 0x1dfc3c685390dbe 0x39a0a7c3d509a6 0xb4417382230492) (w 0x292459086a90646 0x13dc18489e300de 0xcf43bf878d0c5e 0xf5428784d30a5a)))) (q (q (q (w 0x1be04e85910f0a 0x7e40dd8b6b17e1 0x143c269814f00de 0x1be04580e30f16) (w 0x154232846b0f26 0x2f52045c07d003e 0x1c1436d88c910a6 0x2742c888570e06)) (q (w 0xf54232846b0f26 0x134c3bf80450f12 0x24a022c78b0a1e 0x143c26982db03ea) (w 0x53e5e98c34813b 0x22c02a809d0f15 0x7e00f807d008a 0x1e443c982690085))) (q (q (w 0x73c61a401f803e 0xf445744043930e 0x16243748328808b 0x12a202ac56b0ada) (w 0x4843c9407d955a 0x1e5c209801f0117 0x1bd422188f0803f 0x15fc39181bf0b2e)) (q (w 0x1e1c19a82470f2e 0x91a00fc785003e 0x41c08541218c42 0x91c0cf81bf020f) (w 0x1e442168787066a 0x1e14391877f0f1a 0x189c0c6877c82ff 0x1e1c123831f0c42))))) (q (q (q (q (w 0x316c0bf842d0b96 0x1e2c39187830f0a 0x116a0bfc7930006 0x6e60bf801f0b22) (w 0x119442b809d00dd 0x1e2c3af826f0a1e 0x1a9c45287930006 0x1e1412387870f06)) (q (w 0x23cc039406f8a5a 0x214c32c85fb012a 0x19ec12484851516 0x2fc3bf878d0566) (w 0x5fc3c487850e46 0x84a039c7970f06 0x1a9c03788a508d6 0x1e0c3c8875f13c6))) (q (q (w 0x1e5c3c281b9048e 0x1e243c980030f16 0x2dcc391406f82fe 0x5943be84af060e) (w 0x2cd459b811b0552 0x1cc3c9806f09f2 0x1e140dc87950f2e 0x1bc19e808a80df)) (q (w 0x7c22d87850072 0x196400d401f8906 0xe0c05c89b680e7 0x26aa045c4090816) (w 0x47a04ac4110706 0x23c037409d8726 0xcea00fc01f0f12 0x23ba037c3f7016a)))) (q (q (q (w 0x1e43fc408f88ae 0x1b940018c74817f 0x143c20a83ae82ff 0x17741de41b981a2) (w 0x78c13941bb8bce 0x242c4528084837f 0x7b400f40858a1e 0x4b43fb8be683c7)) (q (w 0x159410e821f025e 0x4b626b823d0482 0x7b606480cd1109 0x84e40e80391059) (w 0x876461888910e9 0x95638980390e29 0x4fc11382e304e9 0x1d740a0816b014a))) (q (q (w 0x31c167416b8236 0x66401581a1016a 0x209c0fe816b0552 0x1d74406811b166a) (w 0x9b62b389c082d7 0x220c136893304b9 0x97605a80eb0bf2 0x81441381b504a9)) (q (w 0x7c09d81891932 0x1d740a3814b04b2 0x8bc015825d02c2 0x1962102c80d0006) (w 0xbb401585671602 0x95616c82a91252 0x135403580850c39 0x1494043406b85b2)))))) (q (q (q (q (q (w 0x245c1ab835d08c2 0x16240d48311134e 0x27fc56d82290afa 0x1ac4138b370b8a) (w 0x8bc3ae812b027e 0x16ca035c2d90006 0x13e42e284a90ad6 0x9664068255010f)) (q (w 0x5c412b81631669 0x7841f0826482c7 0x1d7427c808704d2 0x209a12ec17102c6) (w 0xb6400188210c92 0x243c56d813084df 0x9741f08265023a 0x13e413481e102c6))) (q (q (w 0xc0b885c50eba 0x1b41f787148263 0x28ec43e863f0c02 0x6427c880d02d2) (w 0x4c62e28131003e 0x1fea0b1c2491421 0x203421880bb0dce 0x2f8400f85c5031a)) (q (w 0x79a098c1310f7a 0xc0438229023a 0x7860b882a90b8a 0x79e05b805d0db9) (w 0x1b7402c80990375 0x3ac4768659120a 0x20b4120863f0c02 0x208c36e8067027a)))) (q (q (q (w 0x97648481e10fae 0x5d40b98aa30aa1 0x9243f0835d0d76 0xc1c24f880d0866) (w 0x4ac27c84af0952 0x20840f0890904ba 0x5ce09885c50006 0x1ef40a582591059)) (q (w 0x20842e28173031a 0x188c43341e18006 0x954035425980ce 0x4c440f8129105a) (w 0x5cc0c687bd0296 0x78400188210b8a 0x2cdc0b28b3480d7 0x272c058873084ab))) (q (q (w 0x18941a286010cba 0x1ac3fd886704b2 0x6343de81e10256 0x20843eb882302e6) (w 0x2942035c5c50006 0x3ac429805f12da 0x2c630088c901e2 0x2b120b9c13b003d)) (q (w 0x15ac2c487090dd2 0x171415489ff166e 0x22da0f0c06b003e 0x3c40818b59003a) (w 0x32419e860d120a 0x10cc31f85fb019a 0x5a443e82490842 0xc1c5b94259816a))))) (q (q (q (q (w 0x1cc412c880c84bb 0x2f843de81310b8a 0x1ae0f0806b003e 0x4c61b6837708b1) (w 0x29f407882370401 0x29cc3308603146a 0x7f41ea80670ed2 0x1c60388afe83c3)) (q (w 0x196c46188db1355 0x8de038801b0cb2 0x2ec59083d10792 0x143c0f0813d02d6) (w 0x13543eb8823105a 0x7c0fe80031042 0x8da0f0c06b104e 0xf243fd81290176))) (q (q (w 0x208c59083d507a2 0x7c0fe84d50fae 0x208403588270a1e 0x1a642ff41298006) (w 0x1b3437880f10972 0x8de0fe84d500ce 0x78408d81291059 0x319409687fa8253)) (q (w 0x196448588ed0862 0x1f5c4118a7d0cae 0x28ec05d80031042 0x207c00f806b104e) (w 0x7a094c80d0252 0x20b2094c12902d6 0x4a43de814b04de 0x1ac0018821003e)))) (q (q (q (w 0x492096c1690253 0x5a60ec80e701b2 0x12ac0c7835f062d 0x4ec0f781a71332) (w 0x12a20b5c1290012 0x5a20c7c0090386 0x814494416985c6 0x20842878a2b0ac2)) (q (w 0x5ac15480090006 0x20b409685c7103e 0x76603588270252 0x5640b48029037d) (w 0x63c0aa81d90f7a 0x16ac0b381990276 0x1d74004812d02d6 0x1ca096c12900d6))) (q (q (w 0x19ec12480711532 0x143c3eb8823101a 0x1ce05980031042 0x171c0178bc10f79) (w 0x1cc398402f903e 0x20b40968019103e 0x4b451d806b104e 0x642418bf48033)) (q (w 0x4a4416812d005e 0x7a017c8290033 0x7dc318406b8322 0x314417682f305aa) (w 0xfdc26240738ede 0x4b61f5890e8253 0x231a047c5c9011d 0xc1409284f900fa)))))))) (q (q (q (q (q (q (w 0xbfc217877080fb 0x556336886e8277 0x1dc43f38431062d 0x4ec341416985fe) (w 0x13b42c986f71942 0xbfc3f384a9062e 0x19f40b486b10afe 0x4941828aad16f6)) (q (w 0x12b409dc2ff0ef2 0x89a0b4c0150cfa 0x1714114416b81c6 0x6465238246831f) (w 0x91a0dfcc25048d 0x1374250419f833e 0x78626e8a2e83b3 0x10a0d9c4670365))) (q (q (w 0x24402a404383a6 0x2462d7826480ab 0x7a0e9c20d003d 0x84400f41ef8502) (w 0x81e103801e840b 0x7a0aec15d003d 0x56c00f415982b2 0x4de09b801e82b7)) (q (w 0x7a004c009003d 0x61c00f41898312 0x7e0c5801e830f 0x5120b6c17102d9) (w 0x5c4143414582e2 0x1f603e867c82e3 0xde40c5c1730955 0x83609d830500fa)))) (q (q (q (w 0x1be44f080370d3d 0x1954446859308c2 0x1f42bf83030602 0x19c375867f0cf2) (w 0x10bc33b820d09ae 0x12ac5fb84ed0256 0x1fbc0bf842d094e 0xdbc03e813b060a)) (q (w 0x114a106c37506f6 0x7bc2bd4211856a 0x19e450c807c844f 0x1e40c6869e8453) (w 0x19dc09285cb0452 0x62c00186a50862 0x49611483050276 0x273405482a90225))) (q (q (w 0x50408d867f1992 0x494358807d0452 0x12341c186d680fb 0x1a7435980ef1692) (w 0x12d405780b90d22 0x2d0c1fb81191382 0x60433f40ef81a2 0x494358807d0d3e)) (q (w 0x1fbc33c80030d4a 0x4ec4fa820c80fb 0x1f603e8683060a 0x41a08cc9870405) (w 0x28342ee41078576 0xd5c21441258446 0x36c257831108fe 0x144206dc4af0626))))) (q (q (q (q (w 0x181c07b8441068e 0x1604b803b000a 0x65424383cb00f5 0xe2c23d800515d6) (w 0x18fc4828b591392 0x2214504887d0be6 0x17ec078803b01ae 0x25c05d8a530492)) (q (w 0x40c459887c800b 0x3c401d800501ae 0x25c05d82490bf6 0x8e42b3840e800b) (w 0x760108023003a 0x182c22188bf12a1 0x3c400e80050202 0x1605d82490bf6))) (q (q (w 0x1ee42680031079 0x4ee0e982070351 0x2bea03fc07f02d9 0x656269806703fa) (w 0x6a2101c8ff0b7d 0x134c47d420782b2 0xaa40958086841b 0x39411e823f1072)) (q (w 0x22441c42298436 0x1ce039836a8473 0x77211ec3cf0bed 0x31c440a41dd82e6) (w 0x1cca11fc1f71582 0x7040c442598252 0x146c53b426584e6 0x1904427426985b6)))) (q (q (q (w 0x2442137c0cf064e 0x4d4214427f8762 0x2c0088168826b 0x4d613f813482d3) (w 0x34009801700f9 0x1d0a006c45708aa 0x4ec2538b7b07e6 0x238c44b829d0ad6)) (q (w 0x4e27c859102d2 0x2dea00bc15111bd 0x5cc048813b8d12 0x156a0a8c59102d2) (w 0x12ba0b4c4fd03a6 0x20c03f427f82e6 0x141c09b84a880ff 0x106020836a8107))) (q (q (w 0x285a140cc5106d5 0x4403e4283828e 0x622005c0150016 0x15cc04e4011828e) (w 0x5625784a9060e 0x61a04ec05700d5 0x8720c3c2710382 0x5b210ec4ed060e)) (q (w 0x69c52041e983d2 0xa160af89d884e3 0x7b40748611179d 0x1340f440e9955e) (w 0x7a64618b60809b 0x77a0ecc38903b1 0x2f2c52c859b004e 0x2a740ec40279112)))))) (q (q (q (w 0xad44448c8714b2 0x1774111880283b3 0x21720efc257074a 0x31641a1428793c6) (w 0x1ca144c4e309be 0x81a039c465079a 0x9d413c81ab0456 0x81e28e87de8357)) (q (w 0x6b20e4c46b0391 0x31aa0d6c6610bd6 0x1fac12083070256 0x2e82146c8ed0176) (w 0xa5623583c50a32 0x1b0c3838ab70741 0x2ec02542998d66 0x5ec058865e8097))) (q (q (w 0xb440d589e48537 0x8ac13a41ab8016 0x8ae00582e30352 0x6ee33086030375) (w 0x9e404181590455 0x24d41194117822e 0x56413c429d85e2 0x22f441242798456)) (q (w 0xc2c01e429f878a 0xa8618e8470807b 0x2c6c086814f11d1 0x160c278890b0db6) (w 0x1a9c356855d0b02 0x278c445898513a6 0x1fb4426880707aa 0x29f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,132506654711860),(1,2040039),(2,21103644608689889222142126443209138199),(4,136901613223976),(5,163),(6,139103322218702),(7,549710364954037386146134409224),(8,828759099465596967),(9,77380587593328784234315816),(10,12544848922999654096948),(11,6896281739662872597650482724659220),(12,139104932773974),(13,6490685544094578573011241157541941),(14,25691887514806439620190213),(15,792724804889280552),(18,7708187255893969360900892949757981),(19,126035128885293411193028652),(21,16980295708),(23,16980295766),(24,122416726315824528765820994),(25,1035927981531652233),(27,1072094462028075529259763204137),(28,16979255381),(30,12101532533449325879301),(32,279806488733480985624857493553),(33,115465624213968196416708655),(34,1002769819385372382696137433154),(35,83023128240212),(37,572003885947215925),(38,126455045546025),(39,4686036006804967399511),(40,1261048031529304071),(41,106398017173118717551779860),(42,76473819441639867912102038),(49,69275071717431),(50,37783101304552712588304439),(52,178283314408939000453610389508),(53,828759099466383400),(54,1261054629807300625),(55,47834460512285),(56,4685968444013859741716),(57,435582533303409925842277213869775713116201),(59,235303877951596),(60,463918595274367017),(61,876646),(62,9798992004),(63,1035919733248090153),(64,539804728798110070748749037703),(65,139103388934184),(66,124826276857169123924754470),(67,1139547611097170084),(68,139103255052384),(69,841831266569075158925993164872),(70,7895778489426351128631),(71,1139543211977056444),(72,626470505813431943620986159156),(73,34156213156237182746738736),(74,102769025321353052380839956),(76,186922681163795),(77,563003286044237884),(78,828759099465596937),(79,1139534965237276850),(80,123153691705397),(81,5839167541),(82,1121499673590276148),(83,51177427936563469212387987540404125700),(85,51682885214227),(86,51682885410835),(88,1062190941012775673266629435412),(95,7379161548079833210921),(96,1121528262100385878),(98,1927609364018274324),(105,1445702215133593620),(106,1080990367828746281),(107,25994340335139282386731012),(109,9150648028283591532708),(112,1117010917370028164),(114,1387177408398270484),(115,1121500773102043188),(116,6003850754158371204284777993789461),(118,562984041838780436),(119,2535563674878206218898587181834281),(121,1441321209106374685),(122,1396185707164639270),(124,138555176222816),(125,1116946039740997652),(127,10478115467769986367508),(130,8892402629997193773108),(131,311998673001220375388822413332),(132,2793753),(133,1945623764205535252),(134,279808000370424893023302664236),(135,4612068857383009550348),(137,846777896961998900),(139,9334908286393585418280),(140,63473212966840620112853604467378290704),(141,136901614297140),(142,1153054011194450085),(143,846774597487591476),(144,47834460495901),(145,846777896022474804),(146,14943393970311716192260),(147,6896281734222448145959871232253958),(148,4686035992510107721748),(150,1139543212849635529),(152,15034196175),(153,1315079681447600132),(154,5192893616968319584908098972024982),(155,11611185192),(156,1139547608412766262),(157,1153060609002537124),(158,136894969708616),(159,11611185204),(160,12282388532),(161,11074052148),(162,774709854475821097),(167,614078710388724330175499345980),(168,633901773564531379452405776424),(169,111232981829720296198225965),(170,15348154987921621418025),(171,25692736191158262614245380),(172,100617059360808),(173,127005338427432),(174,101717106917416),(175,12550823988),(176,139100906020916),(177,382838957232259080),(178,103916265316404),(179,139100905906228),(180,1153054009718054952),(181,100615448461398),(182,1035923583015108649),(183,126457260597391),(184,136351858475049),(185,11073388584),(189,175930383761463),(191,119860593524838),(192,572013784035156023),(193,828762946817654836),(194,229253879201812),(195,3874408231249658874001166062125096),(196,828759099600830504),(197,124257967702056),(198,140754199961652),(199,1139547611097235644),(200,572004987136606237),(201,14906410433264648798261),(202,4169428071556313440297),(203,9445872477611964604468),(204,1139514621251829812),(206,1720444884026351671),(207,69824827531293),(208,828762948495392820),(209,828760197904244788),(210,1008859098928291862),(211,1022420481855488052),(212,102266259734690),(213,1000311169082473475808432742440),(214,238047824551956),(215,69825498636343),(217,3837359664329499680776),(218,62128917037073),(219,122113314174698170788184105),(220,38387564205356126590017591),(221,1072094461326919092880579641350),(223,1878068120661958733),(224,105016045478050),(225,1022418281489924148),(226,1139542110049198132),(227,136902687326292),(228,4685981954811802279998),(229,508946894094147604),(233,132503030833192),(234,1878069767647240212),(235,8620910540316525224013882622099503),(236,126035128885293409917845548),(237,3925312289969836740056860765980560416540270610),(238,828762946682650664),(239,14943123754333335764996),(240,33853944744784538091667500),(241,103366374359080),(243,270245117452124165),(244,229253879193653),(246,1751936542622015492),(247,136901614297128),(255,10920981455571303841809),(256,1261109063014842376),(257,572024230267830320),(258,132503030603816),(259,8486403063658440163395),(261,4612122919274128056342),(262,314474553079777618542937489446),(263,1139508573870653492),(264,69827377422389),(265,16980295806),(266,1008914624869474312),(267,572010484829167671),(268,828762947891413044),(270,1878131349962858581),(272,16710942804),(273,1824004582758588422),(274,835668),(275,140754199961640),(276,762646328724404762628770406420),(277,828762948428464278),(278,1008859098928291895),(279,139103657705574),(280,882806693041438772),(281,1261144248527691796),(282,1878069768117198868),(283,4169428084751191056404),(284,123159664623712),(285,3210116314929654210589),(286,2515298598248234991777954761556012),(287,122112945239815046927032358),(289,563003286044172317),(290,8377402720568368475406257415856166),(291,8322211925),(292,1878047777884643348),(293,229256698241084),(294,314474552821496179912971034665),(295,14362132566),(296,38387453524891682654838822),(297,38387896273771601955577897),(298,9335174030108822642740),(300,67704531934416691828269076),(301,53171695959886790715772456505453125661),(302,7268589168927510552605),(303,391846156621488148),(305,132504305901620),(306,467996952189886079835745566760),(307,124826276857168573766492182),(308,1720444885033345071),(310,46732666912788),(311,3800421137434477232135),(312,7379544407379843129396),(316,7010591510957923680296),(318,53331682836500),(319,129755525840936),(320,262470492037476332793393225774),(321,108205022563483070654767177),(322,1017933926738911284),(323,1585399018686259273),(324,210015244607574),(325,1396149423549374502),(326,15385724100676346675253),(330,4685936918815461417022),(332,15938558894019246301263),(333,314468810091703526857869025300),(334,9150485814573493723156),(335,38387896242242555669504073),(336,866589160881824022731264958535),(341,2576128492271678045405927876927496),(352,1711436585461194781),(353,307041168527758110209454997532),(356,15503646772),(358,16912982191),(359,32988570238996),(368,38085074311363111413989420),(369,105015642783906),(381,1540300898059345987),(390,828762946816958515),(391,16913186940),(395,112163609419908),(400,21103766337811040899765554716277588012),(412,1035941177416278150),(416,69275071717398),(417,7181353014),(418,3481897),(424,102762605759835960655773702),(425,963839045506080821),(426,1139534415615606868),(428,633901773896662832674883518516),(429,1121496369216421942),(435,153937332576278),(437,15053020595190753755202),(441,53332622671920),(446,1396214294936739878),(454,15385070990219155111948),(455,8892366584155462828206),(466,1491011),(469,13577312602189103489072),(470,3136252753249948565516),(471,4685981958111276752969),(478,14906410433264178602025),(494,2271892346101135253292025345753104),(498,923348437818286216),(499,139102583701558),(500,53331213058065),(510,12618144960200965808201),(511,7268836866907888336937),(524,446468079780808867878660240621650149703686),(525,1819512527667970077),(526,623960167769874388197138931753),(539,68725181423645),(542,1531276106215890964),(545,3449173),(551,1139543211977023664),(552,1783483730447679532),(553,69827377463351),(559,562177046109385386655877040620124123095110),(569,465527215438950561632823577518010874216470),(570,311992929939422362203222278210),(574,7139670653093377691281150787502084),(575,136354408882380),(576,3837138962656239206408),(578,1585336894332985417),(603,262465353659940037060821401609),(607,154488967798857),(610,4686035991410394767380),(626,122414069709930296015732740),(627,328795761368440852),(633,4575296993365510701100),(639,138555176222792),(641,279253416017051656),(645,1135039063399170220),(655,1010191112170163810792387452994),(661,131407076245678),(663,180875367579668),(667,38387564232378824537129022),(671,115154243070420634778779670),(679,51682885574663),(695,153937466695687),(722,16980574422),(731,76473782525634822069125308),(746,1771072099553976156168),(750,1823994134176776196),(751,1842008532686258180),(753,2810153),(754,435607954930828455854969815192073450700806),(756,208915598884893),(757,3547445),(760,8377090783555639134359324038250583),(768,3514649),(769,3547417),(774,3514653),(775,3547421),(777,3252517),(779,3350821),(788,12618036865013211799574),(789,3210116313280856645670),(790,14942340130748496445506),(793,309519165997544756919495245870),(794,463922444504473607),(796,136345281011767),(801,141304157438065),(806,3547447),(807,391846156621488157),(808,108202698242201285109932073),(809,3837202016899514548232),(816,3547457),(819,7379265139667557081129),(821,3468379732013882777622),(823,828762948696006679),(825,3514697),(829,194069506990109),(834,25502392427),(837,3481929),(839,115758705980227952252215369),(841,423386199433068564),(849,1580821747216007212),(859,572019281995685929),(860,14056914437307206746182),(862,3449191),(863,31133049971391631775309844),(871,1157562001754292308),(873,208915598630972),(877,3481969),(888,4169292949822187552788),(941,1117003217700716560),(945,14906410421715883859997),(950,572025875844169757),(951,175930383654953),(955,175924880678941),(960,14906410425567597223965),(987,123160269398220),(994,6490650879657268016648745268994077),(1006,46733807820822),(1008,46733807747080),(1010,46733807820808),(1017,68725181481013),(1049,193521630584849),(1055,4685981958111276490793),(1061,262463237744567271133242507268),(1065,193520556679241),(1076,262474421489152474352848510994),(1077,58492522465415955934092620724577951773),(1078,1842008535035191302),(1079,12101528030948740333609),(1081,47834460299286),(1083,841825221755424061253048385540),(1084,423386198426435592),(1086,1387155418501275701),(1087,3383639),(1088,2810185),(1089,3383607),(1092,3416445),(1098,14093884496544566927422),(1099,1153060609606951132),(1100,7139687986974379778676384686710788),(1101,122414069741461539915972614),(1105,186922815889428),(1106,3383679),(1107,3137917),(1108,1387177408264028189),(1109,3800421132487480287254),(1111,130300450308180),(1114,2793793),(1116,436900846740586518),(1121,3416405),(1124,3514721),(1125,21542740062),(1128,10920940906132697063462),(1129,1842020080779714564),(1131,314470925933311840535187865622),(1132,8338666993577611968597),(1133,3449113),(1135,102762605759835960454053894),(1140,262470492037476332793191841836),(1141,1139543211977179324),(1142,3416373),(1144,186922815889437),(1145,2793781),(1146,968378385838825650),(1147,968375087236792383),(1153,436895898468384788),(1154,3514709),(1157,3383655),(1158,1720444883154198590),(1162,32039854998555396451901444),(1164,131407076188334),(1167,4686036006804967112752),(1168,14093884491595690663998),(1171,314468810091802611547632033836),(1175,169882936098876),(1178,2629913),(1181,12581147876616525348872),(1183,436900845800726548),(1185,69827377479740),(1187,23690125317),(1195,99136086636478846428848196),(1196,175930249445405),(1197,188567720722440),(1198,1724930340168548422),(1199,562997785868541981),(1200,3449161),(1203,31435650401713008532832264),(1206,1787965339640979460),(1210,124826276857169123924820030),(1212,3449129),(1216,229256563998780),(1217,563017030140936252),(1218,563017030140821564),(1231,138550679412790),(1234,170979897286676),(1237,102769025321353052179496980),(1240,3121495),(1241,3514711),(1243,32039854985043498058162180),(1244,37783470270965980770877486),(1246,27649646686),(1248,46734747287572),(1253,153935319212039),(1254,572025878663061564),(1255,208915733127228),(1256,38388006967746290453504048),(1259,53332622688316),(1262,68727664525341),(1264,999917328870719671),(1265,193521630584905),(1266,1819524075560099884),(1271,15090697706924220629047),(1279,1153060609606951100),(1280,1080990362929848404),(1285,108202919607636518232317959),(1290,15348186522466875359270),(1292,8389304373),(1293,572017632124321840),(1300,53331682820104),(1301,572024230267813943),(1302,1711436586065436741),(1304,100061262823445),(1306,3547433),(1307,108307599753224),(1312,124258237055125),(1313,208923115102330),(1317,130870057179807956064346120),(1319,1139547611097268285),(1321,1589817401732931613),(1322,175930383720496),(1326,1157562001888608368),(1328,1220743),(1330,1540287703248609299),(1341,138004548583588),(1342,175929444237353),(1343,1657386792460812336),(1345,572025878663118910),(1346,69825498669118),(1348,170428463505427),(1349,193522570109019),(1353,14094708658021262041135),(1356,193521630584909),(1357,153936527171606),(1358,25502392379),(1359,153937332477957),(1360,188022998622275),(1362,210015244607582),(1363,12101532530700077023273),(1364,14094897809210108289103),(1369,10367538570177045381128),(1372,968378385771675814),(1376,1819512527466668073),(1379,208919893893245),(1381,108202698242201285109817351),(1383,153934379515921),(1384,34088887156744),(1388,15348159500319019548710),(1389,1153060609002537147),(1390,34087612088337),(1396,122408425186410819356295234),(1397,119688342092277903713206338),(1401,279256165937201174),(1402,25568968752),(1412,186922681647133),(1414,1396172513025081391),(1421,13208377720165357969481),(1422,14093884491596093440062),(1424,4169459613798484279344),(1434,139104932995256),(1435,1139547611097268412),(1437,14093884491595489370191),(1442,208928685137965),(1446,1387141674270367764),(1449,69827377422365),(1452,186922681532445),(1462,194069507112989),(1463,2213848007115133894676),(1464,262470492295739760873408970758),(1465,4685855838077974929437),(1469,139104396001444),(1473,1396185707164614678),(1482,1396185709312139317),(1483,13577312605488242302993),(1484,1135039063399170237),(1485,13577312605488242360361),(1501,572025879535558750),(1503,14094852773212156780599),(1509,1878069769794977812),(1511,732948758678933967724783665156),(1516,208915598884909),(1534,1022632168259496368033604354070),(1541,434197),(1546,13503521126143398363185),(1555,14093884498193834369086),(1558,76171182090801048517583012),(1562,13208422760010325221414),(1564,124826276857169123925016614),(1566,112163609419925),(1568,112163609419913),(1569,309517049676330112222436499502),(1570,1012738319093439253098075930628),(1575,2576128492272046993798198600974340),(1577,10920940906132697063460),(1580,1720444884832075831),(1588,1008859098793811989),(1590,1639371844329504829),(1595,123151745458197),(1596,8456413205),(1602,111225344864159681416372293),(1603,208915598770229),(1604,75262347457872778935148598),(1632,1080990919329956006),(1633,16643694613),(1636,572010484829167636),(1644,436900846740611092),(1645,1139547060267884750),(1647,139105067212964),(1648,1139543211977179300),(1655,1117019159009239113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a2151c3d111d1 0x1f92152c3fb07f2 0x2d32153c30b00be 0x180c2f242b1925e) (w 0xaf606680c90cc2 0x7441498097096d 0x404179827d01e2 0xacc05982ed01e6)) (q (w 0x251c4618876858b 0x214c49342c78d52 0x1acc07982ed0912 0x180430188ed0cbe) (w 0x2dba079c2b30bf6 0x17c06b821f012e 0x3cc07580f10076 0xa0210fc0b30566))) (q (q (w 0x123424281cf079a 0x3d448682ed14aa 0x220c452865f0d66 0xb642fc86010c06) (w 0x2bac4648852839f 0xbb44eb896d0cbe 0x29a140c2d915e6 0xec00e85eb035a)) (q (w 0xd9c078869103a2 0xe8c04a82ed05e6 0x122424686590bf6 0x213440c8a530492) (w 0x1cf405982b30fda 0x17ec1b341ad906e 0x1605d8249000a 0xf2165c4370e79)))) (q (q (q (w 0x9ea01ec30b0a5e 0x5bc4f08575009a 0x5be00581a8809b 0xd620ccc00b0331) (w 0x2c17141a98016 0x70600581c084f7 0x61a048c00b0121 0x2c13241878016)) (q (w 0x29c47981248017 0x64c17981f903ea 0x2184053c2490cb2 0x17ec078805b00be) (w 0x1fb442688190492 0xacc0598859100e 0x286440c41258e7a 0x156c102871a8327))) (q (q (w 0x336c2fd83e100da 0x13e440c8013051a 0x49440381ad0b92 0x4c0c9885e8027) (w 0x17ea009c73d0566 0xacc40c82330492 0x10ac009873d0166 0x1340884013835a)) (q (w 0xa5405d8016809b 0xb1200bc2d901ea 0x3cc33085eb0c1e 0x1cbc4f183d50d66) (w 0x1f4c40988170ff2 0x26ac00d8b3a80db 0x230c45282890816 0x1aa435386610c06))))) (q (q (q (q (w 0x240c24683090d66 0x1200dc3d5040e 0x200439680058566 0x1439d40f38f9e) (w 0x3cc00d87e91092 0x29a002cc0b00da 0x3ac078803b003a 0x1ccc15982490bf6)) (q (w 0x1f6c418880f106a 0xa1a002cc0b000a 0x202c40e87410cf6 0xb1a002c0051076) (w 0x230c00b80f100b6 0x1acc354864d0c06 0x1200bc27d091a 0x4c21680030826))) (q (q (w 0x6e071804c800b 0x760a4804302f9 0x313a01dc93500e5 0x2a9c24383fb0646) (w 0x230c34586b30816 0xc242fd85ff0c06 0xf403387e101e2 0x237c2b18aca807b)) (q (w 0xf14461890b0816 0xf419f85fb0bf2 0xf603387e101e2 0x2a9a021c93b0821) (w 0x230c345840b054a 0x19c02185fb0bfe 0x10c19f86508087 0x158c25f88490f8e)))) (q (q (q (w 0x17e4461890b0816 0x19c07887e10bf6 0x2c6c4dc8c868087 0x191435d86f9161a) (w 0xac411a85eb0aba 0x13615a821b01ca 0x58a036ca191039 0x1cd2039c0bb0566)) (q (w 0x1b443140a78006 0x4c217800481cb 0x12bc1c78c40800b 0x74c27e813700d6) (w 0xcc03540f58336 0x1a4446f40338312 0x12c5278844824b 0xc42388110422))) (q (q (w 0xa0402f8ad0826f 0xe94409881d05b2 0x2414029405f84ae 0x92431f85fb0d52) (w 0x14e10d805f10fa 0x2dc40982811039 0xe9410d80530176 0x27bc28f405384ae)) (q (w 0x73c00b8a85052a 0x218c42880bb05b2 0xad412b83a51036 0x4dc02982a9166e) (w 0x1f3410f8726802f 0xd0c59a81ef074a 0x9e2029c413002e 0x7bc07a827b01c6)))))) (q (q (q (q (q (w 0x6aa02fc0030f96 0x260c07183cd15d2 0x1eec2bf81ef130a 0xad403689430fa6) (w 0xd0c029805f1432 0x1ee2029c413002e 0x2cdc0f782a90096 0x1fe450c8809166a)) (q (w 0x3162025c0531016 0x102c46f855f0a32 0x2294300890500a2 0x20c411486370c7e) (w 0x146001842d105e 0x7bc59a8a1901f1 0x203c63480510f7e 0x10b4025883b0ffa))) (q (q (w 0x24fc01d80f08097 0x1ae201dc3c500ce 0xbe417e89830b76 0x9342bf8943139e) (w 0x28a2028c2b509ae 0xaac408403b8076 0xea029c0670fbe 0x7a43e9403b80ce)) (q (w 0x302c078803b0bf6 0x2ec0b1403b80ce 0x2cdc154803b103a 0x5c1a1804b00ce) (w 0x14420e403b8826 0xd0c01d80e500a6 0x12c0018413002e 0x202c07987f8802f)))) (q (q (q (w 0x1cca00bc413002e 0x203c3fe806700e6 0x4c0258017085a 0x28644224005800a) (w 0x10bc00240179022 0xa0c22f40058026 0x4e18f850f1216 0xee135807f0221)) (q (w 0x19cc36a8c8512ad 0x12e1e786c11216 0x14640384d3029d 0x2732029c2b30cd5) (w 0x21b449f405f856a 0x1a72039c3cd06d6 0x32c03983fd0376 0x11a42a7887912ce))) (q (q (w 0x19c26b81b3063e 0x1fe12585fa80e7 0x16f205bc2d51095 0x7dc0ec40bb92ba) (w 0x275c1b986a903a2 0x39612382b50912 0x20a440c82cb048d 0x34445540f3800a)) (q (w 0x4de26981b88223 0x52623485f11379 0x10ca08bc2d1022d 0x4443e3414f800a) (w 0xcf43f9813c8223 0x1400c882b057e 0x79a09ec14f01e6 0x99c2fc412f825e))))) (q (q (q (q (w 0x4e43e5414f81d6 0xacc32787ba8273 0x45a0b1c13d048e 0x5240a78537018e) (w 0x204440d8a0108d2 0xc0f78817103a 0x45e05980f3048e 0x2a6406780cb08f9)) (q (w 0x3c40ba8a7f1542 0x236c36d88c90482 0x197432f887f11da 0xb3c32b86590cb6) (w 0x4bc05981fd14fa 0x33c05b41498566 0x14c05589d706e6 0x1fa4424885d08d2))) (q (q (w 0xacc08b812f0292 0x1f32029c13d02c6 0x14c15f895f139a 0x204c17040ab827a) (w 0x4040e881b10526 0x196430689590206 0x28640ea80c501da 0x95c15f80b3139a)) (q (w 0x14e0558053027a 0x1439880a30e5d 0x1411c405380a6 0x2ac21b880e8157) (w 0x3e2029c0530e66 0x20843fd87bd009a 0x3cc00180050032 0x1361d280b30906)))) (q (q (q (w 0xacc090825f0f75 0x136029804d0166 0x210441381111009 0x3cc0018005009a) (w 0x3e421b880c809b 0x3cc24180050032 0x3162e382268157 0x91c06281cb0ff1)) (q (w 0x2cc159848301f2 0x22a2062c0ab01e6 0x195c31b82ed061a 0x4c40e40ed8566) (w 0x134c45580c701da 0x72c09081ef0442 0x2ac07980b30566 0xacc0c887f881db))) (q (q (w 0x31407680ab1016 0x209c09088168157 0x14c002804d0156 0x14c21880f2809b) (w 0x67c423404d809a 0xac07c40ab9022 0x14c07980050906 0x2864397402b809a)) (q (w 0x20aa015c04d0056 0x2a416740198032 0x199c423404d8552 0x316235829e80a7) (w 0x62076c0051019 0x3b4079800506a6 0x1c1c5df880e81db 0x2e54325864d1366))))))) (q (q (q (q (q (q (w 0x337c44b40f981da 0x1eec07c881c8203 0x2044455872e81f3 0x3b406880f30006) (w 0x44621887f88207 0x1eec08180f901e6 0x3b207cc0f3044e 0x3e607c81038146)) (q (w 0x17ec176866f01d5 0x1418741178cb2 0x3cc01580f90b8a 0x48402f80ec8243) (w 0x3cc07c85cb0142 0x2972050c1210056 0x3cc07c80a100da 0x21ba036c02b0a5a))) (q (q (w 0x28617b82fb1102 0x137c270868f1549 0x135c23480a100e6 0x4bc05b8ad080e7) (w 0x19c05982b309ce 0x1cc11780168143 0x3b40798003000a 0x232c1de400580da)) (q (w 0x1f4c409812f0bba 0x3944088635015a 0x3cc001802b0a5a 0x5e076806d08d2) (w 0x21c189811d0289 0x1fe400b82a9031e 0x1402f881b0d9e 0xac29680e50006)))) (q (q (q (w 0x3cc076806d08d2 0x32c06780a0800b 0x3b4036872f1156 0x1f4c40980031022) (w 0x5e07680a301e6 0x1407981c70ff1 0xc9405d4005802e 0x1200bc46f0a32)) (q (w 0x1640e80ed0146 0x12015c4630135 0x25b430240058206 0x25d42c282a080bf) (w 0x143c45282d918b2 0x14ec1e3804080db 0x11e400d40418a72 0x1ce13d8ab88037))) (q (q (w 0x96a043c8f10e65 0xa1204dc0310836 0x26a050c16f000a 0xa6400e8a8b10a6) (w 0x22941a2865f0d66 0x17fc30086031216 0x338200ec4d70bf2 0x2b6a04dc00502e6)) (q (w 0x15ea051c00502c2 0x94a056c0050012 0x220c12240b38a1e 0xbb44298c42816f) (w 0x197c3598269121a 0x17e43008603114a 0x1cf205dc57f018a 0x15fc16c80c593ba))))) (q (q (q (q (w 0x33e1c281e08197 0x212072c88317f9 0xc43b140ed828e 0x1aa418481848063) (w 0x2a143b180310c5a 0xf341c640f385b2 0x13cc35480fd0612 0x1dbc07982ad0c5a)) (q (w 0x5ec3b187770062 0x312018c2d9150a 0x135405940c58afe 0x1aa40fb80268167) (w 0x3ce15d848906e6 0x228c20480bd1229 0x1bdc01240bd87ee 0x2f434889050cc2))) (q (q (w 0x91c15d802b091a 0x19843bb8026804b 0x119c01286b30d52 0x9612382bb01e6) (w 0x6740a58aa91829 0xbb4560823f0522 0x1b4416c828914aa 0x33a013ca5503fa)) (q (w 0x2aa4244848d08ca 0x2a2c4f7836a817b 0x22245218014819f 0xc8200ac0051186) (w 0x3164549811907a6 0x1aa437f8a55091a 0x11ac00a86590c8a 0xabc15c8a83150a)))) (q (q (q (w 0x5cc22982d90552 0x2362079c0050afe 0x164a07cc123034e 0x1be438380bd817a) (w 0x114c15c80370d66 0x1407c40fd8afe 0x2a745a281b681f3 0x180c44489cb03be)) (q (w 0x1acc35489470cc2 0x229432f80268207 0x2ba42fc86011106 0x12242428853019e) (w 0x164c6368596804f 0x36a08ec8890233 0x36e27c8b7b0ae2 0x20640b980f310be))) (q (q (w 0x21640d78829109a 0x17402f4121800a 0x2dcc147809701ee 0xe0c1d687e50fba) (w 0x123423583dd070e 0xb6456e8a850912 0x1d8c54484e480bf 0x251c330864d0c06)) (q (w 0xcf4090805f0d66 0x17e40c82d9109a 0x11444b6826d1705 0xadc1568a551526) (w 0xa6c32f864b0e0a 0x17c40382a70162 0x17e4308819109a 0xf74482838500ed)))))) (q (q (q (q (q (w 0x17a03bcacf012a 0x1f2439e88191986 0x22d43e2405f874a 0x251c0118a9916b2) (w 0x3c406480cd00d2 0x1acc435402381d6 0x8c30086030cbe 0x8c1e481c88047)) (q (w 0x2a1439e8cc3036a 0xcf4426881905b2 0x17c3e483a510c2 0x12ac10e84a88047) (w 0x2d6454f889880d3 0x230c46d88c91242 0x196432d865f114a 0xb6452a8a850cae))) (q (q (w 0x2134430809583fa 0x17c011873d067a 0x41a011c8190f92 0x19843c04095812a) (w 0x16c06486b30bba 0xa9c514827d13c6 0x20641d2873d1986 0x201c1ea87c9109a)) (q (w 0x1aa011c05f0046 0x19141be405b8a9a 0x29040028069023e 0x640c0821280bf) (w 0x2c6112881b085e 0x3ae123842f0031 0x2c601181390162 0x207419c82d9001d)))) (q (q (q (w 0x1edc4068317000e 0x19c2b88131072a 0x404257814b00f2 0x2cd412a800916f6) (w 0x22bc36787f91036 0x140018483044a 0x3e1388122800f 0x2d414d80f78552)) (q (w 0x297442884ff0e7e 0x5cc00480ad166a 0x1cb2080c005000e 0xaa4257880b04ba) (w 0x202459b84f904aa 0x28d40744107800a 0x2dc401387e10d66 0xa5428180c9019a))) (q (q (w 0x2114428814b09ae 0xb645428067048e 0x232401340c9800a 0xbb405a865f0e6e) (w 0x32459b82a915a2 0x19c123800305b2 0x31e451b40c9820e 0x218c27c8255095e)) (q (w 0x41c03380c9000a 0x12ba003c101000e 0x13e412a800907fe 0x1eec3dc87cb166a) (w 0x8c1d280b1000e 0x23440e4007800a 0x2d4c397408d885e 0x208c07940c9903a))))) (q (q (q (q (w 0x18c4164101842e 0x18e046842f0202 0x3f434288a70511 0x10bc41640fd842e) (w 0xc42a884701de 0x18e046806301fa 0x2734046c2a901f1 0x10bc3e687bd0afe)) (q (w 0x1eec01181730012 0x10bc0114101800a 0x1ef40128726820f 0x1eec3e18101020e) (w 0x8c1d2833d00c6 0x3cc4054025800e 0x23422940639002 0x274078408d8afe))) (q (q (w 0x42c38e8603040a 0x1d0463c82bb07d2 0x5cc0048063011a 0x202a031c0050192) (w 0x276064806301fa 0x31e407881090879 0x122442983c508ea 0x14c42a8103091a)) (q (w 0x18c04e806701fa 0x1c1d280030192 0x1c32029c023004a 0xb341eb8033040a) (w 0x15fc07c82a9130a 0xc0b980090f9a 0x8c3dd85910f72 0x28c401e4033800a)))) (q (q (q (w 0x8c00187c109ae 0x1f341d287c30f76 0x9402987b90066 0x3ac40b4007800e) (w 0x70c6168230804b 0xfdc4e080a90246 0x24217882701a2 0xce002881702e6)) (q (w 0x164401980ef0181 0xc4208849004a 0x214c0674025902e 0x196c32f88db1192) (w 0xcc07b82ec8067 0x2b452e82d9052a 0xf600281730012 0x1acc161864d0515))) (q (q (w 0xcc013803105da 0x194c14a81f303ee 0x52c033824705b2 0xf406a885d000a) (w 0x201400188411092 0x2172013c817004a 0x9c40b884901e6 0xe9401180070f8e)) (q (w 0x17ec17389808063 0x19c54d85030902 0x187c363811c807b 0x10fc01e80e903da) (w 0x122442983c508ea 0x10c08180b9091a 0x35407e814b00f2 0xc42088490062)))))))) (q (q (q (q (q (q (q (w 0x1f1c0138025100a 0x1c40b83a50046 0x5cc07c4007800a 0x140074025800a) (w 0xb640a58084801f 0x2f2c05481c2804f 0xf5424686a900d2 0x5cc004800e8063)) (q (w 0x24840ed400f800a 0x229446d88c91512 0x195c32d865f1106 0x7f416c8a55150a) (w 0x20340c0881c807b 0x62021c023085e 0x2b2029c217011a 0x120c10980638b9e))) (q (q (w 0x5cc004804300a6 0x8c003842f0a5a 0x1adc40e4043800a 0x1a6123801880a7) (w 0x3bc26f853f0d09 0x252042c14b01a2 0x2144118731016a 0x10c26a805300d2)) (q (w 0x8c003842f067a 0x21cc39a4043874a 0x10c408882101a2 0x10e0118003085e) (w 0x7c432b80ed0311 0xb64500809305da 0x1fe440e84d30a5a 0x240b980070006)))) (q (q (q (w 0x8c021800f0552 0xcc3964053800a 0xc1c144892116e6 0x16ac32b84af114a) (w 0x120c16c85cf05da 0xaf2019c2a90a5a 0x66413e86b3039a 0x31e43a083d5050e)) (q (w 0x120c40588550b9e 0x14c01980050a5a 0x3c2bd84330826 0x120c1d281730012) (w 0x1402180070046 0x292c35989e280a7 0x202c0fe819500ce 0xc02980d50d6e))) (q (q (w 0x10c003852d0046 0x2b4019884680a7 0x1941238173001e 0xc408807b0ffe) (w 0xf44234033800a 0x14c03d88110066 0x8c00183a50086 0x10bc3de4033800e)) (q (w 0x1f0400387cd009e 0x2c401180030066 0x278c1838b6c807b 0x1c2d58727095e) (w 0x3c01987b90f76 0x2401e81730af6 0x1f2a021c0050046 0x3c15480430062))))) (q (q (q (q (w 0x1c01181730012 0xcc01e87b90f76 0x32245904031800a 0xc40fe84d307aa) (w 0x1c01180030f82 0x1f34019803d0f72 0x1408940078066 0xc6002811e8047)) (q (w 0x57a019c0050281 0x14099403d800a 0x13e002813e8087 0x592029c0050285) (w 0x140b34065800a 0x21600280e680f7 0x292046c0050305 0x140c64093800a))) (q (q (w 0x2760028196812b 0x682052c0050331 0x140d140b1800a 0x30600281a8816b) (w 0x2f3a064c0050389 0x1410040cf800a 0x3a6002820e81cf 0x412075c0050591)) (q (w 0x1410c40ed800a 0x6002800081df 0x242078c0050235 0x141314091800a) (w 0x3de002818a81e7 0x2207cc00504a9 0x140b94009800a 0x406002815c81fb)))) (q (q (q (w 0x772081c00503c5 0x1413f4105800a 0x160028150820f 0x42639e812910c1) (w 0x2a72085c5cb0159 0x8fc56086451112 0x2de0a580b68227 0x4076852302dd)) (q (w 0x19c10a84ae8003 0x10bc05687fd01f2 0x3b640784f90b8a 0x3b441c8b530e65) (w 0x20ec0038835106e 0x8b440740ed800e 0x1c076881f000e 0xd541f0800481db))) (q (q (w 0x1640d85c90136 0x4ec00683e10121 0x217c07e85c90136 0x52048c0ed085a) (w 0x562bf8889158e 0x3b404dc42d0195 0x3b421688610122 0x2740f2816e8123)) (q (w 0x1724051812d089e 0x33418e88de813b 0x17e428188c3016e 0x8cc03384d70bf6) (w 0x217c661809d100e 0x5c40a58819109a 0x204ec2d9085a 0x217c27c85c90146)))))) (q (q (q (q (q (w 0x2184216809d1086 0x88c0924001885a 0x7dc08980cd006e 0x19c16c86530a06) (w 0x24404d8000806f 0x3b4216886101da 0x89403c81108003 0xbc2d28039000a)) (q (w 0x6fc0934005861e 0xc9c32289a51186 0xbe068862b04c2 0x4002810b0195) (w 0x52c017403981da 0x406580048123 0x26e076843101da 0xda04ec0bf1019))) (q (q (w 0x1fec26b82530a32 0x52c2bf83a51046 0x20040484037813a 0xdc1fb8079002e) (w 0x15fc16c83a5013a 0x1ffc11d8734806f 0xdc4108091844a 0xe404d80cb0006)) (q (w 0x160768001000a 0xde40c86391051 0x10c401b40398216 0x1e4037872c806f) (w 0xc4168091013a 0x1401c803710c2 0x2162000c0ed0002 0x1600080ed085a)))) (q (q (q (w 0x209c40b806f0e75 0x33a000c001000a 0x1630b85df029a 0x1201bc6cb0231) (w 0x1f22002c0b9015e 0x401cc7bf085a 0x28c4262406f800e 0x256c53240798e4e)) (q (w 0xff2048c5df11a6 0x2441b580371362 0x9bc35f830b0612 0x19c1fb857f002e) (w 0x6fc51681548123 0x142f18c448137 0x1605780b907ee 0x1e201bc09b006d))) (q (q (w 0xf9c3de87cb07ee 0x1f3400087bb00de 0xeac11e40018002 0x2e6c29d858502a6) (w 0x20fc05986570daa 0x7f416c80270a1e 0x10bc41b402789b2 0x34a037c0070ffa)) (q (w 0x28ac17683070abe 0x16ac2878c77095e 0x242bd882f0552 0xcf441b8003001e) (w 0x203c00082d900de 0x20ba037c0fd000e 0x1c41b80030d6e 0x1c41c800100de))))) (q (q (q (q (w 0x14b4031883680df 0x403780070b22 0xc059882e80c7 0x1bc2bf8063106e) (w 0x92031c0070002 0x2439981910552 0x15fc40f880f106e 0x18c0038089061e)) (q (w 0x3943438086804b 0x20bc0a5850f09aa 0x34401288370006 0x1c4078063103e) (w 0x18e21580258002 0x2c24012842d0e79 0x210c16c88950abe 0x4012842d1032))) (q (q (w 0x75c0a986a280df 0x1934485806d0db6 0x1a44343868d0cc2 0x225458e856100de) (w 0x21342098007033a 0x201c67788430a1e 0x10b416c800100c6 0x226c3c0406d804a)) (q (w 0x1af45448a0b0e7a 0x1c04330864d0c06 0xe9416c806d0e0e 0x33bc421850f109a) (w 0x10b40008063100e 0xf40184063804a 0x2840bf403182de 0x1324265833302b6)))) (q (q (q (w 0x56c018403d8962 0x79400f40318192 0x20c01e80311982 0xb4520842d10be) (w 0x3f42548397062e 0x429680250856 0x7e03184a301ee 0x51c40c82d900bd)) (q (w 0x142c5cc819b1982 0x3dc1cb801f0b22 0x18c251842b0952 0x429680fd085a) (w 0x330c14e401f804a 0x7c16c81fd1032 0x94031842b0006 0x1db439a401f8002))) (q (q (w 0x1fe42188818805b 0xc3c03485a48063 0x7c02fc0cb007b 0x42031c0250062) (w 0x2744017801183e2 0xfdc154801705b2 0x1fec400800f0ffe 0x18c00180090862)) (q (w 0x3f4018803d0afe 0x7c0128001074a 0x1a635b8224805f 0x7f43b680a700c5) (w 0x1a401e857f0166 0xbe00f8001005e 0x17e00f805f1031 0x274416c801104a1))))))) (q (q (q (q (q (q (w 0x24127850f09a6 0x4609b82248013 0x440c881370e69 0x2b42e3830f0012) (w 0x17c001800f0552 0x7c012800101fa 0x8ba004c02f067a 0xc1d2830f004e)) (q (w 0x7c017800900be 0x2cc01640118002 0x17c2bf800303fa 0x2600880010012) (w 0x2441d401190c2 0x2c243a0401f800e 0x202c31486951186 0x211c06883f70862))) (q (q (w 0x7c216882d103a 0xe00480110006 0x72a004c0070072 0x1c9a008ca31133e) (w 0x3c15487cd0322 0x1eec3de87bf0862 0xc00380090f92 0xc1ad87c8801f)) (q (w 0xf9c0008011000e 0xc3dd8009001e 0x2940ac800a8003 0x3f4019881b0007) (w 0x1e00081030202 0x3f4019800310bd 0xe00081030202 0x5bc14b80e30109)))) (q (q (q (w 0x564052885b01ea 0xcc001842f0016 0x40c08080fd01d6 0xe003803d0002) (w 0x3d4003c0e30455 0xb340758819085e 0x164400081030202 0x22e406380848013)) (q (w 0x11a4541824305a2 0x2064085880f103a 0x205c3978009101a 0x1a004c0030002) (w 0x5642c885cd02d2 0x40c08080fd0016 0x12341e180010066 0xaa441b8bcb0d52))) (q (q (w 0xc00481050152 0x1e00081030202 0xd4014805b020d 0xa5c04280dd0186) (w 0x25421780f502de 0xcc0058159000e 0x41408180fd01d6 0x252003c0010202)) (q (w 0x164400388590b9e 0x23d2003c0010006 0xc1c079816f052e 0x273c37a84430822) (w 0x56408280a90552 0xcc08080fd0016 0x216443080010206 0x240018007085a))))) (q (q (q (q (w 0x20a407d8836800f 0x408081050152 0x2d6403a89b6801f 0x1bd41c3844307ba) (w 0x273c1d18465021e 0x260c1a187d70e62 0xaa412b8cc9130a 0x40408280a90206)) (q (w 0x15fc00380090002 0x96440f40118006 0xcf408280a90022 0xc00480070866) (w 0x782008c0010202 0x1bdc1c3859b037a 0x1aa44828467091a 0x228c0158cd9021e))) (q (q (w 0x20ec41687411796 0x40c15480110fea 0x408081050152 0x4600480070006) (w 0x41405481091051 0x1c00180010202 0x131439d401f8012 0x42c413885d07ee)) (q (w 0x240038011003e 0x40408280a90006 0x2942e740038002 0x1e04a800b02b2) (w 0x40c07e80331032 0x4001852d0202 0x38401481868013 0x2940ac80b104e6)))) (q (q (q (w 0x40c07e803310be 0x460008101020a 0x1d6c03581c111e9 0x2f2c02886a91066) (w 0xcc0088843106e 0x40c15480fd01d6 0xc08081050152 0x17a200fc0090002)) (q (w 0x230c444840b0abe 0xcc003801e804b 0x14b4080810301fa 0x61a003c0010006) (w 0x5640588273008e 0x41408180fd0066 0x309a00fc0010202 0x273c37788a511ee))) (q (q (w 0x4442188610066 0xaa40758007085a 0x400181010206 0x40c00f80a4800f) (w 0x18cc02040118002 0x11b416d82d50096 0x83426186d508de 0xebc0a3849f0a1e)) (q (w 0x2074269831f0026 0x10c4018800b1482 0x4440d80091032 0x204c3e98811101a) (w 0x40c07e80eb0066 0xc0008101020a 0x1c01e4009800e 0x1c00740118012)))))) (q (q (q (q (q (w 0x67c39e400f8012 0x1c41480090027 0x31c2398692803f 0x30d2013c3f70152) (w 0xb440a382ef0a6a 0x434013827504ee 0x165c2cd82c109de 0x1aec37b86d3153a)) (q (w 0x9448286590d2a 0x213400f873d11e2 0x120c3f688431052 0xaa40758033001e) (w 0x40408280a90206 0x4400180070002 0x190c001400f8012 0x3c04a80110b22))) (q (q (w 0x134c50a401f8002 0x1cc43fd850f004a 0xb440424027905a 0xc7c46b820d018e) (w 0xa61fb819f0e5a 0x94269831f15b1 0x9c01487411016 0x93c0558734804b)) (q (w 0x10c4520849f004a 0x3c0058147003e 0xcc00380090022 0x2a408180fd01d6) (w 0xc0008101020a 0x1e08a803a8007 0x205c40c80f11669 0x232004c81b0002)))) (q (q (q (w 0x1fe411b80a901c6 0x3c4216842f101e 0x204400180091032 0x2ea004c00101d6) (w 0x38c073808505a2 0xd0c216881d101e 0x20443e982570826 0x1fe4033800901d6)) (q (w 0x206400180f1085e 0x3a404040098002 0x298402483e506ee 0x7ac0b689190a56) (w 0x7ec38d83ed0aaa 0x4075803303e2 0x2b3a005c4f90006 0x3fa007c0611566))) (q (q (w 0x1a4423583dd0c1e 0x25c5458489091a 0xd0c06b82c70132 0x27040ab827c8023) (w 0x16402e80110fba 0xc000825700c2 0x27c02a85b68023 0xd841f284a508fe)) (q (w 0xcc13a806509f2 0x36c027827b01c6 0x155200fc3ed0002 0xcbc0b6820903d6) (w 0x18438d83ed003e 0x13e400180eb00ae 0xcc06d804f00e6 0x2c66185d50002))))) (q (q (q (q (w 0x4ac0278073028e 0x4001803301b6 0x74119400b8012 0x19c3f68cc30e7a) (w 0x3a4039401d900e 0x194c14e81470152 0x201c26b80670066 0xc00080eb1086)) (q (w 0xc005801c803f 0x210c12b84130686 0x217c41b800101d6 0x2e43088590012) (w 0x4d200dc27b0035 0x27fc006856d07c2 0x3627c85c911d6 0x6a00ecc3d14f5))) (q (q (w 0x3438d807b022a 0xc07581f103f6 0x72006c00101c6 0x1ec07480c1011e) (w 0x51c09580730336 0xd1400688d118a6 0x201c11984d70bfe 0x13e42158cc30146)) (q (w 0x2164421885f0b92 0x2400080eb0066 0x1232005c0030016 0x11ac46188c90116) (w 0x2a1432c865f0abe 0xd0c17882031436 0x7f400482570826 0x407588430a1e)))) (q (q (q (w 0xd42006c8370006 0x2a7c54c803f136e 0xa64260846502fa 0x230c4bc88db1192) (w 0x197c330890b1872 0x135432b86590cb6 0x1c200dc50f0006 0x1cf420d8b21008a)) (q (w 0x95c20983431986 0x20dc26a87ed0012 0x210c287800303fa 0x3416d800101d6) (w 0x6c53e800b067a 0x341688ab9028e 0x104c1a18033067a 0x7f441b800904ae))) (q (q (w 0x407588430006 0x1bc2006c4390016 0xb4455c81471986 0x342158807003e) (w 0x24000803310be 0x2184001800b03fa 0x1da006c0c50017 0x1fc23283cd1986)) (q (w 0x260c4c28ae908d6 0x104c1a182e71582 0xc2bf87ed04ae 0x24005800d05aa) (w 0x2f200dc001106e 0x189444488a51192 0x762bf861f0c3a 0x5e40be80210085))))))))) (q (q (q (q (q (w 0xc2288613003a 0xae457a8bd8803f 0x51c00d801f0043 0xb4416d82d51572) (w 0xd0c0198837001a 0x15fc3f682570826 0x1a00fc0010016 0x1e001800101d6)) (q (w 0x1c6c0fd8cc3001d 0x2ae413a8147000e 0x3416880e308f2 0x240008033003e) (w 0x17ec54f400f8006 0xc0958043002a 0x88c008873c803f 0x184c00f817700b2))) (q (q (w 0xd0c4f28451003a 0x135c3f682570826 0xb6c00d8003001e 0x20dc55c814705aa) (w 0x3ac42180090016 0x4019800d05a2 0x2c2bf801b0042 0x3c26b88070856)) (q (w 0x407588430006 0x11ac23282a28013 0x20dc5dd8b210042 0x201a006c57f0fda) (w 0x28d4370842b172e 0x11e4003871b03fe 0x2ae413a8147001a 0xb4416d82d501c6)))) (q (q (q (w 0x7f428784d5123e 0xd0c00180330012 0x210c00582570826 0x1e430800101d6) (w 0x3bc0588a6102d9 0x3ac0718009811a 0x400380f10006 0x2a41548022800f)) (q (w 0x3600388288017 0x3c400180eb0011 0x2a408b40098002 0x24c05a80150552) (w 0x20b4004816b00a6 0x203400680f10032 0x1e00380010066 0x11a4664800b1305))) (q (q (w 0x91c2bf80010066 0x15bc1fe84188017 0x1bd4301887f12c2 0x1401b86f90dde) (w 0x19c18f8091015e 0x15fc1fb80170006 0x4c40c4005848e 0x1cba006c861000e)) (q (w 0x31c40784690416 0x15ec00486cf0b96 0x3c40038817103a 0x692007c001001a) (w 0x172c0058009018e 0x400680f10af6 0x2012008c007001e 0x20d421880d5000a))))) (q (q (w 0x21243f488410016 0x3c400180eb0022 0x1c0078001001a 0x240638340800b) (w 0x14007800d000e 0x24c02680b4800b 0x31c06f80d900fa 0x7f400680f10012)) (w 0xc0008033000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h15 h16 h28 h32 h44 h46 h58 h59 h64 h78 h79 h106 h108 h114 h116 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2611072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4108,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1202 32),(R u121 Z2102 121),Z3437⟩,⟨Z333,Z1429,(R Z2429 u127 127),Z3672⟩,⟨(R (R Z694 u16 16) u46 46),(R u101 (R u65 Z1698 65) 101),Z2794,Z3883⟩,⟨Z1016,Z1905,(R u57 Z3111 57),Z4021⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4126,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1248 57),(R u108 Z2198 108),Z3510⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R Z2511 u50 50),Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,Z2838,(R Z3942 u78 78)⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),Z3188,(R Z4039 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2291 37),Z3570⟩,⟨Z484,Z1520,(R Z2619 u59 59),Z3791⟩,⟨(R u114 Z928 114),Z1822,(R Z2885 u64 64),(R (R Z3960 u78 78) u127 127)⟩,⟨(R u85 Z1104 85),Z2009,(R (R Z3234 u59 59) u64 64),Z4058⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4166 u60 60) u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1366 u28 28) u59 59),Z2382,Z3619⟩,⟨(R u79 Z556 79),(R Z1579 u15 15),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨Z972,(R Z1867 u116 116),(R u57 Z2925 57),Z4000⟩,⟨(R u85 Z1156 85),Z2045,Z3328,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1218,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3447⟩,⟨Z400,(R (R Z1446 u76 76) u96 96),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3708⟩,⟨(R u79 Z764 79),Z1723,Z2799,Z3900⟩,⟨(R Z1037 u116 116),(R u37 Z1911 37),(R u121 Z3137 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4130 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3517⟩,⟨Z459,Z1500,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R Z2856 u127 127),(R Z3947 u78 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),Z3198,Z4044⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1328,(R u101 Z2307 101),Z3577⟩,⟨(R u12 Z515 12),(R (R Z1547 u78 78) u96 96),(R (R Z2641 u116 116) u123 123),Z3816⟩,⟨Z943,Z1834,Z2894,Z3984⟩,⟨(R u85 Z1109 85),Z2019,Z3304,(R Z4062 u60 60)⟩⟩,⟨⟨Z164,Z1372,Z2388,Z3641⟩,⟨(R u12 Z567 12),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u101 (R u85 Z2745 85) 101),Z3861⟩,⟨Z983,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4007⟩,⟨(R u85 Z1167 85),Z2053,Z3337,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4117 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1227,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3488⟩,⟨Z405,(R u21 Z1456 21),(R u108 Z2467 108),Z3715⟩,⟨(R u79 Z775 79),(R u114 Z1750 114),Z2812,Z3906⟩,⟨(R Z1041 u116 116),(R u101 Z1933 101),Z3158,Z4030⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1282,(R u108 Z2266 108),Z3525⟩,⟨(R u12 Z470 12),(R u32 Z1511 32),Z2594,Z3763⟩,⟨(R Z906 u50 50),Z1801,Z2866,(R Z3951 u78 78)⟩,⟨(R u21 Z1079 21),(R u101 Z1985 101),(R Z3205 u122 122),Z4048⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1338 u122 122),(R u101 Z2322 101),Z3602⟩,⟨(R u12 Z522 12),Z1553,(R Z2646 u123 123),Z3824⟩,⟨Z956,(R Z1843 u44 44),(R Z2906 u116 116),Z3991⟩,⟨(R u21 Z1131 21),Z2025,Z3317,Z4080⟩⟩,⟨⟨(R Z191 u76 76),Z1384,(R Z2404 u15 15),Z3656⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2768,Z3874⟩,⟨Z989,(R u101 Z1891 101),(R u121 Z2942 121),(R Z4012 u60 60)⟩,⟨Z1182,Z2058,Z3351,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4121 u60 60) u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3501⟩,⟨(R u1 Z421 1),(R u85 Z1478 85),(R u108 Z2479 108),Z3721⟩,⟨Z830,Z1765,Z2823,Z3914⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R (R Z3183 u46 46) u58 58),Z4034⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R Z1309 u28 28),(R u108 (R (R Z2275 u76 76) u106 106) 108),Z3564⟩,⟨(R u12 Z474 12),(R u32 Z1515 32),Z2613,Z3784⟩,⟨Z923,Z1814,(R Z2880 u64 64),(R Z3956 u78 78)⟩,⟨(R u21 Z1083 21),(R u101 Z1997 101),(R Z3210 u122 122),Z4053⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4162 u60 60),(R u12 Z149 12),(R u12 Z149 12)⟩,Z1358,(R (R Z2377 u78 78) u106 106),Z3615⟩,⟨(R u79 Z550 79),(R u32 Z1560 32),Z2666,Z3828⟩,⟨Z967,(R u108 Z1849 108),(R Z2910 u116 116),(R Z3996 u106 106)⟩,⟨(R u21 Z1142 21),Z2030,Z3322,Z4084⟩⟩,⟨⟨Z265,(R Z1392 u123 123),(R u79 Z2415 79),Z3663⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1672 1) 37),(R u114 Z2790 114),Z3879⟩,⟨(R Z1011 u28 28),(R u101 Z1896 101),(R u108 Z3097 108),(R Z4016 u127 127)⟩,⟨(R u32 Z1197 32),(R u57 Z2070 57),Z3432,(R Z4103 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4109,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1205,(R u121 Z2106 121),Z3439⟩,⟨(R u79 Z334 79),Z1435,Z2435,Z3680⟩,⟨(R (R Z697 u16 16) u46 46),(R u101 (R u65 Z1703 65) 101),Z2795,Z3884⟩,⟨Z1017,(R u37 Z1906 37),(R u57 Z3112 57),Z4022⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4127,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1251 57),(R u108 Z2200 108),Z3512⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),(R u121 (R u114 Z2516 114) 121),Z3754⟩,⟨(R u85 (R u65 Z862 65) 85),Z1775,Z2839,(R Z3943 u78 78)⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),Z3192,Z4040⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4151 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1316,(R u37 Z2296 37),Z3572⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z1525,(R Z2620 u59 59),Z3792⟩,⟨(R u114 Z929 114),Z1828,Z2887,Z3981⟩,⟨(R u85 Z1106 85),Z2011,(R (R Z3236 u59 59) u64 64),Z4059⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4167 u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1367 u59 59),Z2383,Z3620⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z980,(R u37 Z1873 37),(R u57 Z2926 57),Z4003⟩,⟨(R u85 Z1157 85),Z2047,Z3331,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4113 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1220,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3454⟩,⟨Z401,(R u21 Z1449 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3710⟩,⟨(R u79 Z771 79),Z1727,Z2803,Z3901⟩,⟨(R Z1038 u116 116),(R u37 Z1912 37),(R u121 Z3138 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1274 121),(R u108 Z2254 108),Z3521⟩,⟨(R u12 Z460 12),(R u32 Z1501 32),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3760⟩,⟨Z883,Z1797,(R Z2858 u127 127),(R Z3948 u78 78)⟩,⟨Z1076,(R u37 Z1972 37),Z3199,Z4045⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1331,(R u101 Z2311 101),Z3578⟩,⟨(R u12 Z516 12),(R (R Z1549 u78 78) u96 96),(R (R Z2642 u116 116) u123 123),Z3817⟩,⟨Z945,(R Z1839 u44 44),Z2899,Z3985⟩,⟨(R u85 Z1111 85),Z2020,Z3307,Z4063⟩⟩,⟨⟨Z177,Z1375,Z2390,Z3652⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨Z984,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z4009⟩,⟨(R u85 Z1168 85),Z2054,Z3339,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4118 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1229 u96 96),Z2170,Z3491⟩,⟨Z406,(R u21 Z1461 21),(R u108 Z2468 108),Z3716⟩,⟨(R u79 Z776 79),(R u114 Z1754 114),Z2813,(R Z3907 u106 106)⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,(R u108 (R (R Z2271 u76 76) u106 106) 108),Z3540⟩,⟨(R u12 Z471 12),(R u32 Z1512 32),Z2600,Z3764⟩,⟨(R Z908 u50 50),Z1808,Z2869,(R Z3952 u78 78)⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),(R Z3206 u122 122),(R Z4049 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1339 u122 122),Z2325,Z3610⟩,⟨Z528,(R u32 Z1554 32),Z2653,Z3825⟩,⟨Z957,(R Z1844 u44 44),(R Z2907 u116 116),Z3993⟩,⟨(R u21 Z1133 21),Z2026,Z3318,(R Z4081 u106 106)⟩⟩,⟨⟨Z247,(R Z1389 u123 123),(R Z2406 u15 15),Z3658⟩,⟨Z618,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2775 u50 50),Z3875⟩,⟨Z992,(R u101 Z1892 101),(R u121 Z2943 121),Z4013⟩,⟨(R u32 Z1187 32),Z2062,Z3372,Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4122 u106 106),Z35,Z35⟩,(R u57 Z1239 57),(R (R Z2193 u44 44) u59 59),Z3505⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),(R u108 Z2480 108),Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,Z2824,(R Z3915 u60 60)⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4140 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1310 u28 28) u58 58),Z2276,Z3566⟩,⟨(R u12 Z475 12),(R u32 Z1516 32),(R Z2615 u59 59),Z3786⟩,⟨(R u114 Z924 114),Z1817,(R Z2881 u64 64),(R Z3957 u78 78)⟩,⟨(R u21 Z1085 21),(R u101 Z1998 101),Z3231,(R Z4054 u106 106)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4163,(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2378 u78 78) u106 106),Z3616⟩,⟨(R u79 Z551 79),(R u32 Z1562 32),(R Z2672 u60 60),Z3829⟩,⟨Z969,(R u108 Z1853 108),(R Z2911 u116 116),Z3997⟩,⟨(R u21 Z1143 21),Z2031,Z3323,Z4085⟩⟩,⟨⟨(R Z270 u5 5),(R Z1393 u123 123),(R u79 Z2417 79),Z3665⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1677 1) 37),(R u114 Z2791 114),Z3880⟩,⟨(R Z1013 u28 28),(R u101 Z1898 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4017⟩,⟨(R u32 Z1199 32),(R u57 Z2074 57),Z3433,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1214,(R u121 Z2109 121),Z3445⟩,⟨(R u79 Z335 79),(R (R Z1441 u76 76) u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3689⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1704 65) 101),(R u114 Z2796 114),Z3885⟩,⟨Z1020,(R u37 Z1908 37),(R u57 Z3117 57),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4128,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1265 121),(R u108 Z2201 108),Z3514⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R u114 Z2577 114),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,Z2842,(R Z3944 u78 78)⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),Z3193,Z4041⟩⟩,⟨⟨⟨Z113,Z4152,Z113,Z113⟩,Z1320,(R Z2299 u46 46),Z3574⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z1533,Z2636,Z3799⟩,⟨Z930,Z1830,Z2888,Z3982⟩,⟨(R u85 Z1107 85),Z2016,Z3301,Z4060⟩⟩,⟨⟨Z160,Z1369,Z2385,Z3632⟩,⟨Z558,(R u79 Z1596 79),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨Z981,(R u37 Z1876 37),(R u57 Z2927 57),Z4004⟩,⟨(R u85 Z1159 85),Z2050,Z3333,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1221,(R (R Z2141 u44 44) u58 58),Z3456⟩,⟨Z402,(R u21 Z1452 21),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3712⟩,⟨(R u79 Z772 79),Z1730,Z2806,Z3902⟩,⟨(R Z1039 u116 116),(R Z1931 u46 46),(R u121 Z3150 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4132 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1277 121),(R u108 Z2255 108),Z3522⟩,⟨(R u12 Z462 12),(R u32 Z1503 32),(R (R u114 Z2592 114) u122 122),Z3761⟩,⟨Z894,Z1799,Z2859,(R Z3949 u78 78)⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),Z3200,Z4046⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1336 u122 122),(R u101 Z2313 101),Z3579⟩,⟨(R u12 Z520 12),(R (R Z1550 u78 78) u96 96),(R (R Z2644 u116 116) u123 123),Z3820⟩,⟨Z946,(R Z1840 u44 44),Z2900,Z3986⟩,⟨Z1129,Z2022,(R (R Z3313 u96 96) u127 127),(R Z4064 u127 127)⟩⟩,⟨⟨Z183,Z1378,Z2394,Z3653⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2753,Z3868⟩,⟨Z985,(R u101 Z1889 101),(R u121 Z2940 121),Z4010⟩,⟨(R u85 Z1170 85),Z2056,Z3340,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4119 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1230 u96 96),Z2181,Z3495⟩,⟨(R u1 Z411 1),(R u21 Z1467 21),(R u108 Z2472 108),Z3718⟩,⟨(R u79 Z812 79),(R u114 Z1757 114),Z2814,Z3908⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1296,(R u108 (R (R Z2272 u76 76) u106 106) 108),Z3545⟩,⟨(R u12 Z472 12),(R u32 Z1513 32),Z2601,Z3773⟩,⟨Z920,Z1811,Z2872,(R Z3954 u78 78)⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),(R Z3207 u122 122),Z4051⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4160 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1340 u122 122),Z2358,Z3613⟩,⟨Z532,(R u32 Z1557 32),Z2654,Z3826⟩,⟨Z959,Z1845,(R Z2908 u116 116),Z3994⟩,⟨(R u21 Z1140 21),Z2028,Z3319,(R Z4082 u106 106)⟩⟩,⟨⟨Z258,(R Z1390 u123 123),(R Z2408 u15 15),Z3660⟩,⟨(R (R Z639 u5 5) u15 15),Z1659,(R Z2776 u50 50),Z3876⟩,⟨Z1005,(R u101 Z1894 101),(R u121 Z2944 121),Z4014⟩,⟨(R u32 Z1191 32),Z2064,Z3417,(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4123 u106 106) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1242 57),(R (R Z2194 u44 44) u59 59),Z3508⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),Z2485,Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,Z2826,(R Z3917 u127 127)⟩,⟨(R u85 Z1061 85),Z1957,Z3186,Z4037⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),Z3568⟩,⟨Z477,Z1517,(R Z2616 u59 59),Z3787⟩,⟨(R u114 Z925 114),Z1818,(R Z2883 u64 64),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u21 Z1086 21),(R u101 Z1999 101),(R (R Z3232 u59 59) u64 64),Z4055⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4164 u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2380 u78 78) u106 106),Z3617⟩,⟨Z554,Z1566,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨Z970,(R u108 Z1855 108),(R u57 Z2923 57),Z3998⟩,⟨(R u21 Z1144 21),Z2034,Z3325,Z4086⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1422,(R u79 Z2421 79),Z3668⟩,⟨Z688,(R u37 (R u1 Z1678 1) 37),(R u114 Z2792 114),Z3881⟩,⟨(R Z1014 u28 28),(R u101 Z1901 101),Z3105,Z4018⟩,⟨(R u32 Z1200 32),(R u57 Z2076 57),Z3434,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4111 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,(R Z2112 u106 106),Z3446⟩,⟨(R u79 Z346 79),(R (R Z1445 u76 76) u96 96),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3707⟩,⟨(R u79 Z758 79),Z1712,(R u114 Z2797 114),Z3886⟩,⟨Z1036,(R u37 Z1909 37),(R u57 Z3118 57),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4129,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1268 121),(R u108 Z2205 108),Z3515⟩,⟨Z455,Z1496,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,Z2851,(R Z3945 u78 78)⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),Z3194,Z4043⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4153 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1325,(R u101 Z2304 101),Z3575⟩,⟨Z512,Z1544,Z2639,Z3810⟩,⟨Z936,Z1831,Z2889,Z3983⟩,⟨(R u85 Z1108 85),Z2017,Z3302,Z4061⟩⟩,⟨⟨(R u12 Z161 12),Z1370,Z2387,Z3639⟩,⟨(R Z562 u76 76),(R u32 Z1608 32),(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨Z982,(R u37 Z1880 37),(R u57 Z2928 57),Z4006⟩,⟨(R u85 Z1166 85),Z2051,Z3335,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4115 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R (R Z2142 u46 46) u58 58),Z3458⟩,⟨Z404,(R u21 Z1455 21),(R u108 Z2462 108),Z3713⟩,⟨(R u79 Z773 79),(R Z1735 u50 50),Z2811,Z3904⟩,⟨(R Z1040 u116 116),(R u101 Z1932 101),(R Z3155 u127 127),Z4029⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),(R u108 Z2257 108),Z3524⟩,⟨(R u12 Z463 12),(R u32 Z1504 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3762⟩,⟨Z897,Z1800,Z2862,(R (R Z3950 u78 78) u106 106)⟩,⟨(R u21 Z1078 21),Z1983,Z3204,(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4157 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1337 u122 122),(R u101 Z2320 101),Z3598⟩,⟨(R u12 Z521 12),(R (R Z1552 u78 78) u96 96),(R (R Z2645 u116 116) u123 123),Z3823⟩,⟨Z954,(R Z1842 u44 44),Z2905,Z3990⟩,⟨(R u21 Z1130 21),Z2023,(R (R Z3314 u96 96) u127 127),Z4079⟩⟩,⟨⟨Z186,Z1381,Z2399,Z3654⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2767,Z3873⟩,⟨Z988,(R u101 Z1890 101),(R u121 Z2941 121),(R Z4011 u60 60)⟩,⟨(R u85 Z1171 85),Z2057,Z3341,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4120 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1232 u96 96),Z2188,Z3496⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),(R u108 Z2474 108),Z3719⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z1760 u106 106),Z2815,Z3909⟩,⟨(R u21 Z1052 21),(R u101 Z1937 101),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1305,(R u108 (R (R Z2273 u76 76) u106 106) 108),Z3563⟩,⟨(R u12 Z473 12),(R u32 Z1514 32),Z2604,Z3774⟩,⟨(R u114 Z922 114),Z1813,Z2878,(R Z3955 u78 78)⟩,⟨(R u21 Z1082 21),(R u101 Z1996 101),(R Z3209 u122 122),Z4052⟩⟩,⟨⟨⟨Z141,(R Z4161 u127 127),Z141,Z141⟩,Z1341,Z2369,Z3614⟩,⟨(R Z538 u15 15),(R u32 Z1558 32),Z2657,Z3827⟩,⟨Z962,(R u108 Z1846 108),Z2909,(R Z3995 u106 106)⟩,⟨(R u21 Z1141 21),Z2029,Z3321,Z4083⟩⟩,⟨⟨Z262,(R Z1391 u123 123),(R u79 Z2412 79),Z3661⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),(R Z2778 u50 50),Z3878⟩,⟨(R Z1010 u28 28),(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4015 u127 127)⟩,⟨(R u32 Z1193 32),(R u57 Z2067 57),Z3427,(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3509⟩,⟨(R u65 Z441 65),(R u85 Z1484 85),Z2488,Z3735⟩,⟨(R u21 (R u1 Z847 1) 21),Z1773,Z2829,(R Z3941 u78 78)⟩,⟨(R u85 Z1062 85),Z1958,Z3187,Z4038⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4149,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2290 37),Z3569⟩,⟨Z478,Z1519,(R Z2618 u59 59),Z3789⟩,⟨(R u114 Z927 114),Z1819,(R Z2884 u64 64),(R Z3959 u78 78)⟩,⟨(R u85 Z1103 85),(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64),Z4056⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4165 u60 60),(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2381 u78 78) u106 106),Z3618⟩,⟨(R u79 Z555 79),Z1571,(R u37 (R u21 Z2716 21) 37),Z3831⟩,⟨Z971,(R u108 Z1859 108),(R u57 Z2924 57),Z3999⟩,⟨Z1154,Z2044,Z3327,Z4089⟩⟩,⟨⟨(R u79 Z331 79),Z1424,(R u79 Z2426 79),Z3670⟩,⟨(R (R Z693 u16 16) u46 46),(R u101 (R u65 Z1692 65) 101),Z2793,Z3882⟩,⟨(R Z1015 u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z4020⟩,⟨Z1201,(R u57 Z2080 57),Z3436,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
