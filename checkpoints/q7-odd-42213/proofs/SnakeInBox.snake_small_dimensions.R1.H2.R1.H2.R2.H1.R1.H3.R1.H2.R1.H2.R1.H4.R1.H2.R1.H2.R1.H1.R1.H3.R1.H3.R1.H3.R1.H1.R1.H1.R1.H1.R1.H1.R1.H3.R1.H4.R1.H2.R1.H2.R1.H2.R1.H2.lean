import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107462768) (lf 57349) (lf 57349)) (lf 106114751783057) (lf 1540282755446358038) (lf 16577781975)) (node (node (lf 11745239183) (lf 17047249022) (lf 11745239183) (lf 11745239183)) (lf 68723839311917) (lf 69825364418639) (lf 3408153)) (node (lf 990895282651873420) (lf 5167947781) (lf 13208364209366475784230) (lf 3244363)) (node (lf 15637749925) (lf 15906480269) (lf 62129856897103) (lf 3391869))) (node (node (node (lf 4630585349) (lf 1925288) (lf 4630585349) (lf 4630585349)) (lf 483379) (lf 16711885015) (lf 16846119099)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 139100905971885) (lf 140202699579599) (lf 3195179)) (node (lf 12953329809) (lf 127008023109831) (lf 7584161893) (lf 3277149)) (node (lf 1053944579064430754) (lf 14966972615) (lf 140203773452463) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (lf 170428463464486) (lf 68725718605853) (lf 2089087)) (node (node (lf 5838659603) (lf 2031851) (lf 5838659603) (lf 5838659603)) (lf 12953575611) (lf 1013431976714764448) (lf 3359031)) (node (lf 1351717) (lf 12101532530699875680264) (lf 1007723) (lf 3457381)) (node (lf 15906218149) (lf 7583965201) (lf 13577312605488242360368) (lf 10469531676))) (node (node (node (lf 139273) (lf 15033172035) (lf 139273) (lf 139273)) (lf 12685107379) (lf 15101304989) (lf 3252619)) (node (lf 120409073885339) (lf 12953575601) (lf 128108474179749) (lf 3506497)) (node (lf 1368103) (lf 1679437) (lf 110016824881924623630434348) (lf 3375473)) (node (lf 12819226791) (lf 1761491) (lf 2056439) (lf 12885426211)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (lf 97318390276241) (lf 119311441748167) (lf 136905708339416)) (node (node (lf 113811198697607) (lf 14362173526) (lf 113811198697607) (lf 113811198697607)) (lf 68723570745373) (lf 123710025195735) (lf 3522841)) (node (lf 14966595739) (lf 13758931077) (lf 127008828350631) (lf 3457357)) (node (lf 385069) (lf 6376005711) (lf 69826438291535) (lf 3506557))) (node (node (node (lf 4630814725) (lf 17047027838) (lf 4630814725) (lf 4630814725)) (lf 12550824083) (lf 6376104027) (lf 68726792364093)) (node (node (lf 12013723795) (lf 131956697071716) (lf 12013723795) (lf 12013723795)) (lf 9298023808194401697964) (lf 1843297) (lf 3326251)) (node (lf 123705863938193) (lf 963883583311200390) (lf 136905372803303) (lf 3318163)) (node (lf 3288702989) (lf 16040714383) (lf 9372026984762366017710) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (lf 1396149972701069334) (lf 68725718491165) (lf 1720444884831944766)) (node (node (lf 5838659603) (lf 17047576702) (lf 5838659603) (lf 5838659603)) (lf 17114341567) (lf 1859683) (lf 3506487)) (node (lf 10773348923200854310916) (lf 647245) (lf 2056427) (lf 3408231)) (node (lf 8707709976289488437388) (lf 132505178595473) (lf 1085498367919587504) (lf 125354795368476))) (node (node (node (lf 86321394720901) (lf 15435874371) (lf 86321394720901) (lf 86321394720901)) (lf 12550824091) (lf 16980353229) (lf 3350935)) (node (lf 6241361933) (lf 869299194305052832) (lf 1044961022799544484) (lf 3227973)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 139104396091597) (lf 3482023)) (node (lf 8781505959783715618958) (lf 14430134419) (lf 2056419) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 12886278208) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 122609976533143) (lf 8389615675)) (node (node (lf 10035389073414974177288) (lf 138552827412566) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 103916399665309) (lf 140202833862871) (lf 3178789)) (node (lf 999887088542466190) (lf 5839118407) (lf 8781695141208057757862) (lf 3277139)) (node (lf 1433773) (lf 5302181903) (lf 110621361574202983892762670) (lf 3408255))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 4094074917) (lf 14967087323) (lf 1711436585126035516)) (node (node (lf 237587) (lf 15772467302) (lf 237587) (lf 237587)) (lf 4362592315) (lf 193520556818512) (lf 3244337)) (node (lf 303139) (lf 4765294601) (lf 132506789388457) (lf 3473761)) (node (lf 7315234853) (lf 7583965263) (lf 1974385) (lf 16644177936))) (node (node (node (lf 13356032135) (lf 12885778496) (lf 13356032135) (lf 13356032135)) (lf 16711688361) (lf 15101305051) (lf 1148555360443547838)) (node (node (lf 117657878806662) (lf 16913465468) (lf 117657878806662) (lf 117657878806662)) (lf 1581121) (lf 8634112179769926238370) (lf 3277117)) (node (lf 125905692598437) (lf 1695949) (lf 62129722662957) (lf 3539303)) (node (lf 7449485359) (lf 132506252353681) (lf 1085497268139327664) (lf 131951865233436))) (node (node (node (lf 95118293049477) (lf 1597547) (lf 95118293049477) (lf 95118293049477)) (lf 35738222026805) (lf 9298167940976811278492) (lf 3547567)) (node (lf 103914386186381) (lf 680003) (lf 61029942616135) (lf 3375433)) (node (lf 127005338427527) (lf 14027432133) (lf 139104127590573) (lf 3391859)) (node (lf 35737416605713) (lf 14765719762) (lf 1859763) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 15033761888) (lf 1597587) (lf 1597587)) (lf 132504104607889) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106115557073053) (lf 17114603743) (lf 3211559)) (node (lf 999903581216882830) (lf 6912794631) (lf 1908841) (lf 3473751)) (node (lf 1433763) (lf 14027448519) (lf 140203907735759) (lf 3539327))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 12685058213) (lf 9224371956933029675162) (lf 139105000063164)) (node (node (lf 434181) (lf 139653412798566) (lf 434181) (lf 434181)) (lf 69823350956079) (lf 123709890961617) (lf 3424565)) (node (lf 1351843) (lf 7046995977) (lf 1080992019110461608) (lf 3228003)) (node (lf 12685025453) (lf 62128917192781) (lf 62129454063665) (lf 10940022812))) (node (node (node (lf 1140924423) (lf 138551351017536) (lf 1140924423) (lf 1140924423)) (lf 4228358203) (lf 14832853149) (lf 3162371)) (node (lf 1270064574820999186) (lf 175926223028284) (lf 13134568226422340206628) (lf 3375425)) (node (lf 125906229502117) (lf 1794255) (lf 68726792429645) (lf 3244399)) (node (lf 11879702695) (lf 1728595) (lf 811091) (lf 1376291))) (node (node (node (lf 1171471) (lf 2031811) (lf 1171471) (lf 1171471)) (lf 35738221977645) (lf 53332690001999) (lf 3457297)) (node (lf 846764701413228684) (lf 1728707) (lf 13208364209916567371846) (lf 3490121)) (node (lf 11342766245) (lf 14832738501) (lf 9298240007368015970476) (lf 3449251)) (node (lf 11216124826914795126800) (lf 1761367) (lf 16712130791) (lf 15436374118))))) (node (node (node (node (node (lf 155655) (lf 2031651) (lf 155655) (lf 155655)) (lf 132504104607919) (lf 1540278906820018198) (lf 16712130793)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 68723839311901) (lf 12913153249393756520526) (lf 3424537)) (node (lf 990895282853224588) (lf 6778560517) (lf 128108608643271) (lf 3260747)) (node (lf 15637815465) (lf 8707854109071898083468) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 106501) (lf 16107503728) (lf 106501) (lf 106501)) (lf 417811) (lf 136904298930391) (lf 9372081034554964132026)) (node (node (lf 188435) (lf 139653010145376) (lf 188435) (lf 188435)) (lf 139100905971869) (lf 14967038159) (lf 3244331)) (node (lf 15100813457) (lf 118211393151111) (lf 132506789404901) (lf 3342685)) (node (lf 1417261) (lf 16040714439) (lf 131407143362735) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 139650057355316) (lf 10134560903) (lf 10134560903)) (lf 170428463464470) (lf 68725987057741) (lf 69826438225983)) (node (node (lf 188423) (lf 16912449643) (lf 188423) (lf 188423)) (lf 140200686117051) (lf 1013431976714698912) (lf 3408183)) (node (lf 55528894341157) (lf 1477237857080344584) (lf 1941739) (lf 3506533)) (node (lf 12684992653) (lf 62128917192721) (lf 13577312604388730732592) (lf 13087506460))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 12685107355) (lf 139103322218701) (lf 3260675)) (node (lf 14698373275) (lf 12953575585) (lf 130307497435301) (lf 3522881)) (node (lf 3154436103) (lf 5436448837) (lf 139104396091621) (lf 3408241)) (node (lf 16040452263) (lf 1794259) (lf 2023651) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 17046683683) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 122610110881991) (lf 2056315)) (node (node (lf 13892968591) (lf 15772336214) (lf 13892968591) (lf 13892968591)) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3244315)) (node (lf 12819112087) (lf 15369543813) (lf 131407143297191) (lf 3490125)) (node (lf 876589) (lf 7449747535) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 9463472261) (lf 105565196386356) (lf 9463472261) (lf 9463472261)) (lf 837768498751226002) (lf 6241869907) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 16644866148) (lf 12013756563) (lf 12013756563)) (lf 9298023808194401632412) (lf 53332690051153) (lf 3391789)) (node (lf 123708011454621) (lf 1035941177349128326) (lf 132506789404841) (lf 3375457)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 8855513644349823500462) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 123158187999296) (lf 13355835527) (lf 13355835527)) (lf 12953493673) (lf 12839492374438441861196) (lf 1720444884026638398)) (node (node (lf 5838659591) (lf 16644964464) (lf 5838659591) (lf 5838659591)) (lf 17114325179) (lf 6913040483) (lf 3522871)) (node (lf 10773348927598900822020) (lf 745549) (lf 1941613) (lf 3424615)) (node (lf 1433647) (lf 132506252353741) (lf 8892402629997261095088) (lf 126454307012636))) (node (node (node (lf 95117487743109) (lf 15436636262) (lf 95117487743109) (lf 95117487743109)) (lf 16845856923) (lf 14832738461) (lf 3416479)) (node (lf 6241624093) (lf 1597507) (lf 1062975421309026468) (lf 3293509)) (node (lf 96218610196615) (lf 7315497029) (lf 139104396091565) (lf 3506545)) (node (lf 1450033) (lf 14564352197) (lf 2056403) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 1376323) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 9076798002144061571270) (lf 8523833435)) (node (node (lf 10035389090457605750792) (lf 139652339056726) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 139100906021045) (lf 15101321431) (lf 3227941)) (node (lf 999903581619568790) (lf 6912860231) (lf 9076843046387410583718) (lf 3359063)) (node (lf 1417379) (lf 7449862223) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 882795696314450053) (lf 123157382692916) (lf 882795696314450053) (lf 882795696314450053)) (lf 1387141674136125476) (lf 16846135515) (lf 139105067180253)) (node (node (lf 434195) (lf 131956831289446) (lf 434195) (lf 434195)) (lf 69823350956091) (lf 193520556802128) (lf 3326257)) (node (lf 319523) (lf 5436399625) (lf 136904835899561) (lf 3490145)) (node (lf 7315365933) (lf 62128917192783) (lf 62129856946225) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 15772155968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12886376616) (lf 139103322218715) (lf 1148555359906676926)) (node (node (lf 188425) (lf 17047683198) (lf 188425) (lf 188425)) (lf 35738356260913) (lf 1876069) (lf 3211583)) (node (lf 99517145063557) (lf 1679555) (lf 68727060930637) (lf 3178861)) (node (lf 4228243495) (lf 1080987069898670284) (lf 1007715) (lf 16644276252))) (node (node (node (lf 112711552966797) (lf 16107044931) (lf 112711552966797) (lf 112711552966797)) (lf 35738222026781) (lf 1826911) (lf 3383707)) (node (lf 121506572230797) (lf 811075) (lf 57731273252903) (lf 3408201)) (node (lf 783718705347707014) (lf 14832771277) (lf 130307497500845) (lf 3473779)) (node (lf 62126769446957) (lf 14497235140) (lf 1728691) (lf 15301640227)))) (node (node (node (node (lf 873787397950718084) (lf 15302197348) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466419) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 139101174472877) (lf 140202699612375) (lf 3227943)) (node (lf 10805813393) (lf 56630687948871) (lf 62129454243941) (lf 3490135)) (node (lf 1532079) (lf 14966989007) (lf 140203907735727) (lf 85771570872336))) (node (node (node (lf 1543626759) (lf 15772057652) (lf 1543626759) (lf 1543626759)) (lf 103366241173668) (lf 1810525) (lf 139104999932092)) (node (node (lf 1243022086335774724) (lf 16107044971) (lf 1243022086335774724) (lf 1243022086335774724)) (lf 8523341883) (lf 123709622460577) (lf 3473717)) (node (lf 1368227) (lf 7047094281) (lf 893035) (lf 3375461)) (node (lf 15906250925) (lf 53331750395921) (lf 13577312605488510992464) (lf 11275567132))) (node (node (node (lf 73735) (lf 139650862661696) (lf 73735) (lf 73735)) (lf 4094124083) (lf 139103053766813) (lf 3187075)) (node (lf 10537361555) (lf 175926223028272) (lf 13134550210374361710628) (lf 3408193)) (node (lf 125906229436549) (lf 1925327) (lf 68726792429613) (lf 3285391)) (node (lf 12819243183) (lf 6107619411) (lf 811059) (lf 1376419))) (node (node (node (lf 1216014783430647814) (lf 16912449603) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35738221977629) (lf 69825498701911) (lf 3522833)) (node (lf 990879889489084556) (lf 1859779) (lf 13208364209916567371814) (lf 3539273)) (node (lf 11879653543) (lf 15906480325) (lf 9298226494919463764140) (lf 3187075)) (node (lf 106114751783081) (lf 52232641470535) (lf 16712130775) (lf 1335403))))) (node (node (node (node (node (lf 548871) (lf 2031779) (lf 548871) (lf 548871)) (lf 132503030849681) (lf 1540282755446259734) (lf 16712130777)) (node (node (lf 113811198713999) (lf 125358687682646) (lf 113811198713999) (lf 113811198713999)) (lf 68723570810925) (lf 12913288357932669026382) (lf 3473689)) (node (lf 10805797007) (lf 11953940561512599404548) (lf 131407277777095) (lf 3293515)) (node (lf 15637749897) (lf 1695823) (lf 69826572574799) (lf 3441021))) (node (node (node (lf 303109) (lf 2031784) (lf 303109) (lf 303109)) (lf 12550840499) (lf 16711950553) (lf 2072701)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 139100905906333) (lf 17114587351) (lf 3260715)) (node (lf 15101075617) (lf 127007486173319) (lf 136904835916005) (lf 3211615)) (node (lf 3288703013) (lf 13893165199) (lf 140203773255855) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 12885450816) (lf 11208302727) (lf 11208302727)) (lf 170427658059798) (lf 53332555702301) (lf 1720444884832075870)) (node (node (lf 5838659591) (lf 16913358972) (lf 5838659591) (lf 5838659591)) (lf 12953575599) (lf 1013431976446263456) (lf 3424567)) (node (lf 55528894275589) (lf 1477237857751449608) (lf 1958123) (lf 3539301)) (node (lf 15906349229) (lf 132506252353743) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 92918464454789) (lf 15301640259) (lf 92918464454789) (lf 92918464454789)) (lf 12819325107) (lf 123709890863261) (lf 3293443)) (node (lf 981886983818403986) (lf 12953559217) (lf 1062977070778040516) (lf 3547567)) (node (lf 6912598055) (lf 6241787981) (lf 132507057823949) (lf 3441009)) (node (lf 16040583343) (lf 1728659) (lf 2023635) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 17046986878) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 119311441649815) (lf 8523849851)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 106115557187741) (lf 15101321435) (lf 3326235)) (node (lf 14966546583) (lf 1026932878448541828) (lf 9076870068535266394310) (lf 3359055)) (node (lf 876591) (lf 6375989319) (lf 110620845065368920025317422) (lf 3359103))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 1482805) (lf 8255152219) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 139653278580836) (lf 14161240211) (lf 14161240211)) (lf 9298010295745849426076) (lf 1585320401457348688) (lf 3178801)) (node (lf 123708011454609) (lf 1035945575395639430) (lf 136904835915945) (lf 3408225)) (node (lf 4094009381) (lf 1712209) (lf 9372026984762365821102) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 125357211287616) (lf 11208417415) (lf 11208417415)) (lf 16711688373) (lf 12839366271999406604316) (lf 1148555360443678942)) (node (node (lf 14429642899) (lf 138554572243056) (lf 14429642899) (lf 14429642899)) (lf 17114325167) (lf 106993846205060452603936802) (lf 3359035)) (node (lf 99517413531813) (lf 745551) (lf 68727060930661) (lf 3457383)) (node (lf 3288719399) (lf 123709085556881) (lf 1085498367919390896) (lf 10469859356))) (node (node (node (lf 95118293082253) (lf 876611) (lf 95118293082253) (lf 95118293082253)) (lf 9224227824150620029082) (lf 16980353181) (lf 3449251)) (node (lf 10478164998020038606860) (lf 565315) (lf 1062977070777794724) (lf 3342661)) (node (lf 127005338443943) (lf 7315628109) (lf 132507057627309) (lf 3539313)) (node (lf 35737416622097) (lf 14832836805) (lf 2056371) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 1597608) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 8191327264458147414166) (lf 8523833403)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100906021021) (lf 140202833862863) (lf 3309861)) (node (lf 999903581619568782) (lf 6912925767) (lf 9076870068535266164902) (lf 3408215)) (node (lf 1532077) (lf 7449731087) (lf 132507192058063) (lf 3473791))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 12685058227) (lf 14832853147) (lf 139105067180221)) (node (node (lf 237573) (lf 16644882534) (lf 237573) (lf 237573)) (lf 4362592303) (lf 123710025212121) (lf 3375413)) (node (lf 417827) (lf 7047012361) (lf 136905372803241) (lf 3514795)) (node (lf 90673421238059478307602444) (lf 6510223437) (lf 62129856716849) (lf 139647641436176))) (node (node (node (lf 1122313) (lf 131954281152576) (lf 1122313) (lf 1122313)) (lf 16644571316) (lf 123709890977949) (lf 1148553160883421374)) (node (node (lf 18790662152) (lf 139654889193596) (lf 18790662152) (lf 18790662152)) (lf 1441187619047702576) (lf 59930162274341) (lf 3277119)) (node (lf 125906229469349) (lf 1794253) (lf 68727060930605) (lf 3309933)) (node (lf 7449468967) (lf 1008921229322190992) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 918828891648401540) (lf 16107724912) (lf 918828891648401540) (lf 918828891648401540)) (lf 68723839311931) (lf 53332690034775) (lf 3293453)) (node (lf 121508719730843) (lf 1614019) (lf 61029808365607) (lf 3424585)) (node (lf 1035920284480454790) (lf 15906513101) (lf 139104127393965) (lf 3506547)) (node (lf 62126769446929) (lf 14765670596) (lf 1126035161941164210) (lf 15302156388)))) (node (node (node (node (lf 1089541) (lf 15436415078) (lf 1089541) (lf 1089541)) (lf 434227) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139101174472861) (lf 14967070935) (lf 3309863)) (node (lf 12953329821) (lf 56630687883271) (lf 7047274597) (lf 3539287)) (node (lf 1532067) (lf 16040730831) (lf 132507191861423) (lf 10939924496))) (node (node (node (lf 2617368583) (lf 131953475846196) (lf 2617368583) (lf 2617368583)) (lf 4228276263) (lf 68725987057755) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 16108052592) (lf 1237015) (lf 1237015)) (lf 8523341871) (lf 1013431976714764496) (lf 3506485)) (node (lf 1466531) (lf 1477237857751449668) (lf 909419) (lf 3391845)) (node (lf 12684992677) (lf 7584096337) (lf 13577312605488510992432) (lf 98966515908636))) (node (node (node (lf 1140924421) (lf 14362001475) (lf 1140924421) (lf 1140924421)) (lf 94905178124558541550665754) (lf 15101305037) (lf 3195139)) (node (lf 12550643867) (lf 175926223011888) (lf 13134568226422339960868) (lf 3440961)) (node (lf 6641602578041397330052) (lf 1794243) (lf 68726792233005) (lf 3309935)) (node (lf 11879702671) (lf 5839151123) (lf 679987) (lf 12080021539))) (node (node (node (lf 9731956871) (lf 16913031292) (lf 9731956871) (lf 9731956871)) (lf 68723839311925) (lf 69825498701903) (lf 3277077)) (node (lf 990895282853224602) (lf 1613893) (lf 13208337187768711561254) (lf 3162443)) (node (lf 11342766217) (lf 13758931085) (lf 1957999) (lf 3219847)) (node (lf 97318524493969) (lf 52232641372183) (lf 17114783975) (lf 1925283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449571) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751766697) (lf 12617996332616565440534) (lf 16712016089)) (node (node (lf 11745222791) (lf 126458199326806) (lf 11745222791) (lf 11745222791)) (lf 68723570810909) (lf 12913288357382577635406) (lf 3490073)) (node (lf 12819112091) (lf 15369609413) (lf 128108608413863) (lf 3342667)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 69826572574767) (lf 3473789))) (node (node (node (lf 565253) (lf 16912810108) (lf 565253) (lf 565253)) (lf 12148170899) (lf 136354476007638) (lf 68727731888189)) (node (node (lf 10403111059) (lf 15772450916) (lf 10403111059) (lf 10403111059)) (lf 7084401006900703232156) (lf 17114587343) (lf 3309867)) (node (lf 106113677893777) (lf 127008023044231) (lf 128108608659625) (lf 3293535)) (node (lf 4094042157) (lf 16040845519) (lf 9372026984762366017742) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (lf 170428463366166) (lf 68725987057693) (lf 1720444884832075838)) (node (node (lf 712727) (lf 17046683755) (lf 712727) (lf 712727)) (lf 140200686117039) (lf 1013430876934635680) (lf 3473719)) (node (lf 10773132750418740527108) (lf 1477237857751433224) (lf 1925347) (lf 3359079)) (node (lf 15906218125) (lf 123709085573265) (lf 1085498367919587536) (lf 123155772080156))) (node (node (node (lf 9887652997286160605188) (lf 15302418532) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12819325083) (lf 139103322218653) (lf 3326211)) (node (lf 1286173) (lf 12953559201) (lf 1062977070778040484) (lf 3178821)) (node (lf 6912532487) (lf 7315529805) (lf 132507057823917) (lf 3457393)) (node (lf 16040452239) (lf 14698602707) (lf 2023603) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 12080971828) (lf 1597573) (lf 1597573)) (lf 132504104607917) (lf 118211661586583) (lf 8389615707)) (node (node (lf 44533509398537) (lf 16644751446) (lf 44533509398537) (lf 44533509398537)) (lf 139101174472891) (lf 123710025162959) (lf 3522845)) (node (lf 855771900466610318) (lf 1630279) (lf 9076870068535266394278) (lf 3457359)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 110621361578709332567638062) (lf 3383707))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 33538661834789) (lf 6376087635) (lf 1711436586065559612)) (node (node (lf 945853788618670227) (lf 15435915366) (lf 945853788618670227) (lf 945853788618670227)) (lf 1564735) (lf 193520556818524) (lf 3211569)) (node (lf 1008911880453062800) (lf 5436399685) (lf 136905372803301) (lf 3440993)) (node (lf 3020201997) (lf 6510223439) (lf 9372022478413690945710) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 16711590057) (lf 12839492372788972978204) (lf 1148555360443678910)) (node (node (lf 14429642887) (lf 139654083887216) (lf 14429642887) (lf 14429642887)) (lf 1144019871287689390) (lf 15504023779) (lf 3391803)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 62129722662989) (lf 3506535)) (node (lf 4228259887) (lf 132505178579089) (lf 1085498367650955440) (lf 15771861020))) (node (node (node (lf 112710479126669) (lf 1925187) (lf 112710479126669) (lf 112710479126669)) (lf 1548349) (lf 139103053652125) (lf 3514795)) (node (lf 121506840682651) (lf 581699) (lf 1892455) (lf 3293511)) (node (lf 127004935774343) (lf 100344827939109294114897932) (lf 139104127590605) (lf 3359091)) (node (lf 62126769446959) (lf 120960776290500) (lf 1859795) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 14362673238) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139101174472885) (lf 15101321423) (lf 3326245)) (node (lf 999903581619536014) (lf 5839052807) (lf 9076870067985174806694) (lf 3424599)) (node (lf 1925293) (lf 100949364644900102929432590) (lf 132507192058031) (lf 3506559))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 12148170917) (lf 14967070875) (lf 139105000063196)) (node (node (lf 434205) (lf 138553901154406) (lf 434205) (lf 434205)) (lf 8523358271) (lf 123710025179345) (lf 3391797)) (node (lf 811043) (lf 5436383241) (lf 1117024664621465828) (lf 3539297)) (node (lf 11879686309) (lf 7583965261) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 1140924423) (lf 16644571200) (lf 1140924423) (lf 1140924423)) (lf 1531963) (lf 16980353243) (lf 9408965512754617893054)) (node (lf 1269787) (lf 1441187619047702576) (lf 13134568226422340206660) (lf 3350935)) (node (lf 125905424130181) (lf 1695939) (lf 62129722466349) (lf 3211631)) (node (lf 7449600047) (lf 1080978823360118928) (lf 1007667) (lf 139648446742556))) (node (node (node (lf 918828892453707908) (lf 2031683) (lf 918828892453707908) (lf 918828892453707908)) (lf 68723570860085) (lf 69825498701915) (lf 3211535)) (node (lf 121508719763613) (lf 1630403) (lf 61029808136231) (lf 3457353)) (node (lf 1035923583015338118) (lf 14027432077) (lf 8855504637150434525356) (lf 3252619)) (node (lf 11215908654132681342992) (lf 14765719748) (lf 17114800375) (lf 15435874339)))) (node (node (node (node (lf 73733) (lf 1376363) (lf 73733) (lf 73733)) (lf 3557187603) (lf 15101272279) (lf 17114816699)) (node (node (lf 7674638256168252833928) (lf 16644833376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996946589) (lf 17114587355) (lf 3162411)) (node (lf 15100813469) (lf 98531217821735768159698950) (lf 7584161895) (lf 3178845)) (node (lf 1925307) (lf 14027448463) (lf 140203773452495) (lf 11275468816))) (node (node (node (lf 2617434119) (lf 16644472884) (lf 2617434119) (lf 2617434119)) (lf 4228177943) (lf 53332555816989) (lf 139104060407996)) (node (node (lf 188435) (lf 2031723) (lf 188435) (lf 188435)) (lf 11732696719620923932718) (lf 8302034753247350751392) (lf 3522869)) (node (lf 1859747) (lf 1477224662940811272) (lf 876643) (lf 3424613)) (node (lf 11611185293) (lf 6510223377) (lf 13577312605488510795824) (lf 105563585773596))) (node (node (node (lf 73733) (lf 14362894422) (lf 73733) (lf 73733)) (lf 12819341499) (lf 16980386013) (lf 3227907)) (node (lf 14698127515) (lf 12953575613) (lf 130307766132933) (lf 3473729)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 3342703)) (node (lf 16040468655) (lf 12470404365078690807826) (lf 1666398938913718322) (lf 12080930868))) (node (node (node (lf 113809185431687) (lf 17046683715) (lf 113809185431687) (lf 113809185431687)) (lf 35738221912093) (lf 69825364451415) (lf 3375385)) (node (lf 8117414157133615939724) (lf 6778626117) (lf 13208364209916567142438) (lf 3195211)) (node (lf 11879653541) (lf 15906611405) (lf 69826572574823) (lf 3375485)) (node (lf 132503030849705) (lf 1540282755446358086) (lf 17114783959) (lf 16107044899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cba46bc31507fd 0x192246cc6830ef2 0x6fc07c48db8c1a 0xb1c0d048dd837a) (w 0x175432442c38586 0x45c02783aa858f 0x237e0ed81df092e 0x1d8c39ec7830e79)) (q (w 0x19cc389840491c3 0x1d2471c0d50cfe 0x128420948e586fa 0x1e3c38948e78bfe) (w 0x1b02475c6f111d3 0x23be33f88ed8f1e 0x1cb4478c7830f01 0x12bc47ac62b11e7))) (q (q (w 0x196c348814891ef 0x191a47cc0070cb2 0x17ac32648fb8afe 0xf8c1f848fd8bca) (w 0x24062eb824291ff 0x1e4c36489038c92 0x1c5c38d866d0cde 0x241e2ee8400920b)) (q (w 0x18dc484c5eb07e1 0x243610e82429217 0x105a487c6170c6d 0x1e3c3c649118bfe) (w 0x245648284009227 0x105620a85e50835 0x18ac20dc8f10ec5 0x243c42149178b76)))) (q (q (q (w 0x178431b49199082 0xb0416281a09237 0x247e26584f8923b 0x215a490c6170c75) (w 0x177a491c89f024a 0x1b6a3b7c6730ede 0x166c0f449258f06 0x24a63be86fe924f)) (q (w 0x1e34495c78f0e55 0x682497c4b1125b 0x1de435c4931859a 0x24ce39584b08d73) (w 0x210c1f084a51221 0x1da438c49119062 0x24ac38949358e9a 0x24de39a87329257))) (q (q (w 0x249435b49398dc2 0x24f630686449277 0x191249fc493082d 0x250e1ff89418baa) (w 0xb6a4a2c60d0c8d 0x18e24a3c66f0dc2 0x251c39949498c2e 0xadc32449478966)) (q (w 0x1b624a6c60d1297 0x1b6416d494f8f1e 0x254e3c6867312a3 0x6824aac8ed0db1) (w 0x17ec4494957840e 0x1e3c3b049598bee 0x18fa4aec74712b7 0x17b431c495f8ac6))))) (q (q (q (q (w 0x258e4aa82da92c3 0xd3c35387290e09 0xe544a14965831e 0x166c2e443918722) (w 0x19a435443958ac6 0xf841f846a9831e 0x259e16383fe9287 0x136a4b4c2c9022d)) (q (w 0xa8c31d496b8bb6 0x25be30d81a092db 0xfc24b8c57f0c95 0x1e0c35b497388da) (w 0x201443c801a92eb 0x11bc2b4863e90f3 0x25e606d801a92ef 0x192a4a7c94f0f19))) (q (q (w 0x1e3c3a3497b92a6 0x25f630986488e8f 0x12f24bfc6190871 0x1a9c0c7498188c6) (w 0x260e22f89208d4f 0x25b24adc95b0f19 0x12644b4498588ce 0x254c47d4969824a)) (q (w 0x261e163840092a7 0x9124c4c95505b1 0x1e124c5c6730d82 0x1de43c246b98d72) (w 0x1ae635c862e931b 0x22124c7c4470c5d 0x23b43bf499189ce 0x265615b82409327)))) (q (q (q (w 0x9024cbc6d905b1 0x1e024ccc2b71312 0x266e16c8925924a 0x8ca4cec6210be9) (w 0x24a43ab46b98d72 0xae44cfc58d069e 0x1e4c38d89669343 0x1b14364866d0cde)) (q (w 0x19b615b847b0482 0x1e4c38bc7790e2d 0x252c4d1c3ff12cf 0x11ec33685d70bba) (w 0x26963bc86f48cdb 0x26a61a289a78e5e 0x185c32649ab8962 0x1b163bc86c4935b))) (q (q (w 0x192412089af8f26 0x13a40e085789363 0xa840d041c189ca 0x23cc31749b38526) (w 0x8ca4dbc4b3136b 0x1ddc38049b9843a 0x26f62e984d89377 0x10e24dfc47b07fd)) (q (w 0xb6a4e0c0df08b6 0x176c12049c3856e 0x271e10e8240938b 0xa9614a82a50341) (w 0xb3a4e4c92d0c91 0x99e08b811104ce 0x1dfa167c6690ccd 0x1cd438d466791d2)))))) (q (q (q (q (q (w 0x12ba38dc6c90cd3 0x272e38986730e56 0xadc4e349cd87fe 0x2746306862e939f) (w 0x12ca4e9c3bd0961 0x275e31589d591e6 0xb624ecc77f0c5d 0x276e25789399272)) (q (w 0x205a4eec2f70651 0x266c31749df84a2 0x24ee49d82d89337 0x1cb44f0c3bd0965) (w 0xd7a4f1c7810cd6 0x173c2e483990ada 0x26d425749e585ee 0x173c0dd85c6936b))) (q (q (w 0x1954205860893cf 0x27a621086088817 0x18b42a5854d1321 0xb6436d866b0f02) (w 0x93c0bc883104fa 0x78416481731092 0x193432a860b055e 0xbdc4f483290742)) (q (w 0x271a335c0510276 0xb6436c86730d82 0x1b404c478184fa 0xa0c3d087bd1323) (w 0x1b6406a82d900c2 0x91c36086730cfe 0x1e8a4f5c781018e 0x19fc06a80611322)))) (q (q (q (w 0x2dc36087bf0ce6 0x27ac41580c7048e 0x5cc127817b02fa 0xabc0f082c90342) (w 0xe8432686550c3e 0xca41ad83a50732 0x1440b0813b05ee 0x272335c66b07f2)) (q (w 0x142433549eb8236 0x19ae2fc85070a16 0x27b62e389e70af5 0x279442a87811079) (w 0x18740d0824f02f6 0x4ec0b981610a92 0xe8419449ef80a2 0xb2c4f7864d13e3))) (q (q (w 0xbdc15781e10592 0x5ca4f7c3f900a2 0x19524f9c1d902f6 0xbdc4f789f193e2) (w 0x141c2fc83f900a2 0x6824f7c66b0a16 0x19340ec89f58c3e 0xe641d085cf13ce)) (q (w 0x27a4445888d0652 0x17e417b866b13de 0x142c28380510276 0x19ae492862c83b3) (w 0x279e10e827d1331 0x93c12888311092 0x27be0b0813b02e6 0x224c4f7816d102d))))) (q (q (q (q (w 0x1c6c12249ef80a2 0x31c10e840513ef 0xc3c4fdc47b13f3 0x9344fec80f1052) (w 0x19b440849ff82c2 0x18b2500c161061e 0x46c3e04a038aaa 0x27fc5004a058f4a)) (q (w 0x1cd437c49ff93de 0x27fe4ff8828940f 0x20aa504c5b30c59 0x19b623d866d13f2) (w 0x2dc3da89eb0fad 0x19cc33f80d500c2 0xe941cc8a0b8d82 0x31c10e8329048a))) (q (q (w 0x5ec0be866d1086 0x27bc4ff824f04a2 0x1440b0830f05ee 0x1a26338868893df) (w 0x141c2fc89e913dd 0xf0c25841d983b2 0x27fe0f589c293df 0x1a506c2511099)) (q (w 0x15ea32fc6610cbe 0x19862e485cf06ea 0x275e1de854d13ad 0x18aa4cec3e71339) (w 0x19c43654a0f86d6 0x12cc4d3833e8d97 0x284e0b681a09423 0x1afa50ac0dd01fd)))) (q (q (q (w 0x94440d46718ce2 0x94440746bf909a 0x12ca50cc82b142f 0xef44114a1b934e) (w 0x28461df8a10943b 0x63a50fc3bd0679 0x174c26b46a38d46 0x288e12788109443)) (q (w 0x682380c701069d 0x18c2512c29f0522 0x1da43b34925924a 0x170c513c7310ecf) (w 0x269c19e4a298966 0x10e2516c4b31457 0x187424f8a2f81be 0x28ce12788429463))) (q (q (w 0x1ade35b87830d01 0x27a51ac73d0de5 0x258c4ca4a378236 0x1da437b4a39856e) (w 0x8aa51dc6850def 0x175c4a540ab8156 0x1b043c689951297 0x1a408146738ce6)) (q (w 0x28f636e82da8f1b 0x1e7a136c0dd04d9 0x15c42734a3f80c2 0x196c32c80069483) (w 0x196e06d81128cb3 0x874521c9f70805 0x15244fa4a45818e 0x291e4ef884893eb))))))) (q (q (q (q (q (q (w 0x1b74341c7790d05 0x292e06d80d09493 0x293623d89cb137d 0x27ca527c6170c9d) (w 0xc8440b49f38276 0x294e4f489dc94a3 0x141c2fc805114a2 0x2944500882894a3)) (q (w 0x142c0f0816d149e 0x1cac4e94a018bf2 0x4ec500817294a3 0x4ec0b94a0180a2) (w 0x173c1cc832894ab 0x282c1224a5785ee 0x19b442180c7043a 0xe941cc83a1135a))) (q (q (w 0xfe418782f70652 0x2804127817b02fa 0x17e4285805102c2 0x1ea44f587c48653) (w 0x28e44cc81f504f6 0xe8410e89ad1126 0x277441883a50732 0x1440b084211092)) (q (w 0x93c30483290a16 0x141c2fc817d02f6 0x27a452b888c8cdb 0x142c028817b0cda) (w 0x19b619485070bf2 0x19b44ccc421102d 0x141c2fc86090652 0x10844fe88168653)))) (q (q (q (w 0x5cc0f08a4f0c12 0x17e41948251049a 0x141c02881610276 0x10ec1f843298a16) (w 0x27ae08d81028cdb 0x16d425849fd80da 0x100c2ee82448b6b 0x93c0ec88269403)) (q (w 0xc2c2744a0b8652 0x1b043898a0094af 0xb7452480d48d83 0x183415b899a8e27) (w 0x19bc39989e094b3 0x296e08e81028cdf 0x27724fdc9fb1121 0x36c07e4a5d80a2))) (q (q (w 0x2986036809a94bf 0x25e2531c6db05b1 0xfb408180fd00d2 0x2996038810292f3) (w 0x1014495c92b0961 0x28ee51d80d494cf 0x20a2534c30b07ed 0x195a535c81708f6)) (q (w 0x26443d94a6d8596 0x2dc06a87d500c2 0x6840b9867f02fa 0x1b0430f81e10f1e) (w 0x2354063864d0caa 0x4ec0b089fb13e6 0xc840ec88411122 0xd6c1d08399074a))))) (q (q (q (q (w 0x142c028830f0bf2 0x141c5298a0b0652 0x299a0bec5f900a2 0xef449541d9877a) (w 0x2541bb83d28653 0x37c07e492b813a 0x24ee49d82329323 0x105a4fdc54d0c55)) (q (w 0x9a42fa4a0b87c2 0xa14316426b84d6 0x1ccc2594a6f8aaa 0x1c92538c735077e) (w 0x121c494c34f1252 0x29d613182a894e7 0xb72536c61f14d9 0x1cce39987350dc2))) (q (q (w 0x1c6c2014a778966 0x102c4f842498492 0xbdc09d817303c2 0x139c44a417380a2) (w 0x1dfc316854b0a9a 0x31c13e86c10f1e 0x109444188331096 0x2272205c609061e)) (q (w 0x109445046c1884a 0x18244f286c10816 0x182c30e861713ea 0x102e09d81610a92) (w 0x1b0616d8955048d 0x102c4aac4990c99 0x93c0b6825102f2 0x14240be89f302e6)))) (q (q (q (w 0x14428585f90a0e 0x220c4fc883293e3 0x102c326847313e2 0x1444f9830f02c2) (w 0x5e4128816d049e 0x1424285817d02e6 0x17e44f485f90a0e 0x17e430441738a0e)) (q (w 0x228c284c4250817 0x5ce283817d02e6 0x13a4283c37b09cd 0x27c61f083f28a17) (w 0x20624f9c28305b9 0xdd42e44a79849e 0x176427c4a7b8b9e 0xf041a24a7d8806))) (q (q (w 0x22e045811494ff 0x1912540c0810139 0x256c2e04a838afe 0x2a1e3bc8792950b) (w 0x17e429284cf0a25 0x2a2e03681029513 0x1cfa546c5a10341 0x2a3e316898d931a)) (q (w 0x682548c48f0825 0x1942549c28d0532 0xe8c2d64a958932 0x2a6651a8342952f) (w 0x1d9254dc5d909f9 0x1d2c2de8a9d8ef2 0x174c27c4a9f89f6 0x1cfe3bc873e9543)))))) (q (q (q (q (q (w 0x1d32543ca870e95 0x1194263474d8ed2 0x2a962a6862c9547 0x1372553c57d0c99) (w 0x1da43a04aa9866e 0x1bd654e86f48e83 0x2a760b0830f0a25 0x282a54dca9b0805)) (q (w 0x37407e4a0b883e 0x2ab62b186389557 0x144a557c3151119 0x1be41a24ab1808e) (w 0x106c2e146f98e6a 0x17a43274ab38c56 0x2ade1e08346956b 0x143a167c2cf000d))) (q (q (w 0x18345594ab98bfa 0x2af60cd82aa9577 0xd1255fc57d0c9d 0xf042bf85c10dea) (w 0x2b0e26584fa9583 0x170a371c6e50dc5 0xf4404f4ac58782 0xc5426584fc958f)) (q (w 0x2b2e04183aa9593 0x252566c9f50c9d 0x1d2a024c0450092 0x117c1f8474b8ef2) (w 0xa6c14781a08ef3 0x6440cd82ac959f 0x2b46267850c855b 0x139a569c8eb0689)))) (q (q (q (w 0x166c4fa4ad58376 0x194256bc6550ca2 0x175c3058243055e 0xd3c4dd86e895b3) (w 0x29b44988ad69377 0x13aa498c5fd0b26 0xb2c3284adb8bd2 0x195256ec9f50342)) (q (w 0x2392329c6530bc2 0x4ec0ba4655805e 0x8ae09e822a82eb 0x16ba311c5490c45) (w 0x15142d345af8a8a 0x16ae2a285aa8b4f 0xcaa2d4c5450b51 0xbec268432b85ee))) (q (q (w 0xc3617a830c89a3 0xcb20bbc13b02ed 0x15142d6432d85ee 0x15de2a185768b5b) (w 0x15ea2bcc5430af1 0x4e40af457b8a86 0x57609c815c82bf 0x2aa472c5fb13d1)) (q (w 0x151454b40ab84d2 0x158629d856084d3 0x5a22afc53b0abd 0xbc41ef41698266) (w 0xc16176830487bf 0x51a18fc2ef063d 0x14f42c741478262 0x164629e85908b1f))))) (q (q (q (q (w 0x13322c6c53d0b19 0x4c40a444cd8a7e 0x52e098814a8293 0x27924f4c51d1591) (w 0x12041c849e5832e 0x7760ee88de8723 0x2b0246fc2f512f1 0x4c447c49798a3e)) (q (w 0x1996332800691f3 0x1a32ec65d000d 0x1a7c0c740078cc6 0x1a7e350818e8cc7) (w 0x6d20c7c6a5031d 0x1b3412e41b58d56 0x976367825c8d43 0xd3a352c6fd069d))) (q (q (w 0x1c0c1a746ab8dfe 0x1b3e382834e8d9b 0xdba1a7c707069d 0x1c241b746fd8e16) (w 0x1bfe386839686df 0xf7a1cbc70f072d 0x1ce426643df8e22 0x1c0e3b885de899b)) (q (w 0x177a382c7750bbd 0x1e3c35045df8ee6 0x1bfe3c786fe8d43 0x9720dac7830369) (w 0x1e0c381425d8f06 0x19e63b486788e07 0xe5a1b7c76906dd 0x1cd434343978ed2)))) (q (q (q (w 0x1bf639a86fc8d0f 0x19ea347c6e50d1d 0x1dec331467b8dca 0x1a963bd86a48cc7) (w 0x1a7a32ec77d0cb9 0x1df4355469f8efa 0x1a4e3bb86928d57 0x1ba234dc7770d35)) (q (w 0x1ddc26646e58eee 0x1e3ad8006899b 0x1b320c7c75b031d 0x1ca433a46cd8eb6) (w 0x1ba639486ea8ceb 0x1c9a375c7290ddd 0x1ca433246ef8e52 0x1b3e39486ce8ccb))) (q (q (w 0x1a3234bc6d70d2d 0x1b5c359468d8dae 0xd5e1ab801a8d67 0x6a17cc2f90035) (w 0x21c400d42f585ea 0xbae175801a8daf 0x6a17bc2f70035 0xd4c00d42fb85f6)) (q (w 0xd761ae801a86a7 0x6a383c8150035 0x211c00d470990ce 0x1c3643e801a8e17) (w 0x6a387c8810035 0x217c00d471190ea 0x1ca6435801a8e4f 0x6a39ac8630035)))))))) (q (q (q (q (q (q (q (w 0x1e9c00d4739905e 0x6e3e1801a8eb7 0xd7a00cc01906bd 0x3c1af47698fd2) (w 0x5600a835e801f 0x13421afc7fd0ed1 0x4f405544d1827e 0x1b5e3fd86d68157)) (q (w 0xbea175c7e705d5 0x4dc26642fb827e 0x1c1e3ed8706899b 0x1c2a384c7f50e11) (w 0x2024386470b8fc6 0x1c3e406870e8e1b 0x1c9a388c8010e21 0x1fe439447278fda))) (q (q (w 0x1cd63f887348e53 0x1d6a39cc7df0e71 0x1ee400d475b8f3a 0x1da608d88de8037) (w 0x1dc613d827d0fa9 0x3c00a801910f1 0x1b2c12147739182 0x18ea3bbc7990eeb)) (q (w 0x1df62bb877b838a 0xfc41fb837b0bd6 0x2b123c1c45f1216 0x20da3c7c1f50a9a) (w 0xc5c32f479d862a 0x1e9e200840507ba 0x1f0e41e857f106d 0x1fa613e82830f79)))) (q (q (q (w 0x12f23bec77d0c6d 0xdec3be47fd878a 0x174c315481587de 0x20be39e88f109b2) (w 0xd1a423c3bd068d 0x11cc20e485f9436 0x18ec0dd896e90c7 0x185c32848678c7e)) (q (w 0x83410081a090d7 0x21d605f865e90e3 0xd3a43ec47712f9 0x362440c3b30772) (w 0x153c2dd40a5814a 0x9b6112826c91bf 0x25be2be84730c99 0x25f629d853d0b79))) (q (q (w 0x186424e83e71381 0x286e344876c9383 0x89c1f480cd015d 0x88c12140af81b6) (w 0x12ba560c0bf152f 0x12944354ac588ee 0x126c3b94ac98bfe 0x2b862ee824295bf)) (q (w 0x1b42571c61b0c75 0x45a145c28b031e 0x1c33e46d180fa 0x2b1621f8ac495cb) (w 0x1efa573c37d00ed 0x104a574c7a30236 0xdfc31d4aeb894a 0x2bbe37a834695db))))) (q (q (q (q (w 0x1912578c0b10cc9 0x15fc27c4af38f2a 0x643854af58996 0x90257bc00f002a) (w 0xb241744af98bae 0x1b4606786d095f7 0x1fca57ec06d0129 0x2bfe098813709b2)) (q (w 0x240a43ac0c310e9 0x1cdc39586cb1226 0x21ec2a684d69207 0x2c0617682f310ca) (w 0x14ec2a0862d1185 0x2c163068aa49607 0x96415f818f0da9 0xdf4017830c8dab))) (q (q (w 0x18aa583c10307ea 0x18443174b098a82 0x33406788789617 0x73c0e88646961b) (w 0x73c0e8864a961f 0x2bee08e8afa9623 0x73c0e68af9161d 0x2c4e33186ac95f3)) (q (w 0xd3a29fc53f09b1 0x73412346b38d66 0x14ec5844b15839e 0x2c5e0d386309613) (w 0x9d45854b198ab6 0x2b9657280ba9637 0x2c761c6839309f1 0x1c0258fc4cb09ad)))) (q (q (q (w 0x2c42274b21875e 0x1c04366865f0e42 0x8ec2f6863a9647 0x150429e8644964b) (w 0x2ca61f083f4964f 0xabc595c26f05b1 0x12c41c58644965b 0x14ec29f4b2f88fa)) (q (w 0x156c0d3862c8a7f 0x2cce15982d89663 0x2b9259aca210c59 0xc417a4b378146) (w 0x2cee1df83469673 0x2cc62ad89bd1661 0x2ce258bc1ab162d 0x214c57b4b398272))) (q (q (w 0x2cf63ac858c95ef 0x191a59fc47d0c91 0xde42384b418c2a 0x15ac4a44b4387e6) (w 0x26a5a3c2a1168b 0xeaa5a4c0830792 0x20c1e485950642 0x83c1744b4b8946)) (q (w 0x2d36164811d15ae 0x2d3e36787550abd 0x2cca5a8c75f0b19 0x543934b3384ea) (w 0x2d4e4458019001e 0x2d5625889a7068d 0x1f4a5abc5e90cad 0xf8420e4b598506)))))) (q (q (q (q (q (w 0x26a64d484b296b7 0x2d545aec2fd1651 0x244c4a5824296bf 0x1bdc1a3494b91da) (w 0x3541df8b618d0a 0x80c1618acc96c7 0xb243294acd841e 0x2d9e181834296cb)) (q (w 0x135a5b4c9130c91 0x4841744b6b931a 0x78c0d04b6d8432 0x17a430d85130a1a) (w 0x2dbe31f863b0ad6 0xfc41f983790619 0x25a5b9c00b16e3 0x20c1e484710236))) (q (q (w 0x186c31c4b7586b2 0x2de62cb851496ef 0x6844d9856b0c71 0x2df630689b496f7) (w 0xde45bfc00f0619 0x143a5c0c3f107e6 0x14a42c9864d0bd2 0x19342f4850c9707)) (q (w 0x2e0c2c9817d170b 0x1b2c3a84b838a52 0x2b5a5c4c241170f 0xa7c5128b8b859a) (w 0x111c141899a971b 0x2e4633582d8971f 0x2e4e23e84770d9d 0x23be06a88ef048d)))) (q (q (q (w 0x2e5623e84770e01 0xfc2243c429090d 0x21fa5cbc3e10842 0x10ec2574b99894a) (w 0xeee1dd84b29737 0x6825cec447095d 0x2322107c20f0406 0x2e7e2a285490c9a)) (q (w 0x2e8636c88ed0485 0xb725d1c60f0c55 0x24961408555124a 0x29524a5c2b71295) (w 0x2e96289850d03c6 0x134251ec6831479 0x252c4a845478a8e 0x7942d54951856e))) (q (q (w 0x2bb65768948974f 0x188a4a9c60d12a5 0xfa417c4ba98866 0x12bc49686449757) (w 0x684165864e925b 0x2eb6108820513ea 0x40a4f6c59913d9 0x10f45394baf80de)) (q (w 0x15a4234890e9763 0x2ed6040809a9767 0x2ede2cd82cd0c9d 0x173a5dcc07d0129) (w 0x17dc3044bad975a 0x2cee0308b3a9777 0x135a5dec05b01a9 0xc325dfc2ff0ab2))))) (q (q (q (q (w 0xbb419e4bc186f6 0x16c18f4bc385de 0x2c74258431f867a 0xc7e18f8346978b) (w 0x902589cb1303f1 0x9125e3c2b502ca 0x199443a8bc982ce 0x13e25e5c6a70d46)) (q (w 0x2f165e2838b070e 0x26a5e6c7570b1d 0xb72015c09d0056 0x126c2094bcf83e2) (w 0x2f4e0d8814697a3 0x14340b9c1730a1d 0x18b25eac5f70c82 0xe8c1954bd784fa))) (q (q (w 0x12b25edc50517b3 0xefc2584bdd877a 0x15fc306891697bf 0x2f863818790922f) (w 0xfda5f1c47307fd 0x158c31b4be588be 0x2fa626f877c97cf 0x2bbe1e08aef0f1d)) (q (w 0x2b325f5c54d1669 0x1932566c5fd0b26 0xc544bc4bed97b6 0x1160228ab092f3) (w 0x2ac639588e90801 0x10025f5c27d17d5 0x2dac3184bef8baa 0x12ba5b5c27d0a9a)))) (q (q (q (w 0x2040874ab19562 0x2fce1e185c297e3 0xf0e0fa83c31451 0x106420b83a10655) (w 0x13e25fac5fb07d2 0x12ca5fbc5810626 0x57a5fcc5c1144e 0x18c25fdc03109c2)) (q (w 0x17545584bfd931a 0x25bc27c4bff936a 0x18c2600c31511ae 0xf8c1fa49d593aa) (w 0x159c0ac84e69807 0x14340be850e980b 0x301e26784e682fb 0x302629284cf09c9))) (q (q (w 0x1012605c3e10831 0x11b44904c0d862a 0x12ba608c29d181f 0x133c0be49c99392) (w 0xb3a609c5f90a4a 0xd3c3d380c1018a 0xe4437f4c158e02 0x244c47485850622)) (q (w 0x1bfe49a84f88723 0x24d427e4c17880a 0x256e4ad85ba9833 0x25e260dc5f710d5) (w 0x107c4a1497980c2 0x30760308ab69287 0x29f6474874714f9 0x29f460fc6f10689))))))) (q (q (q (q (q (q (w 0x308e22f863e9843 0x29fa612ca870c8d 0x146c26c4c2780c2 0xf6c5584c298996) (w 0x30b621e84751857 0x154c4f088f30c61 0x2c5c16e4c2f8886 0x902618c281162f)) (q (w 0x100a619c133026a 0x1843d24c35818e 0x17d261cc0d5186f 0x2dc3e04c3b899e) (w 0x9444094c3d81be 0x204a620c845187f 0x31164168c43849e 0xadc4824c3d987a))) (q (q (w 0x14d44094c4788f6 0xcf41de88731893 0x1bdc17682ef0a32 0xb5c50486469897) (w 0x1dbc36d87910efe 0xbc410e827d0e06 0x282615b860d05e6 0x30d2626c57d1825)) (q (w 0x3112627c2f105de 0x1b2c1218c51843a 0x314e0638c350e3a 0x45a62ac59b0ca5) (w 0x130a62bc65303ce 0x30f443b4c5987a2 0x7cc13c82dc98b7 0x17f42c9864c98bb)))) (q (q (q (w 0x31861858b7e98bf 0x87413e876f13b1 0x194a4ecc2f305e2 0x31962cc8c63892a) (w 0x319e00c800f05d5 0xa7431f4c69878a 0x31b614e863a98d7 0xfd2634c3cb18d1)) (q (w 0x126432944e389c6 0x1664253865298df 0x31ce236863c98e3 0x15c430b829b0c71) (w 0x1a4e349814898eb 0x13e23bac7750e39 0x16e643484b10b72 0x15f42d0847305ba))) (q (q (w 0x1b8c3a6872b10e6 0x23a45db8a4f0ca2 0x30d4166871d0e32 0x18ec42e826f054a) (w 0x1f9c177846d172e 0x17dc17982f110de 0x129c0074c778c2e 0x66c1318add15da)) (q (w 0x21bc3f380e5032a 0x218263cc6170bee 0xa941668a9518ee 0x185c63c846d0c76) (w 0xbac43787e70bee 0x26fc23d890498ef 0x31e617882ef018e 0xc84268830b07e5))))) (q (q (q (q (w 0x3c13584a30826 0xfc4236846901ca 0x21742fd842107c2 0xadc175886f18f2) (w 0x318263bcc7710fe 0x131c5f2849706ea 0x98c072811f0982 0xfc42f5863b0c6e)) (q (w 0xbac437842508be 0x318463b886098c3 0x31de30b8bb698c3 0x316c43b8c611089) (w 0xbbc0308a1098c3 0x30fc6304a1185da 0xf1c2624c6190ee 0x31ee338874498f3))) (q (q (w 0x31f620b83a10831 0x31fe2fd8421082d 0x6405380ad0946 0xdfc31c4c8190de) (w 0x21fa640cc810c76 0xdfc4308949149a 0xbc4177843b08c6 0x129c328437f8c76)) (q (w 0xabc15b887f0bee 0xbc41778c52949b 0x21bc1bf8019149a 0x30fc4228c8110ba) (w 0x2936212877886ff 0x9ec6224c53815a 0x19243cc86e305b2 0xadc42e8c7f08e6)))) (q (q (q (w 0x11ec4d186489903 0x218406d87c11902 0xbc417782b718a6 0x314e43f80a7015a) (w 0x934640c0b71059 0x24fe211893e9907 0x1f02642c469172d 0x185c62988451906)) (q (w 0xdfe1bf80db0c16 0x10641d08c850031 0x29c056886f082e 0x16e2629c4210bf6) (w 0x21cc239857d0b42 0x17dc63b8c1b149e 0xb7415782b710fe 0x1d3417982ef05b2))) (q (q (w 0x16e6474872b0e32 0x2dc2dc89b31059 0x9bc43787e70dc6 0x1c7417782f1186a) (w 0x1f045268861186a 0x217406d82f105de 0x1f02056c0ad18a6 0x211414e82971902)) (q (w 0x316c630837f015a 0xde41f940ad90ee 0x2d0c1f8437f87e2 0x1f0405b8c448b73) (w 0x314e5dd887e9687 0x1e2c26d89d10a32 0x8cc35d86710e82 0x318613e82f305da)))))) (q (q (q (q (q (w 0xeb44398217013d 0x28443d284b313c2 0xad42a68b129903 0xb6416e86311636) (w 0x1cdc39686e311e2 0x94c63081431902 0x1f94116821d04fa 0x311450882d110da)) (q (w 0x219401680ef01e6 0x21ec1f8843b0616 0x21dc0568b4307e6 0x61a077c86105d6) (w 0xb740b0814103d6 0x87413e8a450466 0x204c621882d1423 0x19c437187191896))) (q (q (w 0x1c7434480d500aa 0x31c17782f1186a 0x21ec07783e110ba 0x31044308877015a) (w 0x1b8c50840ef90ee 0x1a2406a80550ce2 0xbbc1788c350e3a 0x310c508c82d018e)) (q (w 0x312c61f88451026 0x108442e8c350e32 0x21ec17882ef01de 0x36c43b80ad10c2) (w 0xb62077c8771686 0x2d0e13e8b139742 0x21ca630c20b14f5 0x23a46274c819602)))) (q (q (q (w 0x31a64378c689907 0x2764439843b097a 0x2f0a642c60d1412 0x281e27c874f140e) (w 0x21fc3068be11299 0xbcc17884730932 0x14b44094be1843a 0x20b45f08844990f)) (q (w 0x2f86409824f04a2 0x32262fc85290c11 0x30d438a8c510e05 0xbc4177842310ba) (w 0x314643d860d05e6 0x102a645cc8710d1 0x32146224c8d8a4a 0x3bc6288c3f108a))) (q (q (w 0x21dc056887b18b6 0x101e063840698a3 0x21dc6288be110f5 0x101a5f0c0ad01de) (w 0x2172203c2f105de 0x19a42038c518926 0xbcc178821d0e0a 0x130a382c4730c1a)) (q (w 0x11741fb4c5b8256 0x21dc5f08c52990b 0x164c2928c8098a7 0x193c2be84f910d2) (w 0x1d34121860b055e 0x1c64365873d0e06 0xbc4177871d0e2a 0x30d428c85f705e6))))) (q (q (q (q (w 0x320617882ef018e 0x1dbc27c860b154d 0xbcc17882ef0e8e 0x323e2998812954f) (w 0x17dc553873b1602 0x320442e84910a32 0x2e5a648c82d043a 0x324e05b87c108c2)) (q (w 0x14d44398c9110d1 0x109462988130a5a 0x3bc5f0887f015a 0x2b643b8c4310ee) (w 0x105a077c1230989 0x12945f0c413009e 0x21fc2fd83e10842 0x2c0439d874715ea))) (q (q (w 0x14d4432886910e6 0xbbc40985330a5a 0x392629c519015a 0x44268826b12e6) (w 0xf842fd8be1086e 0x21bc0568c530842 0xdec2bb40e5991e 0xc9c086841889a3)) (q (w 0xf842108be101ca 0x287a072c5fb015a 0x21ca086c2ed05de 0x10845f04c538a3e) (w 0x21fa647c5fb07c2 0x17ec3044aa7954e 0x39607288e4992b 0x182264bc0cf0839)))) (q (q (q (w 0x139a64cc5fb0846 0x23842dd4c9b8ac6 0x321c30448e189ae 0x15cc0ae4c878bf2) (w 0x327e08f84c0993b 0x3102650c42510c1 0x20b410e8243056e 0x31c38e86cb1886)) (q (w 0xbbc2128861137e 0x2c02620c85d05e2 0x68c56e4ca38e82 0xac4533869f08e6) (w 0x5a41288699108a 0x168443983bd1026 0x1f9443787e70b26 0x17e4277800510da))) (q (q (w 0x1c74365824303a6 0x31c17782f1186a 0x1f962f48bd4800b 0x218462580050c9e) (w 0x1b2c12182af084a 0x30d4522871d0e32 0x310c416821d018e 0xbc41778c4110fe)) (q (w 0x39464385f910ba 0x310611c84e690db 0x12f2643c4730979 0x137c3044ca5892e) (w 0x2f964858be50bca 0x10dc1cd83cb0029 0x35221bc4c1098e 0x48c61c4ca780c2))))))))) (q (q (q (q (q (q (q (q (w 0x314e629833c9873 0x30e426283ad078a 0x1c7438c86890dee 0xbb417882ef186a) (w 0x117400a80c7092e 0x2184650886f086a 0x10dc1d68c52886b 0x1a2437b8c39098e)) (q (w 0x31c61a871d0e32 0xbb4178886f05de 0x21a46508861086a 0x2e9c328443590ba) (w 0x2e9e2fb84378c9a 0x21b407284350159 0x21cc10b85ce886b 0xefc1de857d0f4a))) (q (q (w 0xbbc19e84f9075a 0x35261cc2f305da 0x1c74344833b018e 0x1bdc3a68c4b1872) (w 0x2112629cc4f0e32 0x21ec61f824f1422 0x30da508c5d10ac6 0x30de28f8873042e)) (q (w 0xf3c1e48c3d0029 0x30dc50880610f4a 0x21944398c53067e 0x312c61c851d0a3e) (w 0x313c38c86f70e9a 0xbb443782ef1026 0x21a4072885d015a 0x45a056c43510da)))) (q (q (q (w 0x1072072c2af00f2 0x2b443b44358646 0x7760ee809c815b 0x21b62f085eb17c1) (w 0x130a508c28305b1 0x546344c378932 0x30f61f283f09873 0x319a61fc1251089)) (q (w 0x158c5bb4c53802a 0xf144378c3896ef 0x314e4378c529873 0x15e2633c1db0b99) (w 0x133c2744c69838e 0x122c30e84389943 0xe6c1ce86529953 0x32b62468c529957))) (q (q (w 0x18344ec4caf892e 0x32c62f5863693b3 0x32ce1b8837507de 0x87420380c70ee9) (w 0x126443f82b718a2 0x131c61f877588e6 0x182261fc463097a 0x17dc248885d1902)) (q (w 0x21dc10e870510fe 0x30fc22e84bd10f6 0x280e1408a028e0b 0x1c1643b87051889) (w 0x90a553caf5154d 0x314610e8c3f856e 0x20b44228c81818e 0x2174409824f04a2))))) (q (q (q (q (w 0x32d62fb85fb10fe 0x32d43648669189d 0x21dc30485fb10ba 0x21140638c3e996b) (w 0x12640774cb784a2 0x185c22f877c81df 0x310c40985331922 0x32d42d8870510fe)) (q (w 0x324c42e4c9190ee 0x1d443658877196e 0x1464648857f09f2 0x87417982ef196a) (w 0x322c43b8c451026 0x21fa622c877196a 0x117c5dd887b13b2 0x204c12888450876))) (q (q (w 0x310c624882d10ee 0x31144398caf097a 0x15e2382c8770e0a 0xf9c5f049d9838a) (w 0x21dc29a86089887 0x21ec229877c988b 0xd645d3887f1412 0x328c2ef4c4990e6)) (q (w 0x14cc624860b0c32 0x87430485190a5a 0x93c128882d108a 0x311443982f305e2) (w 0x177e4098877091a 0xd043788747154d 0x93c416821d00c2 0x219428c82ed05de)))) (q (q (q (w 0x182429688690a66 0xf1c43987a50683 0x177c6298c390736 0x204c38283ad10ee) (w 0xbbc28f8a068bbf 0x21fc503c57f05e6 0x2a9e2fc88690bee 0x21dc2ef8705075a)) (q (w 0x30e42288438988b 0x1c140568c4510e6 0x177e2ef85e50bc2 0x1c142ef839b1959) (w 0x20b43ba88448bbf 0x204c43b824f04a2 0x21164d286dc8eeb 0x204c4398aa70681))) (q (q (w 0xf2c1d688770eea 0x1c142ef83cd0f4a 0x21821a0c877084a 0x1bdc28c8341021a) (w 0x15f45cc89ac821b 0x2c0457a84f910fe 0x1bcc378873d0e8e 0xbcc17785fb1786)) (q (w 0xd0443083bd0a32 0x14b4434853310ca 0x185c60045df9026 0x17dc39e87471602) (w 0x2f0c43f86f30de2 0x21a42ef885d137e 0xef4409852d0a66 0xbbc28c810d0e32)))))) (q (q (q (q (q (w 0xd0443082f305e2 0x299c23d887e821b 0x87452280c7000a 0x21a4609824f105a) (w 0x2f0c290851f10ca 0xbbc1de8c830de2 0x204c1a0886105e2 0x177e472885c800b)) (q (w 0x16fa002c10d000a 0x9f4119410d8ece 0x1dd64ba82328e0b 0x2ff2432c92f0c95) (w 0x1bc04f4aa78a9a 0x314c5ccc3cf1603 0x237456b84a7093e 0x1e945028217030e))) (q (q (w 0x2dc02a80610f82 0x32dc43f85f701aa 0x29141218161055e 0xbbc127882d043a) (w 0x21cc05682f10fce 0x1a2436580c7000a 0x313c38c8c4b0e3a 0x177c409834110c2)) (q (w 0x1443988130a6a 0x17441ce85c8800b 0xd062ce85c8815b 0x21da2efc32b0825) (w 0x185c5f34005800a 0x237622f83ee8f4b 0x27b2502c27d05b1 0x9124f6c351078a)))) (q (q (q (w 0xb2c1364bc3920e 0x6844fa8a2504db 0x2eaa5fec211040a 0x180420a8417064e) (w 0x119403780fa882b 0x255e0fd89569757 0xa942cb81ff0b91 0x17f42864c018c7e)) (q (w 0x144430089dc9873 0x10a41a74c458a1e 0x17f428a4c4986da 0xaf44b24c4b8b26) (w 0x10943044c4f8576 0x320e018815c98a7 0x17a427384e5037a 0x322e2b1895f0c6e))) (q (q (w 0x90a5fbc51f17ed 0x23a447680c7120e 0x71412f81a09923 0x1f42649c63b0c6e) (w 0x2f42651c0b708da 0x263a1f3c5ff07ce 0x1a8a4c7c60d050e 0x6c431846938d26)) (q (w 0x79c1d485aa97a3 0xa145e882328753 0x261a5e8c8f112ea 0x32be15b8cad88f6) (w 0x1c1265ac24f0fb1 0x1012382c131026a 0x32de18a89e9126a 0x32e622382831369))))) (q (q (q (q (w 0x100265dc3bd1351 0x31c12249419282 0x27de4fb8400997b 0x2b2265fc1591481) (w 0x293a564cc33055e 0x33062c98c338bfa 0x202c0638ac90fd5 0x4d40998995048a)) (q (w 0x15f423986529593 0x33164d786469987 0xc3c4314cc7856e 0x4d40998cbc90c7) (w 0x183423d8644997b 0x32d665a88029993 0x2de2665c3bf0965 0xe646224b7982da))) (q (q (w 0xe8c4ee4c458a22 0x1ffa667c50f199b 0x14d43f98aff0a9a 0x1f72668c5190a66) (w 0x1f62382ccb50e0a 0x9444014cd384a2 0x25d438287e10fb2 0x33543618cbc99ab)) (q (w 0x335e1ba84e499ab 0x15da66cc59317a9 0xfc266dc381038e 0x117c66ecc530bca) (w 0x33544038cdf884a 0x18ec23687b699c3 0x8ca671c26f04f6 0x202c30b863b04de)))) (q (q (q (w 0x2dc3db846d195e 0x1b2c4ba86690f32 0x32f406386c30d92 0x32d43ee8131026a) (w 0x302265eccd5100e 0x32f43f74ce587da 0x32f666987e119c2 0x31cc669c5eb07e9)) (q (w 0x152c17e87b708da 0x2bfc26d80b704de 0x1d24338873d0466 0x1fcc3fb89e90ea2) (w 0x4d409985330a5a 0x32d43ee81370262 0x32f428c8cd5100e 0x338c3ee47b78fb2))) (q (q (w 0x166c5674aff996a 0x33560fe8a80997b 0x26fa670c39b098d 0x26fe59783870baa) (w 0x200a671c3ad0961 0x14a466c47b78f6e 0x339e29a88e499b3 0x33a63db87eb0fb2)) (q (w 0x1faa675c2fd07e5 0x2392676c7b711ca 0x33be3db87eb0a32 0x1c163828c7b19a1) (w 0x185c3618aff0ee9 0x1f8438288071592 0x33b4098813504a2 0x4d665a87dd0fb2))))))) (q (q (q (q (q (q (w 0x237421d89e10fdd 0x136c40382fd07de 0x1d3c39e893719a2 0x202c2bf84fb0e92) (w 0x14b43f987f7026a 0x1f646778ced0a66 0x1ffc09b81310266 0x1fac21083e119d2)) (q (w 0x16ba098c8030f6e 0x4ce2e485d1073a 0x4d62b483cb0ba1 0x4de1f0841f0ef1) (w 0x17d2382c29d12ed 0x9ac05580df0c46 0xbce17984cc84d7 0x31fa266c38118d1))) (q (q (w 0x17f45c1477587c2 0x5f62fc817c8f6f 0x24fa3ecc3731965 0x17dc32847dd8bf6) (w 0x1fae2fc8c3a8fc3 0x31223f7c1291755 0x14ac5bc47f38a76 0x1ffe22b88fe8fef)) (q (w 0x1e3a401c51b15e9 0x445fa478f8a42 0x202e30b8aec900f 0x2cc21adc35b13d9) (w 0xd445ba493f834a 0x24960f9892492ef 0xe424f6c52115dd 0x17f432843918902)))) (q (q (q (w 0x2bb62958c009593 0x144628885e30a29 0x322a28ac3e516e5 0xec41c84aef8a5e) (w 0x4c405a8af08723 0x2c942f584e295e3 0xa8c236863b0c7e 0xfd40188bc089c7)) (q (w 0x25b4592863f0bd6 0x40a4b6c46d0546 0x163a57ac63f19b6 0x1d6429e86a30aa2) (w 0xdec31f4aff8262 0x23b44748bc29663 0xf74060840296e7 0x9025bcc31516eb))) (q (q (w 0x13ea120c25904b6 0x138418649c5938a 0x2752270c37f0062 0x13e25c1c3bd0a9a) (w 0x2f0e2658bab862a 0x2fd62b582a10c7d 0x1cb2600c0c10801 0x20be2a689e1105e)) (q (w 0x312635587250909 0x135a634c3150805 0x31ee2ec82ff0a9e 0x31fe4f48b870489) (w 0x322e06482230489 0x2a92659c5a10cad 0x15145464cb5937a 0x1302546c5fd0a2e))))) (q (q (q (q (w 0x11942614cd199c2 0x10bc2564ce18796 0x7542e04ce98856 0x24bc5414ced839a) (w 0x22e166808a99df 0xadc10e8ba105ad 0x2a16542864a9743 0x13641b5855112c9)) (q (w 0x1912678c13109b6 0x2592679c61308fe 0x33d6098847f0902 0x12ba67bc5ef07e9) (w 0x196267cc4b106ca 0x4c400346598262 0x1976098865c800f 0x197a167c131059d))) (q (q (w 0x4c4332465f8262 0x1a9e09886a68ccb 0x1a8a354c1310d51 0x4c433146a38262) (w 0x1a7e098869e8cc7 0x1e9a0c7c131031d 0x4c44b247a78262 0xa2e098828a92cb)) (q (w 0x2b92591c1311645 0x4c459b4ae58262 0x1b5609886d4966f 0x2f2a43ac13110e9) (w 0x4c460a4bcb8262 0x313e0988c4e982b 0x1742098c1310d25 0xebc4b24693875a)))) (q (q (q (w 0x259417f84d699f7 0x33fe67c834e99fb 0x3406332869d02d1 0x1a9a390c6cd0e41) (w 0x1a440a44d038cca 0x34162d785ca8293 0x341e3cc86e305b1 0x1702684c5f71359)) (q (w 0x17e445c4d0b877a 0x5439a4d0d8bee 0x343e44d8019001e 0xba2688c2cf069d) (w 0x33144e34d13824e 0x33160b2858b057a 0x42608081090205 0x293a598c3791661))) (q (q (w 0x7140814cbd997a 0x4ec5094d15838e 0x2a6654c84d69427 0x1c7e352871f0899) (w 0x23e6119802511f1 0x345e0c8819b054d 0x18040b783270a25 0x11e423a87009a33)) (q (w 0x87406382429a37 0x347e291850e9a3b 0x348628780510a19 0x23ea64bc327192d) (w 0x152431c4d238c1a 0x8ac2fa4d258a86 0x323c1f085de9a4f 0x15544b24d298bf6)))))) (q (q (q (q (q (w 0x34b62ed8baa9a57 0x2324697c5f70c9d 0x208412888c09a63 0x34d618a833c9a67) (w 0x2dca69bc5fd0c9d 0x31c2024d39818e 0x231463987ce9a77 0x139c64184e48f9f)) (q (w 0x34f61ee87029907 0x208269fc2f30e05 0x31c4a84d418306 0x311c202495188f6) (w 0x2b8461a4d4388f6 0x351e2e98baa9a8b 0x9bc13d827d0f9d 0x25923e7c5430a92))) (q (q (w 0x940a34d49856a 0x6b40d984d89a97 0x93c23682a6835b 0x65c4a486370367) (w 0x34cc2a1819f0a92 0x239468e888a9a9b 0x9f416b86d911da 0x93c327883b055e)) (q (w 0x17dc0f585450a92 0x35344628d3310a6 0x15244aa4d4d9182 0x1aa24aac5f70a8a) (w 0x235a6a7c27104f2 0x35464748913058e 0x11cc44d8b9b172d 0x222c1f087750fba)))) (q (q (q (w 0x1b8405e80c7126e 0x20ec3e782d71742 0x34cc42982b703d6 0x23046a688c9049e) (w 0x9d414089648f9f 0xc740658a9a8fbb 0x1f3e3e788209537 0x1f3a5cdc8e918d1)) (q (w 0x1aa43af47cf9a82 0x35062c189649a67 0xb7c44d89db10a5 0x182423984b5055e) (w 0x15142fb89ad0c9e 0x18dc21d8d2504de 0x208225ac5490a86 0x278445e4d4d84a2))) (q (q (w 0x150c2a287cf0b92 0x1f3c22f889a8f9f 0x9bc16c86e1126e 0x150c31b843b1a4a) (w 0x353442982b70a92 0x12d646284b51192 0x34c23e7c9891a39 0x15142a482af056e)) (q (w 0x1f3c472888a9313 0x93c41d827d1312 0x208425a8d4d10a6 0x174c3a38baa896b) (w 0x147c2588cef0e56 0x262623d857f077a 0x311c48387770c95 0x34c623d80c7056e))))) (q (q (q (q (w 0x87412180a311f1 0x273c5018aa502ce 0x19c4365860d04fa 0x348c3c888f10f32) (w 0x13dc4d84d53856e 0x11ec6238d43120e 0x26c606382b71a62 0x17541ec866d11ed)) (q (w 0x23dc194840091ef 0x1f3c157865708e6 0x15342a28549018e 0x11cc4e9432984fa) (w 0x355630689b091ef 0x12d445e85351041 0x235c2ec8baa917b 0x33243c987170e96))) (q (q (w 0x11ec2564d5788f6 0xb4c47d4d59877a 0x1d843ca8aa50b7a 0x1d243a3874d11e2) (w 0x356e306857f0a9a 0x28d626b8a350679 0x16ea6aec60f12c9 0x153c4b24d5f865e)) (q (w 0x241c3bb4d618aa2 0x31c4a68777920a 0x268c5414d63856e 0x17643a58baa9347) (w 0x15fc54189a30f26 0x11cc4ed49a3862a 0x180c32782af173e 0x9bc6a688530a8a)))) (q (q (q (w 0x18dc21d88c91292 0x151625a85490a86 0x151444dc9551135 0x129444545459192) (w 0x14cc41d88a70652 0x23245cf8607049e 0x214c45e84b50c06 0x20842a288c51a9a)) (q (w 0x6ca194c8c91136 0x18dc6a6819f032e 0x208469285490a86 0x22c46a9883a832f) (w 0x12d4437852d049e 0x353442988bd0652 0xcaa0cbc197118a 0x65c410419f8096))) (q (q (w 0x6ce0598bca832f 0x135a194c47b1a75 0x344225ac4db17a6 0x162432244db8166) (w 0x11fc1ff454388fa 0x340a2a2c31507b6 0x1d4a051c0250146 0x197435745498cc6)) (q (w 0x1d4e0fc805f00b6 0x18aa410c2b31681 0x220241dc60f0852 0x214e25784b1087a) (w 0x30606080c5059d 0x21be30882770c59 0x222e14081f305ad 0x197a44dc1ab0b75)))))))) (q (q (q (q (q (q (q (w 0xdc50048a7862e 0x2782458c0c70072 0x1a7c34c48bd8876 0xe241c6833c918b) (w 0x23140b448c985fa 0xae415986a6918b 0x15fc55088fa8567 0x276e2338c6a92ab)) (q (w 0x13ea500c02f0205 0x110c1dd4aa18ba6 0x2e7e065865e8777 0x13ea54dc1671535) (w 0x23025e9c1d303ae 0xe242e04197832e 0x126462c48c18726 0x34ee2ad862c9a4b))) (q (q (w 0x18b215fc6d3057d 0x16ec45d46d38c22 0x359615b86469a9b 0xb3a6b3c1f50b85) (w 0x2b5a6b4c34f062e 0x34ea5a6cb4d0532 0x1e9441e4d3b8502 0x35ae4208843106a)) (q (w 0xe1e1c3838f0b75 0x14a6b6c613069d 0x133c61c405380fa 0x170a6b7c5230b26) (w 0xdae440834f06d6 0x17f426785931a3d 0x35c60e789c69a3f 0x26b26b9c5e909c9)))) (q (q (q (w 0x13926bac5fd0b42 0x32454b4d778a46 0x3ae07582d8952f 0xb0a6bbc4cf1aed) (w 0x65c0d042c3832e 0x24760cb891c8343 0xa92330c1970cc1 0x65c51242a5832e)) (q (w 0x7060cb81c0944b 0x24c2549c1971525 0x65c5674931832e 0x26ce0cb89b2959f) (w 0x3a56ec19715b9 0x65c433400f832e 0x21c60cb887090cf 0x6200ac1970029))) (q (q (w 0x65c5b74019832e 0x2dee0cb8b7a96df 0x2e325c0c1971701 0x65c5bf4b8d832e) (w 0x83e0cb820e96ff 0x2b325d6c1971759 0x65c6494acd832e 0x255e0cb89569927)) (q (w 0x2ff2576c19715d9 0x65c5094bfd832e 0x65e0cb8cbc9427 0x1a9a65ec00f0e71) (w 0x313c6244d79856a 0x35f600c870c9af7 0x1ca26bfc2a31241 0x36060078019002a))))) (q (q (q (q (w 0x2ba4090811d0f35 0x6400a8cbc8f37 0x16602c834495d3 0x14c40a8856709d9) (w 0x360e5e88964997b 0xd261a4834b0909 0xd2e00780190e0d 0x31526c2cbb715b9)) (q (w 0x361e4d98c55859a 0xca6c4c2cd0341 0x9f43184d8b80d2 0x363e2eb82329b1b) (w 0x35f2650c5271941 0xb5a6bec00f002a 0x364611988f9034a 0x364e13882790d4d))) (q (q (w 0x18ba6cac2830f75 0xc5c2014d979b1e 0xea408b4d998196 0x6842fe82cb0ca6) (w 0xb3462b4d9b95ba 0x17f41668cb298af 0x36762be86529967 0x248262bcc571b35)) (q (w 0x9d44b24d879b0e 0x367e2a684dc9b37 0x252650c1551941 0x15c06a4da18102) (w 0x7fc10581a080af 0x369606e81a09b47 0xa9408180fd00da 0x36a61d1864c9b4f)))) (q (q (q (w 0x2bda6d5c57d123d 0x6a6d6c49f094e 0x36be0078019002a 0x28920dec1bd0c7d) (w 0x129c6874db1859a 0x50c1194db3893e 0x541a54db584f2 0xa9455581a08697)) (q (w 0x36de0e981689557 0xcf26dccc8b152e 0x161c3234dbb86ca 0x6c60d882329b7b) (w 0x16f26dfc3c50985 0x47c3df4dc18b0e 0x14c42b18d729b87 0x83c1744d7397ce))) (q (q (w 0x333e66785129b8b 0x9a42874dc78a5a 0x170651385c09b93 0x2a0c3228c4d106d) (w 0x31360a88a409507 0x1ec26e5c41b1549 0x165c2874dcd80c2 0xf1c1e687729b9f)) (q (w 0x6844fa826c9ba3 0x374e53e876084db 0x1dca60ccc191869 0xdd42614dd5892e) (w 0x185c24c877d0c6e 0x376624f87729baf 0x307e1c88311183d 0x376e2b1853109cd)))))) (q (q (q (q (q (w 0x45a6eec5710341 0x28844fd4ddf83b6 0x14b42d08bd49443 0x9b6512826c9bc3) (w 0x31a26f1ca9b059d 0x1b8c3b64de5818e 0x202c2bb89489bcf 0x37ae4748c349bd3)) (q (w 0x2f0a6f6c2af1529 0x2c3c6e04935926a 0x37be0d285bc9b83 0x19926f8cb871585) (w 0x3526f9c735006a 0xc6c5334df59162 0x13ea6fbc4790766 0x34aa27dc58302ca))) (q (q (w 0x156c67a4d2b8aa6 0x37ee0228dc69bf3 0x1f826fecde705b5 0x7543234dff8592) (w 0x380e6768d009c03 0x1840fa8a3d01a9 0x38160f782da947b 0x129c703c5a50cad)) (q (w 0x179c2f98a310ee6 0x382e01b8d009c13 0x324a5b0cb6101a9 0x306c706c9ad03ca) (w 0x2b4a707c5f70c2e 0x2e2c56e4ad380b6 0x122c24a87729717 0x37662538dd89c23)))) (q (q (q (w 0x2a4c14c859b0cc1 0x6845098dce9c27 0x90a70ac5e90c36 0x1c64365874d1a5a) (w 0x15f4696cc690e3a 0x17dc60d89ad055e 0x386611682549c2f 0x15f42884e1b85a2)) (q (w 0x387e18a88029c3b 0x3886240831b182d 0x195a711c59f13b9 0x61a712c1170752) (w 0x364256ac15115aa 0x15e26c8c6e30ce2 0x30945614e279a2a 0x24d649a88d69587))) (q (q (w 0x1e62612c2b11a91 0x5841224d919b22 0x15fc18a8c209c53 0x38ae128884a9843) (w 0x1b5612281d30da9 0x15242af4e2d9a3a 0x235c2e986fe8a93 0x1dca37fc9a3062a)) (q (w 0xf2c2634e2f878a 0x70e0e180fa9c63 0x3ea719c499193d 0x1a6c68d4e3581be) (w 0x371e2fc8dc69c6f 0x38e618e831b1a21 0x387271dca8712e1 0x7d416d4e1d861e))))) (q (q (q (q (w 0x38fe041809c9c7b 0x170a720c6f50b75 0x118c3b94e438ece 0xe743b9445388a6) (w 0x2fce0fa8bf288c7 0x293a6bcc2b11af1 0x39162fe85a1059a 0xa541528da30681)) (q (w 0x2ddc6d180ac852b 0x2b62988563052a 0x2dba14ac3bf0689 0x1bfa3fbc7f7054a) (w 0xa9431d46ff8afe 0x16ec51384b09c8f 0x4e46ed88009c93 0x31d663a82c29bb7))) (q (q (w 0x185c32783a710d5 0x33366668ba49c97 0x213a726c91d05d1 0x14844654e4f8a3e) (w 0x16846194e519156 0x394e2d0850e9867 0xe5640d83951051 0x30ca6e4cdc90a25)) (q (w 0x30ce567829b0586 0x83a6e2c91d1b89 0x284c7294b7796ee 0x1742729c5fd0342) (w 0xd7c0d04e558ad2 0x186c0be85970b2a 0x15a42b585e90c32 0x39662b581a09caf)))) (q (q (q (w 0x172272dc2cb0341 0x57272ec56b0372 0x58470e4e5f8012 0x36261658d889c3b) (w 0x301a730c2d104a5 0x16ac5274c078a46 0x377630d8ddc9cc7 0x39962b7846f0c6d)) (q (w 0x20d2733c5e91905 0x3602734c57d1826 0xdd43be4d81893e 0x18ec6ee863e9cd7) (w 0x392c7314ddd854a 0x39b612f82a69cc7 0x2902735ce6b0c6d 0x364a0dec571037a))) (q (q (w 0x119c6ee4e6f83de 0x35062c08d409ce3 0x2b9a739c59f11f9 0x129c0454ae7805e) (w 0x31ee2908c7a8117 0x376a692c1231a49 0x146c6ad4ddb827e 0x34a62108d289ab7)) (q (w 0x34aa72bc5291cad 0x14ec6b04d2b8a76 0xbbe1778e389ac3 0x2d326a0c53d1a81) (w 0x147c4d14b4d8592 0x36e60018db89347 0x307a37fc51f0dfd 0x14844174c1f8762))))))) (q (q (q (q (q (q (w 0x38262f68e08905f 0x1fda176c2ed06d5 0x14fc678436b8a56 0x1fde0048bc08a7f) (w 0x2f0a271c4e312d9 0xb34704496d8a3a 0x33c614e8e129787 0x1432176c97d05d9)) (q (w 0x186c72c497d8732 0x3826152863b0c7e 0x20a2709c52d0815 0x16943b94e399776) (w 0x37562468dd49cb3 0x3822033c06706dd 0x2e1c27e4e7598aa 0x39de24c8d8689fb))) (q (q (w 0x164273cc98b0cfd 0x176c5214d339a66 0x2b7260cc0c71832 0x26b42cc859b06be) (w 0xb347034e7b8bee 0x167c5ea4e07894e 0x130a5eac4cf0a4a 0x377c1334e7d878e)) (q (w 0x47c6ea84c284cf 0x39fe3b386c69bbf 0x3a0616d8c910db1 0x23b447486831be9) (w 0x3a1636c86dd1d07 0x3a1e0f981ef0d51 0x394e6d189e51ca5 0x682744c1d51a01)))) (q (q (q (w 0x2ae2571c9b315c6 0x4ec09f880d0b26 0x6400782fa9573 0x17a431d4e8b802a) (w 0x3a3e3748d789d1b 0xb1c3228b2f1341 0x1cdc3cc8cf9164e 0x243a178c2f10baa)) (q (w 0x339457749a18a96 0x12fa593cc890ac6 0x11a41a54b2f878e 0x17042584ce588ae) (w 0x31ae2368c6a8b83 0x243a619cc331241 0x12c23bdc6170ef6 0x39bc16d49bf937e))) (q (q (w 0x3a461598e6f85b2 0x272749c083022d 0x3a5604181170736 0x3a5e2b7830709d5) (w 0x1dca656ccad11a5 0x68274cc45708d2 0x395c31d4e9b83b6 0xf6c1de82f09caf)) (q (w 0x1cdc23d84010962 0x3a761db85ba85e3 0x314a74fc9dd0a21 0x11a46d74ea18a5a) (w 0x3a962368ea388ae 0x295a753c1f30565 0x1a9a754c4cf02ae 0xb7213fc27304fe))))) (q (q (q (q (w 0x1bf2753c2d91d4e 0x1bf62a782ff076e 0x33cc1a7854f1d39 0x25ae181896a9d3b) (w 0x1e9c1ed8c7b0e01 0x11ec1c88eab8802 0xdc41864ead91d2 0x3a9c0c48d929d5f)) (q (w 0x7b416d41899d22 0x3a9e1ee8d009d23 0x2dcc758ce1d1281 0xaf47534eb38652) (w 0x23a46488b730802 0xcfa753c0c7000a 0x5a4259831706d2 0x1a8c4b2869b076a))) (q (q (w 0x22c43d3847508f2 0x1a8c34d81690002 0x3aca75ac0c7000a 0x11ec06388e91226) (w 0x1b2c3cc86489d67 0x7a46d281149d6f 0xf4c6d2c39d0736 0x3aee02084049d73)) (q (w 0x1a8c332869b1b71 0x391e2368e469d7b 0x143c1d1801513b9 0xfd450983070a26) (w 0x17842f5861b0c32 0x3afe22f8527099e 0xfd262cc12318b1 0x3b062f5861916fe)))) (q (q (q (w 0xd7c00a801905e9 0xfd2761c30b060e 0x2dfc00c8ec585f2 0x3b1e1af8015001e) (w 0x35a2764c42707e1 0x35a61a3834505fe 0x2cf2765c05b0cc9 0x10144a087a7071e)) (q (w 0x16c18b88e2967b 0x2bd42b88ebe9d9b 0x276e4ed812b0c76 0x3b3257ac67b0e6d) (w 0x75c1634ebf818a 0xb1e59e89410802 0x11b430c83e3145d 0x32be0638cae967b))) (q (q (w 0x276a717ce2f1bbd 0xca24edc46d053a 0x23a45b98ea70082 0x32b2767c47b018e) (w 0x347448286cb0f32 0x32b623d80c70c82 0x3b46680803701a9 0x3b444fb83d91d91)) (q (w 0x3b3c33f8cad057a 0x87400280c707f2 0xfe44ed889f08f6 0x1f4c412846d09de) (w 0x2cc05c80b704aa 0x2f040958a0093b7 0x17ac1fa83f1084e 0x11b4635895f0c76)))))) (q (q (q (q (q (w 0x2dc4ed87d3053a 0x3a9a4edc25507f2 0x23a40638b731d76 0x276e4ed883e995b) (w 0xe64186800914a5 0x15a42b185cf19ee 0x1e0a529c1ff1b9e 0x37ca753c425191a)) (q (w 0x9bc6c9878d14be 0x72c3e7811b1132 0x28f43d5811b1b4e 0x1fc400280b30172) (w 0xadc05b87c708da 0x206406382511096 0x276c753889d13b6 0x13bc7678a509be7))) (q (q (w 0xbc2764c47b1d77 0x21546288c470d96 0x31c05c84ef1d92 0x26bc4c342f184a2) (w 0xadc6288c47130f 0x2e475d4ec988f6 0x244c1634ebb88f6 0x3aec41142c791d2)) (q (w 0xbc64ed8df305e2 0x2bb41b5816d14a5 0x38242cb85290bf2 0xe64760436b88da) (w 0x80c31d8b6f0b9e 0x94c5938705053a 0x11b4704859706d6 0x14a42fc87c70fe2)))) (q (q (q (w 0x1efa382cc89084a 0x294e12887e306d6 0x11b414e8e5718d5 0x294c12987bb15db) (w 0x276c17887051d92 0x3a9a178c0c7016e 0x211a382c4251912 0x9c00f88350a42)) (q (w 0x17541ee8ae51506 0x20b45338401062e 0x2694395891311d2 0x11ec1de84b10e5e) (w 0x3ab47348940908f 0x23a423d882d1072 0x211c4194a539226 0x294a423c0c70e0a))) (q (q (w 0x12c4396872b0e7a 0x211c05a847b077a 0x211e3828833018e 0x20f43ef836b101d) (w 0x294e17889db108e 0x33e456283af1645 0x3b3439584b1095e 0x1ef405a80c71d66)) (q (w 0x211c41e852914a6 0x11ec41688390c4a 0xbc44ed87051066 0x185c7228e4685e3) (w 0x276e05b87d2908f 0x201446988470fa5 0x3ae2529c0b705e2 0x2543e7806f055e))))) (q (q (q (q (w 0x7f466a816d1b26 0x369c04081910396 0x18433287b50236 0x231c406805500b6) (w 0x317475a4a8390fe 0x347412282b1056a 0x23a437b86e10e6e 0x1a14343868911da)) (q (w 0x13bc54180d50cfe 0x233c10e80c7118e 0x1c14128885b1146 0x2cc05c882908da) (w 0xbc405b87d714a6 0x2bb41b582529507 0x2bb6128882886d7 0x20343eb836b1505))) (q (q (w 0x1c1405b82f11146 0x1fc4423436b94a6 0x34045b94a838f8e 0x3b3425882b50e56) (w 0x2b7413784730f9e 0x31c30b877b0c76 0x2dbe2538d08964f 0x2c9c3df4c5d8b3e)) (q (w 0x1f441de8ea31866 0x2e405b84ef0f72 0x2c9e72280050166 0x4fc619cdc70fb5) (w 0x2c9c42380130276 0x1c1454185f907f2 0x3a8a541cc5d016e 0x330455c8c93108e)))) (q (q (q (w 0x391462e8a830a52 0xbc41b58617016e 0x294e41f836b94a6 0x129c541c46915d1) (w 0x317c5db8c93093e 0x17f430b87df1982 0x20d429085ba964f 0x2ba4398856f0ece)) (q (w 0x11cc24f857d0962 0x324c2a58add149e 0x1f7c31289190ef6 0x24661de88430c2e) (w 0x2464541c4571505 0x31745938e45107a 0x1c1441988430bfa 0xbc6178836b14a6))) (q (q (w 0x100202cc3c100b1 0x294e23f891987b6 0x369a593c3dd1801 0x2b145904bb78236) (w 0x1e7a590ccf90962 0xe7400a4c0183ea 0x1aa45a84cd586e2 0x186c2b58dc496a3)) (q (w 0x8ea2b5c63b0c7e 0x2044934da782be 0x11b408e856a924f 0xa6c16181969b8b) (w 0x37ce1f185f4832f 0x395e09e813f06be 0x17dc0cb8b450585 0x2d1613085f4832f)))))))))) (q (q (q (q (q (q (w 0x2d12734c0b70f75 0x3c00a81a105f2 0x127c2a3835f0032 0x185c60d8cc118e2) (w 0x39ea5a2c5f718ee 0x324c72b8359094e 0x1e943bd863b168a 0x17dc63b8bb30c2e)) (q (w 0x39ee2cc8b6e968b 0x6400780151d89 0x3a8e2b78ec306be 0x3a9e30b82cd1925) (w 0x47414e87db0ad5 0x31b22b5ce6908da 0x18141f84c6d88da 0x28ec1a24ead8bca))) (q (q (w 0x35cc30c8ec29477 0x2b60568d7397ce 0xfb4761861917cd 0x158c6098c090b2a) (w 0x176427e4eb59912 0x144a27eca43048a 0x1843da4e299c52 0x29540048da69d73)) (q (w 0xd2a6d3c1e11366 0x90c1c2821b1be6 0x293c3ae82af0b1e 0x15f40ea8af10d96) (w 0x101460b8cb70e3a 0x1406386171d9a 0x14742778547062a 0x361265bc81b0996)))) (q (q (q (w 0xe526c2c7db08e6 0x33944d98e4b03b6 0x134c3d2852f155a 0x1f6c3dd8d85196e) (w 0x2ecc2fb86170b62 0xfd20edc4e3168e 0x33944ee890f0fee 0x17bc6d38c4b0742)) (q (w 0x14a466c8cc10be2 0x2d1c1fc881d0f6e 0x8e41f684ec872b 0x158c2978aad1776) (w 0x1fe211cc6170f4a 0xe543fbc13f19b2 0x13f20edc23903b6 0x20a211ccc190bba))) (q (q (w 0x93451141db83b6 0x1ffc1e58ec6872b 0x117c17384c719a2 0x30662f583ee9447) (w 0x315265bc48b18bd 0xa746e24cc1894e 0x369e1648c709b0b 0x371622b84691a1d)) (q (w 0x31346d183410341 0x14c42b185e90c36 0x242c2b48ec68683 0xcb41d54c4d8ffe) (w 0x3aee1a08d728757 0x8e2681c2211a05 0xf6c6884239818e 0x3b066348b7917ee))))) (q (q (q (q (w 0x367653e82af1b39 0x345c73685ab0ca5 0x3b1662782429a2f 0x257c57785e91881) (w 0x2bbe297856317ce 0x18ec3bcc5eb0ef1 0x131a511c45f1446 0x1de431d8e6b05ce)) (q (w 0x2044511c45f1446 0x3b362f588dc9883 0x117c62683c51949 0x117c3bc8e6a989b) (w 0x32962f08c528ef3 0x39ae22f852f17ce 0x109422f8be51499 0x18ec26f8ecc949b))) (q (q (w 0x237226fc45f1846 0x117c7618ea31962 0x32c61af82f897cb 0x117c31d84df1949) (w 0x147c40e44df884a 0x393c42a4ca59046 0xf1424b84c49c9f 0x23a41878d449d47)) (q (w 0x58433f851111da 0x23be06388ef01aa 0x45a766cbf515c5 0x330472d4ecf8096) (w 0x129c6c04cc198e2 0x396e22284b29b03 0xa5c6414ed1876a 0x2f9c4af85e90536)))) (q (q (q (w 0x8140d042978ac6 0x257e05a8b22840b 0x1bfa769c0b10cbd 0x18ea37fc9a30baa) (w 0x7cc6bc49a39832 0x396a60cc2dd05b2 0x11b46bf4e5b8772 0x113e390844e9aff)) (q (w 0x3b562c0831b123d 0x26fe48988e9137d 0x3b5e32281d70b19 0x381276cc3b5069d) (w 0x306413f8e05856a 0x3aaa76ec6cf1db7 0x3245cf4eab8622 0x2e7e01b865e8193))) (q (q (w 0x3b7e29e896d115d 0x353629d853d1a99 0x27a435581d51799 0x3062355cedf12da) (w 0x841824bcd84fe 0x346a010c345067a 0xda476fc0210dca 0xff47144ee1867a)) (q (w 0x364c60c43fd861e 0x396c76e4e298d9e 0x2e405982ce9dc7 0x12c419984049dcb) (w 0x2c432f8ed11a36 0x391c3de4333803e 0x23a45bc4ee78fbe 0x17641fd84f89dd3)))))) (q (q (q (q (w 0xccc1ee8ae487f7 0x1004202801f0072 0x135a01cc40701aa 0x115c57443338052) (w 0x338e67185ce89f3 0x3bae1ba837109c9 0x241433f853d0071 0xadc7598d311206)) (q (w 0x1e7a01cc0c708f6 0x2042776c0610246 0x2bc413f4eef824a 0x28c61f18a309de3) (w 0x2f22570cae118d1 0x35e435186650192 0xd4468b4bc98562 0x375c24c877d023e))) (q (q (w 0x117c30b89210ef6 0x2d9e02f8b668efb 0x2f3268bc0270685 0xbbc53e4bcd95e2) (w 0x117c75d8be69de7 0x39b275dc5b11bb6 0x13fa72ec5991cba 0x191a27fca7d047e)) (q (w 0x1d1c27f4d479a8e 0x1d1c4898d4689ff 0x17c1a14d478afe 0x3124392865d0602) (w 0xf6c29e8393090a 0x30d40028a7d080a 0xc543a380c71536 0x1a72180c8e916f2)))) (q (q (q (w 0x37d45e64a9b95e2 0x143452e850e9beb 0x39b6755840494bb 0x61a755c37b0c79) (w 0x1bfc42a4ef583be 0x20a277bc47b109e 0x29ac4118ef98dfe 0x3bee1fc8819103a)) (q (w 0x204477ecc111cd1 0x3bfc2b58efa9dff 0x15ae730880f1022 0x3bfe0fc86630d59) (w 0x2ecc5a28e7b09f1 0x2d16756860889f3 0x20942128e611881 0x31c6a1456b8ad6))) (q (w 0xc5440c81db1883 0xe562b58825072a 0x17741fd8b870485 0x385c2be82af0ad7) (w 0x299c2398d091836 0x208c77d83bd018e 0x329441283151032 0x1cac81d072a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,99143871166988698312605766),(21,7674638256168252850309),(28,70126220505421030774808628),(34,9076843046387410083975),(36,6494006103054195196039),(41,7305658333200229924999),(43,153933104422919),(44,12101573076290661130247),(51,578524555094182224912445523076310490021892),(69,1148531716178313370),(81,262463237744553761984903045126),(82,1270064574820999191),(85,12081062043),(86,76473450452714095593668765),(87,118209647976595),(96,1842020080779714564),(100,1787976885251268612),(114,999887088273317903),(117,1441203012411834397),(119,1148541614534819985),(132,1004423675800428684),(134,15680241429891399680048),(152,32040223829836485148057604),(153,76775681939149551442460846),(154,9335137996365679403184),(155,16980386007),(163,1315079681447600132),(164,1747451633954234372),(165,1315106070263537668),(174,810742502202318980),(175,1026915284316102788),(180,1324114368627269638),(185,616568497283720817802066059390),(186,126455112851590),(187,126455515504774),(190,9187550532977523703905),(196,122113314269304002955452469),(199,1806001728584532012),(203,77078356174462718240612514),(207,126457663250575),(208,102266259734690),(214,13134550210374361653293),(216,11363685274753373192237),(217,51509735027119074660960470826538598404),(218,126034501461787381667758092),(222,9335097462319832858797),(224,76171182117838041390874820),(225,8117418667880270241946),(236,4169401061505099153430),(237,626472924402819317193073500247),(238,4564057206446336809721012212007047),(258,8892168410377017901201),(263,1085473625552068770),(277,102266662445202),(284,468430991934406694),(288,170428396429350),(292,26297162157932335048474646),(302,126035017979635242799349786),(307,76774980764686125607600270),(308,1144046262788087982),(309,628949711360424914528448520347),(310,9408654724793481052317),(319,14905446628856040898589),(325,307041168527758110209454997532),(330,12101532540045724098568),(331,76473450466229845700911272),(338,1139514621251829917),(342,1135011022027219100),(345,14905541226988472623148),(351,14462814842529937571886),(353,1148524020670759074),(355,8376949636931804880066890956980228),(359,1842008532686258180),(373,80273342496835),(374,8276134276314787336632057165553712),(375,262474421489161483201370275844),(376,139103724535895),(377,218259904036963),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(384,124833692506833550320599127),(386,1459221259950268420),(390,125358017388676),(399,812187197062890234389511913540),(404,1540300898059345990),(405,126457663250566),(406,126458200121478),(409,107598382910851810972704773),(416,76473819441643715665666210),(420,1576329145255452749),(421,119860593524904),(423,15053020595190753755202),(425,923326993851793540),(427,932334193106534532),(429,77078319244940828349309135),(430,986377388634980484),(431,119860593524899),(437,1139537711398051893),(439,128452353245149422426816524),(447,14497235149),(451,13577312604388730724423),(456,1860056472676393039),(458,9335088454570687660119),(459,128452427041132916653998094),(468,131957436235919),(469,589328980125787105439928926342),(477,1585335794821341201),(481,34156139369260889183625233),(495,1801489334743490578),(499,1148538315999994054),(509,108202919607636519708975187),(510,6288156113757567189795192640692274),(515,188022797295683),(517,136904768807128),(522,69823657410009289765077124),(525,3121521),(538,74357129229057803783684231),(539,77078245480486929828659406),(551,307041169708493860410606764060),(553,1139547060267884750),(561,1117024113858846924),(579,12913288357382778961998),(602,881501563393400308432514744324),(614,138554573168781),(616,1080994217999245484),(621,262470492037476332792855969796),(623,1139547610292166844),(624,1049457474527600805),(625,16980025501),(636,9408979025202968428596),(637,13208377720715449483311),(638,31435871731111196553953302),(639,124825649627337670324174911),(643,8560320698774472663204),(644,136904768807137),(645,1044961022799618212),(648,1071984270166769830),(650,15302590611),(671,484580867950477526198262923972349360717860),(673,14093884496543895789647),(674,1540300898462031959),(675,15436906723),(676,277331515939669825596911108140),(687,13429734148748914294828),(688,13429788193594314162220),(693,272378244514550809819443871766),(699,1080994217999302828),(700,1135039063399170220),(701,1135037413527748780),(710,13503521126143398363182),(711,13503584177088541343790),(712,13503584176538181550126),(723,1144046262788341966),(724,1144046262788341934),(725,1080995317645164718),(726,1144046262788145326),(727,1144045712428351662),(730,12987016795678822875185),(732,9298167939327409668252),(736,34156213156237184156172336),(751,609136020754362200886062203014),(785,1144052860663316666),(809,140203706269886),(810,108313439240333),(812,1751936540138848260),(813,8191210140627708854419),(814,1769950938648330244),(815,1787965337157812228),(816,76171219038349435975631020),(817,1751958533056086060),(818,1823994134176776196),(819,3121495),(820,3514711),(821,1445724208050831420),(822,14497235037),(823,235852828254300),(824,3547445),(825,1860056471401144358),(826,3318029),(828,3481873),(829,3547409),(833,3449113),(835,3514649),(836,3547417),(838,3350811),(839,3547421),(841,1085497268139065425),(843,3350821),(845,3252519),(847,1769972931565568044),(848,124826092160020613624643610),(849,1783483730447679532),(850,14352044320389790793794),(851,1819512527466643500),(852,1842030525603495980),(853,487322567291523635773375323645597236953154),(857,11252991316006586122306),(859,2531609),(860,37783433282875301464260644),(863,136904499298368),(864,292768063861080086),(866,3449143),(869,3547447),(870,14794766178158820032578),(871,14942340130748496445506),(872,8191322747111268819079),(873,1711436585125773371),(874,6287858970060813434042345415082006),(875,80273342496875),(881,3547457),(882,3252549),(884,3318085),(885,3318087),(887,3318111),(890,3023177),(891,3481929),(892,1932101420115869704),(894,15827815377532200001548),(895,572019281996005463),(896,14610298737421724516418),(897,1878068121400131634),(898,139104932913377),(899,92368775725188),(900,1026900988382969956),(901,864771401797632064),(902,1134987379439861884),(903,1143994578694602878),(904,1080944183911415920),(905,292766964349321224),(907,3449175),(909,2810167),(911,262472305979671133941301526556),(912,12876304794493026664514),(915,963850593599782998),(916,1035908187637710950),(921,194068164870192),(922,1008886589873487968),(924,810728206269186100),(926,3416421),(927,3449189),(928,3481957),(931,3383655),(933,3449191),(934,3481959),(937,277318517883936931955645480969),(941,657604719426961424),(947,3481969),(948,65591494578024475215929478),(951,1860053722890649650),(952,1134992872366907445),(953,136354073264332),(954,136904097587350),(955,14130777969297078075414),(956,9335133490567028867281),(957,140204712886445),(958,631425893449107674148160143540),(960,562985691710398502),(961,1139542662422733016),(966,8117414157133615865989),(967,13577366650332836798481),(973,88514981232656),(974,1035926876180766772),(978,1148557009375502556),(979,119998505593084561080893444),(987,9408961006405741690977),(993,8855473082259450224692),(999,391848905870377013),(1004,139102718140621),(1006,2535563670948496279326200072478766),(1008,1148555360644874430),(1010,9408970018003512787175),(1012,810733703222796349),(1013,9224493560170953719986),(1015,1013422626637562001),(1017,15053034108739421585474),(1019,1148554810351706214),(1022,8892344075504718643407),(1023,16980336856),(1025,13208440776058035019846),(1027,9187514495383337353363),(1029,140204712763580),(1034,626473226597632967273738862802),(1040,1720444884026400827),(1047,4612194980717128286244),(1053,1711436585126060123),(1058,2695489),(1059,1148557008703864989),(1065,1010265462141191375150966882370),(1071,3837359667078345818120),(1073,9076766473643772076103),(1074,4685968444013859700798),(1075,9335043396581027332258),(1077,1148557009710989502),(1078,1130525566757953671),(1079,1711436585125765173),(1080,869296994543485073),(1082,218257487486980),(1084,136349240836228),(1086,1720444883154198590),(1088,123314603042287727034376258),(1093,11806479219254303899693),(1101,111225344864159681416142893),(1107,14647106646730057334788),(1112,1540401502701559815),(1118,193528878473313),(1120,13577312602189103489072),(1122,32040297616812779986280454),(1124,1477288986652958799),(1131,1540287703718486098),(1132,2892057),(1133,1720444885033271358),(1134,1139534415280095428),(1135,111225344864159682825683021),(1136,279807698323500494243930701892),(1137,423386198426435592),(1138,16712007895),(1139,9408812373322977894598),(1140,3383639),(1141,2810185),(1142,3383607),(1143,8781695141198728511496),(1144,3416445),(1145,3121505),(1146,1589839396126687324),(1147,193529012691041),(1148,6247229765882061438279230744051718),(1149,14093884496544566927422),(1150,140203706269907),(1151,14765744344),(1152,170432557203478),(1153,1589840493758890006),(1154,1544804497485185046),(1155,1540282755446104086),(1156,16846127320),(1157,139104060408024),(1158,170428463489046),(1159,140204713017564),(1160,7969804170247281492020),(1161,3383679),(1162,4685896380921458180118),(1163,314474553079800153585719410768),(1164,1540282755714834454),(1165,139104798736604),(1166,106115691282594),(1167,13208364209916567396422),(1168,140204712886460),(1169,136350247157824),(1170,563012082002829357),(1171,77077913186856835860447377),(1172,12950091770787864870978),(1173,594278926303732231058777817224),(1174,4686022494356415168604),(1175,210562987049040),(1176,9408924972110560198818),(1177,226505905651792),(1178,33249297426095927156465746),(1179,3514721),(1180,194068164886588),(1181,2398355985748044693540),(1182,1720444885033402462),(1183,114861087508177387602190381),(1184,115465033918161135642271766),(1185,15101296855),(1186,1720444885033402430),(1187,3579082725450198794288),(1188,140204713017532),(1189,1860056471401144342),(1190,1720444885033271361),(1191,3137857),(1192,572010484829003824),(1193,38388006967746290789105712),(1194,945894393560867997995703517246),(1195,869296994543542434),(1196,136905774579798),(1197,14130714927699797540944),(1198,3023207),(1199,2515281262251981704483690611187718),(1200,139104060145843),(1201,170978420703280),(1202,262470492037476332793191841836),(1203,3137879),(1204,1148541612990840974),(1205,13134550210371207331845),(1206,1612349146651205719),(1207,1148555360442638431),(1208,14093884491596093440062),(1209,139102718148765),(1210,3416373),(1211,623994625845600194305648066696),(1212,4685981958110806671377),(1213,4685968442362645954608),(1214,74357719601440902302277839),(1215,9335052421375286984858),(1216,9335065933273479381197),(1217,140204712927420),(1218,1139548159779184797),(1219,103374632023873477340020758),(1220,572019281996030039),(1221,227052506890262),(1222,3121509),(1223,14020097521897922011165),(1224,990912327162527901),(1225,3121463),(1226,1396185707835703334),(1227,226503757905980),(1228,136903761657942),(1229,4612235508163824566332),(1230,9076816018191838306482),(1231,2271904730338006202848682145497134),(1232,140204712886381),(1233,1139531666500911292),(1234,3449161),(1235,2892105),(1236,3837359667078345834504),(1237,3837359668177857462280),(1238,1148557009711120606),(1239,3137847),(1240,4686022490508124414017),(1241,1139514621721690274),(1242,4612235510914550038588),(1243,4612235510914415722556),(1244,169328817643556),(1245,11990861078954968186946),(1246,13134635782615975370788),(1247,124834577955048839111696463),(1248,139102919516317),(1249,175930383802416),(1250,108210298332288151586324518),(1251,170428463489062),(1252,4686022487209388245054),(1253,188572754493532),(1254,3579091739247999860806),(1255,1396185707835727910),(1256,1711437685778513980),(1257,193521630584926),(1258,4612172460519632535612),(1259,4612235519711112863836),(1260,1135039063399170237),(1261,16644276277),(1262,117661570228358),(1263,136903560536150),(1264,193521630584924),(1265,209464549187676),(1266,72846562326915467196104877),(1267,572025876515299366),(1268,1612345298226176038),(1269,990895282651799692),(1270,37783101282018770190213128),(1271,1585329197751713809),(1272,14497276100),(1273,1441220604597764125),(1274,1148555905367113890),(1275,3468379744108309430294),(1276,423386198426689574),(1277,14020088513050473963612),(1278,990895283725639825),(1279,175933739753537),(1280,8117454704923626414213),(1281,14020088513050473668653),(1282,1441220604597878837),(1283,572019281995890755),(1284,4686036006802551218229),(1285,1108009218291196054),(1286,1121521662883037248),(1287,14020088513049064480837),(1288,1441220604597878813),(1289,1040433780048076967),(1290,8117414171977224265868),(1291,136902151143476),(1292,136901277777972),(1293,3023129),(1294,131952670416977),(1295,12101573076292473503812),(1296,7708197100478707265419444872773700),(1297,1139536065151566017),(1298,851279847053607069),(1299,3023201),(1300,34156139369260889183748144),(1301,1589827848435712068),(1302,3837359667078345834564),(1303,9224371956933029675165),(1304,140202498285725),(1305,1144051205892194356),(1306,32644834507279763107266628),(1307,7674638254518985392264),(1308,571992890159792166),(1309,468418346409443336),(1310,508942496181698577),(1311,11275468809),(1312,9335097462319832473764),(1313,3210102802481169088534),(1314,391858252256026662),(1315,136903559659584),(1316,2629913),(1317,963856642323177606),(1318,139104932896993),(1319,1148557009711120574),(1320,226506979418206),(1321,1540300897656692758),(1322,95668787273862),(1323,1044961022799282309),(1324,572025878327337020),(1325,990898033511342220),(1326,74357719601440902302318798),(1327,990895282853224595),(1328,62870636653085369849487502),(1329,228702781161532),(1330,8117414164280642871429),(1331,3579091736498750930966),(1332,125908847100037),(1333,1144031964371361887),(1334,1148553160883421371),(1335,14020088513050473570349),(1336,235851754471441),(1337,311992929939422362203222278210),(1338,9298023808193998979227),(1339,3579082725450198777904),(1340,136904231526496),(1341,1085498367650930864),(1342,124825649627337670324174870),(1343,12101573076290661130248),(1344,7674638264415596716168),(1345,1139532215585505332),(1346,314470926191642825358326612016),(1347,3137895),(1348,1121523316177813670),(1349,8117414164280642871441),(1350,631419243840446821342454792354),(1351,1607853794636169276),(1352,74357239914028594649227462),(1353,869298643609600157),(1354,1148555360443572414),(1355,170430141284371),(1356,32644834507279762436161544),(1357,162182394519558),(1358,9076843046387409543207),(1359,279807698323500495343442067494),(1360,13208422760010325221414),(1361,8302007725051778171037),(1362,14020088513050473963580),(1363,13171538280711226884156),(1364,107598382910851809831845897),(1365,76472675441738631538278557),(1366,1139548160853319868),(1367,1080981565830127687),(1368,3579091739247999860758),(1369,309521886228293921513503588400),(1370,1148553160883462334),(1371,12101573076290526912520),(1372,1085495069048594558),(1373,314474553079800153584981114928),(1374,9298023808193663434908),(1375,1148555360443285615),(1376,20804255763),(1377,314473646274736963223181312038),(1378,1585336894333083677),(1379,72846082459336082153635976),(1380,1148555359436914878),(1381,8781650092566125265041),(1382,9408924972108614082722),(1383,1139516821281816738),(1384,9076870068535266418886),(1385,1544791852162007047),(1386,70126147164342885991891080),(1387,77078097884006443725979810),(1388,11438129878859730870294),(1389,1130533264211607716),(1390,9408947485157673500834),(1391,9408956492909435797708),(1392,12618969118932505968662),(1393,9335043392732535292066),(1394,2435204420304654876676),(1395,108313439338637),(1396,981897982156111924),(1397,9408947481861890392262),(1398,139654688415870),(1399,9335174030110769250472),(1400,222655534047238),(1401,1909596069181636702),(1402,2892049),(1403,981897982156210240),(1404,1720545490481061935),(1405,1148524020469465245),(1406,53199119357155448965939336),(1407,980486596373007170792585642030),(1408,62871706577752443885592712),(1409,208924121587772),(1410,14020097521898996146236),(1411,8412706204990915739805),(1412,208915598762076),(1413,1711436584052031547),(1414,136353871487108),(1415,1720444884831576111),(1416,1720444882952527919),(1417,292768064666484758),(1418,170427591024662),(1419,114859759342597481028878381),(1420,14020088501504192159789),(1421,1711436584052072507),(1422,13208337187768711766095),(1423,13134568226422474448964),(1424,980554901272097694702830632989),(1425,2515281262251981704483690610999300),(1426,1139531664621740196),(1427,188022797295635),(1428,14765711556),(1429,175934544551998),(1430,175934679785537),(1431,68010268698602297288294545),(1432,139101979844796),(1433,1441221708136063035),(1434,940942028867007175288410374204),(1435,2435204420304990420996),(1436,108312969494662),(1437,1477237858892283921),(1438,139103120875677),(1439,14093884496543492988990),(1440,1720444884026376251),(1441,4611978786491584626710),(1442,136904768717016),(1443,1148557009375109293),(1444,8892262985418631422092),(1445,1085494518219399313),(1446,77078097884006443927224477),(1447,2271899778577775274351287710793772),(1448,277332120402588641210264829996),(1449,981902380337037398),(1450,3837359668177857445896),(1451,9408947493957323702462),(1452,1116978477883990077),(1453,1108007568553853078),(1454,14765711429),(1455,66498852647183993585401864),(1456,468418346275225608),(1457,3837359653880313552904),(1458,140203706269889),(1459,1477237859160735749),(1460,1860056473280430142),(1461,2535581006341135292622127065735221),(1462,1085473625820594321),(1463,1148557009912447183),(1464,125358822801540),(1465,1860038328989302806),(1466,188022327394323),(1467,76473450452699253461885090),(1468,188023401275411),(1469,76473782548131927001776290),(1470,4686035998008270356540),(1471,1026940575633998021),(1472,1026940576305135822),(1473,4612194980717128286268),(1474,77078097870501145153880262),(1476,197366498344998),(1477,9408947495606255190178),(1478,631423777865780786454074769565),(1479,4612235510912603635741),(1480,4612235516959917588540),(1481,122408425186410819356295234),(1482,119688342092277903713206338),(1483,16711909591),(1484,72845344589573134576918664),(1485,1860043276791988246),(1486,1585335794821480477),(1487,14647012053542475210756),(1488,4685765761686911189014),(1489,1711436585126035547),(1490,74357498236005667501834374),(1491,77078245493997728710770894),(1492,1144052860663341242),(1493,13208364209916567371863),(1494,631423777865852867689424634001),(1495,8117490733720645378193),(1496,20937876497285489741964483696322510914),(1497,140204713058509),(1498,7674638264415596716172),(1499,9335043388883439165585),(1500,6493974569610130817159),(1501,140204444549336),(1502,18790662151),(1503,13134644787616005505101),(1504,130307430326404),(1505,77078171576397250046582941),(1506,108211847831768195333365839),(1507,1396172513696170031),(1508,3456759802611396243640586916811338986385719300),(1509,51509735027119074660946957828498800644),(1510,792315781208054506148671496198),(1511,1441187618913361937),(1512,15385147558008279416877),(1513,13208337187768711503919),(1514,1148554809681158351),(1515,14020088513050138124341),(1516,131407076188294),(1517,131407277514886),(1518,1585329197751713884),(1519,193520556818449),(1520,9076798002144061571207),(1521,1540353673946349638),(1522,9335083949321390588110),(1523,1139548160853319900),(1524,626473226597632970022517833925),(1525,7708197100478707247403394881036341),(1526,77078245480483081000902790),(1527,1540298698834763798),(1528,7010550965915685666961),(1529,111225344855152483302383633),(1530,1139543211641315501),(1531,1612350795918622799),(1532,34156213156237184021954608),(1533,1049447026616762533),(1534,77077913146324988097437841),(1535,37782510954696409709248534),(1536,756683909819277361),(1537,14765744324),(1538,8892375604550803300525),(1539,1085497268072390820),(1540,1121526065091354820),(1541,1108004270018969750),(1542,1540287703718486038),(1543,140204712624285),(1544,140204712665245),(1545,1121527164602982497),(1546,6936846556150277352341345514569732),(1547,272378244514564324466885181462),(1548,14906410425567597305916),(1549,1148557009912316094),(1550,1477242807164370961),(1551,4685981958660562739208),(1552,314470925970277389025893597192),(1553,139104060448956),(1554,262470492037476332793661743148),(1555,1477242807164387345),(1556,13134590746619634556964),(1557,3579091739248268337174),(1558,563003285842878486),(1559,563012082338471996),(1560,14020966716625669070893),(1561,75264155684703894609617030),(1562,188022327492678),(1563,1148541614803255456),(1564,9408911461862038323398),(1565,9224480049372071608498),(1566,14765719699),(1567,1396185707835703318),(1568,572010484829044801),(1569,9076798003793396162695),(1570,71939646596776409890603142),(1571,12655038445049581412374),(1572,311992929976338370547801489474),(1573,9408924972660920205478),(1574,1139543212178546904),(1575,314468809833471633322033012780),(1576,1396185707835727894),(1577,136905708339425),(1578,140203907596463),(1579,77077876437481676621480086),(1580,1085491220154384529),(1581,8302034753246813757597),(1582,1148557009912389839),(1583,1148555360108077278),(1584,8892402627796425613481),(1585,1148548761964372158),(1586,1148550411231813822),(1587,8892402629995650343087),(1588,1540287703248683030),(1589,139104060186781),(1590,139104999710877),(1591,140203706294462),(1592,140203907473598),(1593,1139548160517439645),(1594,9408979014204631015586),(1595,1148557009711145135),(1596,8302034751047723122833),(1597,1603343596529541197),(1598,9076770979996205965462),(1599,3800484190578643615766),(1600,1396185709312221237),(1601,71335183677961894102401192),(1602,123709555318980),(1603,1013430876934635615),(1604,136905372786904),(1605,170430141087763),(1606,136904701681880),(1607,136904097587335),(1608,227055460081726),(1609,9335178522162974015650),(1610,136904768684247),(1611,9076838537839242788999),(1612,136904768757975),(1613,9335137996365948010660),(1614,71637304344289428509073540),(1615,1013431976714764445),(1616,1040457421158785193),(1617,1139542661952045109),(1618,131956831748201),(1619,18790662161),(1620,9408852908469007302810),(1621,140201759989950),(1622,15237582618118167650308),(1623,14094852773212156780609),(1624,65894242622850078675615876),(1625,1148555359436914863),(1626,7708197100478707265419444872511524),(1627,9408965510005369086171),(1628,4612235510914549817373),(1629,4169432588352093732872),(1630,1085493417432424617),(1631,9335097462319832539309),(1632,1148550410023567522),(1633,140200484135007),(1634,572024229797994543),(1635,1400689311288770625),(1636,14093884498193632993367),(1637,193520556802065),(1638,609138741206458775317888958598),(1639,74357498236005668575559814),(1640,1013430876934627488),(1641,16846127300),(1642,1076480171736342663),(1643,8560320698774741164228),(1644,1148554810352263394),(1645,131957302001805),(1646,1121523865665372376),(1647,139104932921569),(1648,8892344075503711551645),(1649,106394364528715161852977246),(1650,139103053660328),(1651,136905372655785),(1652,1585320401255948368),(1653,14497235013),(1654,13577312602188096593959),(1655,38387896287281850679541840),(1656,5172611206156221633643797888123037),(1657,1720444884026613847),(1658,2576128491667288936085707345477676),(1659,15235514564),(1660,193520556818509),(1661,2150175605558518084890695901233196),(1662,3969679664935341329451999059053977205614166060),(1663,1010265461440143036158426333250),(1664,30830043577577798159613956),(1665,262463237486299344951694114820),(1666,5152328797761643523430703074508974),(1667,210560839303228),(1668,1148557009912447198),(1669,13577312605488242499632),(1670,136905774579814),(1671,1008926177124515936),(1672,262470492037476332790507159556),(1673,7121298999746992775313),(1674,1067474069577007261),(1675,1477237857079853061),(1676,8560329705974398263431),(1677,119687567288493311217205314),(1678,170430141284405),(1679,1148550411634647206),(1680,9076870068535266394247),(1681,14093884498193834369086),(1682,1148550411231920273),(1683,75566940541927565508903058),(1684,1121522765952377038),(1685,309519165997544756919495245870),(1686,33249297426088229769560086),(1687,1148555360645005502),(1688,572017632325853249),(1689,311994441502579288907440308268),(1690,12101532543345400348740),(1691,1148555359906750654),(1692,227055460081702),(1693,14020088513049668362285),(1694,15385134050510213890067),(1695,126045163959114853190877234),(1696,279808000370424893023302664236),(1697,4685909891719535009814),(1698,12618969110135272095766),(1699,124826276857169123924959294),(1700,2150158270771006118245676999983148),(1701,160532187676709),(1702,1657456611449176144),(1703,15089914069593136472110),(1704,15237582618667923464254),(1705,38388006967746290856239157),(1706,4686036001307006525505),(1707,38388006954236044213231703),(1708,12987079847173117673559),(1709,108505778346419773397311553),(1710,2535605765745535260714062871642156),(1711,111225344864161882050191429),(1712,279807395833728110513388732462),(1713,572025878461734977),(1714,1720444884832075841),(1715,111225344855152482161532945),(1716,3657466509564609364549745593785629328673931268),(1717,66497561474192870334038068),(1718,123315119627687931564097602),(1719,1148550411634647238),(1720,1396145024831709222),(1721,9335137994716076425385),(1722,1148557008704356527),(1723,1085497268072390852),(1724,1819512527936544812),(1725,2150173131189928839054456693186604),(1726,1135026966690889852),(1727,140204712566941),(1728,1148544363783618662),(1729,4649875532691232542928384145858649373337337902),(1730,1139543209829220509),(1731,77078356138423477673042082),(1732,140200551743650),(1733,7231862353554427674757),(1734,14020088505352482988085),(1735,1387176309222187044),(1736,63638818702590945100217602004863827974),(1737,14905446628856040955950),(1738,756690507694350397),(1739,114859316620739711664037924),(1740,188022327492615),(1741,20771337592410081520240230993746051116),(1742,8377266582827395804328259190513686),(1743,107599010140684363212816420),(1744,6494042131851214160008),(1745,1085469776657326242),(1746,34730280319139297086324912641604296846),(1747,140203907473601),(1748,9408965512753544028359),(1749,13208945174268498190406),(1750,1148540514217754688),(1751,981897982155915292),(1752,9408699769036695945373),(1753,1148541065248735328),(1754,11363649248705133297709),(1755,1324114369768120326),(1756,1396277519539953683),(1757,12101532537847171039300),(1758,14093884496544566591535),(1759,8892344075504718569632),(1760,945897415875457571913424764975),(1761,1013415480079679516),(1762,1139533865859792992),(1763,75264155684703894810968198),(1764,628947897750361596845895303334),(1765,13614260143428863828028),(1766,16644177929),(1767,74357830281905344559308966),(1768,1117016417277452433),(1769,111527465611576749402406934),(1770,136354543165644),(1771,77078356133923176916418720),(1772,140204377366732),(1773,1139536611148849264),(1774,9335083946569658286237),(1775,9150598491436335333533),(1776,9408961000907847622825),(1777,8296391996328656499407974377340932),(1778,188023401275474),(1779,3023169),(1780,9408979020254293754028),(1781,227054990278726),(1782,1148555360443572287),(1783,111225344864161882049978405),(1784,11474370266987869544486),(1785,1126035161941237938),(1786,3813863041891659549596842109608083235472121878),(1787,4169428084752130891798),(1788,172884213794315999365151217887529065201710),(1789,5050929127934815293999836757803145),(1790,202864257908784),(1791,1148555360644874433),(1792,14093884496541143916583),(1793,61146779975913701523868611845883478020),(1794,175929444278319),(1795,1148555360443424943),(1796,9335137989765186732189),(1797,30830043577577798159638532),(1798,631425893818114609917518667938),(1799,9408979025201693687970),(1800,1148554259522642124),(1801,136904701575337),(1802,5132071149981424160061994871103650),(1803,5172640921854877454336033135673366),(1804,16644571189),(1805,16643530805),(1806,1044962114592628775),(1807,13208440776058035019863),(1808,314470019275912684101796749334),(1809,9408915964910768808070),(1810,5172633493308612027649046307143830),(1811,76171182140351090248646813),(1812,53171412006152339592386521244270764078),(1813,1121519463859748928),(1814,51510140682745135012031167555195731990),(1815,74962293160181413904482461),(1816,8892344074404938490016),(1817,1148541614803320989),(1818,990912325283455116),(1819,89162190343223924555874370),(1820,1121523865060966526),(1821,13245334264205454065726),(1822,1441214007528112145),(1823,7674777876553801015432),(1824,12138466567739165966416),(1825,15680241428791619616816),(1826,140204712976559),(1827,1139548156356477085),(1828,34156213174255431157792848),(1829,1148557009710866622),(1830,7121289985950399873184),(1831,1080990367291875392),(1832,136355549839465),(1833,347128062080518212994444297075377734754466),(1834,9335137996364538552496),(1835,1126035160598937763),(1836,9408956501705730130095),(1837,1585329197751574557),(1838,42374274412031141592333892354777186460),(1839,810742502202318983),(1841,77078356160951372085706926),(1842,1139548160047816861),(1843,75868803088981791333515432),(1844,11275567157),(1845,1139547611097506017),(1846,59157582676319694354885823030234365956),(1847,122113314206249757130080309),(1848,9335083949318437355677),(1849,1148544913472381135),(1850,77078356138423477672886429),(1851,77078356138425126940483746),(1852,154484739457046),(1853,1148557009912471759),(1854,8302034753246746378385),(1855,3023159),(1856,423386198091218992),(1857,1896242498112765959),(1858,176477454909447),(1859,15089945617330784911409),(1860,33551454927356013437829124),(1861,124809201172684),(1862,139103456428220),(1863,1463728157374275628),(1864,1441187619047596049),(1865,8191286718314249896081),(1866,62568921720526574835605640),(1867,1139536614974398628),(1868,139104865722574),(1869,860289795288826018),(1870,4549872033103966266778950729452905511210565698),(1871,71939646596769812619509894),(1872,1121531562649460905),(1873,1085491219751624864),(1874,139103053660188),(1875,1148557007965905058),(1876,1044962122512277637),(1877,9335178522163913728188),(1878,16712130780),(1879,125358352932996),(1880,63477573957288180182837350397078986774),(1881,15238055566999756218455),(1882,9335174030110903541857),(1883,1400689311288639550),(1884,139647641436169),(1885,1139543212245655721),(1886,551308944146944960352404977147522742009860),(1887,6308945927),(1888,3992298915592425017078105234542910230082142212),(1889,125908712800453),(1890,51510160965155645874642697679431630870),(1891,1026941675950948556),(1892,4685909891719199367190),(1893,1823994134176800772),(1894,9335137989765656592546),(1895,8191250689517230932103),(1896,193520556679197),(1897,1787965337896009732),(1898,108203030288100962368938063),(1899,7748786679091591283086777245089855),(1900,123314344747334449559617602),(1901,14906410425567597305885),(1902,6490650879657268016648745269075997),(1903,446468079780833630306850659425438015209538),(1904,446468079780833630306850686450884338565186),(1905,58492522465415955934092620724578033693),(1906,224854557499398),(1907,9335178500171599609884),(1908,227056064061459),(1909,1044961022799651021),(1910,123706333732873),(1911,123706333732928),(1912,32038969482772916761501702),(1913,562164749188525324883156363724867061825540),(1914,72241877799447149084442760),(1915,72544035543912610829885504),(1916,9371702656311170416727),(1918,1148557006153777205),(1919,33853833920188962826453008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c4d88c4717dd 0x31343c149b188f6 0xe561ca8825084a 0x14a4178822d0071) (w 0xe64128819072a 0xbc401c81db1031 0x339201cc395104a 0x391457141db98ba)) (q (w 0x1f6c41481db0ef6 0x76e1ca882505e2 0x1cac4748913195d 0x11ec41183bd0962) (w 0xe640c803903b6 0x20420edc2b71051 0x209401c82f1049a 0x1c141ca4039872a))) (q (q (w 0xe5641280398072 0x2b8e30a82bb0c91 0x35325c3c1290985 0x2eea626c8bb077a) (w 0x107c2094c5d8846 0x2f5c4284d4d87c2 0x16545684e459072 0x39861de8cee95a3)) (q (w 0x3bee2468451097d 0x2e0a597c497165d 0x50c6a04f01888e 0x1cf43a68c2912da) (w 0x183c20187150e32 0x153431686d30baa 0x1dfc39d8bbf062a 0xaf40b28ac29e07)))) (q (q (q (w 0x3c166f385be9587 0x3c1e09e813f0be9 0x151a14dc29b0c7d 0x140e20985f50a06) (w 0x26b231fc3a30b99 0x541954f098bfe 0x123c63c4f0b8732 0x11f42c2864a98f3)) (q (w 0x28c622c8a309e1b 0x30e269ac51f1a69 0x23e2787c59f0642 0x352788c5550a9a) (w 0xc7411c401f803e 0x9d467a4f1382ce 0x7c1674f158502 0x1b7447686831582))) (q (q (w 0x23c2584f178db2 0x324433f872b01aa 0x2e7c06a4f19818e 0x1a245608247003e) (w 0xd3c1dd87370d96 0x1a8c3548f1908f2 0xb6c140827503da 0x2e7e0638c2d05b2)) (q (w 0x3541dd80371a21 0x2b041238479003e 0x23b46488683126e 0x2e7c36c86dd0dc2) (w 0x1a8a1ddc0c7185a 0x29ca5cfcc311636 0x14942864d118852 0x347a78cc5f9099e))))) (q (q (q (q (w 0x385278dcd6f00a2 0x98c1554e158a56 0x3c7621e834e84c7 0x3c7e17b82f90825) (w 0x237a790c2510e0d 0x2da436c43b98772 0x2da629284e891bf 0x16ea0ecc31503b1)) (q (w 0x132c7814f239a82 0x25bc2024f038a3a 0x1aaa4b7c8e914fa 0x1d1c5df8c69085e) (w 0x19fc1c4873d11d2 0x238c06a8a3b0d02 0xc5428e84cb09de 0xd441b88d04885f))) (q (q (w 0x4ec09f85129a0b 0x3c9e296880e9e4b 0x1c1a794c52d0e0d 0x17dc7314f2b8a66) (w 0x1b4e3698d5c9cc7 0x3c1a603c563180d 0x4c6674d5d87c2 0x36ea667c13f0276)) (q (w 0xdb438f4dbb86d2 0x357630b8d5c9e5b 0x395a241c9290905 0x10ec31849298c3a) (w 0x135617e84d507ee 0x2ab26aec5ff1ab9 0x158c2754e578c2e 0x1d3a797c13f0272)))) (q (q (q (w 0xe6419546f98df2 0x4fc09c850a9e63 0x20242218a728a17 0x9bc3a38de912da) (w 0x2fe416e87610852 0x1f9c0c98d0b0b82 0x1c241de85b10ff6 0x1904009800d002e)) (q (w 0x35e437784868b83 0x20242218d9a890f 0x121c16c826f1bd2 0x25b44f084b10852) (w 0x1d843b58747126e 0x16c43fd87e70326 0x3400b8709077a 0x2522243c6410026))) (q (q (w 0x15344048e63165a 0x7cc0f784870b76 0xef42d881990b82 0x3400b87290e12) (w 0x344425844878026 0x24dc4b683b913c2 0x1b7c37087470ece 0x19042bb84870db2)) (q (w 0x16ac2d48351070a 0x14cc29687090e52 0x4c00680170326 0x16c43fd87e70332) (w 0x15f428c83bd0fb6 0x2fdc5438f0c8773 0x15de05c8bca890f 0x7cc2eb8ee30516)))))) (q (q (q (q (q (w 0x23ec43e8b411a46 0x1cc416d82d91582 0x1f9c36f86c70f2a 0x20122d4c2b70ff6) (w 0x35843fa84e70a66 0x4fc09c887d1682 0x17062a5857f0fce 0x10a4714824f0fbd)) (q (w 0x2784258880506da 0x1e643cb86e3126e 0x16a43b385bb0b82 0x1f6c15b87fb0fce) (w 0x16a628f83bd0afe 0x33ba2e0cdfd1a15 0x16a423e84870ba6 0xadc2bf85c103de))) (q (q (w 0x15e2243c51f077a 0x34242d4c4e70a16 0x4fc09c81930a66 0x5c00688788ed7) (w 0x147c70b4a878026 0xee40638ccf0e52 0x185c6848f0707b2 0xfe423d880d0bee)) (q (w 0x11cc009800d002e 0x1c9c6ae880c8773 0x3400b88050772 0x3439484870026) (w 0x143a243c013002e 0x4c00680171e52 0x3ca2596c13f0276 0x3446009800d002e)))) (q (q (q (w 0x185c5dd84091e0d 0x344479282690813 0x1c9c2fd8487165a 0x3400b85b10772) (w 0xee640281990026 0x333c79284091019 0x2cb42be8d110c96 0x357439344098bf2)) (q (w 0x185c78383d911ae 0x1ca44b8880d0bee 0x1cac47489130812 0x3400b83b90962) (w 0xee640283bd0026 0x5c204c24f0e0d 0x1f7c243c013001a 0x1cdc3718a0511af))) (q (q (w 0x2cb61dc8809100a 0x281436c88ed1a39 0x1c9a1dcc3b91012 0x10ec40283b9172e) (w 0x5c0068b2d13c2 0x10243ef43b98026 0x4c00b800d0772 0x3ca447243b9900a)) (q (w 0x1fe4009800d002e 0x371c3834b2d950e 0x3400b87f9165a 0x2a1c09f813b0026) (w 0x1b64774865e8ff3 0x28ec7148d1b00be 0x3c4c6168a671bee 0x1fec3f382b5018e))))) (q (q (q (q (w 0x9f46178315077a 0x398c404851f11ae 0xabc5438989101a 0x1fe427785b10772) (w 0xc341f947fb8332 0xd441d187db0ed6 0xf842528d290826 0x17ec15b880d0842)) (q (w 0x5c00687fb0e4e 0x16c41dc8a870026 0x10121dcc7f909de 0x9443ed476b8622) (w 0x20141dc87e30ff3 0x4e40c985a88773 0x1abc0fb45a9827e 0x3cac2d447fb8d3e))) (q (q (w 0x235e11d87de8b53 0x24a61ac83551251 0x2e8a543c2bb1681 0x258c1214b2d887a) (w 0x1ee423083f69683 0x124450547b9816e 0x9a65dd82689417 0x17e42928a890a1e)) (q (w 0x143c13485129747 0x66409f813b0b62 0xee43f884230bf2 0x4c00680171e52) (w 0x4c09d813f1866 0x18346e585bc827f 0x9a62a6851b0afe 0x4fc39487e71aa5)))) (q (q (q (w 0x3400b87f90e16 0x25bc7814c338026 0xf843f68315018e 0x146c13e87e71e0e) (w 0x20342fb813f0e52 0x343fc870b1866 0x1ee23f3c0170026 0x1e1439f8b1f05fa)) (q (w 0x10943f3860b154a 0x1ca428d83b90fe2 0x1c2c13e854d027e 0x4c00680170ff2) (w 0x5c40484870e72 0x235a09fc013001a 0x4e409e826f04fa 0x4fc2d487f48273))) (q (q (w 0x4c00680170b62 0x10945268782827f 0x1fc4526813e890f 0x4fc2d887830772) (w 0x4fe1dc87f1084a 0xb721dcc4510981 0x11844a145a983ea 0x1f9e0928c368f73)) (q (w 0x34009813f10f1 0x8c46cf413f802e 0x17ec21184128feb 0x58428b87288ff3) (w 0x30641408d788a2f 0x235e10e8b429013 0xbdc21085ff15d5 0xd741ab877305f2))))))) (q (q (q (q (q (q (w 0x2baa5a1c13f06a6 0x2bae2ff82f905ee 0x145a26bc32f09ad 0x25ec33989710afa) (w 0x244c09f82f705f6 0x145e15b82db0db2 0x91c06a801f1c15 0x244c34188fb1b7a)) (q (w 0x1b742eb822311da 0xadc16d8b410db2 0x90c02d8d028447 0x1b1406a801f1582) (w 0x108478f46738d06 0x25ee2fd813f08e6 0x15f4394852d0a19 0xbdc17d864b12e2))) (q (q (w 0x2f43394971827e 0x108c4e98d0e9867 0x24dc2fd8c330832 0x7bc4b887930f2e) (w 0x1c1c4bd851703e6 0xbac36b85fb056e 0xd4c1ab82f706ba 0x2d0c387813f05f2)) (q (w 0x2fdc4b2451790f2 0x14340f185ac92e3 0x10841f941e38a26 0x145c7908af692f7) (w 0xd4c1ae83570ee6 0x107c1f74517827e 0x2d0e2528dfe93a7 0x3e23fcc4910ff1)))) (q (q (q (w 0x11841f740f980da 0x10f423c89649867 0x50c6c74c378886 0xfd2681ca6f050a) (w 0xb4c3394d118876 0x23a43a38ec09abb 0x366e29981c09b1f 0x1c0c614822f0c59)) (q (w 0x387c3a4873d11e2 0x8be265854d0c1a 0x23c43b38d5f17d5 0x290c36186c70e7a) (w 0x8742be80c7048a 0x371c29681610a1a 0xd5c28b8b5305ee 0x1484204873906ba))) (q (q (w 0x18946cd87090a9a 0xbec09f82f506a6 0x290e128870b0b62 0x1ca40638b9b1e05) (w 0x2d4c17585f71486 0x1c241ae83570a2e 0xbd41a986251b36 0x9f42d882fb027e)) (q (w 0x102439c82510e16 0x1ca42fc8a429737 0x1c245cd870f045e 0xbec2d886251b36) (w 0xd5c28b8b5305ea 0x1ce409f835d06a6 0x11b41fa422f8812 0xbe417a80b71b5e))))) (q (q (q (q (w 0x1024117870d0e72 0x4fc1ae835306ae 0x343c21288dc845f 0x237621283f28e73) (w 0xfd402d843b1351 0x31c6fb834f059e 0x1b5c51a82ff0606 0xf6c1ee85d905d6)) (q (w 0x2d4c18a854d0a42 0x237468783bd0a2e 0x16c417d8d9b0e12 0xbd417c822f0e1a) (w 0x4fc1ae835306ae 0x91473f85ba9487 0x237468780c7077a 0x14b40b0850d0afa))) (q (q (w 0x290c39485f91b8e 0x366c38485210a9a 0xbd417d85b10e1a 0x145c5a982f905ee) (w 0x4fc1ae835306ae 0x762117c22f0bba 0x2e9c23988dd818e 0x16c44c4870f0c2e)) (q (w 0x102411782f10e52 0xd4c1ab851716a6 0x8bc39c813f06ba 0xd4c1ab82f506ba) (w 0x8be383813f05f2 0xfd228bc57f1755 0x20ec1ff473988c2 0x8bc43c4a4387b6)))) (q (q (q (w 0x187c7298c38845f 0x164c29585e90c3a 0x17542014b9b98be 0x2eae30e8df2974f) (w 0x7025f5c6e31799 0xde47554cd799ae 0x2cc32e43798bd2 0x2a5c68e8ae49a1f)) (q (w 0x23c46cb4d5f800a 0xac461b4d9792ea 0xb6425984b1039e 0x38dc5934c3785ba) (w 0x2fa43044d9b9b72 0x242c2f285eb06f6 0x1cea485c3f107ee 0x234a5f4c3151bd6))) (q (q (w 0x182c5c74a339466 0x36be22184b29b3f 0xc845684dcb876a 0x138627083f295a3) (w 0x17d2519ca331051 0xc41fb4ba99752 0x27c1cf80948063 0x1cb26fec1271be7)) (q (w 0x352705c9e11b2e 0x1ade06389b90d6e 0x35e270bc27d1275 0x2e9c31541f183e2) (w 0x7c0598bc89c3f 0x1b0c340878b1862 0x365c15a86710db6 0x235413e8e171372)))))) (q (q (q (q (q (w 0x50443f88c712e6 0xfc421d80c7043a 0x2dc3eb4e298bca 0x944302885b1c52) (w 0x30a2714c9591a1a 0x24dc5e2858f15fe 0x1af43a38a7d0e82 0x26e415886b50d76)) (q (w 0x197c6c9875d0f9e 0x31fc78981650cca 0x31c10e851d0996 0x155c7214aff862a) (w 0x30640f98d1b0dbe 0x26e22abc3bd03b2 0x38de0638a7d0d6a 0x390e23c83af14cd))) (q (q (w 0x235402d827d0d6d 0x17243ab85630cba 0x233c43f857d0b1e 0x59c73c80d48cbb) (w 0x2b446a475780b6 0x2b6406843b0886 0x12cc39b86711371 0xcec5338d1b015a)) (q (w 0x19746c98e370d6e 0x390c4638aff115a 0x1d5c32f8665062a 0x233c43f821d018e) (w 0x1d340e88500815b 0x9243638b410bb2 0x31c0b28bc7056a 0x147c2ab8d788493)))) (q (q (q (w 0x9246c980ad0f9e 0xc543ab86650cbe 0x31c10e887f118e 0x1ad4680898a815b) (w 0x1adc4dc82b500b6 0xbc446a827d1c2e 0x216c06380ad1172 0x228c128817f1126)) (q (w 0x1f5c0c08c5311ca 0x87405980b70172 0x8b40a0887f1c52 0x23b436a890c815b) (w 0x2a92280c2850cfe 0x19c43c382330bae 0x153461487450e82 0x19761f0897a8aaf))) (q (q (w 0x20a236ac0b31a01 0x2b64698a33015a 0x1314228845d1e15 0xe84761487f8982) (w 0xf8420a84190862 0xe9c209497b8c02 0x352519c6010a1a 0x3a57fc05b007e)) (q (w 0x2a425a0c46b08b2 0x38c2548c6010642 0x15543184c2988ba 0x15c0fc42898512) (w 0x1a7c33286af018a 0xb7416c81cf0d4e 0x3ec53a810280af 0xd8e1b1830494eb))))) (q (q (q (q (w 0x23943c1c5350f05 0x956511825504a6 0x3b0a511c4cf16d1 0x11641f84b69893a) (w 0x38c61858d8a9c53 0x133c68681731e31 0x2b9c1c084ec82e7 0xd64238407780ee)) (q (w 0x11ec5be4e3786a2 0xe6c1b98ae896fb 0x2a742024e538862 0x2a7606388e91a72) (w 0x203a642c3071909 0xf1c5744e798a66 0x175c5894e7f879a 0x20da760cb911d57))) (q (q (w 0x356c4014ee99e4e 0x210a781c8371ab7 0x13e650c82b709f2 0x306c419847303b1) (w 0x20ac15b88430efa 0xabc27c883d142e 0x31c42084ef09a6 0x6445958de889f3)) (q (w 0x1b640b28bcd1dce 0x1e744b782391e26 0x20e441684f9018e 0x210430b85f70b62) (w 0x13e626984ef0a36 0x210427c82f1106d 0x278477081d889f3 0x14cc6298833077a)))) (q (q (q (w 0x25bc40786f10e56 0x20e4416879d0a3e 0x31c41b88350bee 0x210430b84f905e2) (w 0x1df673c88e489f3 0x99463e80cd0455 0x11a422b85f515d2 0x94c29683f10a8e)) (q (w 0x210447286170bee 0x9963be83e10842 0x2ba447383210a71 0xb7c3bd880b08ae) (w 0x99412881970586 0x108442088e50fbe 0xfc20cbc77d07c2 0x392c24d8ae908d2))) (q (q (w 0x10841f081971836 0x305a0cbc8410bee 0x1e74265851d018e 0x11cc2be82f1106e) (w 0x21042fb8c1b149e 0x99641a81971062 0x1d3a29cc7df1d4d 0x16644b6883d0cde)) (q (w 0x2a0c2538d090afa 0xbc441b85390876 0x65c41884251066 0x14e613288351082) (w 0x20c412884f91055 0x166441e880f032e 0x2a0c5b788411506 0x14d401c466f9082)))))))) (q (q (q (q (q (q (q (w 0xb0c41584f9107a 0x14e45dd866f0ef6 0x20c442087df04ca 0x13e450c4039832e) (w 0xe426986411ad6 0x2ab2132c1971062 0x13e441e852f1cba 0x2a0c7258c751056)) (q (w 0x17dc3ef826508da 0x65c41888410c2e 0x7940d040398072 0x99608584c4832f) (w 0x20aa27cc9370e85 0xbc441b82511362 0xe44218841101e 0x19be29a8c948a73))) (q (q (w 0x7bc02d8beb0e6d 0x88c51d89e10f7a 0xc3c1f8843b08da 0x11cc3ba8413017a) (w 0x210441c882d10ca 0x10842fd80391086 0xef429c883107c2 0x13bc01c88430f86)) (q (w 0x20ac337883d0a3e 0x14e4418842104a2 0x210c128882b056e 0xadc42142238072) (w 0x1d0e5a485ae8cdf 0x23923bec3cf1ca9 0x88c41b87c38a5a 0x3c7a111c5391062)))) (q (q (q (w 0x105620a80cf019a 0x108429cc3e112e5 0x1b2c3a589c49433 0x88e111880e938b) (w 0x2a0e1e283cb15d1 0x210412ac42304a9 0x2ab626982231066 0x20f43bc8c870dfd)) (q (w 0x117c7568c530a6a 0x203c5568831084a 0x210401c884309a6 0x25e2556c2231066) (w 0xb9c3d0882b03ea 0x1ffc25e84c11cfe 0x137c41e86ff08e6 0x20c4212845f1cd6))) (q (q (w 0x20cc42080391086 0xe655688350446 0x108c26fce790c11 0x2ab441a80390bf6) (w 0x131a01cc2231066 0x3c9c2054aad8252 0x20dc17888310846 0x210411188330072)) (q (w 0x131c2448e7e8073 0x119457442238982 0x4a4111845518f2 0x1fa433589f28447) (w 0xbf461944658f7a 0x1cf44f98b1f0f7a 0x1db43b183e10dc6 0xe42a6878f03ea))))) (q (q (q (q (w 0x2b6405e89108cd7 0x1b6442188ed0922 0xfe423289f304d2 0x11963f487bd0a9a) (w 0x2fdc5df86d31549 0x1b6c3a3873d11e2 0x1b4e265854d0db2 0x3bc54a861d1cfd)) (q (w 0xb6415782b71086 0x11940f981ef0da6 0x19ac3d082230fd2 0x20b4407852d106e) (w 0x20ac01c85fb1072 0x17ec26f88e5106a 0x88e29a8c9881df 0x3be077883d04a6))) (q (q (w 0x2f6c3fc4465942e 0x119226fc5eb10da 0x14bc5dd44658a32 0x1b4e29a880e8cd7) (w 0x17442e781c5032d 0x135c48f419784be 0x1dfc3c287470e7e 0x146c58f44d78996)) (q (w 0x285c41f47f98a9a 0x17dc55a817c9223 0x285e2528b4c923f 0x191c3cc89c50f25) (w 0xa642cb8660938b 0x1ddc46d4ab59526 0x2c7e23d80c70eef 0x80e1018acf16ed)))) (q (q (q (w 0x10cc4bd80a90be9 0x18041f083f107e6 0x180456840a9899e 0x3b0c2b28d7692f7) (w 0xf9c621832a95a3 0x17c02d865e9657 0x35bc78d89dc96df 0x30ce47e88e696ef)) (q (w 0x20d4290854d1565 0x7d44bc8837191a 0x2a0c73f883d0f42 0x183425c843b075a) (w 0x20fc01c89111056 0x14640774ab388a2 0x20c42fd860901df 0x12e4488883f1566))) (q (q (w 0x31e622888329567 0x1e8415780c71479 0x2a0c73f8cab107a 0x20ac1b98c7915d2) (w 0x20cc55988431222 0xe741cc8c329507 0x19345ed8bba9867 0x2ba42198c4307ce)) (q (w 0x17dc54188311866 0x20cc25c8ab31086 0x12e641f83731ca6 0x11643f489390965) (w 0x17dc32882af0876 0x12e41d68e530866 0x2444415883f0072 0x17242be8d648867)))))) (q (q (q (q (q (w 0x210c3068535042e 0x18ac2a5880f0072 0x1cb439588f11226 0xeb425983d307aa) (w 0xd6425483730876 0xe421988430c1a 0x20fc488882b0972 0x17401180908867)) (q (w 0x17623d8d628047 0x17ec21083e10825 0x16c1578d5e8123 0x210c06a801f1956) (w 0x11c40738caf018e 0x23a439b86890d96 0x10ec259872b1226 0xe640488831075a))) (q (q (w 0x24444158e5315d2 0xdcc25c84a90866 0x10ce41f80390c4a 0x24225cc11b0229) (w 0x24046b24a838732 0x2ace25288429203 0x3c22621c2191a25 0x25ea63cc5990942)) (q (w 0x3b5c324497b8a46 0x133c2938d188c93 0x131421984c0990f 0x119623288e48867) (w 0x14cc2968f031069 0x239401c883d101e 0x24418789111056 0x239264ac8e50da6)))) (q (q (q (w 0x183473046d38da6 0x1b4c41e8ee90072 0x11944198c9508e6 0x38dc694446591ca) (w 0x325621d8a588da7 0x28ba64cc4290905 0x119441f4a2f88b2 0x344e22c8e3488cb)) (q (w 0x26a590cb951641 0x2a4c50a409b80fa 0x20fa100c20110e2 0x28ea232c4650842) (w 0x187421b4a1580c2 0x35de1858b289ad7 0x37a630b8e0d0ca1 0x383621d8b97107d))) (q (q (w 0x1c0221ac0cf0869 0x3bc62e4e3596de 0x20d44eb883c81df 0x182c12985330a6a) (w 0x275e01c8bdb0c9a 0x119442185ff0c11 0x3bc41989d70842 0x24442108091191e)) (q (w 0x119442185ff107e 0x23c459a44659c1a 0x7942d649d78e7a 0xacc1b686ce966b) (w 0x191c316862f0902 0x244c3c58cf3127a 0xace30686b50ce2 0x26fa679c0b91a1d))))) (q (q (q (q (w 0x6e474d49bf88f6 0x2dc3e241b984be 0x1aaa687c83104bf 0x295c17a46ab89de) (w 0x8bc3884e3789d2 0x56e71b815b0e23 0x2092400c13f1001 0x5271bc5270a4a)) (q (w 0x13925d5c59f1756 0x32745114e539d86 0x14942678ec31ca6 0x114422e834a993b) (w 0x73c1b389649cab 0x2c6c16e82d90c62 0x15d414d4c319862 0x5ce29281728537))) (q (q (w 0x282a2bac3d1170d 0x10f467d4a0b8bfe 0x2e1e67c84af0962 0x91267dcdcb12c9) (w 0x18b26dbc2431b6e 0x397614082d70356 0x398646d81d71279 0x39ae228845d0ee5)) (q (w 0x376a73cc0dd0229 0x1fdc400413f827e 0x2ae655c88008fef 0x37126edcf2f1001) (w 0x149c7544dc588be 0x36ce24c8db29d37 0x39ca0b9c4ef02e5 0x12846194e73892a)))) (q (q (q (w 0x28be1f18a2e9867 0xd02504ca091aa5 0x178470a413f827e 0x28ce1908a328683) (w 0x145a20ac6010829 0x6e40cb45178a3e 0x6e61cd8a82832f 0x315a541c53d16a1)) (q (w 0x16247104b519002 0x351e28f8d4698af 0x34125d1c4cf1745 0xc447214d0586f6) (w 0x80609382009aa7 0x30823d3c4070f4d 0x147426b4c218a3e 0xe7e1cf8da489af))) (q (q (w 0x2e7a3abc0c30ead 0x101c7364b9f9612 0x36962908e9c880f 0x29d2584cb091861) (w 0x3912618c4cd1a2a 0x187465b4e158a76 0x2f3e1408bce996f 0x36c710c00f0e21)) (q (w 0x11fc3244e4381be 0x35b66b6875f069e 0x18ba55ec1911579 0x2ac2722c60f0852) (w 0x69426c4e6d818e 0x27ee30689fa9d3b 0x96612d82590485 0x96e23084251c65))))))) (q (q (q (q (q (q (w 0x2f8207fc06d01fd 0x3592753c5ff0922 0x35ea683c2b71a0e 0x30d468e8401071a) (w 0x35ee06388ed11d2 0xd8e1a283630685 0x22421dcc48d0771 0x261a754cc810926)) (q (w 0xadc364866908e6 0x261e4208ea9018e 0x992754cc330989 0x2f6c6be86531866) (w 0x1dd4647845d08a2 0x12442118b970122 0x94442c426598ba 0xd3c78982ce9867))) (q (q (w 0xadc2b58d2c98bb 0x1b2c3ca89008ad7 0x240615b87510e9a 0x2f423087711625) (w 0x124c10e8775172e 0x235415b824f1082 0x209c128885904ca 0x34b60fa89c284cb)) (q (w 0xf341e388ff1af9 0x11840948425097e 0x94442c8b130ee2 0x31c1278841043a) (w 0x1ecc41382651122 0x320447686d91a5a 0x224412789871082 0x94442c82b704ca)))) (q (q (q (w 0x96c3ea4771904e 0x21043b888d5016e 0x327a3b8c827049e 0x2dc3ea88ff88c2) (w 0x10945dd88d5130e 0x93c420825110b2 0x233429a82651122 0xe2132c8270ee2)) (q (w 0x115421c4771849a 0x133c1fe443981be 0x14945d243fd8a4e 0x26fa22ac5ef0bca) (w 0x149e33f86890e6e 0x2f22420c9dd1749 0x164c48f4987978e 0x187424f8650937f))) (q (q (w 0x327e2368b289793 0x36ba756c2b105b1 0x11e423a834f1102 0xe042bd485390a6) (w 0x11ec73041c7838e 0x36be0fa89f29103 0x398613a82211625 0x3b5e49b8f1710a5)) (q (w 0xb6c36086e102c6 0x1b820b1c0c703de 0x1cba76bc0c71dae 0x222c35488530ce6) (w 0x20ac0b180c71cc2 0x20e441680391222 0x1b747418ed69dc3 0x20b441c8ee10db2))))) (q (q (q (q (w 0x3a12741c0c70072 0xc05d4e85818e 0xa0c0c7867d0002 0x222c16d82d903de) (w 0x63e0638e611d0a 0x1a6c0b484ef0f39 0x17740f784030d46 0x91c121888b05b6)) (q (w 0x1a1c47688e90dc2 0x20ac73088390cfe 0x5a2770c0391222 0x7bc351869b062a) (w 0x1b644768d5e9dcf 0x7c7308ee705b6 0x31c41c818f1dc2 0x244441582810506))) (q (q (w 0x23a46a24ee78072 0x1c6c54b4d4591da 0x1a6c32f816916f2 0x1b6416d81ef0d46) (w 0x39844168ee71a8a 0x20e40c78ee1003e 0x24444158281018e 0xf8c73f41698072)) (q (w 0x109423083f1097e 0x4a432f8b2708e6 0x1b243d086a30cd2 0x1b0412381f503de) (w 0x20b43f4828102d2 0x63c770801f1cc2 0xe474188331072 0x5a6488882b018e)))) (q (q (q (w 0x154c1c68e45069d 0x2e446488d4511e2 0x175c36c86db1e2e 0x63c0b48b1305b2) (w 0x20ac01c882d1072 0xfda0b4c0c71222 0x2eec337418f8612 0x14cc337c9111056)) (q (w 0x2fac3c58aa48d83 0x182c12d87bd0fd2 0x17dc15a8f131bda 0x20b43ce8d5b1086) (w 0x146c01c89111056 0x5a421286c1106a 0x5a2360c839106e 0x1094360852d0cde))) (q (q (w 0xf0451d4169901e 0x3c5c224834e8cdf 0x1fa416c8a591d0a 0x11fc219811f0f7a) (w 0xadc6b184730902 0x10945dd8843018e 0x20ac01c882d1072 0x5a441e85351222)) (q (w 0x816108820482d3 0x203a360c11f1545 0x88c407416982d2 0x210a3dec1691062) (w 0x3bc41b883504d2 0x7d4304852d0a66 0x47c09187e90f42 0x20ac01c84930866)))))) (q (q (q (q (q (w 0x20c421185fb1222 0x203c3de883d02d2 0x322419583e681df 0x29c4370416986b2) (w 0xf9e29a8bba84d3 0x1cac489894d1565 0xe42328473095e 0x20cc70689111056)) (q (w 0xb4c514443381de 0x23c406a86310672 0x278439b872d0d12 0x10ec1fb4339877a) (w 0xac415a8d2b0672 0x210c1f3883d1d06 0x31c02e8d53185a 0x24444158039105a))) (q (q (w 0x10cc41880ef1066 0x19a1f3c80f05fa 0x18c433a86cf0502 0x1b8c5f588f11012) (w 0x278439b872d0e62 0xad41588d2b077a 0x35402d801f194e 0x111c6cd8ae480cf)) (q (w 0x7c02d80670886 0x1c5c34186c501aa 0x30b46a9882d1072 0x3bc4198039018e) (w 0x1b3a033c9111056 0x1cbc40489e10886 0x34d403344658dba 0x354c6168465134a)))) (q (q (q (w 0x20e41de8e83018e 0x24444158039105a 0x10cc41880ef1066 0x210a1f3c83d07ce) (w 0x20ac01c8bbb00ba 0x20c407788331222 0xf9e1f385350866 0x203a33ac6e31665)) (q (w 0xa0c78043e787ce 0xa0c2238a768f43 0x203e5ea8b768f7b 0x16c2238b7515c9) (w 0x7c06a83390662 0x34ac38b868300ce 0x30b415882b508ca 0x20e40638e831aa6))) (q (q (w 0x3bc4198039105a 0x10cc41889111056 0x1cac671406789de 0xabc7408c9103d6) (w 0x1edc2c989bf08e6 0xe4418805d1086 0x244441580ef1066 0x19c210883d0a52)) (q (w 0x17401c406787ce 0x3bc41989111056 0x29c621088308673 0x28b219cc3e70672) (w 0x1aaa516c3af0626 0x1d1c3988a7793c2 0x2fa2551c6f10dee 0x2d9c5b784b507ba))))) (q (q (q (q (w 0x20e43808aa30686 0x147451684cb105a 0x28d2551c0ef1066 0x273251ac3b50ab2) (w 0x2a8a559c47507b6 0x28b451a834f0d2e 0x1474265882d1072 0x3bc41980391566)) (q (w 0x28b60638d528d2f 0x23a43a6872b14ed 0xef42174a358e32 0x28d45bc8b6f1352) (w 0x28b41a787010182 0x2acc34b82ff0606 0x20cc01c882d1072 0x28ea34bc51d01de))) (q (q (w 0xb3c5b78ebf0956 0x20246af4a358182 0x1b8c365874d0d56 0xc5bc871d0e32) (w 0x1474488882b146a 0xd3c38086cf088e 0x10f441688390886 0xe407788330d2e)) (q (w 0x15343a386aa8007 0x2d9c1818a990de2 0x132c416800300be 0x1a5c221843d0a3a) (w 0x28b407788330072 0x20cc21988310f3a 0x19c41b883501de 0xfec61a40038672)))) (q (q (q (w 0x194c38b874b0afa 0x11d474182af08ca 0x20e446e847308f2 0x3bc4198039105a) (w 0xce628f89111056 0x11cc0bf869314cd 0x32f42b28ad709da 0x31c45e48ec315d2)) (q (w 0x14bc07788330fbe 0x1fa45188ec282ff 0x1b642e482d90b32 0x35146d18567197a) (w 0x5fc15782cb1b12 0x20ac01c87df04a6 0xce441e852f1222 0x3554421417f818e))) (q (q (w 0x20cc01c879d02fe 0x20dc488882b01de 0xf9c538800300ce 0x20dc6aa88308007) (w 0x17dc2fc85fb1086 0x244441580390006 0x195a001c0ef1066 0xe62f583d917c6)) (q (w 0x394a033c4470965 0xebc25840ef8ae6 0xa0c58484b282ff 0x7c17742cb888e) (w 0xd9c31542ef880a 0x198a19cc443095a 0x31a46cd4367856a 0xf9e06482cf07ba))))))))) (q (q (q (q (q (q (q (q (w 0x90c31582b51a55 0x2c6c2ee85d507b6 0x1a4e1ac8d6a8867 0x1a8a34bc1eb0055) (w 0x2b045b780d304b2 0xe001883e8f3b 0x36fa0cfc3a5033d 0x334c63643a5892a)) (q (w 0x92e12580028fbf 0x2b923f4c369141d 0x148c602482b9916 0x1874328482d899e) (w 0xaec12e48318bfa 0x368212ec6150442 0x2c4a419ca930402 0x20d6623847b120e))) (q (q (w 0x26420eec3c703b9 0x129c08a483788b2 0x2fc454948399b12 0x278241ec11b01e2) (w 0xb14549483f9272 0x83448e8e789087 0x128456f420d90e2 0x63e22e818e90e3)) (q (w 0x1a4a27bc4f70651 0x159c09946938936 0x4ce170891d058a 0x5ca172c2e51569) (w 0x21d45ca41738b26 0x24e647288169223 0x11ec55885d51391 0x10e624684389323)))) (q (q (q (w 0x283e09584610981 0x259210fc21f1a79 0xc1c2bc4a2d90de 0x133c538ca2309ce) (w 0x45a53bc15d0a4a 0x3c1416e4a99809e 0x136e05c84da9547 0xf4a55ac0b311f1)) (q (w 0x3bc57b4adf873a 0x2282077c9f50c3a 0x122c41848a184ca 0x29d608f8a749063) (w 0x8ba4e5c9cb0809 0x2e0a574c78d14be 0x229c51a4b1b84fa 0x622453c0b90166))) (q (q (w 0xddc56f4a359726 0x2d9e4ad8cc895bf 0x2b925f1c2810d51 0x2ac400f85d51972) (w 0x23a459387370d12 0x1c02558c4af0e56 0x2cc0698b6f1aa6 0xb744378e8697d3)) (q (w 0x24dc36d878b10a6 0x9f435e89750ce2 0xc84251841c97d7 0x311e3d087ba97e3) (w 0x20a425888f31609 0x32d2636c3bd14d6 0x322e2a6873d11e2 0x33642c985e91a6d))))) (q (q (q (q (w 0x14440bd8a7a996b 0x32f61d68a6682f7 0x236a671cb4107e1 0x373a69bca05129e) (w 0x2ab269ece8d02da 0x93c0014aad88ce 0x7160e2857a9aab 0x20a22bdc2270475)) (q (w 0x3ae43894d6b9c26 0x2fa26d1c1eb042e 0x368c38988cf185e 0x9f4463800503d6) (w 0x15a6d1c0c7185a 0x7c16e80b3034a 0x1a1c36c84650466 0x1b2447686c512ea))) (q (q (w 0x30b46a980050d86 0x31c13e8b130562 0xed461b4dbf843a 0x694370873712ca) (w 0x1c4c35b86870d12 0x5840c3805501aa 0xac46d18dbf048a 0x9f46168b13056a)) (q (w 0xc178821d11aa 0x14b40638d53049e 0x2b446380051052 0x228c5cb889310b6) (w 0x246623a89189bdb 0x37b42fc8ea11051 0x128c0484ded95da 0x23c451043218642)))) (q (q (q (w 0x20a2510c54d0e7a 0x35e45894e0d8a5a 0x183c38086cf10ea 0x3634317855b0ab2) (w 0x363613e821d000a 0x35ae6f683ed1ad5 0x37b61f0842107dd 0x30da709c24d0005)) (q (w 0x1cdc5c38d8d0956 0x5140a188f10dc2 0x1adc34086870d12 0x5840c3805501aa) (w 0x347412282b50562 0x23546df827d1b46 0x93c00182f1043a 0x22b446380051052))) (q (q (w 0x354c0568d6b1446 0x17e462988a3018e 0x23944498aed10b6 0x36d46124c378a52) (w 0x30b45f584431a3a 0x153458d8dbf1aa6 0x228c063821d11aa 0x93c629800305e2)) (q (w 0x142fc88290a5a 0x35ac51188ad118e 0x233c576885b015a 0x383447242f1986e) (w 0x35a2178c2f11126 0x23b447486f71b36 0x2d8433f868505fe 0x146a98c2d01aa)))))) (q (q (q (q (q (w 0x1f9432b4aed818e 0xabc239857d0fcb 0x1d8c68e84ad0b76 0x2fae2fc86c30e5a) (w 0x1edc10b8a7b1b59 0x11ac6184c258b26 0x3b0c57b8e531942 0x14b4267817317aa)) (q (w 0x30520b9c2f11462 0x14b4612476b8ed6 0x30960028be8982b 0x110c17f8a2117d5) (w 0x148405c8aed184a 0xef429684ef0a9a 0x34025f5c0c7185a 0x7c0e98aff16ea))) (q (q (w 0x2a7468e824507fa 0x1cac365868911d2 0x31c00284ef0e6e 0x5ca1fec4cf043a) (w 0x12cc22387bf0f36 0x21645f5884d07fa 0x14b42fc822d06d6 0x305442a83bd10a2)) (q (w 0x5ce6aa82f10f46 0x2f543288de101dd 0x347442682af099e 0x37a4001885917d6) (w 0x13bc3fb85f9049e 0x1edc42a88510a5a 0x12c425984730876 0x19fc34488ed0e6e)))) (q (q (q (w 0x31c0b98ca7077e 0x2dc3df40ef85e2 0x1aa4429805682e7 0x8cc58182dd034a) (w 0x23c434389370db2 0x1b0c36488ed12ea 0xff613e80b90166 0x1aa45eb87f30c5d)) (q (w 0x23c44748b03174e 0x1a0433f81a508f2 0x35435b871311c6 0x91468080370082) (w 0x1f3c15a82b107fa 0x874063800504fa 0x30d25bac0b90166 0x1cf4474813118f6))) (q (q (w 0x69423c84750d9e 0x238c60c86810cfe 0x3a1406a86b70e26 0x1468080370082) (w 0x230c05c80b3018e 0x1f3c15882b516ea 0x3547658c18806f 0x1b2447686870db2)) (q (w 0x31c0028037048a 0x230c05c80b3043a 0x8b41b584ef16ea 0x1f3c15789bf119a) (w 0xbc40778b750a5a 0xde116836b09de 0x19e4122803d0125 0x19fc342866511da))))) (q (q (q (q (w 0x18451e8ca71af2 0x2ba201ec3bd000a 0x35e4332811b006a 0x34720d2c8c3000a) (w 0xf43d9467992c6 0x1f9201ec8c3034a 0x6962fc859f094e 0x35f4466846b0079)) (q (w 0xabc51881a5137e 0xdac10e80c70cf2 0x46c5d7403d845a 0x35f40fa846b0f66) (w 0x28c44df81a5119a 0x40c0838100834b 0x2bf2080c46b00e6 0x1ecc08d81078106))) (q (q (w 0x129c3db88cd03ea 0x6946c481011afa 0x7ac27787f71462 0x1b2434380d500aa) (w 0x9e401e82d31a3a 0x31c296803704de 0x2dd43ea80b90166 0x2dc27782f101de)) (q (w 0x58a01bc22d06d6 0x1442986a9056a 0x23c43708b16807b 0x3be14086810d0e) (w 0x6965e78a49194d 0x3b5c49b82b10079 0xb4e00286e11d0a 0xb6233cc2b11cc1)))) (q (q (q (w 0xb4c00281630f3a 0x1cdc365868901aa 0xb4e0638679007a 0xb4c15a8ebd1af1) (w 0x23a406a801f1162 0x1cdc39586cb0d12 0x31c33c8005007a 0x111c141883e8f3b)) (q (w 0x94401b8d548fcb 0x32c18b8404806f 0x36430886a08197 0x2c4c01280c881b3) (w 0x9f410e80051c2e 0x105625284148193 0x3142350ca6f1459 0x11cc05e864b135e))) (q (q (w 0x106615b84130832 0x8a630d82290fd5 0x284c0d08ef50a1d 0x1fae2cf8c628c97) (w 0x131a0d6c1ad19f9 0x28a4b1c45f0ef2 0x90c11981ef007e 0x19c416b888b138e)) (q (w 0x87400286e30d96 0xd5464e403f84fa 0xf8c71440a39756 0x275c26a8c8a85af) (w 0x3b226ac8f10a9a 0x141c51140d781ae 0x141e24f87b681db 0x2a324dec9bd17ad))))))) (q (q (q (q (q (q (w 0xe5440b417182e2 0x292623687c4945b 0x4522dac9030b69 0x3e2546c081059a) (w 0x36c546826d144a 0x2a360078cb081f3 0x1cd43938c411571 0xbde18782f70e16)) (q (w 0x209a4c8c2b71321 0x30644114ab99b2a 0x135442c4afd903e 0x350c38a884d10aa) (w 0xbc440b80c70652 0x14642948bed1216 0xe841d1881902fa 0x2774185826f049a))) (q (q (w 0x17bc1f083f70476 0xfc401885eb0be6 0x93c2fc830f0812 0x129c32643a1987a) (w 0x208c4138c6d0b3e 0x3c48588191036 0x2e94184826f0a52 0xf8422a83f70476)) (q (w 0x17ac2f985ef07c6 0x93c2fc83f10062 0x14a45d244098742 0xe8420482fb0e22) (w 0xe8661e824f0bf2 0x76c53580c71229 0xf8440c8811102e 0xbc4126824f07b2)))) (q (q (q (w 0xe840048b710813 0x311c41144558a4a 0x245640888271036 0x245b84b179032) (w 0x5c25bac5250742 0x4c512829f0522 0x404084865082e3 0xdf40b8823b17f6)) (q (w 0x42600483f7061a 0x205c411879d104d 0x28b448a4171903e 0xf8453c8109122b) (w 0x11545ba85eb0be6 0xe8412785f9049a 0x2dc2084c5250a52 0x2429281090bde))) (q (q (w 0x35241dd41098742 0x1e7c33c8d53185a 0x1440f8811104e 0x68c04c8455818e) (w 0x57e11d815f036e 0xfda084c1090815 0x36c43274a2d9d86 0x141448a840902be)) (q (w 0x9341ca840b0a52 0xdc41be8819102e 0x24009824f0bf2 0x17ac19380470096) (w 0x28b400a83610be6 0xe84084832507c6 0x1b02025c3f107ee 0x32341fb830d06e2))))) (q (q (q (q (w 0x208a084c0090096 0x1b6c40d88f1154a 0xadc306828305b2 0xbc2192c7bb02bf) (w 0x12a438288a102be 0x42440887bb1912 0x12c127824d191a 0x34ac4cf41098006)) (q (w 0x2e447228d6506da 0x244c4a588f11606 0x296433c86d90db6 0xadc306800505b2) (w 0xe141378a250396 0x93c27780c7064a 0x12a44508c891002 0x2044178824f102e))) (q (q (w 0xf840c7823b151a 0xfc401885f307c6 0x322461e81090e22 0x93c1268705191a) (w 0xfc2018c0030096 0xfda084c04b1ce6 0x12c64684bd1d5e 0x57c24c804a82bf)) (q (w 0xfdc0c78b7e82bf 0x4240af83f107c6 0xc646804b0062 0x208c2a68b908063) (w 0x12e408881b03b6 0x12c084cab91021 0x167c025c2f10c1a 0x57e64684a91142)))) (q (q (q (w 0x8ec137899b1021 0x138415785ed0c16 0x17e473987eb0c9a 0x57c20584a91142) (w 0x93c0258c89049e 0x323425488a11912 0x117c230843b092e 0x57e00a8e208097)) (q (w 0x322464685150096 0x12e126845d08a2 0x11a440b832102bd 0x145458b839508ae) (w 0x3234127824d0096 0x63e00180311912 0x8ec07a80f70115 0x381c2f585ed09c2))) (q (q (w 0x14540af840b0bf2 0x11642358c89191a 0x17b4270823a8117 0x129c07ac64d11fa) (w 0x20042fc808b144a 0x14540af859f0816 0x11642358c89191a 0x3de06389908117)) (q (w 0x3564192c8f313f5 0x3dc42a8859109a 0xbc419088171032 0x323428a815f0116) (w 0x11b422c846b1912 0x10ec025824d031e 0xc6001824f0062 0x1ea025c01902bd)))))) (q (q (q (q (q (w 0xe1c19e407b8cee 0x22e3b186f30762 0x390c07d806907ad 0x148440d415f8012) (w 0x1614432418f9046 0x149426780ec849f 0xadc65a82f081db 0x2ef45e64387855e)) (q (w 0xe8600286db0d02 0xc4001842514f1 0x110c1f38d1a8813 0x1425984b110a6) (w 0x16fa1f3c8e911da 0x5c42be81f30aaa 0x26fc48f8823143a 0x2044413805d05e2))) (q (q (w 0x384c20484ef0ec2 0x68c3ce44e187f2 0x204440f882704da 0xc27184ef0006) (w 0xbc448f85a11046 0x17e46678e131d66 0xfe4271860709c2 0x141600184090062)) (q (w 0x14144df8eb305e1 0xc4271860709c2 0x222a270c0030812 0x1a0c002803d08ca) (w 0x1a2439b86870dc2 0xf9a2dfc81f0a0b 0x16c14081f30e66 0x35400f8171103e)))) (q (q (q (w 0x354c1fc83bd0b7e 0x5c60638679185a 0xc21f3cd5509c1 0xf9e1f384e19332) (w 0xf9a2dfc4e30005 0x1cec0d643e79aaa 0x1534616867905b2 0x209c76b816302e2)) (q (w 0x354c02d881f1046 0x14277881b11de 0x205c40880c7031e 0x5f4264842109c6) (w 0x102401880031826 0x384c6aa83e7055e 0x28c4080804a82c7 0xbc42cf88011b12))) (q (q (w 0x108440b88111a62 0x384c6aa84090062 0xf9c0f28a250afa 0x181c0b188010006) (w 0x19a459341018062 0x17c6af8ae50d92 0x58e00288ef1d7e 0x39c0b184a5102d)) (q (w 0x14a46aa83e7055e 0x10243db84730b26 0x5454641018202 0x5c66aa84e082c7) (w 0x5c458f84e3104d 0xabc6aa810105e2 0x406204800307ce 0x32442c9847b05e1))))) (q (q (q (q (w 0x5c6294840911de 0x20440028ee31045 0x1cdc34386e1103e 0xe1c0b8417d8d12) (w 0x36e45b780d502fa 0x102400284ef11da 0x1eec7098811018e 0x2dba0b8c69b0202)) (q (w 0x5c433f80d50162 0x207c06380050e02 0x30aa0b8c1010f76 0x37a20bec475087e) (w 0x206c0848bd519ca 0xcd43db84b515fa 0x241c61a84730662 0x1a446db85db0bba))) (q (q (w 0x16c32c8af11536 0x23a406a801f0162 0x1b8c36586890e7a 0x1cdc396872b05e2) (w 0x5c42228ed101ee 0x1f6c3dd8d5302fa 0x17e427780c71022 0x10247098101000a)) (q (w 0x35540188421102e 0x40636c80ea8063 0xbc20b8c0c315e1 0x95c54381a10b42) (w 0x10c4025418f8afa 0x6b630b880b0c76 0x8b41b58c51148d 0xdac4ef41e58062)))) (q (q (q (w 0x3402198c031045a 0x38240e583358172 0xe1e018800509de 0x1b7c0a287671c05) (w 0x17021f3c2d91276 0x9c446281cd03aa 0xef429083e704f2 0x1f142368387111a)) (q (w 0x212415b8995016e 0x79405f80c30662 0x1fb410e800509de 0x8b41b588851112) (w 0x109444141e58062 0x8b41b581e504f3 0xdac13c41e58062 0x94a13cc031045a))) (q (q (w 0x17e42948e091a7a 0xc7a198c031045a 0x3c34375844f06d2 0xef4290818913c2) (w 0x9bc2368331111a 0x2dc16c887d0f8a 0x142778849056e 0xdac44487ed0c4a)) (q (w 0x9e44ef8031045a 0x1bdc49b86d90f32 0x1b1c36488ed0d96 0x8b41b5888503ca) (w 0xdac68741e58062 0x1fb44238031045a 0xbc4018822d06d6 0x397c52a41e583ca)))))))) (q (q (q (q (q (q (w 0xe8c2d18a8902f2 0x288c5a9857104f3 0xfb422b84691812 0xdac21288831826) (w 0xc7e0f28031045a 0x9e6018822d04f1 0x133c0048e9b1081 0x15bc1308baa8663)) (q (w 0x16b44878de9035a 0x133c0de85f90342 0x186461d43878a4a 0x15bc5a943e787c6) (w 0x66c11583e71ca6 0x5e46e38011070e 0x6f413c833102ba 0x8b41b587ed0bf2))) (q (q (w 0x304c29284cf0062 0x79421288831d6a 0xc7c018822d06d6 0xbd40b7881682bb) (w 0x168c54481a10452 0x220c60987ed0746 0xc4116836b084a 0x133c2928a4114ae)) (q (w 0x7940ae8a2307d6 0x8b41b5881682f3 0x6b42d641bd8062 0x192a114c19b04c2) (w 0x6f41148a131bf6 0x2d4c1f380ab12fe 0x288c52083eb02f2 0x3ad418f815d01da)))) (q (q (q (w 0x149421288831826 0x17e43f681e5099e 0x2ae018822d06d6 0x3b622d846f0095) (w 0x1f1a0aec22d04a5 0x10840554179816e 0x102c29682528157 0x6f60558031045a)) (q (w 0xadc58980bf0669 0x12a0f2c21d000a 0x2e5c114c45708d2 0x205c0558c890642) (w 0xc4116836b04a2 0x2dc01840ab837a 0x18346638c50837b 0x11747618b7e84c3))) (q (q (w 0x2a445cb83f308a2 0x1614627427987c2 0x10841908ce2863f 0x10845b8432187c2) (w 0xcd6190833187c2 0x2ac3ea8421191a 0x30f42358af6870f 0x94c643870b0152)) (q (w 0xcd426785251466 0x1f8c21083e10642 0x2a6018822d0f7e 0x26f219ac52511c9) (w 0x1aec33887410f16 0x36da1f3c27d0466 0xc8420a4409977a 0x13bc3fb87d10817))))) (q (q (q (q (w 0x2e5a20ac4211912 0xc458d845b8876 0x108420587c888df 0x105423784ef0fee) (w 0x102e1c382b705e2 0xbc42a681690fa1 0x296431887c90b72 0x2dc421d80090642)) (q (w 0x281436d88f1172e 0xcd421083e10816 0x12a405580a904fa 0x2a601881bd070e) (w 0x94419883210f75 0x33a44b24169866a 0x6f40b480a88643 0x5a612888188153))) (q (q (w 0x9e2198c2b711ad 0x1f0c40c42798846 0x277c054c0a904f2 0x183415b8b9084f3) (w 0x14b45dd82f1066b 0xc413e854d102e 0x22442128c89111a 0x2a413c88490156)) (q (w 0x191c0598d90870f 0x348430682b70afa 0x2eec39382f1006a 0x2214267852514d2) (w 0x11842128c3d070e 0x17e413c884904fa 0x6f43e2821d000a 0xc405580a91122)))) (q (q (q (w 0x35944a78a0484f3 0x30c21c3c60d056e 0x2a8c0fa87a90236 0x2d4c729846b0a96) (w 0x6f43e2822d1462 0x14945ea827d05a2 0x203c44683bd099e 0x304c2be838705e2)) (q (w 0x220c01880ab1122 0x205a0dec0a904f2 0x944424440b8152 0x102c05481bd082b) (w 0x94c6308e8a837b 0x141c16484a71b12 0x33642c987b7137e 0x220c3f68031045a))) (q (q (w 0x102e29480a904f2 0x2c4c0ea80c303c9 0x9f41c389e7056e 0xbc40f2ca47043a) (w 0x224401884ef0816 0x7921c3c0a90156 0x2244178803109de 0x36f20f2c0a90156)) (q (w 0x102e15e858712b6 0x28ec33f80411315 0x106061805b01aa 0x12c4502839308c9) (w 0x1b644248b2d0b76 0x9444788767126e 0x1b1c36488ed0d8a 0x1412288170d86)))))) (q (q (q (q (w 0xef44448031043a 0xe1c446854d0a42 0x2ac44882791106 0x11be05481bd110a) (w 0x16ec2e181d10d4d 0x23c43b38d0310de 0x153436186c712ea 0xe3c06989aa896b)) (q (w 0xef40eb85910726 0x1443a87590a42 0x202452340d38172 0x34c2dd876d0dc6) (w 0x2fc33284b5138e 0x222400284ef08de 0x794320854d0172 0x148402080ab1122))) (q (q (w 0x22341de81bd110a 0x2a413c8883070e 0x1052069c031043a 0x22240e98817007e) (w 0x23c4437876d01a6 0xe1c446854d0ec6 0x224401881bd110a 0x21bc46280ab0152)) (q (w 0x1d8c33888f11a06 0x153444484ef0eda 0x148402080ab1122 0x22341de81bd110a) (w 0x2a413c8883070e 0xfe0698031043a 0x148402080050da9 0x34c01f8ced043a)))) (q (q (q (w 0x2e429083bd09de 0xe1c44681bd110a 0x2a413c88830062 0x2a65b780d4807f) (w 0x30b405c8c2515d9 0x2d9c01b40d3818e 0x6f601f853d103e 0xbfc4f08a210e59)) (q (w 0x34a0ebc5210886 0xfc01884ef037a 0x75c1de85210a9a 0x9f4128885081a7) (w 0x2bfc68041bd8062 0x2cc3658689048a 0x207c0de8b030f16 0x87400284ef031a))) (w 0xfc01880c70156 0x31b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1474612),(2,67),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,18790662149),(16,99143871166988698312605766),(17,1225023080250851333),(21,7674638256168252850309),(24,16711999540),(27,9187518973138468347991),(28,846828064969070597628530188358),(30,7139717699651274885052054817423404),(31,16711999574),(32,57179973763079),(34,9076843046387410083975),(36,6494006103054195196039),(37,131956026753228),(41,7305658333200229924999),(43,3568500366627193245553119710929085336419188740),(44,12101573076290661130247),(46,572025878663061569),(51,1585335794821365789),(59,70126146921143557438939268),(61,1765453937969848326),(69,15348200035464847679556),(72,136904097587398),(77,7674638256168252833927),(81,23295459122616046743833533921442569923996003917956),(82,1270064574820999191),(84,1788082988123340818),(85,16980582631),(86,17047003262),(87,118209647976595),(96,1842020080779714564),(100,14647277792311923687477),(101,188022797295623),(105,9187518948948340154465),(107,10478448742390829391884),(108,68627115231416724649671504049622712338),(114,999887088273317903),(117,1441203012411834397),(118,1139542661952815261),(119,1265580220942393389),(122,631423777755149879752009416885),(123,572010485164728385),(124,631416522096983577911708770449),(127,66497856833787026402918545),(128,1855534178129920029),(131,62568405198181712555810952),(132,1135012670489198653),(134,15680241429891399680048),(152,32040223829836485148057604),(153,628946386297930165079093272738),(154,9335137996365679403184),(155,16980386007),(156,89618586804285),(159,9335183037310023884969),(163,1315079681447600132),(164,1747451633954234372),(165,1315106070263537668),(173,594281345004146879235148103814),(174,12886278197),(175,594277717488728213050944102533),(177,981900731069595794),(180,136904231624800),(184,222655534047255),(185,105563585773621),(186,126455112851590),(187,126455515504774),(188,123155772080181),(189,72846562326922614424518825),(190,436899197472710678),(191,193520556818511),(196,122113314269304002955452469),(198,1121523309197746180),(199,115461603328233109619753019),(203,8892375593003582464162),(207,15436669071),(208,102266259734690),(210,562985690569293841),(214,9408979020253958357180),(216,11363685274753373192237),(217,51509735027119074660960470826538598404),(218,126034501461787381667758092),(220,136903627776207),(224,76171182117838041390874820),(225,8117418667880270241946),(226,1135037413527748797),(227,138554371768461),(236,4169428084752600719382),(237,139649251549247),(238,557135586046667262227242877063),(241,628947897750361596845895565510),(248,14905446628856175140881),(256,66498041319243261519470732),(257,9335137994714264248482),(258,1085469776657268881),(262,549703714644382321117173522574),(263,1085473625552068770),(271,15385134050510213914643),(273,1121528813467656361),(276,139104328851662),(277,102266662445202),(279,80273342496881),(284,468430991934406694),(288,170428396429350),(292,3800421130839018324015),(293,12953395252),(295,38387564173825980926386238),(298,9335174022963675193524),(300,170428396429334),(301,140204444491933),(302,1878070867628875802),(303,117658213859381),(304,4686036005153149460502),(305,9298023808193461977243),(306,138555177050236),(307,76774980764686125607600270),(308,176478126571537),(309,628949711360424914528448520347),(310,9408654724793481052317),(319,14905446628856040898589),(324,14020088508101261893661),(325,307041168527758110209454997532),(330,12101532540045724098568),(331,76473450466229845700911272),(333,1139531665762689197),(338,1139514621251829917),(342,1135011022027219100),(345,51344007512730298545539453113579569196),(351,14462814842529937571886),(353,1148524020670759074),(355,8376949636931804880066890956980228),(357,63145470000283397004500115044417675293),(359,1842008532686258180),(361,309519165886895822622364778540),(363,14698610845),(370,5111763977345377460464585245212829),(373,80273342496835),(374,8276134276314787336632057165553712),(375,56830176156968597671105409694923145234),(376,139654688727166),(377,218259904036963),(378,887298196832829572),(379,4706091024053079385247435927371908),(380,950348591616016516),(381,124804368744580),(384,124833692506833550320599127),(386,1459221259950268420),(390,125358017388676),(399,2576145827664243249198766473338924),(400,479135186863224760473875253633936626401324),(402,13023973341918680359004),(404,1540300898059345990),(405,126457663250566),(406,126458200121478),(408,572025876515299350),(409,107598382910851810972704773),(410,572025879401078844),(412,114860939934234693262360653),(416,76473819441644812828483746),(420,1576329145255452749),(421,119860593524904),(423,15053020595190753755202),(425,923326993851793540),(427,932334193106534532),(429,77078319244940828349309135),(430,986377388634980484),(431,119860593524899),(433,99143871166988697640960004),(435,14352044306644888666156),(437,1139537711398051893),(439,128452353245149422426816524),(444,1139535514053419196),(447,14497235149),(456,1860056472676393039),(458,139103523110999),(459,128452427041132916653998094),(463,4239536171769933726358021562695837),(464,125732454681499390244528150),(466,9408924968811891384480),(468,131957436235919),(469,589328980125787105439928926342),(476,123709756735648),(477,309517049934625056153391317009),(481,34156139369260889183625233),(495,1801489334743490578),(499,309517654655852330344134361124),(509,108202919607636519708975187),(510,423353137667056060519086487936034710896686),(515,7221384604042931439805398318759940),(516,11438305537928842330134),(517,38387896287284599928258607),(524,4990007617582793537149608980389941),(525,3121521),(535,2555893128923655251886275052093448),(537,517280707840244132668245683202358092767254),(538,9076798001593970188423),(539,77078245480486929828659406),(540,1126023616599310493),(551,307041169708493860410606764060),(553,1139547060267884750),(554,623979814437927741194448240684),(557,16711868509),(561,1117024113858846924),(562,69787005359715028778042311022960189503),(577,262472306053458114634320543810),(579,139104932987105),(602,8194863516362811662362238727618613),(604,8191210138978240045198),(614,138554573168781),(616,1080994217999245484),(618,126038486251277016797847612),(619,14056914439506230026321),(621,32039854985043497655377926),(623,5172635970095348083144870864814295),(635,103367843550001706660716583),(636,2924897),(637,13208377720715449483311),(638,31435871731111196553953302),(639,124825649627337670324174911),(640,5699669097298862165923155138723862),(641,5071211537840587720849703134970034),(642,46691668932952115486338668299196833850),(644,136904768807137),(645,127558718431395),(648,1071984270166769830),(650,15302590611),(651,13208440776058034995287),(659,1265581320789745743),(668,139102718189725),(671,484580867950477526198262923972349360717860),(673,14093884496543895789647),(674,1540300898462031959),(675,15436906723),(676,277331515939669825596911108140),(683,37783101291044111051563044),(687,13429734148748914294828),(688,13429788193594314162220),(693,314470019275912682452529192982),(698,8892344075504718160017),(699,51509735027119074660960470826538598418),(700,1135039063399170220),(701,103366241058963),(710,13503521126143398363182),(711,13503584177088541343790),(723,1144046262788341966),(724,1441214007528095761),(725,1080995317645164718),(726,1144046262788145326),(727,1144045712428351662),(730,314470926228504788307146055702),(732,9298167939327409668252),(735,16979828788),(736,34156213156237182209867824),(751,609136020754362200886062203014),(785,1144052860663316666),(799,8892393607403165769904),(804,945896811412547764048678862926),(809,140203706269886),(810,108313439240333),(812,1751936540138848260),(813,8191210140627708854419),(814,16711868612),(815,1787965337157812228),(816,76171219038349435975631020),(817,1751958533056086060),(818,1823994134176776196),(819,3121495),(820,3514711),(821,1148554810352247000),(822,14497235037),(823,4169432573503988703240),(824,3547445),(825,127243353521455010417049622),(826,1950128466028929083),(828,68723839295510),(829,3547409),(833,3449113),(835,3514649),(836,3547417),(838,3350811),(839,3547421),(841,9408947495057036632279),(843,7674566190327676313649),(845,3252519),(847,1769972931565568044),(848,4237311749177297981555786200275051154778791982),(849,1783483730447679532),(850,14352044320389790793794),(851,1819512527466643500),(852,1842030525603495980),(853,59485508672314747789346716269643661378),(857,11252991316006586122306),(859,391846156487131144),(860,37783433282875301464260644),(863,136904499298368),(869,3547447),(870,14794766178158820032578),(871,14942340130748496445506),(872,8191322747111268819079),(873,623997043918613871498832306332),(875,80273342496875),(881,3547457),(882,3252549),(884,3318085),(887,3318111),(890,3023177),(891,3481929),(892,1616849446199934984),(894,15827815377532200001548),(895,572019281996005463),(896,14610298737421724516418),(897,1878068121400131634),(899,92368775725188),(900,1026900988382969956),(901,864771401797632064),(902,1134987379439861884),(903,1143994578694602878),(904,131951194325124),(905,292766964349321224),(907,3449175),(909,2810167),(911,262472305979671133941301526556),(912,12876304794493026664514),(915,963850593599782998),(916,1035908187637710950),(922,1008886589873487968),(924,123709152592029),(926,3416421),(927,3449189),(929,5152328798668263857952305454391436),(931,3383655),(933,3449191),(934,3481959),(937,277318517883936931955645480969),(939,6912622599),(941,657604719426961424),(947,3481969),(948,65591494578024475215929478),(949,6936846556150277352340245331492868),(951,1860053722890649650),(952,136902150684724),(953,136354073264332),(954,136904097587350),(955,4686035996358532907030),(956,9335133490567028867281),(957,140204712886445),(958,9335137996364336988305),(960,562985691710398502),(961,76473745618638075261026473),(966,8117414157133615865989),(967,13577366650332836798481),(973,88514981232656),(976,4612194980717128065053),(978,1148557009375502556),(979,14648255077280829849604),(988,15101255837),(990,4612122911576070422557),(999,391848905870377013),(1004,139102718140621),(1006,2535563670948496279326200072478766),(1007,1139531665158709405),(1008,1148555360644874430),(1010,4612194978515957301277),(1011,1148541614803255489),(1012,1711436586065436741),(1013,1148544913673674942),(1015,1013422626637562001),(1017,15053034108739421585474),(1018,881451091072486303439392317493),(1019,140204443983974),(1020,13134644792563942072388),(1021,32038895664264827462058000),(1022,8892344075504718643407),(1023,16980336856),(1024,1966243),(1025,13208440776058035019846),(1027,9187514495383337353363),(1028,122113314260296803700711487),(1029,140204712763580),(1031,9408961006405741748438),(1034,626473226597632967273738862802),(1040,1720444884026400827),(1045,767549120928716814424890982404),(1046,1085494519158710445),(1047,4612194980717128286244),(1048,1148544913673773246),(1049,4462608014786254092587878518456456),(1050,38386973832963681820311574),(1051,120409141018781),(1052,77076658727187332730142862),(1053,1711436585126060123),(1054,477902286114187410320435323021),(1055,4169401060404111065148),(1057,869299744127860893),(1058,2695489),(1065,1010265462141191375150966825026),(1071,3837359667078345818120),(1073,9076766473643772076103),(1074,4685968444013859700798),(1075,9335043396581027332258),(1077,1148557009710989502),(1078,1130525566757953671),(1079,1711436585125765173),(1080,1148554259388358860),(1082,218257487486980),(1084,136349240836228),(1086,1720444883154198590),(1087,8486515705882839933088),(1088,14093884498192760496175),(1101,111225344864159681416142893),(1104,138555176222816),(1107,1012754941860397484441644580917),(1112,1540401502701559815),(1118,193528878473313),(1120,13577312602189103489072),(1122,32040297616812779986280454),(1124,1477288986652958799),(1131,562985691710398486),(1132,2892057),(1133,1720444885033271358),(1134,508963389252026455),(1135,1445725307562344510),(1136,279807698323500494243930701892),(1137,423386198426435592),(1138,16712007895),(1139,9408812373322977894598),(1140,3383639),(1141,2810185),(1142,3383607),(1143,8781695141198728511496),(1144,3416445),(1145,3121505),(1146,1589839396126687324),(1147,193529012691041),(1148,6247229765882061438279230744051718),(1149,14093884496544566927422),(1151,123709958062237),(1152,1616862092596879382),(1153,1589840493758890006),(1154,1544804497485185046),(1156,16846127320),(1157,1139547611030323416),(1158,170428463489046),(1159,140204713017564),(1160,314468810091802611547631706116),(1161,3383679),(1163,314474553079800153585719410768),(1164,1540284404982276118),(1165,139104798736604),(1166,106115691282594),(1168,140204712886460),(1169,136350247157824),(1170,563012082002829357),(1171,77077913186856835860447377),(1172,140204243116195),(1173,594278926303732231058777817224),(1174,4686022494356415168604),(1175,210562987049040),(1176,9408924972110560198818),(1177,226505905651792),(1178,33249297426095927156465746),(1179,3514721),(1180,136904768290902),(1181,2398355985748044693540),(1182,1720444885033402462),(1183,114861087508177387602190381),(1184,115465033918161135642271766),(1185,15101296855),(1186,1720444885033402430),(1187,3579082725450198794288),(1188,140204713017532),(1189,1860056471401144342),(1190,1720444885033271361),(1192,572010484829003824),(1193,38388006967746290789105712),(1194,945894393560867997995703517246),(1195,869296994543542434),(1196,136905774579798),(1197,14130714927699797540944),(1198,3023207),(1199,2515281262251981704483690611187718),(1200,139104060145843),(1201,9335133490567028867232),(1202,262470492037476332793191841836),(1203,3137879),(1204,1148541612990840974),(1205,13134550210371207331845),(1206,1612349146651205719),(1207,8377266591295115421459993787416598),(1208,487303126926414804873430394193598350737452),(1209,139102718148765),(1210,3416373),(1211,623994625845600194305648066696),(1212,4685981958110806671377),(1213,1085494519158989007),(1214,74357719601440902302277839),(1215,9335052421375286984858),(1216,9335065933273479381197),(1217,140204712927420),(1218,1139548159779184797),(1219,421967749342211455522532582618571519180804),(1220,572019281996030039),(1222,3121509),(1223,14020097521897922011165),(1225,3121463),(1226,1396185707835703334),(1227,226503757905980),(1228,136903761657942),(1230,9076816018191838306482),(1231,2271904730338006202848682145497134),(1232,140204712886381),(1233,1139531666500911292),(1234,3449161),(1235,2892105),(1236,3837359667078345834504),(1238,1148557009711120606),(1239,3137847),(1240,572013784035156033),(1241,1139514621721690274),(1242,4612235510914550038588),(1243,4612235510914415722556),(1244,169328817643556),(1245,11990861078954968186946),(1247,77078208564476386293039201),(1248,139102919516317),(1249,175930383802416),(1250,38387896273771601955635238),(1251,170428463489062),(1252,4686022487209388245054),(1253,3579091739247999762454),(1254,3579091739247999860806),(1255,1396185707835727910),(1256,1711437685778513980),(1257,1013430876867543236),(1258,4612172460519632535612),(1259,126035128867289459990233148),(1260,1135039063399170237),(1261,16644276277),(1262,117661570228358),(1263,136903560536150),(1264,193521630584924),(1265,209464549187676),(1266,72846562326915467196104877),(1268,1612345298226176038),(1269,990895282651799692),(1270,37783101282018770190213128),(1271,1585329197751713809),(1272,14497276100),(1273,1441220604597764125),(1274,1148555905367113890),(1275,3468379744108309430294),(1276,423386198426689574),(1277,14020097521898996146268),(1278,990895283725639825),(1279,175933739753537),(1280,8117454704923626414213),(1281,14020088513050473668653),(1282,1441220604597878837),(1283,572019281995890755),(1284,4686036006804967137333),(1285,140202833797270),(1286,1121521662883037248),(1287,1013431976446140573),(1288,1441220604597878813),(1290,468418346409443345),(1291,77078097884002595636527261),(1292,139104932782237),(1293,3023129),(1295,12101573076292473503812),(1298,851279847053607069),(1299,3023201),(1300,34156139369260889183748144),(1301,1589827848435712068),(1303,137453853434013),(1304,17114554525),(1306,53171695977222787670108087562583679029),(1307,7674638254518985392264),(1308,571992890159792166),(1309,468418346409443336),(1310,508942496181698577),(1311,11275468809),(1312,9335097462319832473764),(1313,114860570999345522087223366),(1314,391858252256026662),(1315,136903559659584),(1316,1139532216121606172),(1317,963856642323177606),(1318,139104932896993),(1319,1148557009711120574),(1320,226506979418206),(1321,1540300897656692758),(1322,95668787273862),(1323,1044961022799282309),(1324,572025878327337020),(1325,990898033511342220),(1326,74357719601440902302318798),(1327,990895282853224595),(1328,62870636653085369849487502),(1329,228702781161532),(1330,8117414164280642871429),(1331,3579091736498750930966),(1332,125908847100037),(1333,1144031964371361887),(1334,1148553160883421371),(1335,14020088513050473570349),(1336,5111783786803894572796981974237348),(1337,311992929939422362203222278210),(1338,623989789994617163968484188300),(1339,5111783786803857670274693641601156),(1341,1085498367650930864),(1342,124825649627337670324174870),(1343,12101573076290661130248),(1344,7674638264415596716168),(1345,33854018585804027250196524),(1346,314470926191642825358326612016),(1347,210015244632123),(1348,1121523316177813670),(1349,8117414164280642871441),(1351,1607853794636169276),(1352,8523409190731657134287),(1353,869298643609600157),(1354,1148555360443572414),(1355,170430141284371),(1356,8191250689517230866567),(1358,124830667718256849698144343),(1359,279807698323500495343442067494),(1360,13208422760010325221414),(1362,14020088513050473963580),(1363,13171538280711226884156),(1364,107598382910851809831845897),(1365,76472675441738631538278557),(1366,9335065929974407209105),(1367,1080981565830127687),(1368,20771155060631400615686478490794901510),(1369,436899747497435206),(1370,762601289780525077914945159174),(1371,12101573076290526912520),(1373,314474553079800153584981114928),(1374,1135012671898640540),(1375,1148555360443285615),(1376,20804255763),(1377,38387896273771601955954735),(1378,1585336894333083677),(1379,72846082459336082153635976),(1380,1148555359436914878),(1381,8781650092566125265041),(1382,9408924972108614082722),(1383,1139516821281816738),(1384,8892371100950639263949),(1385,1544791852162007047),(1386,70126147164342885991891080),(1387,77078097884006443725979810),(1388,11438129878859730870294),(1389,1130533264211607716),(1390,9408947485157673500834),(1391,1080995317242536077),(1392,12618969118932505968662),(1393,210015244501051),(1394,2435204420304654876676),(1395,108313439338637),(1396,66497856775238581174190193),(1397,77076990962235442539315332),(1399,9335174030110769250472),(1400,222655534047238),(1401,1909596069181636702),(1402,2892049),(1404,1720545490481061935),(1405,1148524020469465245),(1406,14906410495390746419260),(1407,18790801415),(1408,62871706577752443885592712),(1410,14020097521898996146236),(1411,8412706204990915739805),(1412,63144820480369490933441471402446692412),(1413,1711436584052031547),(1414,136353871487108),(1415,1720444884831576111),(1416,1720444882952527919),(1417,292768064666484758),(1418,170427591024662),(1420,14020088501504192159789),(1421,37783101282034714921148469),(1422,13208337187768711766095),(1423,572025878663061566),(1424,980554901272097694701622673437),(1425,2515281262251981704483690610999300),(1426,1139531664621740196),(1427,188022797295635),(1428,14765711556),(1429,631423777459952433327488295118),(1430,1711436585126076507),(1431,8302025743848468381841),(1432,139101979844796),(1433,1441221708136063035),(1434,1144046262788145343),(1435,2435204420304990420996),(1436,108312969494662),(1437,1477237858892283921),(1438,139103120875677),(1439,14093884496543492988990),(1440,121509860581509),(1441,1148555360644817089),(1442,136904768717016),(1443,1148557009375109293),(1444,8892262985418631422092),(1445,1085494518219399313),(1446,77078097884006443927224477),(1447,2271899778577775274351287710793772),(1448,9408920463559774961814),(1450,3837359668177857445896),(1451,9408947493957323702462),(1452,1116978477883990077),(1453,1108007568553853078),(1454,14765711429),(1455,66498852647183993585401864),(1456,468418346275225608),(1457,3837359653880313552904),(1458,140203706269889),(1460,1031446924644434117),(1461,2535581006341135292622127065735221),(1462,1085473625820594321),(1463,218257487446025),(1464,125358822801540),(1465,1860038328989302806),(1467,9408924972111030304974),(1468,188023401275411),(1469,76473782548131927001776290),(1470,4686035998008136097852),(1472,1026940576305135822),(1473,4612194980717128286268),(1474,77078097870501145153880262),(1475,7139717697535322645810782765695020),(1476,197366498344998),(1477,9408947495606255190178),(1478,631423777865780786454074769565),(1479,4612235510912603635741),(1480,4612235516959917588540),(1481,122408425186410819356295234),(1482,119688342092277903713206338),(1483,16711909591),(1484,72845344589573134576918664),(1485,9408924972110560174242),(1486,1585335794821480477),(1487,119697677108564913964982318),(1488,4685765761686911189014),(1489,75264487748623469211140262),(1491,1540298698364862486),(1492,628949711360424920577775976626),(1494,631423777865852867689424634001),(1495,8117490733720645378193),(1496,20937876497285489741964483696322510914),(1497,140204713058509),(1498,7674638264415596716172),(1499,9335043388883439165585),(1500,6493974569610130817159),(1501,140204444549336),(1503,13134644787616005505101),(1504,130307430326404),(1505,77078171576397250046582941),(1506,108211847831768195333365839),(1507,1396172513696170031),(1508,140204243116222),(1509,51509735027119074660946957828498800644),(1510,792315781208054506148671496198),(1511,1441220604597739537),(1512,15385147558008279416877),(1513,13208337187768711503919),(1515,14020088513050138124341),(1516,131407076188294),(1517,131407277514886),(1518,1585329197751713884),(1519,193520556818449),(1520,9076798002144061571207),(1521,123617277219031559224901678),(1522,9335083949321390588110),(1523,1139548160853319900),(1524,262472608100432061257272958985),(1527,1540298698834763798),(1528,9076838533990616522902),(1529,111225344855152483302383633),(1530,1139543211641315501),(1531,1612350795918622799),(1532,34156213156237184021954608),(1534,77077913146324988097437841),(1535,37782510954696409709248534),(1536,756683909819277361),(1537,14765744324),(1538,8892375604550803300525),(1539,1139543212379906212),(1541,1108004270018969750),(1542,1540287703718486038),(1543,140204712624285),(1544,140204712665245),(1545,1121527164602982497),(1547,272378244514564324466885181462),(1548,14906410425567597305916),(1549,1148557009912316094),(1550,1477242807164370961),(1551,4685981958660562739208),(1552,38387564200843730399445000),(1553,139104060448956),(1555,1477242807164387345),(1556,1085491219751608480),(1558,563003285842878486),(1559,563012082338471996),(1560,623994324093756124721187127453),(1561,1135044006637436992),(1562,188022327492678),(1564,9408911461862038323398),(1565,9224480049372071608498),(1566,14765719699),(1567,1396185707835703318),(1569,8892199942722308776081),(1570,71939646596776409890603142),(1572,311992929976338370547801489474),(1573,9408924972660920205478),(1574,1657456611449176161),(1575,314468809833471633322033012780),(1576,1396185707835727894),(1577,136905708339425),(1578,140203907596463),(1579,38387232159456451411697686),(1580,1085491220154384529),(1581,8302034753246813757597),(1582,17614380569791767223513991230766858244),(1583,1148555360108077278),(1586,1148550411231813822),(1587,8892402629995650343087),(1588,1540287703248683030),(1589,139104060186781),(1591,140203706294462),(1592,140203907473598),(1593,1139548160517439645),(1594,9408979014204631015586),(1595,1148557009711145135),(1596,1148557009375387855),(1597,1603343596529541197),(1598,9076770979996205965462),(1599,3800484190578643615766),(1600,1396185709312221237),(1601,71335183677961894102401192),(1602,125909182644429),(1604,136905372786904),(1605,126035128889807458127020068),(1607,136904097587335),(1608,227055460081726),(1609,9335178522162974015650),(1610,995365345026383932),(1611,9076838537839242788999),(1612,262472306053471625433202655298),(1613,9335137996365948010660),(1615,139102650925213),(1617,1139542661952045109),(1618,131956831748201),(1619,18790662161),(1620,9408852908469007302810),(1621,140201759989950),(1622,15237582618118167650308),(1623,14094852773212156780609),(1625,1148555359436914863),(1626,1148554810352263358),(1627,1148550411634614491),(1628,4612235510914549817373),(1629,4169432588352093732872),(1630,7711175923657333063702),(1631,9335097462319832539309),(1632,1148550410023567522),(1633,140200484135007),(1634,572024229797994543),(1636,14093884498193632993367),(1637,193520556802065),(1638,609138741206458775317888958598),(1640,1013430876934627488),(1641,16846127300),(1642,1076480171736342663),(1643,76171182117838041390915780),(1644,1148554810352263394),(1645,131957302001805),(1646,1121523865665372376),(1647,139104932921569),(1648,8892344075503711551645),(1649,972892982058655877),(1650,139103053660328),(1651,136905372655785),(1653,14497235013),(1654,13577312602188096593959),(1655,38387896287281850679541840),(1656,5172611206156221633643797888123037),(1657,216058464477190),(1658,2576128491667288936085707345477676),(1659,15235514564),(1660,193520556818509),(1661,58488567378209362966962027421277470764),(1663,1010265461440143036158426333250),(1664,30830043577577798159613956),(1665,114859316620751259287593005),(1666,628946386297930151885222052014),(1667,572024230267854908),(1668,1148557009912447198),(1669,13577312605488242499632),(1670,136905774579814),(1672,14094467165),(1673,120407261945996),(1674,1067474069577007261),(1675,1477237857079853061),(1676,8560329705974398263431),(1677,119687567288493311217205314),(1678,170430141284405),(1679,1148550411634647206),(1680,9076870068535266394247),(1681,14093884498193834369086),(1682,1148550411231920273),(1683,75566940541927565508903058),(1684,1121522765952377038),(1685,309519165997544756919495245870),(1686,1441221707330756625),(1687,1148555360645005502),(1688,572017632325853249),(1689,311994441502579288907440308268),(1690,12101573075742046683204),(1691,4686035996357056512053),(1692,227055460081702),(1693,14020088513049668362285),(1695,126045163959114853190877234),(1696,279808000370424893023302664236),(1698,1860034479557951510),(1699,15237582624166085582910),(1701,160532187676709),(1702,1108009218291196102),(1703,15089914069593136472110),(1704,15237582618667923464254),(1705,53332153065494),(1706,16711491636),(1707,38388006954236044213231703),(1708,12987079847173117673559),(1709,38388006967746293205090369),(1710,8539156906375356124217553421959190),(1711,11437373172954242793476),(1712,279807395833728110513388732462),(1713,572025878461734977),(1714,1720444884832075841),(1715,111225344855152482161532945),(1718,67798375979969928268801065987965812802),(1719,1148550411634647238),(1720,1396145024831709222),(1721,9335137994716076425385),(1722,1148557008704356527),(1723,125908847091845),(1724,1819512527936544812),(1725,68623545455525960599561125613449682988),(1727,140204712566941),(1728,1148544363783618662),(1729,4649875532691232542928384145858649373337337902),(1730,1139543209829220509),(1731,77078356138423477673042082),(1732,140200551743650),(1733,7231862353554427674757),(1735,562165247649021266835262127364142683701252),(1737,14905446628856040955950),(1739,15385147558008749203492),(1740,188022327492615),(1742,8377266582827395804328259190513686),(1743,9260828528286292754461),(1744,6494042131851214160008),(1746,555404300916011507175164883964768922746946),(1747,140203907473601),(1748,9408965512753544028359),(1749,13208945174268498190406),(1751,11806479219254303629329),(1753,140202699489376),(1754,11363649248705133297709),(1755,11438305440068817567750),(1757,1477237858623922246),(1760,945897415875457571913424764975),(1761,1013415480079679516),(1762,139103053660256),(1763,75264155684703894810968198),(1764,628947897750361596845895303334),(1765,193522435891277),(1766,16644177929),(1767,74357830281905344559308966),(1768,1117016417277452433),(1769,111527465611576749402406934),(1770,136354543165644),(1771,77078356133923176916418720),(1772,140204377366732),(1773,139103590449315),(1774,9335083946569658286237),(1775,9150598491436335333533),(1777,8296391996328656499407974377340932),(1778,188023401275474),(1779,3023169),(1780,9408979023552426246306),(1781,227054990278726),(1782,136903963369668),(1783,111225344864161882049978405),(1784,11474370266987869544486),(1785,7637744768020833730696),(1786,3813863041891659549596842109608083235472121878),(1787,4169428084752130891798),(1788,172884213794315999365151217887529065201710),(1790,62569032400989367489888392),(1791,1148555360644874433),(1792,14093884496541143916583),(1794,175929444278319),(1795,1148555360443424943),(1796,9335137989765186732189),(1797,37783101264017565485015076),(1799,9408979025201693687970),(1800,1148554259522642124),(1801,16711688244),(1802,14020390286112150470763),(1803,4611978786491584626724),(1804,16644571189),(1805,16643530805),(1806,1044962114592628775),(1807,940937797626638517488289628182),(1809,9408915964910768808070),(1810,5172633493308612027649046307143830),(1811,76171182140351090248646813),(1813,1121519463859748928),(1814,51510140682745135012031167555195731990),(1815,74962293160181413904482461),(1816,8449347462419258081413),(1817,1148541614803320989),(1818,32039854985043497655091209),(1819,15638257893),(1820,1121523865060966526),(1821,13245334264205454065726),(1822,1441214007528112145),(1823,7674777876553801015432),(1824,12138466567739165966416),(1826,1711436584253612092),(1827,1139548156356477085),(1828,34156213174255431157792848),(1829,1148557009710866622),(1830,7121289985950399873184),(1831,1080990367291875392),(1832,136355549839465),(1833,8707908163813708087502),(1834,123709890871464),(1835,1148557009375502524),(1836,9408956501705730130095),(1837,1585329197751574557),(1838,114859759342613973703311405),(1841,77078356174462170967818414),(1842,1139548160047816861),(1843,75868803088981791333515432),(1844,11275567157),(1845,136354543149262),(1846,436900847076171858),(1847,122113314206249757130080309),(1848,9335083949318437355677),(1850,77078356138423477672886429),(1851,77078356138425126940483746),(1852,8191210155471317213326),(1853,1148557009912471759),(1854,8302034753246746378385),(1858,21542658055),(1859,15089945617330784911409),(1860,33551454927356013437829124),(1861,124809201172684),(1863,1463728157374275628),(1864,1441187619047596049),(1865,8191286718314249896081),(1866,62568921720526574835605640),(1867,1139536614974398628),(1868,139104865722574),(1869,127008962322565),(1870,107598382910851810972803117),(1871,71939646596769812619509894),(1873,1085491219751624864),(1874,139103053660188),(1875,9408852906269715611783),(1876,77077323035183658147897504),(1877,553978492455714838),(1878,175926223011899),(1880,63477573957288180182837350397078986774),(1881,15238055566999756218455),(1883,1400689311288639550),(1885,1139543212245655721),(1887,6308945927),(1888,4612172442925433061398),(1889,125908712800453),(1890,51510160965155645874642697679431630870),(1891,1026941675950948556),(1892,4685909891719199367190),(1894,9335137989765656592546),(1895,8191250689517230932103),(1896,193520556679197),(1897,1787965337896009732),(1898,108203030288100962368938063),(1900,123314344747334449559617602),(1901,14906410425567597305885),(1902,6490650879657268016648745269075997),(1903,446468079780833630306850659425438015209538),(1906,224854557499398),(1909,1044961022799651021),(1910,123706333732873),(1911,123706333732928),(1912,32038969482772916761501702),(1913,562164749188525324883156363724867061825540),(1915,72544035543912610829885504),(1916,9371702656311170416727),(1917,1013430327178821792),(1918,1148557006153777205),(1919,33853833920188962826453008),(1920,4612194980717128024093),(1927,9408884439714182652111),(1928,51177813418727112107920468847133605894),(1929,57181517570055),(1930,21104029996757999467943174895263260718),(1931,15090882344062843797510),(1933,1148550411634647175),(1934,1010196854899879905402200621122),(1937,500914421643819640010504582637496452988972),(1942,269902968640626434001976442908),(1944,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c25a833713ad 0x33cc33286991b6e 0x153400280d500b6 0x6f610e80b90a42) (w 0xbfc2ea860f1af5 0x23c44eb8d03154a 0x14340867f12ea 0x6f20ebc5210a9a)) (q (w 0x6f606381d70166 0x2e9c63d83b10d41 0x340418b8d990082 0x91420381d31076) (w 0x23c447688e91a3a 0x14340867f0e7a 0x2e4290854d018e 0x1cf45544041843a))) (q (q (w 0x1a646db86c3096a 0x16c1188cf30cca 0x6f4059804101aa 0x148405c80d3031a) (w 0x31c10e800509de 0x1062a68031007e 0x1422069c2b71625 0xe8c05141bd8a4a)) (q (w 0x8ac0c88a891b92 0x2ac0048a77032a 0x33340088031045a 0x133c01f83f90a4a) (w 0x11ec49940118bf2 0xfc29680371d66 0x27842218be88147 0x1b24343893701aa)))) (q (q (q (w 0x304c0088161048a 0x30b4051881b103e 0xc410e8005077a 0xfc02085b1018e) (w 0x206c0de88188023 0x36dc67986988147 0x9140b08dc7006a 0xc410e800509de)) (q (w 0x133c01f80c707f2 0x212c2128ba2832b 0x2ad40e5827d04a2 0x63c5d38a6f0d46) (w 0x2a242878ad5061e 0x17e429684cf043a 0x19a436188f112ea 0x197c02a86cb0f32))) (q (q (w 0x1406a805b0166 0x6543648687003e 0x200402080110146 0xfc06380310b62) (w 0xfc423087be831f 0x38aa0dec42504a2 0x1c420ebc03104fa 0x75c74d81bd07ca)) (q (w 0x29c20dec03104fa 0x23e44dc81a30282 0x2cc0c7816f037a 0x1a1c05b80d500b6) (w 0x65436186c912ea 0x31c055821d000a 0x28c296803f0b62 0x133c01880410022))))) (q (q (q (q (w 0xc405c818c831f 0x213406982f0831b 0x87421282511776 0x14b401f80c70062) (w 0x34c13e8a0c81a7 0x28c0c6818f112a 0x4602080310022 0x209c01b8ec91865)) (q (w 0xfc06380310083 0x4605580111142 0x2ac01880411141 0x208a020c03f018e) (w 0x28e00885290a5a 0x34e42a82511045 0x6362be83851d3d 0x27e46648d6d02c2))) (q (q (w 0x19a401a83170f2e 0x1aa435187a70cbe 0x31c1fc800509de 0xce458f82bd0576) (w 0x1cac23d860d0efe 0x63e05c80b31d66 0x65614281b10c59 0x3acc3bf86b5031e)) (q (w 0x21440c7c21d0c1a 0x207c0c741b180ba 0xc405181b104a2 0x63e0208011007e) (w 0x22ec44c852918a5 0x27420d8c0110bf2 0x23c44cf8bd706da 0x1b0c23f848103a2)))) (q (q (q (w 0x2e846408d6304c2 0x31c002884b04fa 0x13bc28481690c1a 0x63c0d880110062) (w 0x28c01f804105e2 0x190401b88228083 0x5a6008803f0082 0x5a44df82c904a5)) (q (w 0x1904018822d006e 0xde051803f0082 0x164c01b817b1b65 0x1b243348405061e) (w 0xc465a82af1a3a 0x33642f48c5f08e6 0x104051803f018e 0xf540e3804882d3))) (q (q (w 0x29ec2e484b70736 0x295456682e30b9e 0x312c0f0816904a6 0x1b243348405061e) (w 0x317c15784731a3a 0x32242c985e9196a 0xc4116880f19b2 0x1fdc06383f90156)) (q (w 0x28c01f84ef0082 0xc4629889c8063 0x442fc80a3006e 0xc66d484368023) (w 0x17dc32884df0ca5 0x2daa01bc4910846 0x30f201fc4cb0a36 0x33420b404188c2)))))) (q (q (q (q (q (w 0x37c44e7404987d2 0x2ae15883668147 0x11cc24986ff102d 0x11cc24c8ef882d3) (w 0x42c015417b9046 0x171466581e90f3e 0x2dec31d86390876 0x1f6c2818225046a)) (q (w 0x63e2fd86090a5e 0xa52015c2050055 0x3b320d8c79f147e 0x1734085863303d2) (w 0x186c0d882050056 0x3cc40cf8bdb031e 0x103c008830f0fb6 0x17ec20686090a32))) (q (q (w 0x1c1c39b86fb0822 0x2552015c04f019a 0x34a2027c7990ea2 0x63e00884a51b4e) (w 0x6f63cf8a3f16c5 0x1f6c20284731699 0x310c4938a9283af 0x347412282af02c2)) (q (w 0x384c10c80c7043a 0x1b2c3448ca70f3e 0x17dc3ed81d70e3a 0x31c008881d062a) (w 0x2dc00141d7902e 0x75c0f0c7bb049a 0x1854351418f831e 0x79622389b683af)))) (q (q (q (w 0xa343cf87bb077e 0x18343ed820f0432 0x8160c7882904de 0x28643dd80b70ee1) (w 0x134c4138395102e 0x17241ce8ce4846b 0x2bbc2b182030ba2 0x209c11a881b0a5e)) (q (w 0x9bc55a42038fb6 0x27e40ca8b6d02ce 0x329c001879f043a 0x1a2433888f1049a) (w 0x31c38e87150266 0x24e423d83150652 0x1f6c409881b0a5e 0x20a43068011103a))) (q (q (w 0x4ce1018819031e 0x198449c857d1aad 0x8d63128011103a 0x7a437b80810361) (w 0xca42be81610e32 0xc546ab80c718fe 0x19b44db41b18a3a 0x94e1f0879f077e)) (q (w 0x1c1a0bac04d02e9 0x128c06780cd19c6 0x94c0408115021e 0x6c440b83e104d6) (w 0x2a4c11a86070c06 0x9bc10282df0532 0x147430686250fb6 0x4cc2698547103a))))) (q (q (q (q (w 0xc08e821d0022 0x63c4148819049a 0x2ea20d8c20303c2 0xf840668b970456) (w 0xb0458f88170bf6 0x8164148625055e 0x1c0c39b81950641 0xbfc189897511e2)) (q (w 0x95c51d86810d12 0x83c1df8ca716c2 0x310c174879f147e 0x207c40980bd040a) (w 0x151c28e84cb0fb6 0x331410e813309a6 0x4743068011103a 0x20a440c824d0006))) (q (q (w 0x6c410181e1031e 0x24c57a8bde840b 0x44c1df807908e6 0x3743cf8a3f021e) (w 0x7ac107821905c2 0x349a03cc11d0fb6 0x1dd424e88070c46 0x205c2fd83e10842)) (q (w 0xba415782c1163e 0x4740d8820500f2 0x63c4148625049a 0x151c10181e11032) (w 0x1e6008813309a6 0xee46148ea30695 0x1e421282d11dde 0x3765078e6880f3)))) (q (q (q (w 0x37424c81691051 0x20741268003084a 0x37603c88230022 0x108c008887f0121) (w 0x20644c48998821f 0x208c008881d01ba 0x2684724411380f2 0x392c239857d0452)) (q (w 0xe5463a87e10c9e 0x20a42fb87db0c2e 0x205c0088ca50226 0x37440c83bd0842) (w 0x82099c0791046 0x7da0b4c54d0aa6 0x5a42dd85c30b06 0x2dbc32c86b10dce))) (q (q (w 0x26943b3828916f2 0x17c02d88f111d2 0x1cac397873100c2 0x111c2598cbb0e5a) (w 0xfea0c7c315077a 0x31c61a84051986 0x20a438b874b0592 0x108440b83150226)) (q (w 0x4440e8079194a 0x7862398b648363 0x182c12686a10005 0x10f422182c91a5e) (w 0x160c2c081e1095a 0x20a440f85bb0afa 0x4cc41383bd0226 0x208c06e8819194a))))))) (q (q (q (q (q (q (w 0x204c008881d00f2 0x6c43b2872f0f0a 0x129c2f48e5283c3 0x2f243298d2f0c0e) (w 0x44c41485f70592 0x7842a6881b0a96 0x1e44118133104e 0x31c2648c168407)) (q (w 0x93430382991906 0xc54089882915f6 0x108440b818f0f76 0x152c40982d1103a) (w 0x7ac0f0854d1036 0x209c101857d1a16 0x1d9406e88190266 0x208c0088ca50362))) (q (q (w 0xa64733420580f2 0x2bec6ff824d0c0e 0x342c0f5820508e6 0x153440d82030afa) (w 0x6c43b281e10a96 0x4cc413818f0f76 0x204c2108ca5102e 0x208c008881d05a2)) (q (w 0x20a406e881900f2 0xef44db41138226 0x63e4f1862a8267 0x3b0c1a5846b1bd9) (w 0x26940b4830f11ce 0x206c1de89e10e5e 0xf84349818f0a9a 0x182428c88230022)))) (q (q (q (w 0x34ac47a418f8bee 0x31c6fb8c2d10a6 0x1aa4376818f102e 0x2074411881f1026) (w 0x1b2c4e3418f8022 0x27845fc8737039e 0x63c2c18165077a 0x17dc30485191046)) (q (w 0x9dc1428011103a 0x39b20c7c2870f76 0x2d0c6ff881708e6 0x63c30585d50363) (w 0xc03c80dd1032 0x20620c7c113049a 0x175430580dd0362 0x37440c818f0266))) (q (q (w 0x3172099c0791046 0x2e5c40b80c71bee 0x204c11980250166 0x874008881d103e) (w 0x1dbc1ec83f0831f 0x87428c818f0d6a 0x2f1427d86a08363 0x73e39b87510f16)) (q (w 0x7860b28d71153d 0x392423c8b97102d 0x1b2c0f089650766 0xa1413b8d41039e) (w 0x207c40981b10c52 0x10ec28c8011103a 0x205a0d8c443087a 0x73e4748b971bca))))) (q (q (q (q (w 0x9dc6a085bb0ec2 0x20744098629050a 0x110c21e843b0022 0x73c35a41e1877a) (w 0x20742ec81e1031e 0x10f421d85190022 0x23dc3f041cf8886 0x2f144b281a30586)) (q (w 0x1af43a3893709f6 0x1844313818f0d6a 0x110c0e781b10c16 0x204c099843b087a) (w 0x37440c87db103e 0x182428c80791046 0xc008881d0bee 0x2e5a099c113049a))) (q (q (w 0x24b42398a6b0da6 0x206431287bb088e 0x1834008881d0afe 0x1a5c51f418f9052) (w 0xef44d4822f17f2 0x67c652811d019a 0x17ec1f08be1061e 0x29ac0dc87750122)) (q (w 0x1164496834b08e6 0x15fc40c843b08d6 0x20a43068011103a 0x3740898133031e) (w 0x205a089c0791046 0x208c008881d1312 0x20a406e881900f2 0x44e0998113172e)))) (q (q (q (w 0x4ce1148ec31bd9 0x9340018a191cd1 0xa0c7c113104e 0x44c413824d1dfa) (w 0x44c4c488288227 0x1e44118011103a 0x63c40b80dd1032 0x239c1d189ac80f3)) (q (w 0x2c0206ec5ff0942 0x196a089c1270432 0x47416484a5019a 0x6c62538e92831f) (w 0x131426384951ca9 0xd2c24584c08373 0x30a40dc83c51caa 0x344c14c80748373))) (q (q (w 0x1d61aa811d106e 0x73e2a88def09b1 0x35dc1848d131d8d 0x46c5a080691652) (w 0x80e7228b0883c3 0x2092102c0111049 0x36ec492420f884a 0x7c4d28bcb1b1e)) (q (w 0x83c40c850508ca 0x17742ec83db163a 0xc546348f13080a 0x81440e8ca516f2) (w 0x31c411881f1026 0x1d1c47488ed102e 0xf2102c2b50562 0x1cac3b085c303e6)))))) (q (q (q (q (q (w 0xfe440f8205077a 0x31c6168df71a56 0xad441182b11032 0xf6467542059026) (w 0x1c5c4d28403067a 0x204c18a83bd08ca 0x31c6fb8c2d103e 0x81640c8823040a)) (q (w 0x10ba107c48f0ff9 0x209c40980c71dda 0x260210cc011103a 0x319c32742338796) (w 0x12945c542358b36 0x10841f0837e849b 0x1545fe8a3684a7 0x31c4d8882911c6))) (q (q (w 0xc008881d0fb6 0x1bc3dd80791022 0xef45ef88230f3e 0x12c43dd83ad062a) (w 0x205c008881d173a 0x23a459382ee84af 0x95c39b872b0d12 0xd840638c2d103e)) (q (w 0x95e40b8011103a 0x68c03989eb08a9 0x1f6c62a8b8d04da 0x1e4129881706c2) (w 0xa0416940738bee 0x1cc4118afd1012 0x1b3c535847308d6 0x30b440f881308f2)))) (q (q (q (w 0x31c03c881104ae 0x205c001882706c2 0x68c56b407384a6 0xb6457e82af1af2) (w 0x17dc36780730212 0x95c2398a6b08f2 0x207c40980c7185a 0x205c03c88110fb6)) (q (w 0x1ce413836104a6 0x3546a98b791c69 0x23a434180c7185a 0x204c03986d90dba) (w 0x205c1b08827103e 0x1ce008881d04a6 0xc1c51d851d1035 0x18bc5b783f50956))) (q (q (w 0x10145d3870107b2 0x207c4098d5318d2 0x95e5bc831506c2 0x3061a780b90181) (w 0x9861b0881f1026 0x204413e80c704ad 0x4440e846b00f2 0x9ae21e8ab284af)) (q (w 0x2a213cc47902fd 0x24dc13c87010182 0x95c3c587890d12 0xd8440f881316f2) (w 0x4440e831504d6 0x9845f480d48183 0x23a4344872b04f2 0xc5413580c10e3a))))) (q (q (q (q (w 0x20741b0881f1026 0x1cc05b87bb0022 0x1ce1298817104e 0x3066388bc90695) (w 0x94e1ac849b1655 0x32944f083bd1455 0xd2a12bc0111046 0x9e621882618946)) (q (w 0x25dc40d851d0379 0x95c185802d005e 0x2f4066830f0e0e 0x1dd464780911a52) (w 0x12a4008881d04f2 0x10ec32e82fd00e6 0x2df44144257972e 0xa36253882884f3))) (q (q (w 0x272a113c2270005 0x4440e8315018e 0x95c40b843b052b 0x26c414642c188e6) (w 0x20441f883e30696 0xa36008881d00f2 0x357c41482af0181 0x4440e86051362)) (q (w 0x1c7436580791022 0x238c202882300be 0xc5475f81d9088e 0x2074063828d052a) (w 0x26d2060c4730022 0x302146c60f087a 0x205c03988270582 0xc7455840c184ae)))) (q (q (q (w 0x329445342959396 0x10f41a787010022 0xb0640f84431026 0x166432982af0191) (w 0xd2c1c287010582 0x204440f88131462 0x1eec221843d00f2 0x35444cb40c9888e)) (q (w 0x3244148a6b03b6 0x4440e80791022 0x29ac6b140c9902e 0x205c03c88111052) (w 0x46c5fe8e3e83b7 0x208c02a8a3f075a 0x1f6c0ec88e314ce 0x5d41cf42c1862a))) (q (q (w 0x6c404a809d00da 0xb6416e82af03d6 0x2dbc5bc871d0dc6 0x20743ed881300aa) (w 0x20c03c88110022 0x16641e48bac812b 0x25451d8519194a 0x4440e83150fb6)) (q (w 0x69422a40958bee 0x1e440888270f3e 0x2520d2c257102e 0xb0425581a50236) (w 0x1c040ed8a310696 0x32400180c71aa6 0x4440e881f1026 0x95c40b80c100e6)))))))) (q (q (q (q (q (q (q (w 0x111c3dd8443087a 0x27f40d24095904e 0x354c4b281cb04da 0x9d400180c703b6) (w 0x254137827d0502 0x20443ed881f1026 0x10ec12b881700f2 0x111c3dd8443087a)) (q (w 0x28c44144095904e 0x207403c88111362 0x3261a588170022 0x261c4928c711045) (w 0xad405c80b307fa 0x8743e78679055e 0x207440f8813018e 0x9f45be88290022))) (q (q (w 0x1cc06480791022 0x209c04a8257102e 0x22c4279882a834b 0x7c2198c35040a) (w 0x23c447482d301aa 0x1cb439586cb0d12 0x249433c803d0e6e 0x1e4408881f1026)) (q (w 0x39c008881d0952 0x6941c285b1018e 0x209c04a80730192 0x2d2201ec257102e) (w 0x1e7c0db81bf0236 0x36242f683bb0476 0x31c43268b8d055e 0x207c40985f70b32)))) (q (q (q (w 0x6de03c88110fb6 0x208c0db8a6b0529 0x69400180c7007a 0x1e440888130192) (w 0x304008881d00e6 0x2544138257102e 0x19341578d9e807b 0x29ac2fb859918e2)) (q (w 0x205c03c881117fe 0xb646a286d88193 0x19441578315034b 0x4440e85f70c3a) (w 0xd2c13c80791022 0x208c40b80c70192 0x16cc77940c98f76 0xb7431885530b6e))) (q (q (w 0x1cb439586e311e2 0x2d405889e10e6e 0x42406480c7185a 0x30404a803d0f76) (w 0x207c0398257102e 0x2044008881d104e 0xa7c001403d80f2 0x2560a6800280e7)) (q (w 0xa060c22d0455 0x54c00140c98476 0x54e11682a6829b 0xa0dbc2370005) (w 0xa4400141bf844a 0x816149800283b7 0xa0aac1550005 0x8b4154415982b2))))) (q (q (q (q (w 0x8ae1518002844b 0xa11bc2a10005 0x26cc001423b944a 0xa4611682ac84f3) (w 0xa057c0af0005 0x2c940014293968e 0xa7e4c28002852b 0xa150cbf50005)) (q (w 0x9b400142a39b0e 0xa9e73b800284db 0xdaa154ccbf0005 0x35fc00142ad845a) (w 0x95611682548583 0xa161c22d1c29 0x3014001415b82b6 0xb861168c3085a7))) (q (q (w 0x29d2171c57b0005 0x20b4001422d845a 0x3e607c800285df 0xa07ac0f50005) (w 0xe4c24140038056 0x1164235804a8057 0x5940f78a3885e3 0xbfc3718a348643)) (q (w 0xef42dd88e10eda 0x113c138883e866f 0x11dc19b854f1ac2 0x2dc1de886508fa) (w 0xf045424271856e 0x12f43d4847303ea 0x220c2128779155a 0x5943e2827108da)))) (q (q (q (w 0x134c26580a3016e 0x147c2d8885d1112 0x282444882b70afe 0x282452688908147) (w 0x28c442888f1092 0x9c644788831092 0x244c5608a870aed 0xcde2bf821d11da)) (q (w 0x27842dd8d4f0fe5 0x1b64395876105b2 0x21940f9847d066e 0x15fc28f83210b82) (w 0xc8610e83bd056e 0xcde30f81bf0be9 0xce611d8a8b04d9 0x76e0df81db0191))) (q (q (w 0x2f8a19ec5ff16b5 0x39416d436784ea 0x50c2ab40938126 0x38145e640e5850a) (w 0x1a2406a805b06d7 0xe1e4f087370dc6 0x175465c438f818e 0xeee2248c98873f)) (q (w 0x10121eac11f19c1 0x244c4748b731d62 0xfee0d58e9c87d3 0x17fc30e849b0c99) (w 0x10362488ea887fb 0xb6462882590515 0x96615b86e30d96 0x103e10e827b1625)))))) (q (q (q (q (q (w 0xadc58985d71a0d 0x9ec52488908823 0x2e4c5c3441584fa 0x52605581488847) (w 0x18e40768e070549 0x3b62a586170c6e 0x2122218c9df111d 0x158c7294415882a)) (q (w 0x58a219c4711d16 0x13b20b1c3e507c6 0x2d5a22ac56702b2 0x244c4a044658bc6) (w 0x11ec4a0446f91d2 0x322238c91311d2 0x1274130415982b2 0x120e2358bae84c3))) (q (q (w 0xfc2245c8c907e9 0xf8404884a319ca 0x982048c8250842 0x209421083e106fe) (w 0x1b8c4ff809884c3 0xbc0168003037a 0xe1c32e882305fa 0x20643dd85191052)) (q (w 0x182406e870702ba 0x5d421d845f08da 0x2e5c79880bd019a 0x9845f084171a52) (w 0x204c40f8091033e 0xf8403c88110022 0xe41285fb0842 0x2192048c0dd0265)))) (q (q (q (w 0x42c0874133877a 0x38e42488a0b006e 0x95c40c84211052 0x204201bc8250006) (w 0x10ec01b882714b2 0x20645cb84610212 0xc412807904ae 0x1e468388108007)) (q (w 0x4440e857f0c1a 0x1e2c5374037904a 0x43e30686710566 0x12f41e5816307e1) (w 0x57641284250ffa 0x204401b8823192a 0x42201bc82500f2 0x109403c803711fe))) (q (q (w 0xd1201bc625104a 0x36bc18a8061108a 0x208c09183ad0f3e 0x20740ae84c1097a) (w 0x205c03c88110022 0x109471c85190006 0xdc414825b0f76 0xc546134109904a)) (q (w 0x20746d786dd134a 0x209403c88110022 0x1e7c28c8003102e 0x19ac10c881a82eb) (w 0x205c09181751046 0x109471c86250006 0x2094414825b0f76 0x208c1e38174837b))))) (q (q (q (q (w 0x39540de81b9098a 0x38e412d87bb0212 0x209421280371052 0xe746848828806f) (w 0x30043cf834b12f2 0x12f441181230fb2 0x117c3ff815d0982 0x4440e803704ca)) (q (w 0xc40b80791022 0x208a01bc825084a 0x10ec6728599071e 0x207c2fb8d091bd2) (w 0x1e440888130fb6 0x206401e8003102e 0x2072084c825006e 0x204440b80111362))) (q (q (w 0x424414882500f2 0x42601b88190006 0x576304852f0729 0x20720bacaef0729) (w 0x383c41480111312 0xf408487bb08da 0xc40b88250fb6 0x208a0dcc0371032)) (q (w 0xc40b81b902ea 0xf408487bb08da 0xde41280371032 0x31c0bd81d91031) (w 0x2094008881d0b62 0xdc2398003102e 0xe6c1d385c68213 0x14bc2b18aef19ca)))) (q (q (q (w 0x20940848823006e 0x4260018817072a 0x1e44088d631051 0x205c412803708e6) (w 0x126408488270006 0x42401e8819006e 0xec42dd4003904a 0xf66768aa0806f)) (q (w 0x1e658781cd1541 0x4261c4889b1181 0x27820bacbd312e1 0x80a0bdc5bb144e) (w 0xa0dcc38904fa 0x49466841bd83f6 0x125c73e41cd88be 0x80e606888e83f7))) (q (q (w 0x345408181fb0ca9 0x276c3ef8c6b053a 0x117c0e68425024a 0x8661288002839b) (w 0x95e00882511949 0x147c130c2ad1169 0x4dc12b88cb111e 0x114c6b9829684af)) (q (w 0x98214bc5190432 0x94444788ab0a3a 0x73409b8257052e 0x36144ed42578006) (w 0xc1288261900a 0xace2448772852f 0x3932111c2230005 0x223c1ca89571246))))))) (q (q (q (q (q (q (w 0x15bc30d89a3084a 0x12a4611863b1662 0xa6c14b880105a2 0x2f944b1429b88be) (w 0x73417389db084a 0xa6c14e8355052e 0x15f46e985ba8537 0x38442618653075a)) (q (w 0x2041eb84c28697 0x234c0f486ff08e6 0xb9c16f834b0b4e 0x8e40b080c71196) (w 0xc4ab88b5062a 0x152c21882ad04ae 0x18ec567828f0c6e 0x73414d804b0c32))) (q (q (w 0x86414b880108be 0x2f94092896284af 0x73412b841f0ffe 0x92c0014125852e) (w 0x25f2092c125039b 0x50414a424b873a 0x90e12185db09b2 0x270c587805b1de1)) (q (w 0x1b643cc80d505b2 0x1b2447686cb0d0e 0x95e15b80c7000a 0x270c57f8af91de1) (w 0x1b8c344891305b2 0x91c00287450e76 0xd02147c0c7056e 0x147472888b50542)))) (q (q (q (w 0xadc12b828f0486 0x215c45588d30fa6 0x16fc0638805117e 0x152c447863b0c16) (w 0x49422f8c231306 0x7c74442439aaa 0x1d9c1238a971b4a 0x244c1c88d470d06)) (q (w 0x1b7c7428f1711da 0x31c00286d90dba 0x232c15b82d9056e 0x22fc42b88ab11a6) (w 0x201415388d284af 0xb6415b845f1aaa 0xa5e6aa88ca851f 0xa6e402845f054d))) (q (q (w 0x104457084810b19 0xa6c46982b71296 0x355440282790396 0x23b414b80c704de) (w 0x3a14578875d11d2 0x9bc002828f0db2 0x35543e9428f852e 0x101c2398d74852f)) (q (w 0x1a0c180801f116a 0x1b6436e88e9134a 0x190445f80c70952 0x1ec40918dd68537) (w 0xe8439e829b0b52 0x22fc45582571ca2 0x31c092845f1aaa 0x200413c81cb0b62))))) (q (q (q (q (w 0x9bc14b828f0b62 0x215a121c2430456 0x90e09282431aaa 0x90e1218d55111d) (w 0x117c21287831689 0x13a147c85704af 0x13e15b8c810d96 0x13c469811f1bad)) (q (w 0x3152027c45f1196 0x316214bcbb31c22 0x329c20287b108e6 0x3514364867f0cd2) (w 0xa5c46982b71902 0xc543e9804f1c12 0x22d406380b70a3a 0x95c40288ab055a))) (q (q (w 0x1264449404f88be 0x22343bc84bd0146 0x10944438b450a6a 0x13c442888f0022) (w 0x494147824308be 0x8fc1ee8c68809f 0xa051c005130e 0x15ac37f423f809e)) (q (w 0x932121c0c70afe 0x3464001424d8bfe 0x38044e342578a32 0xa3e15e88ed1226) (w 0xc032806310f1 0xd641aa83d6852f 0x5460a880028537 0x18ba150c5310005)))) (q (q (q (w 0x2e6c00142a78cda 0x2ac34842df8922 0x143c71185128157 0xc75d804e85cf) (w 0xd066aa8002809f 0x4fe5f3813f1ae5 0xc6aa846d04bd 0x14d43028b448697)) (q (w 0x1dba1acc0030696 0x21d436c814303ae 0x75e58982d91276 0xabc1cd8e0f1126) (w 0x2242ce81e90b9e 0xf9417c816302d6 0x72c0ff83f507b2 0x132c3f6885d1112))) (q (q (w 0x221405c8011110e 0x15a46aa821d0a6a 0xd2c31b80031782 0x1fb4152825e8113) (w 0xd2c31d80031aaa 0x224c15b81d6870f 0x16742e7839b1c1e 0x3042fa83d902c6)) (q (w 0x72c0ff80890016 0x18dc2b483870336 0x151c3f6885d1112 0x2e400888870996) (w 0x87429a8359110a 0x2e001834b1aaa 0x244c3b7887d07bd 0xb6405f86d9000e)))))) (q (q (q (q (q (w 0x185c44982b71626 0x132c05c800b0c16 0x221c3ab885d110a 0x87402788830022) (w 0x1992003c0031aaa 0x38240e58d930166 0x1c05c827b0f8a 0x355410e8757027e)) (q (w 0x1fb442e88890696 0x291c0018011110e 0x12c7328152800f 0x2f240c8819b035a) (w 0x447318e4b1836 0x3922005c5f70c2e 0x291c168815301da 0x1fb454a8883077a))) (q (q (w 0x64444688870a3e 0x185c327857d0336 0x6b423980111cc6 0x17dc72580071836) (w 0x97a044c2af009f 0x1fb41668c9308ce 0x20fa060c617009e 0x10ec0608883082a)) (q (w 0xb4402782cd1926 0x185c003888d0fda 0xc6aa8a470112 0x2264ad8646809f) (w 0x221c42e88890641 0x224c003888d0022 0x3065238341009e 0x304441812504e1)))) (q (q (q (w 0x1c446804f1126 0x1e1a08011110e 0xa027c3c11acd 0x53400140c18a56) (w 0x25604a800281db 0xa09fc5330005 0x554001414d82de 0x5560b6800282a7)) (q (w 0x18da0b6c9570005 0x23c4153416f902a 0x2b341cc85ce8337 0x148c6b7859316ee) (w 0x234c09988ca835b 0x29bc0ba8d228267 0x23c43a3891310de 0x110c21e87630ec2))) (q (q (w 0x153426589170b76 0x147c2bf83bd0c1a 0x75e75b890c82eb 0x12a138c51f1169) (w 0x171a13dc49b0942 0x442d780030a6a 0x21e417a81990e22 0x19041bd837106a2)) (q (w 0x17dc29a8c528697 0xd2c4068003100a 0xa1a5c71105ea 0x94443c4359830e) (w 0xc321c4c003070f 0x14bc66e434b8696 0x3221c7c34b0e22 0x118400d82ab016e))))) (q (q (q (q (w 0x14bc212838f1936 0x2ce417d8711100a 0xe240ce813d0326 0xa3200dc34b05ea) (w 0x339c388413d9c8a 0x20140cec0030327 0xd2e17a87270557 0x1d6a1c7c5350005)) (q (w 0x1540c3821700c2 0x1c4429a813b1672 0x4ee17a88050006 0x243c063842f0e19) (w 0x20345dd83ed1782 0xd2c38482eb045e 0x1ca400187110a6a 0x4ec17a88050022))) (q (q (w 0x1d6c3988bde830f 0x34141a182170dee 0x66417e830d062a 0x1ca400187110a6a) (w 0x4ec17a88050022 0x6c39a847b0c82 0x1ca200dc1870696 0x6c38480110a3a)) (q (w 0x31c4761401b90f2 0x203415785f71792 0x139c2a583350f9e 0x1c9c12887e30272) (w 0x326c38682f50326 0xbec59c801b0a5e 0x21e41a080030e22 0x24a473d835e8037)))) (q (q (q (w 0x1cd209cc5f71766 0x4e438789b1047e 0x1c9c40280110e52 0x376c38887e30556) (w 0xc1c3870d0036 0x2bbc29784328273 0x16fc2128d55072a 0xd4c1ab835d0ee6)) (q (w 0x4ee38687110272 0x3dc0ae85f70e1d 0xfbc21d8dc51aaa 0xbe400d87110276) (w 0x1c343b983890e16 0x4e41ab835d06a6 0x2dc75283f481ef 0xd5c17c801b01ee))) (q (q (w 0x239207bc70d0272 0x1c9c43c8139871e 0x3b5207bc71101ee 0x1504161413b8a36) (w 0x61e2ff869282bb 0x94a0c9c35115a1 0x48c59741998bfe 0x44e1e78112845f)) (q (w 0x34ca0fdc12303f5 0x14ec2a442518a7a 0xaae28e893484a7 0x56a161c58b1585) (w 0x14ec5a7415b9002 0xbee15b883485eb 0x83219ac11b15d1 0x2140ee420d823a))))))))) (q (q (q (q (q (q (q (q (w 0x776421883c810b 0x1e207cc01701f1 0x17f4173407983a2 0xe62f2803885cf) (w 0xce2090c1211065 0x81c00143398236 0x8261048002840f 0xa105c20b0005)) (q (w 0x84c001414f829e 0x85610a80028427 0xa10bc2170005 0x7f400141ff83fe) (w 0x60e0c1800283fb 0xa032c0650005 0x614001406380c6 0x6060c08002830b))) (q (q (w 0xa0b5c16b0005 0x129419e400382ae 0xd0e0a984e882af 0xd0a1a5c17706b1) (w 0x9f452c43538542 0x6760ce887886af 0xfcc2f2838f0c11 0x6e00d871110f2)) (q (w 0x6e00d842510f1 0x27521aec3890e15 0xd7e1da84430aba 0xb3c332834f1af2) (w 0x2e405987571aa6 0x31c5898c2d070f 0x9f436b82eb043a 0x3dc00d873506ba)))) (q (q (q (w 0x67439380110e52 0x21e41a0801b90f2 0x6763658ad881ef 0x334a175c3e50e71) (w 0x4a4563435d805e 0x19404f4389842e 0x194a1cac06b0412 0x213a1cdc2cd0b42)) (q (w 0x12e21d3c0110432 0x7fc0d043dd8102 0x123c159420b8416 0x159418384ec8567) (w 0xfb61f089d287bf 0x78c680830f1489 0x2a4c2d080350396 0x4ac0818a5d01ee))) (q (q (w 0x1f4c2f283d907ca 0x2dc05c80b307ea 0xfb4447850b06a2 0x1334277887708ba) (w 0x54c00184e50ade 0x146418384cf09d2 0x105621283550326 0x1054116c22d13b5)) (q (w 0x15bc266857302a6 0x64c26784e509d2 0x1174183851906aa 0x33dc7294415884a) (w 0x9c44658565082f 0xd541a88519082a 0x1056212845d060e 0x10c610a82a10ba1))))) (q (q (q (q (w 0x10ce3d88dcd14fd 0xc1c1aa8351082d 0x33da229c38108ba 0x13aa244c45d060e) (w 0xe0418384890302 0x33dc275418188a6 0x3dc1f283f48703 0xf3404f806500c6)) (q (w 0x1174183812d0426 0x151403c86a0825b 0x234c3068979183e 0xdd42b788d10fce) (w 0x21dc45f83610a96 0x22d40638c2080f3 0x15f405e8a7c88a7 0x114c4698c6f16a2))) (q (q (w 0x247403c8383096e 0xc5440284a91246 0xf042d882d1116a 0x1e6489874711d2) (w 0x132421b851711a5 0x13ac56d84b70bc6 0x1e42b981510706 0x1bcc37888f10e8e)) (q (w 0xc541a885b10866 0x1e66e687b1116a 0x5461e585650861 0xc1c22e81810705) (w 0xddc03c81cc8303 0x10541aa81811ba2 0x117418383ed111e 0x1e621281511196)))) (q (q (q (w 0xf043f3845311a5 0x133409687b11b9a 0x232c03c83750ade 0xc1c1f6888f02a2) (w 0x26a03cc42508ba 0xa8420b412d8402 0xc1c1aa83510aca 0x21142d4418188ba)) (q (w 0x1bc100c7b10866 0x54c13e80b70fa6 0x22d420a8381062a 0x6044658857111e) (w 0x1e422e830707da 0x24a1bbc42511a2 0x1bec05e86e30cf6 0x373421981f51476))) (q (q (w 0x12ec25b8dd10f62 0x90c4694093875a 0x24c1c18377121e 0x1e442b81811196) (w 0xfb444788b5062a 0x109420a845d060e 0x2ccc67a437786aa 0x7cc0f783010dfe)) (q (w 0x1e1437189a513e6 0x21dc45f878b0efe 0xc0646888570fa6 0x821c0c2b110ad) (w 0xec437485bb0dea 0xe044b286a71a82 0x27cc16c81f303de 0xa0c43b88bf09a6)))))) (q (q (q (q (q (w 0xe0646888570fa6 0xd8a01bc581006d 0x1c043728b6f016a 0x26943b38b79006e) (w 0x1b6436e86df11d2 0x21dc45f84d30702 0x18c422087d3062a 0x215c3e982830602)) (q (w 0x2646e6430191a2 0xbe4214808711c6 0x9bc0198631018e 0x17cc06481850306) (w 0xfd417581a10686 0x2f5c0a981db19ee 0x10941f6888f100a 0x37ac3bf40878c1e))) (q (q (w 0x223c18a83db010e 0xd8a043c42507da 0x1c043728b6f1a2e 0x26943b38b79006e) (w 0x1dfc3c2878711d2 0xec40104183862a 0x2dbc16787010dda 0x40a010c05f00b6)) (q (w 0x1c7c0c2c63104de 0x4a401083450762 0x21dc45f84a90866 0x4a40c2402181ce) (w 0x13c01b87b10e3e 0x39c43b88bf0952 0x26945bc8020809f 0x13c3b0876511d2)))) (q (q (q (w 0x12a418080870306 0xc5443b88bf09a6 0x234442b83ed111e 0x7f45da4021884a) (w 0x13342b98020809f 0x24c1bb854b0ade 0xc5420a835506c2 0x232c42b888f116a)) (q (w 0xc1c1f684250302 0x8b2010c07908ba 0x15bc266857305a2 0xd4471b8e530686) (w 0xd540c9845d099e 0x1e618384250042 0x4b41378dcd0d6d 0xf9417c812b0206))) (q (q (w 0xc05b83f50fa6 0x13a42b784cd0282 0x38dc7298eeb0686 0x20141a8807910ae) (w 0x117418383ed111e 0x133c1aa8193084a 0x183415340218042 0x1dbc26982f280f3)) (q (w 0xdf401783d9061a 0x9dc08183f10d46 0x38dc273408784de 0x11440254093899e) (w 0x60e1c78bba8303 0x22720c2c4a50ee9 0x8644258b6b0306 0xc2c44a851d0996))))) (q (q (q (q (w 0x27c417e80cd15d6 0x12945f08b970876 0x4444b85f70fe2 0x227c1a0818507c2) (w 0x11ac18383f6819b 0xb842f784e68307 0xf84048418587e2 0x8b655387f88123)) (q (w 0x38dc267800314ad 0xb8618589f0854f 0x200a175c13f0c11 0x1dd418784731c76) (w 0xafa17cc5fb1816 0x8f405142bf8d3e 0x8f60318bb88147 0x2512180c20900da))) (q (q (w 0x2dba15cc2b90b16 0x50c26c436396f2 0xa142ad8a8f0ab6 0xe061cc863e86ef) (w 0x8d21c1c5ff142d 0x202c31b827906e6 0xcf211ac6170ad2 0x5546e7432b8656)) (q (w 0x6407b43738182 0x104a007c00f002a 0x3a9c2ef40158702 0x68200cc5ff0922) (w 0xba430f85a1040e 0x602103c6510ca6 0x12a0c0c3f106fe 0x33821bfc7eb1062)))) (q (q (q (w 0x125c00743818256 0xd3a1d6cc290772 0x940a443b99d0e 0x21b45ec841287db) (w 0x17fc32886530bd6 0xa8422a824c8827 0x1bc03f804a849b 0x12a03fc09b013a)) (q (w 0x12e03f83cd078e 0x319404dcbc9001d 0x105e041800e882b 0x10c616484a50825) (w 0x1944174861f02d9 0xa7e30b829e82db 0xf4a229c21306b1 0x27c6f981c906ea))) (q (q (w 0x34821bac20900da 0xff400744558b42 0x27a11acc79046a 0xff608d806d0412) (w 0x32ca22ec5fd1709 0x12262fe83730bd2 0x53403180cf00a5 0x8240834053864e)) (q (w 0x16618b8058820f 0x24c422e820b13c9 0x164c2fe849914da 0x7a2193ccb70182) (w 0xb3422ec08103fa 0x276224ac5a102aa 0x15bc487449786f6 0x127619b81a08937))))))) (q (q (q (q (q (q (w 0x2672039c07302b1 0x18740074159837e 0x12442ff8c650ca2 0x12ae13b8b0a8943) (w 0x395c11a859b04f1 0x9f435c44b58bfe 0x12e60308752896f 0xe746c4820914c1)) (q (w 0x10dc328864d0106 0x19438844379002 0x2541ba44bb80c6 0x20041668d890476) (w 0xb3622b800e812b 0x19407d80db0035 0x2e64235806f00c6 0x1bc11e401b842e))) (q (q (w 0xdd60f0800f01ee 0xd62126c30b0499 0x10c22bc1530542 0x10e191841d009a) (w 0x5c006801301ed 0x4e093892a801b 0x360a001c0031c61 0x41404c40178e3e)) (q (w 0x2a440c0404d872a 0x27d2082c3e1083e 0x164c564846506e6 0x55424e4181801a) (w 0x3468f84cf05de 0xb7e00682de8647 0x272232cec31651 0x27608d8b99082e)))) (q (q (q (w 0x2e6404e83c9001d 0x11f4127409d842e 0x27608d809c849f 0x11f41d7858910c9) (w 0x37a45d98870882f 0x2d7a24ec00d0bfe 0x12f63d88dcd077e 0x2442262c1d11505)) (q (w 0xadc1988d370172 0x7cc01281b2898f 0xb745e389b90562 0x1b8c3658671140a) (w 0x386a0d9c21d04fa 0x1a2c06c44c988b6 0x59447688751796 0x1e0436c80bf004a))) (q (q (w 0x87450288d71c2e 0x128c5b4402584fa 0x366252839a817f 0x137e0068191176d) (w 0x3a270c8df05b1 0x3da1e3c3c7079a 0x4a46f9804b00d2 0x1bc007404b8976)) (q (w 0x4a46e8804b013e 0x18c07b404b8976 0xe941ea800e813f 0x83c00743a5823e) (w 0x25a107c2330ffe 0x368204bc19f1e62 0x15fc044423383fa 0xc4c18c84da8113))))) (q (q (q (q (w 0x138e10c884a8633 0x6f408e82c505d1 0x3442b829d1bba 0x13960068d84858b) (w 0x132442b843b14b5 0x1394635829d19b6 0x132442b843b058a 0x247474a8374858b)) (q (w 0x270410984bb09be 0x3408e829d14be 0x3dc5008b2886eb 0xc16014830489cb) (w 0xb1622d82c513b5 0x29bc49e831f11b5 0x1cb439588f11226 0xa9c07b431f8c1a))) (q (q (w 0x13b61f08601192e 0xb941748a651239 0x3b12279c00d023a 0x25d447888ed032a) (w 0x2dbc06a86810cfe 0x183405c88750166 0x11f45ca84fb843a 0x10f42218877117e)) (q (w 0xebc49785428a07 0x13ee27d87008a0b 0x2dbc283c87501a9 0x2b8c05986a30a13) (w 0x23c4489828f032a 0x1cb439586890ce2 0x13ec1d784b10e6e 0x13ee10e860d0172)))) (q (q (q (w 0x1e3403480650241 0x3ea090c00d023a 0x47406d8a5f03ba 0x22fc27d40fb801a) (w 0x49c07f41dd90ee 0x77444f40ff8532 0x10f4221850311a2 0x325a0eec89f11a2)) (q (w 0x1bc09642998c02 0x1be006811d079e 0x4b622d82c503b9 0xe347288e410865) (w 0xfe40908a730726 0x35dc4658877117e 0xbf4669865683bb 0x37347248b550afa))) (q (q (w 0x1294164812103ba 0x232c1de88d30bfe 0x132442b8d771ca2 0x1534096843d0886) (w 0x1f4c6bb88cb1156 0x227c16288d1088e 0xcf20eec43b08b6 0x47458680f71d9e)) (q (w 0x77425282c9031e 0x111c3e9812d11a6 0x215c44f82c511a2 0x37320eec45b0992) (w 0x1f4a089c0550226 0xb1446884470706 0x4b446981dd113e 0x3422d84c910ae)))))) (q (q (q (q (q (w 0x4b421d8942825b 0x350401e8964825b 0x15543a3876717ee 0x1cc42e9860f0c22) (w 0x30bc4db89d50e56 0x21dc45f83bd13c2 0x37345ae885e807b 0x297c27280cf06ea)) (q (w 0x4b4138811d077a 0x227c236829d1196 0x12f42328e5083bb 0x325c02984730946) (w 0x4744e08a5f09ca 0x180423683e1053a 0x7764ed889f03ba 0x1a8c5b780b90a0d))) (q (q (w 0xa14344828f0166 0x26dc39b872b04ee 0xa7630683bd13c2 0x48458680fb01ed) (w 0x21dc45f829c81f7 0x232c0ee88d1025a 0x9bc0b6429d913e 0x1294164811d007a)) (q (w 0x4b400685ff1196 0xb165968f2282db 0x22d4465827102d9 0x227c0ee88d113b6) (w 0x20ba0b6c29d11a6 0x13b44558b830462 0x232c09684a5031e 0x276c14e816d11a6)))) (q (q (q (w 0x5b644f81dd11a2 0x63e00689db1b0a 0x1be235806f01f5 0x1bc007845901f5) (w 0x9dc14286a280df 0x26dc1da8b9481f7 0x1d5c32f80fb136a 0x776306821d198a)) (q (w 0xa3c653887501f5 0x12cc39b872b0d12 0x8c630683bf136e 0x1ec45a5805300dd) (w 0x4b40ee88b50462 0xe0c4698877117e 0x227c05c80b3001a 0x276c0c788d102da))) (q (q (w 0x3a6424e40539c32 0x6e4259406f98f2 0x23c43708737095e 0x5b634086870d12) (w 0x14e4ed87b900a5 0x24720c7c00d0341 0x3415241a1801a 0x776006823a8373)) (q (w 0x2a4a118c00d0ed1 0x3413c423b801a 0xa760068adc84f3 0x219a152c00d15ad) (w 0x34566433d801a 0xa8e00682a286eb 0x33c2136c00d04d9 0x347384383801a))))) (q (q (q (q (w 0xe4e0068e08871b 0x391a1e7c00d1555 0x345db4459801a 0x65e006819688d7) (w 0x37a224ec00d1b11 0x3410644a3801a 0x13260068838841b 0xce2172c00d05c9)) (q (w 0x347074339801a 0x6b600681ac89cb 0x3302276c00d1ce9 0x3410344fb801a) (w 0x82e006820a840f 0xc9a11ac00d0469 0x3425a4327801a 0x36006824c896b))) (q (q (w 0x3760b780dd0451 0x14a0b7c28703c9 0x15c424e41e58842 0x22944f189fa8453) (w 0x4445988b9116e 0x108610c8052849b 0x4405b85390f95 0x140c175824c8a07)) (q (w 0xc843eb424d8bf6 0x140e50c80050f7e 0x231c42882b70111 0x140a283c53b0a82) (w 0xef428f8507016e 0x4b402981e5049a 0x328c5cb45038842 0x2132281c50300a6)))) (q (q (q (w 0x281c190885902ea 0x5d61de851f0a0e 0x23544568b1b10b5 0xd5c42a417582ea) (w 0x5d446788cd0643 0x4b4126850305d6 0x10840f280530bf6 0x185c1f080dc82eb)) (q (w 0x14c2fd82eb01bb 0x382a126c17503ca 0x249405c883f0292 0x213c45788b704fa) (w 0x287c18788e68843 0xfcc17e8ec30a07 0xf844f0872f134a 0x134c10c84210a3e))) (q (q (w 0x5d40cc812d0022 0x934029801103ca 0x10c600884308843 0x23c43b38bbf0589) (w 0x1cc413b82850e7a 0xef44f08b830e5a 0x2292162c54d0996 0x140a283c51f0a42)) (q (w 0x26941f98b8105fa 0x6641f089e10e5e 0x4b421080110a0e 0x10860ba81e500a6) (w 0x12464782e10e21 0x25a024c5fb094a 0x2f465387af0236 0xbc00488e718fa)))))))) (q (q (q (q (q (w 0x2dc42dc8b81005a 0x21541f0816d07e6 0x21cc46680490862 0x17ec096824d0842) (w 0x7940ba81990952 0xb62017c0530022 0x1cb43718d9707da 0x9f449284b30e6e)) (q (w 0x25e2fd82ea8093 0xc3c05e89011005 0x17ec15b841905f2 0x212c451857f07c2) (w 0x25c12a8895112e 0x9520bac2190022 0x9362fd8609027e 0x5d612681751139))) (q (q (w 0x5d40cc809101b9 0xbc0f280530022 0x27ec26b89168123 0x213c06ec57f0a9a) (w 0x5d6283884d10b6 0x22e44568ceb007d 0x4410c817506ae 0xfe450809707c2)) (q (w 0xfc46782190641 0x42c209403f9142 0x282c00c8491081a 0x14c1f08011019a) (w 0xbc048803f1142 0xbe029812d03ca 0xba01fc1d3057d 0x1e2017c0530272)))) (q (q (q (w 0x4c3bf84bb07ca 0x7a42be85a308de 0x9bc11d81550102 0x4743d8821305d2) (w 0x1ddc18f82af13de 0x12a445f8877018e 0x223c4c488b508f6 0x111c3e988cb005e)) (q (w 0xab4468843d0886 0x12a44c48427116a 0xbc44788d31196 0x2dc6dd871e8027) (w 0x29f421484810de2 0x9c42bf83150dfe 0x31c45f8877116a 0x2772029c02f111e))) (q (q (w 0x2cd42d681e71532 0x1e61258a5d03c6 0x1f4c43c823b14bd 0x144405b814d02aa) (w 0x38dc153839d0732 0x178421c8ec28123 0xbc26180790122 0x37541f58e37099e)) (q (w 0x133c71b80210382 0xf740c74091824a 0x37c07f86210342 0x377c3b983d70872) (w 0x2e465640979baa 0xba41378b050efe 0x3360638777055e 0x1bcc39e87f513ad))))) (q (q (q (q (w 0x15343d88dcd156e 0x65402c88c481ff 0xaec3bf86b50de2 0x10ac3bb8cad13ee) (w 0xc0c205871f08fe 0x1ec407f83c106d2 0x2dc063821d0c1a 0x21dc45f802f111e)) (q (w 0x307c2a6805309de 0x166017888f1b9a 0xf1c1e683e3012d 0x7ec06684730986) (w 0x232c09288d1111e 0x394402c8213005e 0x14c27780911156 0x234405b87d30876))) (q (q (w 0x234c009889f024a 0xe6428840979196 0x3bac14d83d719aa 0x3752066c4cf19ae) (w 0x1c4406684bf0306 0x1e2066ca690082 0x3bec1f184390bc2 0x334109804b091a)) (q (w 0x133c71b8711029a 0x10ec53480530082 0x227c09280b70fa6 0x10601788cb11a6) (w 0x12c3b980db0fdd 0xf8c18683ee8097 0x484117804b06aa 0x1f4c21d80590426)))) (q (q (q (w 0x227c09288d1016e 0x10472888ab1196 0x215c0098923012e 0x262444f401391a6) (w 0x223c1568125116a 0x39046dd4041805e 0x2512025c36d06ca 0x112a029cd1d135e)) (q (w 0x12c21484810e42 0x21dc4c483150dfe 0x9c42bf888f117e 0x223c46882ad116a) (w 0x1c7a02cc8d3005e 0x1b2c6404079816e 0xdb45eb80978f16 0x21dc214847b00f2))) (q (q (w 0x223c469860d117e 0x358c4694079805e 0x164017888f00f2 0x2ad203cc8cb0026) (w 0x10141ff803b0bba 0x21dc18883b1072e 0x280c552802f111e 0x1e4c3ca88f10e2e)) (q (w 0x1204087893d0f22 0x9f430680790b0a 0x22fc43b801300b2 0xbc44788d31196) (w 0x234402088568027 0x1dc8d31196 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1031410636062523525),(2,67),(3,139104932773974),(5,631425893781194104018746982453),(6,9408924971010578489396),(7,14631420108),(8,2040039),(9,1144050660900839477),(10,4990069520932061162111104649388208),(11,38091780363807241605667215380810507569909612265500),(12,77077507516135194125549774),(13,8892253969423082332213),(15,18790662149),(16,125909182652621),(17,1225023080250851333),(18,20771337624600148950179575305024667676),(21,274854728797776962301364633666),(23,1761333),(24,77078245480486929828659399),(27,13577312604388730921039),(28,103372566488501108851007558),(29,9372063014101757460533),(30,614056042586844165162639523900),(31,38085074315869460088848423),(33,40878649498144284453102837642296352820),(34,9076843046387410083975),(36,2535581006945561304437695411920949),(37,4169459613798215819334),(38,515036255462052825211459403909),(39,936844940499099788),(41,4686036005154625929269),(43,3568500366627193245553119710929085336419188740),(46,572025878663061569),(49,9731907719),(50,9731907717),(51,1585335794821365789),(55,1148557009845362903),(57,1031422182813835316),(58,986394431803490436),(59,70126146921143557438939268),(61,1765453937969848326),(63,4868318109604165922084120947654791),(66,68009715093587312283549831),(67,2531847276787346292088743878462239900284719780851395969068),(68,314473646385435442613838282814),(69,15348200035464847679556),(72,2832532240202900387141259798821326308611694645),(73,129757876101284),(74,5172608727856926215956153263783988),(75,1715941282855526453),(77,1148553158735790270),(78,1085487367500996744),(79,80274080735364),(81,56830784629256706962851107893556862980),(82,1270064574820999191),(84,1788082988123340818),(85,1319612969298419756),(86,17047003262),(87,118208037281844),(95,125909048418501),(96,16175145191),(100,103366039732276),(101,188022797295623),(105,136905304703040),(107,10478448742390829391884),(108,140203236450479),(110,38388006967746843095375964),(114,4612194981816908029997),(117,1441203012411834397),(118,11074052148),(119,1265580220942393389),(122,631423777755149879752009416756),(123,9798992004),(124,77077212075463598836686900),(125,14610384314609596538926),(128,1855534178129920029),(130,131956899324119),(131,7637731257222756966536),(132,111225344864159682423021613),(134,15680241429891399680048),(137,9150670540783029035017),(146,16980385985),(152,32040223829836485148057604),(153,76775940211513902750220350),(154,9335137996365679403184),(155,16980386007),(157,13208377720165559361615),(158,1711436584387829820),(159,16712016101),(163,1315079681447600132),(164,32040223861371028388487172),(165,1315106070263537668),(166,15503515783),(167,11611185285),(168,1085493419378843841),(169,15369281588),(170,15503581351),(171,140202162569366),(172,9076816018191838306356),(173,72544109497576520995094580),(174,1711473419906539573),(175,594277717488728213050944102533),(177,14161658060),(180,812186593374793230412621152326),(181,11745419399),(182,84931650950845872730546229),(183,4612235510913610194973),(184,222655534047255),(185,105563585773621),(187,126455515504774),(188,123155772080181),(189,34156213174255431157776464),(190,436899197472710678),(191,193520556818511),(192,77078097884011393675935916),(193,125908578574493),(194,343044507402265589731338898050443147190325),(195,1148549861811642583),(196,122113314269304002955452469),(198,70126220897272134661693519),(199,12483674284),(201,1085494519159013581),(202,114859316620756203868667949),(203,1085495067505320125),(204,1148544363515281623),(205,15385557450450388598844),(206,15976028920992280567830),(207,15436669071),(210,3210048756537667059734),(214,9408924972111030304961),(216,9408771827179080302737),(217,1072093857122443874072489631797),(218,126034501461787381667758092),(219,12013838388),(220,139100905914525),(222,12953460911),(223,12550823988),(224,76171182117838041390874820),(225,8117418667880270241946),(226,1135037413527748797),(227,138554371768461),(230,1581108),(231,911231467481445198121057140781),(235,4686022485557973000214),(236,4169428084752600719382),(237,102815344336948),(238,103915527053364),(240,968387180119597189),(248,14905446628856175140881),(253,123709823770769),(254,11879702673),(255,16174686383),(256,74958713987364174378311740),(257,12618689956779578343446),(258,139100906020916),(259,631423777496845907179511185568),(260,11879686289),(261,16174760113),(262,8191223660772439761038),(263,76473450434700800018809047),(265,12953460881),(266,16174817457),(267,16174686353),(268,2040001),(271,15385134050510213914643),(273,136905372737751),(274,9298023808194401632309),(275,12013690932),(276,1148557009107067071),(277,139100905775156),(278,37783101291044113199169596),(280,8006774240481167679622),(281,788217905451991176),(282,77078356160951922378596404),(283,139100905906228),(284,468430991934406694),(285,106115557081245),(286,792721505079361671),(287,139103523578070),(288,170428396429350),(289,4685981958661636546625),(292,3800421130839018324015),(295,4685981954811802279998),(296,38085258954455229361668140),(297,33853944789819433645621292),(299,1040455773166035049),(300,8782597832631763190715382524772374),(301,140204444491933),(302,1878070867628875802),(303,117658213859381),(304,1139547061341397045),(305,9298023808193461977243),(306,138555177050236),(307,76774980764686125607600270),(308,176478126571537),(309,563003285842878534),(310,1148513574035103796),(312,136354877808745),(316,139100905914420),(317,1148549861341847756),(319,14905446628856040898589),(324,14020088508101261893661),(325,307041168527758110209454997532),(326,563003286044237884),(327,1860056473280094255),(328,1135011021691519029),(329,1148557009375043636),(330,1139531664621600820),(331,136349240926345),(332,1040453574143393927),(334,1148553159809286316),(335,1148557008301170740),(336,16175145189),(337,9408979020803647176756),(338,9408947495606255337644),(339,15504023685),(340,9335097462319832473652),(341,4058747622509366665298),(342,139103723774005),(345,1117016417613045964),(348,14093884498193162969135),(352,140204712370228),(353,4686022491058282995759),(354,2535581006341209093111971175743541),(355,8376949636931804880066890956980228),(357,63145470000283397004500115044417675293),(358,139103053660364),(359,1842008532686258180),(361,8892375604550803234868),(363,14698610845),(367,1148550411634614487),(368,125908578656389),(369,103365100068916),(370,623994626140793147029368316061),(371,77077581330138584218648710),(373,136905708314840),(374,8276134276314787336632057165553712),(375,1085494519158644788),(376,131956228079773),(377,218259904036963),(378,277331515718263861816842534956),(379,4706091024053079385247435927371908),(381,4685909891719199424534),(384,779210707002597511),(386,1459221259950268453),(390,125358017388676),(396,32040334654432609967816757),(401,77078097884011394145861684),(402,13023973341918680359004),(403,140203907670241),(404,1540300898059345990),(405,77077507502623844883153030),(406,126458200121478),(408,572025876515299350),(409,107598382910851810972704773),(410,8117414155483543027825),(411,9408947487359112798260),(412,9408830365177941729332),(414,1139531664621707438),(416,2039860),(417,1044961022799544372),(420,1576329145255452749),(421,70126183832651601462493318),(423,15053020595190753755202),(425,1085493419445878836),(427,572025878327337013),(428,1044931881714614408),(429,77078319244940828349309135),(430,138003474391173),(431,563003284903133229),(433,14648255082228632535049),(435,15089999660526313381934),(437,96718235010748841082462214),(439,128452353245149422426816524),(441,1108018014988288175),(442,1148550411634352305),(443,37783433336941040000999469),(444,1139535514053419196),(447,9408920468511134417086),(448,8892344075503711821981),(449,631422266376491898638158921885),(451,11419163621355655058000614045694086830530310324246),(452,8892344039765556953224),(454,1139536614907035805),(455,16712081641),(456,1860056472676393039),(457,1139543211641258141),(458,936843840987472005),(461,140203236507823),(463,4612122919273859915805),(464,125732454681499390244528150),(466,77077913344508114606178461),(467,16710942784),(468,131957436235919),(469,589328980125787105439928926342),(470,1085491220221460640),(476,2292174755704676234238833057022001),(477,2535563672762512274618839613325341),(481,34156139369260889183625233),(483,123709689569425),(487,9335043388884110278813),(490,1085491220154261661),(495,1085495068914720932),(499,309517654655852330344134361124),(500,124830151204862002740256790),(509,13134550210374361554989),(510,936843840786145416),(515,7221384604042931439805398318759940),(516,11438305537928842330134),(517,38387896287284599928258607),(519,292768064196550678),(520,572017630178148374),(522,9408947495606456778942),(523,572013784035090494),(525,3121521),(529,551315923019910383822771350907974771392556),(535,2555893128923655251886275052093448),(537,12102181084233475096646),(538,9076798001593970188423),(539,5172633493308612027649044293853329),(551,307041169708493860410606764060),(553,8560158536199786602632),(554,77078097843478997297913991),(555,8892362064610836152372),(556,139104999555229),(557,16711868509),(558,1071961176664227985),(561,1117024113858846924),(562,1031445275578392782),(565,1139531663682019473),(568,15237582622516415488022),(577,923341288442667153),(579,139104932987105),(580,1148550411634589871),(581,12102055019727188385871),(586,140203236122769),(587,1135039063399112893),(589,1148557008570122445),(590,17114325164),(592,9408924968811555815614),(593,1148557009710989532),(597,1711436584052023349),(602,9408979020804116897844),(603,37783433282878050243330084),(604,33852358140129020014116873),(605,131951194415241),(606,74961518351852532736467038),(610,33854018585804027250221100),(611,314474552821496181562238574645),(612,9408771817283475685518),(614,138554573168781),(616,1080994217999245484),(618,126038486251277016797847612),(621,32039854985043497655377926),(623,1139531663614910609),(624,4686022485558174400572),(625,136904230830144),(626,1148557009912316124),(630,9408979020803647176861),(633,41875570502413332156247481718685278341),(635,103367843550001706660716583),(636,2924897),(637,140203907473580),(638,31435871731111196553953302),(639,124825649627337670324174911),(640,5699669097298862165923155138723862),(642,4686022490508124471375),(643,126459138941033),(644,1788082988123308036),(648,1071984270166769830),(650,15302590611),(659,1265581320789745743),(671,484580867950477526198262923972349360717860),(675,15436906723),(683,37783101291044111051563044),(687,13429734148748914294828),(688,13429788193594314162220),(698,8892344075504718160017),(700,1135039063399170220),(711,13503584177088541343790),(725,1080995317645164718),(730,314470926228504788307146055702),(735,16979828788),(804,945896811412547764048678862926),(809,140203706269886),(815,1787965337157812228),(817,1751958533056086060),(818,1823994134176776196),(819,3121495),(820,3514711),(822,14497235037),(823,4169432573503988703240),(824,3547445),(825,127243353521455010417049622),(826,1950128466028929083),(828,68723839295510),(829,3547409),(833,3449113),(835,3514649),(836,3547417),(838,3350811),(839,3547421),(845,3252519),(847,1769972931565568044),(849,1783483730447679532),(850,14352044320389790793794),(851,1819512527466643500),(852,1842030525603495980),(853,59485508672314747789346716269643661378),(857,11252991316006586122306),(863,136904499298368),(869,3547447),(870,14794766178158820032578),(871,14942340130748496445506),(872,8191322747111268819079),(881,3547457),(887,3318111),(891,3481929),(892,1616849446199934984),(894,15827815377532200001548),(895,572019281996005463),(896,14610298737421724516418),(897,1878068121400131634),(904,131951194325124),(905,292766964349321224),(909,2810167),(911,262472305979671133941301526556),(926,3416421),(927,3449189),(929,5152328798668263857952305454391436),(931,3383655),(934,3481959),(939,6912622599),(947,3481969),(949,6936846556150277352340245331492868),(953,136354073264332),(957,140204712886445),(958,9335137996364336988305),(966,8117414157133615865989),(967,13577366650332836798481),(973,88514981232656),(976,4612194980717128065053),(978,1148557009375502556),(979,14648255077280829849604),(988,15101255837),(990,4612122911576070422557),(999,391848905870377013),(1004,139102718140621),(1006,2535563670948496279326200072478766),(1010,4612194978515957301277),(1011,1148541614803255489),(1012,1711436586065436741),(1020,13134644792563942072388),(1021,32038895664264827462058000),(1023,16980336856),(1040,1720444884026400827),(1051,120409141018781),(1055,4169401060404111065148),(1065,1010265462141191375150966825026),(1071,3837359667078345818120),(1073,9076766473643772076103),(1077,1148557009710989502),(1080,1148554259388358860),(1082,218257487486980),(1084,136349240836228),(1086,1720444883154198590),(1088,14093884498192760496175),(1104,138555176222816),(1118,193528878473313),(1131,562985691710398486),(1132,2892057),(1134,508963389252026455),(1137,423386198426435592),(1140,3383639),(1141,2810185),(1142,3383607),(1143,8781695141198728511496),(1144,3416445),(1145,3121505),(1146,1589839396126687324),(1148,6247229765882061438279230744051718),(1149,14093884496544566927422),(1153,1589840493758890006),(1154,1544804497485185046),(1156,16846127320),(1157,1139547611030323416),(1159,140204713017564),(1160,314468810091802611547631706116),(1161,3383679),(1163,314474553079800153585719410768),(1164,1540284404982276118),(1165,139104798736604),(1168,140204712886460),(1169,136350247157824),(1170,563012082002829357),(1179,3514721),(1182,1720444885033402462),(1183,114861087508177387602190381),(1186,1720444885033402430),(1187,3579082725450198794288),(1188,140204713017532),(1189,1860056471401144342),(1190,1720444885033271361),(1192,572010484829003824),(1193,38388006967746290789105712),(1196,136905774579798),(1198,3023207),(1199,2515281262251981704483690611187718),(1200,139104060145843),(1202,262470492037476332793191841836),(1203,3137879),(1204,1148541612990840974),(1205,13134550210371207331845),(1206,1612349146651205719),(1207,8377266591295115421459993787416598),(1209,139102718148765),(1210,3416373),(1213,1085494519158989007),(1215,9335052421375286984858),(1217,140204712927420),(1220,572019281996030039),(1222,3121509),(1223,14020097521897922011165),(1225,3121463),(1226,1396185707835703334),(1234,3449161),(1235,2892105),(1236,3837359667078345834504),(1240,572013784035156033),(1243,4612235510914415722556),(1244,169328817643556),(1245,11990861078954968186946),(1248,139102919516317),(1249,175930383802416),(1250,38387896273771601955635238),(1252,4686022487209388245054),(1254,3579091739247999860806),(1256,1711437685778513980),(1259,126035128867289459990233148),(1261,16644276277),(1264,193521630584924),(1268,1612345298226176038),(1270,37783101282018770190213128),(1272,14497276100),(1273,1441220604597764125),(1275,3468379744108309430294),(1276,423386198426689574),(1277,14020097521898996146268),(1281,14020088513050473668653),(1282,1441220604597878837),(1284,4686036006804967137333),(1285,140202833797270),(1288,1441220604597878813),(1290,468418346409443345),(1293,3023129),(1295,12101573076292473503812),(1300,34156139369260889183748144),(1303,137453853434013),(1304,17114554525),(1309,468418346409443336),(1310,508942496181698577),(1312,9335097462319832473764),(1313,114860570999345522087223366),(1315,136903559659584),(1317,963856642323177606),(1319,1148557009711120574),(1320,226506979418206),(1321,1540300897656692758),(1324,572025878327337020),(1327,990895282853224595),(1329,228702781161532),(1331,3579091736498750930966),(1334,1148553160883421371),(1335,14020088513050473570349),(1337,311992929939422362203222278210),(1342,124825649627337670324174870),(1344,7674638264415596716168),(1352,8523409190731657134287),(1358,124830667718256849698144343),(1360,13208422760010325221414),(1362,14020088513050473963580),(1367,1080981565830127687),(1369,436899747497435206),(1370,762601289780525077914945159174),(1373,314474553079800153584981114928),(1374,1135012671898640540),(1375,1148555360443285615),(1376,20804255763),(1378,1585336894333083677),(1380,1148555359436914878),(1381,8781650092566125265041),(1385,1544791852162007047),(1391,1080995317242536077),(1393,210015244501051),(1394,2435204420304654876676),(1395,108313439338637),(1400,222655534047238),(1401,1909596069181636702),(1404,1720545490481061935),(1405,1148524020469465245),(1411,8412706204990915739805),(1414,136353871487108),(1415,1720444884831576111),(1416,1720444882952527919),(1418,170427591024662),(1420,14020088501504192159789),(1422,13208337187768711766095),(1423,572025878663061566),(1424,980554901272097694701622673437),(1425,2515281262251981704483690610999300),(1427,188022797295635),(1428,14765711556),(1433,1441221708136063035),(1435,2435204420304990420996),(1436,108312969494662),(1437,1477237858892283921),(1438,139103120875677),(1439,14093884496543492988990),(1448,9408920463559774961814),(1450,3837359668177857445896),(1452,1116978477883990077),(1456,468418346275225608),(1463,218257487446025),(1465,1860038328989302806),(1468,188023401275411),(1472,1026940576305135822),(1473,4612194980717128286268),(1476,197366498344998),(1479,4612235510912603635741),(1480,4612235516959917588540),(1481,122408425186410819356295234),(1482,119688342092277903713206338),(1484,72845344589573134576918664),(1486,1585335794821480477),(1487,119697677108564913964982318),(1496,20937876497285489741964483696322510914),(1497,140204713058509),(1501,140204444549336),(1503,13134644787616005505101),(1504,130307430326404),(1505,77078171576397250046582941),(1506,108211847831768195333365839),(1509,51509735027119074660946957828498800644),(1510,792315781208054506148671496198),(1511,1441220604597739537),(1512,15385147558008279416877),(1518,1585329197751713884),(1519,193520556818449),(1523,1139548160853319900),(1527,1540298698834763798),(1528,9076838533990616522902),(1529,111225344855152483302383633),(1531,1612350795918622799),(1535,37782510954696409709248534),(1537,14765744324),(1539,1139543212379906212),(1543,140204712624285),(1544,140204712665245),(1548,14906410425567597305916),(1550,1477242807164370961),(1558,563003285842878486),(1559,563012082338471996),(1564,9408911461862038323398),(1565,9224480049372071608498),(1566,14765719699),(1567,1396185707835703318),(1570,71939646596776409890603142),(1572,311992929976338370547801489474),(1574,1657456611449176161),(1575,314468809833471633322033012780),(1577,136905708339425),(1578,140203907596463),(1579,38387232159456451411697686),(1581,8302034753246813757597),(1586,1148550411231813822),(1588,1540287703248683030),(1591,140203706294462),(1592,140203907473598),(1593,1139548160517439645),(1595,1148557009711145135),(1600,1396185709312221237),(1602,125909182644429),(1605,126035128889807458127020068),(1608,227055460081726),(1613,9335137996365948010660),(1615,139102650925213),(1619,18790662161),(1620,9408852908469007302810),(1621,140201759989950),(1623,14094852773212156780609),(1625,1148555359436914863),(1629,4169432588352093732872),(1630,7711175923657333063702),(1634,572024229797994543),(1637,193520556802065),(1645,131957302001805),(1647,139104932921569),(1655,38387896287281850679541840),(1657,216058464477190),(1658,2576128491667288936085707345477676),(1660,193520556818509),(1661,58488567378209362966962027421277470764),(1663,1010265461440143036158426333250),(1664,30830043577577798159613956),(1667,572024230267854908),(1670,136905774579814),(1672,14094467165),(1673,120407261945996),(1677,119687567288493311217205314),(1678,170430141284405),(1681,14093884498193834369086),(1682,1148550411231920273),(1685,309519165997544756919495245870),(1686,1441221707330756625),(1688,572017632325853249),(1690,12101573075742046683204),(1692,227055460081702),(1693,14020088513049668362285),(1695,126045163959114853190877234),(1698,1860034479557951510),(1701,160532187676709),(1702,1108009218291196102),(1705,53332153065494),(1708,12987079847173117673559),(1709,38388006967746293205090369),(1710,8539156906375356124217553421959190),(1711,11437373172954242793476),(1712,279807395833728110513388732462),(1713,572025878461734977),(1714,1720444884832075841),(1719,1148550411634647238),(1722,1148557008704356527),(1723,125908847091845),(1724,1819512527936544812),(1728,1148544363783618662),(1733,7231862353554427674757),(1737,14905446628856040955950),(1742,8377266582827395804328259190513686),(1747,140203907473601),(1749,13208945174268498190406),(1754,11363649248705133297709),(1755,11438305440068817567750),(1757,1477237858623922246),(1760,945897415875457571913424764975),(1761,1013415480079679516),(1765,193522435891277),(1766,16644177929),(1768,1117016417277452433),(1770,136354543165644),(1772,140204377366732),(1775,9150598491436335333533),(1777,8296391996328656499407974377340932),(1779,3023169),(1785,7637744768020833730696),(1786,3813863041891659549596842109608083235472121878),(1787,4169428084752130891798),(1788,172884213794315999365151217887529065201710),(1790,62569032400989367489888392),(1795,1148555360443424943),(1800,1148554259522642124),(1806,1044962114592628775),(1807,940937797626638517488289628182),(1810,5172633493308612027649046307143830),(1811,76171182140351090248646813),(1814,51510140682745135012031167555195731990),(1815,74962293160181413904482461),(1817,1148541614803320989),(1819,15638257893),(1822,1441214007528112145),(1826,1711436584253612092),(1828,34156213174255431157792848),(1831,1080990367291875392),(1832,136355549839465),(1835,1148557009375502524),(1836,9408956501705730130095),(1837,1585329197751574557),(1838,114859759342613973703311405),(1845,136354543149262),(1847,122113314206249757130080309),(1852,8191210155471317213326),(1853,1148557009912471759),(1858,21542658055),(1863,1463728157374275628),(1864,1441187619047596049),(1867,1139536614974398628),(1868,139104865722574),(1875,9408852906269715611783),(1877,553978492455714838),(1878,175926223011899),(1881,15238055566999756218455),(1887,6308945927),(1888,4612172442925433061398),(1889,125908712800453),(1896,193520556679197),(1897,1787965337896009732),(1900,123314344747334449559617602),(1901,14906410425567597305885),(1902,6490650879657268016648745269075997),(1903,446468079780833630306850659425438015209538),(1906,224854557499398),(1912,32038969482772916761501702),(1915,72544035543912610829885504),(1919,33853833920188962826453008),(1920,4612194980717128024093),(1927,9408884439714182652111),(1928,51177813418727112107920468847133605894),(1929,57181517570055),(1930,21104029996757999467943174895263260718),(1933,1148550411634647175),(1934,1010196854899879905402200621122),(1942,269902968640626434001976442908),(1944,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec020c2710485 0x234c46882ad116a 0xee017888f1196 0x102202cc6431a39) (w 0x1a24365821d018e 0x21dc380869b0f16 0x234c3bf8391117e 0x18bc017888f1196)) (q (w 0x4c469803b0c1a 0x154c02c85ba80f3 0x223c46988cb076e 0x6bc0984059805e) (w 0xaf44dc82bb0172 0x70417e836f1a3a 0xbc44788bf0a32 0x19c436587870c4a))) (q (q (w 0x234c306862f0f16 0x232c1db855306c2 0xfa2066c8ab099e 0x234c4478e37018e) (w 0x1e2c36580cd00b2 0x18bc3c387670efe 0x22ac01788d30c1a 0x7dc67986ae80b3)) (q (w 0x30741a381a900b6 0xbfc37e8dc11576 0x154c1db80590a42 0x244c45a887700f2) (w 0x1d9c3c289a50efe 0x183431787890f0e 0x232c00988d30076 0x313c2c3805280b3)))) (q (q (q (w 0xa1413b848119ea 0x1e9c4b3893c80a7 0xaf405c858501f6 0x31c02981d7189e) (w 0x232c44788bf10ee 0xa1401788d30c1a 0x21a03cc0590076 0x70410e828f0122)) (q (w 0x183431288bf1c6e 0x1184095828511a6 0x22d426782870fa6 0x356444f877f06c2) (w 0x154c3158789126e 0x223c46588d30c1a 0x21e01d8013005e 0x2aec6e08c1d0ff5))) (q (q (w 0x21c4558e5105fe 0x1e1c48989a50ece 0xedc315877f0f0a 0x4c45f80790aa6) (w 0x215c469860d1196 0xec02c828504ee 0x23a40638a5280b3 0x1e6017888f0efe)) (q (w 0xaf438a8d3f01f5 0x87406381d714a6 0x18bc1ed847f0c1a 0x4c45f807913f6) (w 0x234c01d860d1196 0x166017888f00b2 0x18bc3bf80c714f9 0x13bc138857f0c1a))))) (q (q (q (q (w 0x1e6017888f062a 0x14c69583b7122d 0x120423f860d198a 0x1bfc138807904ee) (w 0xbc44788bf10ee 0xec009805909de 0x274202cc8cb11a6 0xec13e8013012e)) (q (w 0xbc447805911a6 0x234460889da8027 0x28ea01dc8570026 0x2cc7728b6f062e) (w 0xef46a98d1b069e 0x168411d4059818e 0x17f409582070ca6 0x133c01a82e680f3))) (q (q (w 0xd3c28c8e511dca 0x22fc43b8d5300b2 0xbc44780c71196 0x2dc03c87d2810f) (w 0x5841578087113e 0x87445a82451a3a 0x11cc017888f018e 0x1e61648078810f)) (q (w 0x2463e98473113e 0x24404bc0a91a35 0x1b2434380b70166 0x22d445f8877010e) (w 0x21e017888f018e 0x227c054c0790fa5 0x11cc04384430892 0x23ac50f4087916a)))) (q (q (q (w 0xd3a065c3170196 0x32c066cee51aa6 0x32e06383f705fa 0x1143d8814108a5) (w 0x1c4465389b9029a 0x2a7461e867f0d6a 0x146472884cf054e 0x21dc25484270196)) (q (w 0x4c2fe88cb117e 0xbc44780c70876 0x10145698ee48197 0x113418883b10e46) (w 0x22fc43b80b70e3e 0x3fe017888f018e 0x139c09583071c4d 0x2dc0a087d309d2))) (q (q (w 0x133c54e86b51372 0x227c07f85191ca2 0xbc465888f0196 0x10ec00985fd0c4a) (w 0x2fba065c03b10ae 0x1dfc364862d0cd2 0xdfc1578c911a3a 0xd841b68443113e)) (q (w 0x215c00980870196 0x223c06388b50076 0x8747164087805e 0x2cc04b40cb818e) (w 0x110c06586c90d0e 0x215a04bc285018e 0x22fc43b80970122 0x22d40098641111e)))))) (q (q (q (q (q (w 0xec0438287005e 0x19a405c876a8123 0x110c04bc0cb0d92 0x25a085c285018e) (w 0xb241bf4097818e 0x42c44f809706c2 0x21dc04382850122 0x4c320888f117e)) (q (w 0x22d401d802f10ae 0x22ac0108182810f 0x14842de4091954a 0xba412882f303d6) (w 0x9bc13b862901f6 0xabc0e9837f0122 0x1c0c3b38d1d14de 0x1c5438c86cb11e2))) (q (q (w 0x31c4fb84010e3a 0xbc44788bf043a 0x4ac45a86411196 0x10a4215889f0fa6) (w 0xd3421e84410c1e 0x4c01d8857010e 0x24605b80a8810f 0x1dca010c0211909)) (q (w 0x8ec2cf810306fa 0xfdc4848cb30cae 0x47451882c90bfa 0x195c30589b6812f) (w 0x17f404b82f10b3e 0x232c05b87d3077a 0x2a642b82c908e6 0x324469c84ab007d)))) (q (q (q (w 0x1cb439588f117a2 0x109c1de80a9095a 0x190446588bf113e 0x21c45a803b0026) (w 0xfe017888f043a 0x1e14474873f080d 0x22ac2a686310efe 0x11cc70880b90042)) (q (w 0x232c45f803f0122 0x22d401d88570026 0xbc44780c7010e 0x3cc25d8dfc807f) (w 0x20c08a820d014e 0x1ec404b82f10362 0x4743648687194e 0x22fc21380cb0592))) (q (q (w 0x31c00988570c82 0x1f4c142802f111e 0x1e4239803b050e 0x1f4c42b801308e6) (w 0x32a048c03b050e 0x25e14287370d96 0x227c03c84990025 0x22fc048809717ba)) (q (w 0x215c00986411196 0xbc4478087116a 0xec01f82870fa6 0x11d42218058807f) (w 0x1e628f803c80b3 0x1b2447886691c3d 0xa140658d2b0d86 0x11e402c807904ee))))) (q (q (q (q (w 0x31c45f887708ea 0x223c18a823902ca 0xa4203cc51f005e 0xba4219823d01e2) (w 0x6f437880a701a2 0x16ac53e8969022a 0x31bc655857d0752 0x189449182c90fce)) (q (w 0x147c18a84ef0076 0x223c01f80c71196 0x215c009889f005e 0x21c23089da810f) (w 0xfc03c889f08e6 0x232c00986410076 0x36ec21680fe80f3 0x2cc78886310c5a))) (q (q (w 0x49c46e82e904de 0x10cc15787d30426 0x23c437b8d1d016e 0x1c5438c86cb0ce2) (w 0x21dc03c82030e3a 0x87418a803b10ae 0xbc4478f13018e 0xee465803f0a3e)) (q (w 0xfe28f84470079 0xee43808b6f0e25 0x2cc0638c2f1aa6 0x234413e8679185a) (w 0x232c45f8877055a 0xbc44780c70076 0x23a401c897280f3 0x36ec02586f10afa)))) (q (q (q (w 0x15f422e404b889e 0x27843958a7d08d6 0x11b426f849d0096 0x8e43e98dcd02c2) (w 0xc5405b8a3b08ea 0x21dc21383bd03b2 0x37dc2548013117e 0x9c444780c7116a)) (q (w 0x1e4465802f11a2 0x9c46f188528097 0x1cdc3a880b90166 0x22d402581b30e3a) (w 0x232c45f887700f2 0x12e01d802f111e 0x3b9203ccebf0199 0x354c51d834f00b6))) (q (q (w 0x136a043c31504d6 0x24618a826b08f2 0x10a425b89250291 0x1dcc1c28c490c1e) (w 0x22fc43b88ab0042 0x290a04bc21d113e 0xec4478801711d2 0x35451d86810cfe)) (q (w 0x1a8c3328b6f062e 0x15341f381431af2 0x19e445f8877012e 0xad410e80b30172) (w 0xbc44780c711ae 0x33cc7428c18802f 0x5a053c7250dde 0x235c1a480970a42))))))) (q (q (q (q (q (q (w 0x9f406380a70172 0x21dc45f802f111e 0x1b644768db6802f 0x3afc332869d1832) (w 0x21dc05c80b3002e 0x223c063821d117e 0x1904465827d005e 0x276c4688a3101ce)) (q (w 0x22d4156804b0026 0x25e017888f0076 0xe3424d8a311cb1 0xbc05b823f0fa6) (w 0x117c3bd849d18de 0x1c743718c18814f 0x2cc10180a98cca 0x22fc43b80170172))) (q (q (w 0x223c789827d018e 0x5e2778271005e 0xf6c722866718d1 0x121467987248197) (w 0x3c4c13e80c70196 0x39c00b88ca8197 0x19044ed8a3111a2 0x4c01d8097014e)) (q (w 0x984009c04b113e 0x87c5e5401790ae 0x2b8c0ca80b909ea 0x23c4306821d048a) (w 0x1e5c440803b927a 0x1c5433486cb0ce2 0x21dc23d82030e3a 0x22d400b88d1117e)))) (q (q (q (w 0x377a025c02f111e 0x2f2a04bc351078a 0x132c28e86cb06ee 0x75c455871d0576) (w 0x377c23981510406 0x4c45f887718b6 0xbc3068cc5043a 0x28ba053c0b30172)) (q (w 0x1dcc03a8d1306ba 0x25c05383cb1baa 0x29a066c01308c2 0x276c23080cd07a2) (w 0x4c46988d1116a 0x215c025889f1246 0x238a00bc8d3002e 0x8ec0898c5508e6))) (q (q (w 0x1f4c5188afb0ee6 0x223c18a8215016e 0x5c0098da7005e 0x2f7a00bc857116a) (w 0x632025cca711b2 0x192449e81610182 0xd418b879713f2 0x1e9c32f875f0cd2)) (q (w 0x1ad40ca86a30d52 0x2e405982c70efe 0x11ec58f82bd0576 0x87427785b10c1a) (w 0x2bec0608382806b 0xd446981ad06ea 0x22fc43b80b70fa6 0x223c15688d10026))))) (q (q (q (q (w 0xd642b8017005e 0x30410a82a709e5 0x15d403a8772814f 0x1d623080970702) (w 0xb942e881c70205 0x375424681930796 0x1f4c23080a700ea 0xbc44782ad016e)) (q (w 0x248c00980c1042a 0x215c00b8035113e 0x5e017888f018e 0x17242e887d908c5) (w 0x26c444740358ffe 0x2ecc6ec84ec80eb 0x2344236807511a6 0x31c1c388d680eb))) (q (q (w 0xc54135827d043a 0x21dc45f802f111e 0x3732053c8b5002e 0x1d2066c055013a) (w 0x4c05b87d3014e 0xbc45a8017113e 0xab402e88d080eb 0x29e00b802f111e)) (q (w 0x354367844302d9 0x21dc06388d71af2 0x5c017888f117e 0x1224536818f0346) (w 0x2344239847508f2 0x164c017888f055a 0x1e2068c5fd0026 0x21dc0638bff0886)))) (q (q (q (w 0x9f4146888f117e 0x334068802f002e 0x4c05388d31462 0xbc44782ad11a2) (w 0x227c03a80b70fa6 0x2cf41ea8e2e80eb 0x1d422f80b70fa6 0x29e46884730026)) (q (w 0x3466ea8b3d0ee5 0x25b4469874d15e5 0x182c2be88ab1766 0xf2c31b85cd0542) (w 0x7fc0688569026a 0x117c4ed8393012e 0xab445a801300ea 0x29c017888f11a2))) (q (q (w 0x118451883a4812f 0x31c19888d3014f 0x1d40178013111e 0x11cc009c017012e) (w 0x3cb431640d193b6 0x358a078c60d13a2 0x223c00b809701a2 0x12640094017805e)) (q (w 0x276c03a801711a6 0x3b9448c8cfe8027 0x149c18e88e90e6e 0x354471867f0d12) (w 0x263c4798bdc802f 0x11b42354075888e 0xcc18483d2812f 0xe54035814f1be6)))))) (q (q (q (q (q (w 0xe7c4e640338412 0x7c416e406b888e 0x215a068c27d140a 0x1f5a07dc8d1024a) (w 0x3fe3e887cb1312 0x1eaa085c2190025 0x1ebc3d687b51312 0x1d43e2410f8f52)) (q (w 0x3fa03ac88d1126 0x147c12140ff816e 0x228c42588970227 0xbc00380ff113a) (w 0x5ba08ec0130022 0x183444687c5077a 0x224c448807508f6 0x4c10c811c80eb))) (q (q (w 0x47407f8074823b 0x5e40098011005e 0x3fe77b885a80eb 0x11cc39588bd09c9) (w 0x185c2fb81d912de 0x31c08ec51f062a 0x1c00887cb0fa2 0x1d405b8013005e)) (q (w 0x8643df407582f2 0x76402c82c50092 0x31c1de87cd0f82 0x1f1400887cb0a3e) (w 0x1f543e88013005e 0xef45c1804880b3 0x1d405b80588093 0xbc523405982f2)))) (q (q (q (w 0x13fc69140758026 0x1f5a090c57f1226 0x8fc121813f1776 0x443e587c50a3e) (w 0x12a445087d1084a 0x42c3df8013005e 0x357a092c0b700b2 0x135433286c31af2)) (q (w 0x3942ab81450166 0x1f5c2fb82eb0f92 0x1f343e08a091e26 0x1f2c28f842504fa) (w 0x1efc01787c50022 0x16409280130216 0x224202cc0b70fa2 0x3fc4254007800e))) (q (q (w 0x39600380110432 0x1d842dd849d157d 0xc541de85f712de 0x1dec2a580c70c2e) (w 0x2164727846d121e 0xe9c07282191096 0x4c00380590022 0x39600980d3005e)) (q (w 0x62459380b90cc9 0x1cdc39586e311d2 0xef423d8ebf0962 0x39240058506824b) (w 0xb641578a4f0afa 0x152c25887370dc6 0x1394487826f08e6 0x49468688b91242))))) (q (q (q (q (w 0x22bc43482d1077a 0x225c45b846d0022 0x44e08981258022 0x49e23686071215) (w 0x4ae0fe81b90679 0x11b4095812706b1 0x2b402a8061021e 0x8e408e8a3b02c2)) (q (w 0xc540898011018e 0x1c07281250a3e 0xef40098059005e 0x293c6d58894821f) (w 0x1c6424e800b0e9a 0x1dec23980c7080a 0xc5428f85f709ca 0x11b4089810f1146))) (q (q (w 0x164072812505a2 0x43e0178013000e 0x8cc3298adf00fd 0xa7424e833503fa) (w 0x44e08d8a31044a 0x37cc007837107e9 0x44c03683fd0412 0x28c421b85eb0c3e)) (q (w 0x2b7c0f441138236 0x63c0fe823300fe 0x1f408d849d1cf2 0x1eca08ec11b0602) (w 0x11cc02a80610226 0x4406381d91476 0xef428f831505a2 0x4944c488d50bee)))) (q (q (q (w 0x164017800701ca 0x49e009810f1142 0x7ac08a80f31be5 0x129c041811b055e) (w 0x19941678e6f05da 0x1d9c3d98b79143e 0x18437188e9134a 0x1cc402a805b00be)) (q (w 0xe1439b872b0e5e 0xbc44f08cbb1566 0x262446a81270876 0x230c45083150a3e) (w 0x164092810f10f6 0x3940178013000e 0xfd41ec82aa80bf 0x2c2be88a909a2))) (q (q (w 0x11cc3e782af149e 0x1394487877b04de 0x26c446785f71242 0x233400888b305a2) (w 0x2274466805908da 0x17c017800701ca 0x121c132400b8026 0x26ea005c00b0026)) (q (w 0x34d42dd81690fd2 0x147c18a857f0c1a 0x1dfc37f848108fe 0x18ba02fc7610de2) (w 0x17c1db80530e3e 0xc5430681210efe 0x1bfc240847f0a3e 0x36c0e1822480a7)))))))) (q (q (q (q (q (q (q (w 0x187c03184bb066a 0x16400884370226 0x4c2fb800b0c4a 0x1324525811680bf) (w 0x20c08e8107093a 0x4541578d4481cb 0x12ec1a280db0de2 0x20e04180e500aa)) (q (w 0x1e6c04182f100bd 0x13f450a81610f46 0x393c5188315077a 0x874063821901fe) (w 0xe9c0738011005e 0x1d4239801300b2 0x4c03a83a711ba 0x2a02fc01309c6))) (q (q (w 0x4c00888871412 0x3a3c0124083805e 0x160401b810902d2 0x1db421e8a730626) (w 0x21740d980490df6 0x30bc1de851f1112 0x44443808304fa 0x164073800b00be)) (q (w 0x1cda012c013005e 0xef401284b10366 0x4442e8889110e 0xbc02f800b0026) (w 0x30647428ee4804b 0x30bc367834f04fa 0x4c0088869115e 0x11d402f800b04fa)))) (q (q (q (w 0x242024c02508f2 0x3132041c087018a 0x20a043c15d0836 0xef46178087000a) (w 0x2c13e82d10a3e 0x12602f80250092 0x21a445780c700f1 0x30bc01280130022)) (q (w 0x17c13e8049051a 0x9402488dd0016 0x199436c8c18804b 0x160405c80b309fe) (w 0x282406587cf1e26 0xc5444c886104fa 0x12600888970a3e 0x147c09d895d006d))) (q (q (w 0x2c024805e806f 0x4c012802f1106 0x2e405980a88093 0x21840638083880a) (w 0xc5413e8ebf1132 0x4c00888970092 0xbc441800b00be 0x3b9476c4025804a)) (q (w 0x31c3ab8d5314ce 0xd7c3514049843a 0x2e4059865f0122 0x31c3ab82490cf2) (w 0x34c02fc27d043a 0x22cc45d800b155e 0xbc44680130022 0x2abc135804910e6))))) (q (q (q (q (w 0x22cc45d88730016 0xbc44680130022 0x26a2012c025113a 0x216a043c443076a) (w 0x864428805304b6 0x12a400580e7074e 0x1402c80250026 0x96c449405380ea)) (q (w 0x4401788871412 0x2c02c80250026 0x32044c980f08123 0x22e46b1847f0902) (w 0x39c00888af1c66 0x2a6002827d0952 0x22b4056813f0309 0x28243128e33023e))) (q (q (w 0x31621284610152 0x14f40ae8a7d0efd 0x32c2a6803681b7 0x282400284a9018a) (w 0x109423080a90a3e 0x147c78980db0106 0x2a40638005062a 0x864212846104fa)) (q (w 0x4c02c80250122 0xcc2029c00b00a6 0x96c4674083818e 0xbc44680d30106) (w 0x4c02c802500a6 0x110c1ab400b8016 0x11f42824025898e 0x1a4689809c80a7)))) (q (q (q (w 0x9403a405980ca 0xbc42e8889000e 0x66c53140258026 0x109462985e5056e) (w 0xe3c30680251106 0x4c003827d0016 0xc12012c02f00ea 0x26e41a2833f0a3a)) (q (w 0x1b6c36e8975134a 0x1a613e806101a2 0x1a43d4811b0035 0xd3c1c283af001e) (w 0x2224221843d0632 0x1994003825f1462 0x3b9437680b30172 0x256462988830eae))) (q (q (w 0xe3c10e8011110e 0x4c00580251126 0x1a6017885d00ea 0x2b2a048c26901a1) (w 0x3c2cc83c9094e 0x46c031801b065a 0x1a404887a9013a 0x2e40598a310cca)) (q (w 0x220c10e875704be 0x94449895918a6 0x2174005838f00ea 0x1c00888871112) (w 0x5a003c013005e 0x21443d1847b00c2 0x1410c80071096 0x5e00380c70026)))))) (q (q (q (q (q (w 0x25b43058be71099 0xabc0f4857d0c8a 0x2040b0874d0f2e 0x27e438c8669120a) (w 0x11ec194809708da 0x86442588590f7e 0x1c06383150026 0x2dc00b800b042e)) (q (w 0x4c008810b109e 0x6e63b8458802f 0x4c2fb800b02e6 0x42c42c885b0c2e) (w 0x13dc5b94017802e 0x9623d88e908e2 0xe3c00b8cdf04c9 0xea00bc0130016))) (q (q (w 0x19a435a86cb0f2e 0xca4012871d0e2a 0x11ec18a8cc5018e 0x42c425884f10a2) (w 0x14003860d0022 0x1cda012c0170026 0x372c23989b7033a 0xd3c0248443076a)) (q (w 0x31c18a8d53185a 0x18404e87a28077 0x3b9401d406980aa 0x87400985f70eae) (w 0x1a406a8501000e 0x87442d88511462 0x213c05b87bf018e 0x2c00380130022)))) (q (q (q (w 0x5c002810b1096 0x19404f4017804a 0x16602c80f6804b 0x370c23083ad0981) (w 0x42c21280b70f7e 0x5e009800b002e 0x18c2ce83c90755 0xe4c04e800f0102)) (q (w 0x11b410b877d167a 0x1f1c3d584731142 0x2dc65384050106 0x2c1c7802f062a) (w 0x4444b8687018e 0x19a43658799195e 0x5c0038c810d92 0x360443540698026))) (q (q (w 0x9bc6074075855e 0x1d420787cf0f96 0x22dc45c8d0d1766 0x31c00580130022) (w 0x17a464d4075800e 0x13fc35a408197ce 0x204456851d1b6a 0x364c2c787cf1af2)) (q (w 0x354c77286650ebe 0x1f5c23682490eae 0x235446380ad1146 0x4c005838f0b62) (w 0x31c05b8315043a 0x2cc05c8017000e 0xabc73d809a8107 0x2c3e68d930f9e))))) (q (q (q (q (w 0x173a048c013000e 0x166c0ff8473197a 0x24423684590946 0xe3c12487570cca) (w 0x31c05b8315043a 0x185c0098017000e 0x1f1a048c00b1766 0x2c30b80910036)) (q (w 0x2743d9401b816e 0x28a048c05500c2 0x351414e82450346 0x19fc62a88ed11d2) (w 0x24447180d508e6 0x230c18a80c71462 0x2cc041801b0faa 0x874002800b0172))) (q (q (w 0x1c0348075016e 0x17dc041401b802e 0x1a403a80050036 0x12200dc0170026) (w 0x228c18a805f185a 0x31c00288b9118e 0x11cc0d182a48093 0x3c1b0807912ca)) (q (w 0x22bc3e58a3118e2 0x4c2fb800b0022 0x2ad202fc0071aa6 0x36c3c5851d0ce2) (w 0x3b9401d818b02ba 0xad402f83150eae 0x30b446b8679055e 0x31c10e800505a2)))) (q (q (q (w 0x17dc00b827d000e 0x7e201dc0b70026 0x329c47c89e902ca 0x19fc35a874d05aa) (w 0x34746a286c70db2 0x1d5c18a80c71af2 0x2743d5405f843a 0x11cc471805500c2)) (q (w 0x68c518849d054a 0x33cc33286af00be 0x31c10e85b10eae 0x1f1c44c80b30172) (w 0xec44b8315016e 0x1400580490bee 0x9f40098011000e 0x6e034801b002e))) (q (q (w 0x158c629845f1235 0x2c1c7802f047e 0x66c361402f8026 0xee13e8c810c1a) (w 0x2dc3eb846107e1 0x314c5dd85e50076 0x4c005838f084a 0xbc4508017000e)) (q (w 0x1e00d84a90026 0x159c03687430b91 0x3512005c1910422 0xa6407b40139b3a) (w 0x16f41d883b8802f 0x117c107401b8b76 0x5fc367402f883e 0xee7688ac51726))))))) (q (q (q (q (q (q (w 0x3c0e2848f0029 0x12623482cc802b 0x35dc05f843501ed 0x2a0202fc3e11d86) (w 0x110c78e406983fa 0x1e624c80a680eb 0x20e41b8483001d 0x246003822b18e5)) (q (w 0x3b0c0c7800702b1 0xbbc4bd837306a6 0x25e0038601099e 0xa9c19183e505ed) (w 0x3c6c6b785fd0542 0x1141ac409b800e 0x1c0e64045829a 0xb8c31a8c3a813f))) (q (q (w 0x1c06440a3844e 0x28e00380a2814f 0x7fc0b5806308ad 0x17cc06440a9800e) (w 0x2b6003822b12e6 0xf8418580bf002d 0x26604c812e802f 0x2344059c0070681)) (q (w 0x3b442848700816f 0x244c341893710fa 0x1b7437080b1016a 0x1f4c13782d90db2) (w 0x17c420b8091014e 0x25c64d88b50bd2 0x232c15b85630542 0x140a988bf10ae)))) (q (q (q (w 0x232c25a88d3000e 0x32205cc0070166 0x2c8a05fc0070bce 0x104405a84450186) (w 0x2fc062c26f107e 0x22d42bf813308ee 0x19042d888bf0c02 0x1f4c1de82b7049e)) (q (w 0x5ea05fc0070b7e 0xa544b0843b0a96 0x31400383bd0192 0x9c42bf813308ee) (w 0xadc12788bf116a 0x19042df87d3077a 0x2cc42b80b90b62 0x1c05b8153000a))) (q (q (w 0xd0c0518016818b 0x3142678e370126 0x140a983e1017e 0x2cc05b80b910ae) (w 0x8a44a440bf800e 0x17c474b827b10d6 0x54c2ff85b10192 0x2fc46980070172)) (q (w 0x262062c0b3016e 0x55c712832b008e 0xd545738b0d07a6 0x2cc2328b291aee) (w 0x17fc24e86570752 0x195c74c81df094a 0x9e4252849d1c0e 0x12a4062822b046e))))) (q (q (q (q (w 0x185c2ff80b90b62 0x2dc05980bf11a6 0x115443c4099800e 0xcdc52080a3031e) (w 0x133c71b8093054e 0x2fc46985ff0132 0x2cc0a980b707c2 0x26600381cd000e)) (q (w 0x2cc04c8137113d 0x18045f84099816e 0x232c7598a508147 0x26c445a8c071c6e) (w 0x2de003815308f6 0x1c0a982a10101 0x232c02088b48103 0x212020c45f0102))) (q (q (w 0x8c404183cf0976 0x117c11580ad14be 0xa52042c0070246 0x2b6003845f02a6) (w 0x13c2be823d1889 0x9e4208815503fa 0x21403b80ad04de 0xa9c0a9845f0102)) (q (w 0x133c71b82a90686 0x28f43d880070246 0x117c04088cb056e 0x2dc44f8041018e) (w 0x1064688099111e 0x395c01a82050415 0xd600385630542 0xbf44f089a71a69)))) (q (q (q (w 0xef41f883f30876 0x1dcc7038278809f 0x17bc1f180c91d2e 0x185c02785e50be6) (w 0xd44658153000e 0x6fc0644035800e 0x37641cd8279031e 0x133c71b8e970552)) (q (w 0x12a42138035116a 0x54c4688099111e 0x1c42b804111a6 0x4c36c8bcc806b) (w 0x22d413883151e26 0x38440e58d75018e 0x126c13c87d31196 0x117c4c1829f0f4a))) (q (q (w 0x1044698035113e 0x2644478877117e 0x27c003885711a2 0x125c27440358166) (w 0xd43128e370126 0x1a2020c00702a6 0x118407c83390976 0x13e00381230932)) (q (w 0x1c04351860f1405 0xd0c171801680d3 0x1946c540778082 0x63c05480f70616) (w 0x2bc0ed811b0016 0x2e00382a102a6 0x1962678e3700ed 0x13a03bc5890775)))))) (q (q (q (q (q (w 0x27c4244081878e 0x397415c86a6810b 0x23c448986cf1666 0x1bcc37884430dc6) (w 0x2cec42f84770df6 0xefc59b802716aa 0x30c00587b11b9a 0xadc32088bf000a)) (q (w 0x25c45a860d00a6 0x26600387d3006a 0x354054c00b1b99 0x1f4c32080970132) (w 0x2ccc72e8cfa8133 0x1b8439b82b910fa 0x1a1c34488f11226 0x1404c86810cfe))) (q (q (w 0x183402982b7117e 0x26601a8097116a 0x21f416c8dcb0fb9 0x7b434f807a815b) (w 0x270c5998bcf0046 0x3592011c6e30cf6 0x1bec3cc833f09e2 0xefc59b80270046)) (q (w 0x30c00587b11b9a 0x14c32088bf000a 0xd404b88b50c1a 0x2e00380990fa6) (w 0x8e32080970151 0x1f4c011800b01a9 0x1cdc15c80ac8017 0x1a1c34489130dc2)))) (q (q (q (w 0x8e30680530cfe 0xadc0118b8f0015 0x25c45a88bf000a 0x2e44f80350c1a) (w 0x2c011c1cd10ad 0x10c3b9400b800e 0x2bc0068a3110f2 0xf843e981db0416)) (q (w 0xa841ef88710bfe 0x35a021c00702a6 0xabc6bc81190352 0x1b8c34782d913e6) (w 0x462029c283088e 0x17c424e80c904c6 0x152c2af84e70346 0x1cdc3c58dcb0c62))) (q (q (w 0x2bc40cf875500a6 0x134c05e80c3083a 0xf8445f80050c4a 0xf7c43885ff012e) (w 0x39c16881530542 0x232c0218283088e 0xb8a029c007006a 0x14443c8177157a)) (q (w 0x18940068b0d083a 0x21c42ff809707c2 0xb440a982a107be 0x36003803501ce) (w 0x1546e6821708ad 0x14c06a4051800e 0x232c021800d00a2 0xac415a8252801b))))) (q (q (q (q (w 0x1cdc31882d91b96 0x1a2407788f10dc2 0xa0c00686810d0e 0xd42698043088e) (w 0x2c46980231196 0x2e003889f1196 0x11dc3cc86750771 0x254c6778d230aa6)) (q (w 0x22fc13888b50112 0x361de824f0c1a 0x133c71b80170685 0x1f943e980af001a) (w 0x2c01a8005056e 0x802006c007113e 0x1cc1378b510236 0xc3c01885ed0192))) (q (q (w 0x54c05e84a502ae 0x3446985ff0b62 0x5e003800b04e2 0x2c3403e8095022d) (w 0x28443c84a50236 0x16c6e68ae50006 0x1406a801f00aa 0x5c00688d30b62)) (q (w 0xe003800b0fa6 0x10ec59480af00bd 0xc344873713c2 0x2c2d8889f030e) (w 0x1f4c00688d30bfe 0x54c0324003800e 0xa0c01e400d800e 0x9c445a8003088e)))) (q (q (q (w 0x2c01a85b1001a 0xe0038023113e 0x107c1f0866d14b1 0xd404f88570506) (w 0x223c00187b90fa6 0x3cc40cb82e28017 0x17fc7538d4d10f2 0xacc00588d30942)) (q (w 0x232c15083df012e 0x107c17083e102a6 0x2e003888f0006 0x22d45488e6b07e1) (w 0xf843068d070afe 0x1f4c01a8283083e 0x2c34505400d8f72 0x107c170800d11a6))) (q (q (w 0x8c005888f0006 0x10ec0774003800e 0x372c1ec896507e2 0x351439b8403056a) (w 0x35433f868911d2 0x143e982d7019a 0x19e41fc8427117e 0x227c0638d53185a)) (q (w 0x21c07789648017 0x5840b2805101aa 0x19e445f80050472 0xc540638d53185a) (w 0x15c0d58630801b 0x1cdc39686e311e2 0xcec05880670f7a 0x19e400280d5003e))))))))) (q (q (q (q (q (q (q (w 0x5e1418447018e 0x1cdc3188dcb05e9 0x1a0434480ef11e2 0x111c141800d002e) (w 0x26c45a83150016 0x22fc00284d31196 0x17446982d107f2 0x31c01a8d53185a)) (q (w 0x3b7a006c89f0006 0x4c378872b1b96 0x22d418a81d908e6 0xef445f800504e2) (w 0x6ec02288788027 0xd0c1bd857905c6 0x24c15385fd0082 0x16c400984cf1c6e))) (q (q (w 0x134c02e88d3001a 0x31c0a980350c4a 0x8c003889f0006 0x20dc066400d800e) (w 0x19fc16c80d504de 0xadc6a2811f0db2 0x1e44694013818e 0xb4c0c740138026)) (q (w 0x1dcc2f18ca901c6 0x105462a8e6b02c6 0xadc4698e1118ca 0x69200bc007055e) (w 0x4e063801316b2 0x5c0018035062a 0x34150815307be 0x179c2894031800e)))) (q (q (q (w 0xb8c43c814d0192 0x4c760830f04de 0xa9c2a58007018e 0xc445a84cf0126) (w 0xd415083df002e 0x1c006800302a6 0x357c38d83628027 0xa0406a801f0d46)) (q (w 0x146a281a50cfe 0x5e18a80c70cf2 0x1ec46e683c116c1 0x2f0c275833905fa) (w 0x40c06484cd0be2 0x1c46580350c4a 0x8046e8804e803f 0x28c408f801f04de))) (q (q (w 0x54c3e984610042 0x90c469800d018e 0x232c1388003062a 0x3600388b50026) (w 0xa242aa80e90369 0x1a54353814b03e6 0xe8447880b515e2 0x8e40b2800d0506)) (q (w 0x9c445a8f13062a 0x232c45f800509a6 0x31c01a80130cf2 0x432006c0070006) (w 0x1a141e081f50afa 0x11c06a87b10a22 0x5341ac80550976 0x15e417181bb02b6))))) (q (q (q (q (w 0x1041a1854b06f6 0x342678e370126 0x31c0a980350c4a 0x1c00988cb0006) (w 0xe05980070046 0x2ea006c09f10ad 0x1c0a34013800e 0x8600381b6803f)) (q (w 0x772011c0070455 0x1c13c4031800e 0xf600380ae806b 0xa2a020c0070525) (w 0x1c59b4043800e 0x11e00385be808b 0x9b2027c0070545 0x1c1604051800e))) (q (q (w 0x15600380f480a7 0xcda02bc0070671 0x1c076405d800e 0x1960038d4a80bf) (w 0x8d2033c0070129 0x2cc44f4007800e 0x1ee05988ca80e7 0x30fa043c07d04cd)) (q (w 0x9d412e868d014a 0x24e4b2834f0442 0x2a8204ac8a111a1 0x25e4e285d71712) (w 0x26642782191169 0x3dc067808700fd 0x8c23383c70f1a 0x124c01e84bb1382)))) (q (q (q (w 0x37c04e407f8246 0x33c03e80630222 0x2ce405340638236 0x15f428682990be2) (w 0x2f7c6b2830f08e6 0x1bec39b8799067e 0x18041df82fd07c2 0x21e59f84c480fb)) (q (w 0xefc03082ff10bd 0x1ab44e481f91726 0x1aa433186a700ea 0x26e30684170586) (w 0x21e30680871289 0x2866e584230d4d 0x1ec4051811b0105 0x28458a81ed017a))) (q (q (w 0x1e643cb86cb126e 0x26c45a8083810e 0xb6459981a704de 0x1f4c45f83e11386) (w 0x183415b88ab171e 0x25ac00940878006 0x1a440ea899500ca 0x1b3435280930cfa)) (q (w 0x251459f8d3b1b96 0x23c449b8ac110fa 0x1b8447689130e7a 0x22fc04386d90db6) (w 0x183415b88ab171e 0x9bc04140878006 0x270c16c8b33034e 0x2e3c3e988bf07c2)))))) (q (q (q (q (q (w 0x20e45a860d056e 0xa6407b801d0025 0x372c36684730cfa 0x2b0443e894d167e) (w 0x1b844768913126e 0x147445a80830db2 0x2e3c3e9803d010e 0x22ac45f83e10c1a)) (q (w 0x112009c003056e 0x30c1b0830d003a 0x11f442f8b61089e 0x1ec425e83bf08ee) (w 0x2c1c06682fd0236 0x39c23689c1193e 0xc46888bf07c2 0x3540008874808b))) (q (q (w 0x9fc25c86a315e2 0x1b2c3448ac115f2 0xb6413989c3034e 0x19426c4001856e) (w 0x9fc2b08b0f0ba6 0xec76886950eaa 0x69c00087370e8a 0x19615b82d91386)) (q (w 0x9fc25789111629 0xec76880b501d6 0x1e5c3658083926e 0x1143e980650f32) (w 0x4c46588ab117e 0xadc16c826f1386 0xde412b40658006 0x28c00e800f01ee)))) (q (q (q (w 0x90405e80c31a02 0x1f436582591582 0x1ec40f680430c2a 0x327c58380cd0236) (w 0x39c01e846d1382 0x69c46888bf07c2 0x147445a851904de 0x10e00182b71156)) (q (w 0x1b2c00080830f2d 0x615b82d91386 0x1a1c05a80b10a11 0x2be458886c9172a) (w 0x1e6401d8ed104fe 0x10c3e980010e6e 0x22fc4e182d900ca 0x600982b71196))) (q (q (w 0x10e46880230089 0x3b4405a85091641 0x218c19f4045926e 0x2f430083bf17be) (w 0x46c06a88b50f62 0x2c1c06682fd0a3a 0x8c4e08c9f0086 0x2b0402287d308da)) (q (w 0x23b44d28683126e 0x436c86dd0dc2 0x232c15b801311a2 0x141f088bf1156) (w 0x112000c88f0006 0x442b40139582 0xf403180588003 0x6000889e8047))))) (q (q (q (q (w 0x1b8447686830025 0x19ca009c6d90dba 0xec5e6872f0186 0x270c76d81f303de) (w 0x282009c2b70026 0x9d41408075064a 0x15345c8840b06ce 0x1f4c02388d10c1a)) (q (w 0x39441de824f0026 0x16c445f88ab056e 0x227c0018001000a 0x9404e400190ae) (w 0xb6c04780d48027 0x240c36c867f0962 0x2012c2b71296 0x13e46e54001813e))) (q (q (w 0x23d46e5403b977e 0x2cc00040438ab2 0x294c1c586b28003 0x241425881f919f2) (w 0x940d381d11206 0x254469882b705f6 0x1423d88bf10ae 0x27c0598001018e)) (q (w 0x25442da8d30804b 0x94000847b018e 0x27c0598857056e 0x3c4c0b28ef08003) (w 0xc5428e8239034a 0x40394025818e 0x1162248df88003 0x11e00180b31155)))) (q (q (q (w 0x2a441f884511701 0x166001841f07c2 0x12a404a8493005d 0x2cc447402f8002) (w 0x3f2017c02f00c7 0xc40c7800f01c2 0x1b42e585970b2a 0x3041c48b99038e)) (q (w 0xc094821707a2 0x1b63dc800080cb 0x341c27080771169 0x1f4c141805914b2) (w 0x183400084a900da 0xadc01788bf000a 0xbe0008223001a 0x138422484410055))) (q (q (w 0xa0c15b8a591a0e 0x22fc30680010952 0x18a015c7d310ee 0x8fa017c07b005e) (w 0x11427040638006 0xa0c33c8a591722 0x21dc45f802f0fa6 0x116023860d056e)) (q (w 0x1cec0788bbf1e29 0xc5423f8d450efe 0x1140738d6318ae 0x425484cb0586) (w 0xbc0638877117e 0x116023860d056e 0x1ec452f829700c9 0x19fc0788ca704de))))))) (q (q (q (q (q (q (w 0x21dc45f84a90efe 0x118408f80e711a2 0x38744a240658002 0x23b44898d45048e) (w 0x19450887d280db 0x120423f806d0db2 0x22d406080659ac6 0x234415b80c7008a)) (q (w 0x401783f900c6 0x11a022c09f10ae 0x19445a406d8a3a 0x234415b80c700da) (w 0x401783f900c6 0x11428c809f10ae 0xbe05988cb0166 0x1e44197873d0ff1))) (q (q (w 0x1166ad8d230112 0x1f4a02cc0590001 0x34b43d8807f179a 0x1416885b10c82) (w 0x42548095117e 0x15fc04b816702ca 0x2f2a032c02f056e 0x73c29f8d610666)) (q (w 0x23ec41085d70c26 0x1cf43b38ac117ee 0x1b7c47687471226 0x59403286d90db6) (w 0xbc2bf84cb012e 0xadc45f88ab000a 0x16445a40658006 0x22ac017852100ca)))) (q (q (q (w 0x1ee401540598006 0xae059800100b2 0xac00080631121 0x18e015888e80b3) (w 0x44443851b0089 0x164306854d00c6 0xadc0158885005e 0x1a4400f402b8006)) (q (w 0xac07d40458cc6 0x22aa02cc0b30002 0x372031c0030d7e 0x4404c8e4f08b6) (w 0xac03185b110ae 0x4602c809f005e 0x46008802b0109 0x8fa015c0290089))) (q (q (w 0xc000801107f2 0x300c0af830c808b 0x7ec26183c7079a 0x28f46b187b108e6) (w 0x16c40008461023e 0x4406382b7005e 0xa0c5c840118006 0x2cc15b80110fa6)) (q (w 0x11404a854d0c1a 0x11c01780010952 0x22aa000c0b3001a 0xe41fa40118006) (w 0x12cc2be82fd0876 0x269449b896d1a6a 0x1b7437088e90e8e 0xbe18a83bd0db2))))) (q (q (q (q (w 0x127c027403985ba 0x10427d8049001e 0x6ec1a540419766 0x1344004802d0322) (w 0x327c04880211782 0x1d5c1b540098006 0x396c21f8a728043 0x24dc5fb89e10962)) (q (w 0x8436c86e10e8e 0x86c1de80090fa6 0x17d44658537113e 0x151c1f0806f026e) (w 0x44265800509de 0x17fc4688617117e 0xc00088d3111e 0xdac157802e8013))) (q (q (w 0x232c02987d3004a 0x1474789889f0082 0x234400483f9047e 0x4400288bf11a6) (w 0x2ec2004c0010006 0x46658bdf178a 0xbe13a8eac8043 0x2c72022c2b51d21)) (q (w 0x1d425e83130df2 0x329a023c8bf0876 0x1cdc013868910ea 0x1a8c0238ccb10be) (w 0xefc5e780450d52 0x9e01788bf011a 0x8e3d8811b0045 0x28c425280cd004e)))) (q (q (q (w 0x234c00484cb000a 0x232c008851d111e 0x129401140458002 0x1b843a389370042) (w 0x22fc00280450db2 0x132c01d888f11a6 0x232c00480110a3a 0x18401340218002)) (q (w 0xcc2d280508047 0x1b4432980f703c2 0x129425d811b00ce 0x379c0114027807a) (w 0x153401387b117e6 0x132c00280210b62 0x1474469888f0012 0x8600084a90022))) (q (q (w 0x3bfc1fd898d1631 0x27cc0178023056a 0x22fc265800505b2 0xa0c01f851d111e) (w 0x843e984470022 0x2f1453940238012 0x23c449b813d173a 0x1b6436d86e10e8e)) (q (w 0x1f4c01180010506 0x132c002803b0042 0x4428e88bf0012 0xd6c00a80548043) (w 0x35341d183510416 0x107c1f085ff0922 0x8b446540158006 0x27c421d82fd002a)))))) (q (q (q (q (q (w 0x640cc828307e2 0xf8420f805d0fa6 0x4427785470f72 0x227c2ff80090c4a) (w 0x4469888f0042 0xc6c03540158006 0x24dc165401988f2 0x1d243a786e311e2)) (q (w 0x11d401d86ab0ea2 0x132c03580190f42 0x6600083150a3a 0x861418eab171d) (w 0x5947898025002d 0x5e28e83150472 0x1474030866f085d 0xe2011c001062a))) (q (q (w 0x2594465828103e6 0x30b401d8d530016 0x59446984cb0952 0x19e428e83150472) (w 0x2445f8017055e 0x31c00880e7000a 0x202012c001002a 0x28c4012889f00f2)) (q (w 0x31c01187b111a6 0x140088009002a 0x319473540258002 0xce00088d31a4a) (w 0x2efc03480291da5 0x1cf44788c8b13ae 0x232c2a683a1006e 0xa0c00c889f0066)))) (q (q (q (w 0x5c15780250fa6 0x3c4c45f84cb0cf2 0x147418a823902ca 0x5406380230f62) (w 0x2600280110012 0x275a008c49500ad 0x24fc0f78c8b0056 0x27cc017854d0506)) (q (w 0x4200ac8f10e7a 0x3c3c007401788c2 0x29c0e485f10ada 0xc4105805f00e2) (w 0x122453680f700a2 0x1294518803d0532 0x22d42c980c10bfa 0x223c1f088d30012))) (q (q (w 0x14245cf40198002 0x7b4371868911e2 0x2d405887370e5a 0x111c1df8ccb0f7a) (w 0xb7415a8efe8047 0x9614182d9005e 0x3b4425983af14e5 0x23c449b813d173a)) (q (w 0x8c01286db0dc2 0x1224536818f0346 0x1f4c2238283094a 0x16c445f80050032) (w 0x17f42c9800711a2 0x234c44782df113e 0x1e0008009116a 0x66000805311a5))))) (q (q (q (q (w 0xf0c4f682fd1a21 0x153401387b11b9a 0x227c728801911a2 0x234c45583e10f72) (w 0xc00388cb111e 0x2ac71e40198002 0x13426e87b1003e 0x3c1e9873d12fe)) (q (w 0x68c0dd801d005a 0x2f041bd83850116 0x152c66d82fd09a2 0x10fc31e83f51dba) (w 0x185c455843b088a 0x12941f080d9006a 0x23447288137113e 0x1c46580190fa6))) (q (q (w 0x22d44698005117e 0x4001888f0012 0x35402d8af0801f 0x278439b868902e2) (w 0x22fc0028edb001e 0x4dc44f80190fa6 0x1c46588d1111e 0x10fc2458a72801f)) (q (w 0x3b444f084b10876 0x1b7437089a5126e 0x4dc44f83bd001e 0x232c45f800507c2) (w 0x1c72880190fa6 0xc000888f11a2 0xa0c78088aa801f 0x227a00ec0030fa6)))) (q (q (w 0x64007801d020a 0x22d444780071196 0x11cc56440078012 0x1ec42f482af0096) (w 0x3340098c3911de 0x1f4c0058a31061e 0x164c02088d1018e 0x234c00488b50182)) (w 0x1c1fc84270a2a 0x2e00080030952 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,229),(2,67),(3,16643702849),(4,16643842113),(5,1117025205249122332),(6,2031680),(8,1148544913337720977),(10,8458557124130990514718501178449949),(11,1148544913673265297),(13,500914421684394363645333125108622170791994),(16,4612122903329531731990),(32,17114833137),(33,4612235513113774620749),(89,249),(128,1855534178129920029),(190,436899197472710678),(192,77078097884011393675935916),(287,139103523578070),(403,140203907670241),(464,125732454681499390244528150),(828,68723839295510),(836,3547417),(869,3547447),(881,3547457),(947,3481969),(967,13577366650332836798481),(976,4612194980717128065053),(1140,3383639),(1144,3416445),(1170,563012082002829357),(1187,3579082725450198794288),(1199,2515281262251981704483690611187718),(1202,262470492037476332793191841836),(1259,126035128867289459990233148),(1264,193521630584924),(1293,3023129),(1300,34156139369260889183748144),(1362,14020088513050473963580),(1380,1148555359436914878),(1456,468418346275225608),(1473,4612194980717128286268),(1535,37782510954696409709248534),(1558,563003285842878486),(1608,227055460081726),(1619,18790662161),(1705,53332153065494),(1710,8539156906375356124217553421959190),(1766,16644177929),(1786,3813863041891659549596842109608083235472121878),(1832,136355549839465),(1858,21542658055),(1888,4612172442925433061398),(1902,6490650879657268016648745269075997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x182c0d1804312c9 0xad42398ac90302 0x111c0108bff055e 0x30b46a9800b0506) (w 0x1402088d10cf2 0x22d42fe88ab117e 0x1c06388d30012 0x402005c0030002)) (q (w 0x23a46fa400f9922 0x1cac37186cb0d12 0x257a009c0c70e6e 0xecc00ccedd1d0a) (w 0x3c15a80130962 0x3e22280c702fa 0x111400784790031 0x4a007c0c702fa))) (q (q (w 0x66259894703de 0x4417e8dcd16c1 0x4600088d307ee 0x249451481ef1ab9) (w 0x1cbc1de854d1706 0x11b4468401d93c2 0x22fc008843b003a 0x31c00488b51156)) (q (w 0x232c1de8e51000a 0x1c1fc84270016 0x4a008c0030952 0x3c4f08019056a) (w 0xef400887d30f42 0x22fc002800b1196 0x2e00180071156 0x234c00483271169)))) (q (q (q (w 0x3e000800b113e 0x463c78a1b194d 0x2445a801711a5 0x8fc46880110f62) (w 0x232c005889f07f2 0x22ac00380c7001e 0x6a008c0010006 0x182c3b386570afa)) (q (w 0x2a9436f82ff0882 0x544eb84990c62 0xabc15a83a111e2 0x443e982831d82) (w 0x17f445f80050cf2 0x31c4698009116a 0x8fc468854d1ca2 0x2c44f800707f2))) (w 0xc455800f1196 0x2cc00680b30002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h10 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h106 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4010,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1216,(R (R Z2193 u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R u79 Z334 79),Z4102,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1515,Z2399,Z3433⟩,⟨(R Z722 u74 74),(R u36 Z1725 36),(R Z2620 u59 59),Z3665⟩,⟨(R u92 Z1030 92),(R u101 Z1941 101),Z2812,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4029 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u106 Z2252 106),(R u121 Z3150 121)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1544,Z2425,Z3519⟩,⟨(R u79 Z811 79),Z1808,(R u36 Z2659 36),Z3746⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z2850,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2339,Z3211⟩,⟨⟨(R u12 Z516 12),(R Z4157 u60 60),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u79 Z1582 79),(R Z2484 u128 128),Z3572⟩,⟨Z883,(R u36 Z1841 36),(R u37 (R u21 Z2720 21) 37),Z3780⟩,⟨(R u85 Z1109 85),(R u36 Z2030 36),(R Z2884 u64 64),Z3947⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4085,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1478 85),(R u106 Z2368 106),Z3322⟩,⟨Z654,(R u92 Z1637 92),Z2583,Z3618⟩,⟨Z936,Z1905,Z2777,Z3826⟩,⟨(R u85 Z1166 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z2935 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1220,Z2198,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z345,Z4127,Z345,Z345⟩,Z1520,Z2409,Z3439⟩,⟨(R u79 Z754 79),(R u106 Z1756 106),Z2636,Z3675⟩,⟨(R u21 Z1044 21),(R u37 Z1960 37),Z2823,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4033 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3178⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1548,Z2435,Z3525⟩,⟨Z818,(R Z1813 u100 100),Z2678,Z3756⟩,⟨(R u21 Z1079 21),(R u101 Z2000 101),Z2854,Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u27 Z1367 27) u59 59),Z2349,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4161,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u79 Z1589 79),Z2488,Z3578⟩,⟨(R Z906 u20 20),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z3786⟩,⟨Z1128,Z2047,(R Z2907 u128 128),Z3953⟩⟩,⟨⟨⟨Z284,Z4089,Z284,Z284⟩,(R u85 Z1490 85),(R u106 Z2372 106),Z3328⟩,⟨(R u10 Z689 10),(R Z1656 u128 128),(R Z2591 u122 122),Z3635⟩,⟨(R Z959 u20 20),(R u37 Z1910 37),Z2793,Z3830⟩,⟨Z1180,(R u121 Z2106 121),(R u121 Z2939 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4019 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2214,(R u57 Z3112 57)⟩,⟨⟨(R Z375 u16 16),Z4131,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1532,Z2414,Z3488⟩,⟨(R u79 Z772 79),(R u36 Z1770 36),Z2643,Z3703⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),Z2832,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u10 Z1305 10),(R u101 Z2304 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4149,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u27 Z1554 27),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3547⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1822 36),Z2686,Z3761⟩,⟨(R u21 Z1083 21),(R u36 Z2017 36),Z2859,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4073,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1438 92),(R u106 Z2356 106),(R Z3260 u128 128)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4165 u60 60),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1606,Z2537,Z3602⟩,⟨Z922,(R u101 Z1889 101),Z2766,Z3792⟩,⟨(R u21 Z1133 21),Z2057,(R Z2911 u128 128),Z3957⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,Z1501,Z2379,Z3339⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),Z2600,Z3652⟩,⟨Z981,(R u101 Z1932 101),Z2797,Z3835⟩,⟨Z1196,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u121 Z2943 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4025 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1228,Z2220,(R u121 Z3137 121)⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,Z1540,(R u79 Z2418 79),Z3500⟩,⟨(R u79 Z776 79),(R u36 Z1775 36),Z2647,Z3721⟩,⟨(R u85 Z1065 85),(R u101 Z1985 101),Z2840,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1325 92),Z2325,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4153,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,Z1562,Z2472,Z3566⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1834 36),(R Z2696 u100 100),Z3769⟩,⟨(R u85 Z1104 85),Z2025,Z2878,Z3942⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4077,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1449 21),(R u106 Z2362 106),Z3317⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2563 u58 58),Z3614⟩,⟨Z927,(R u101 Z1895 101),Z2770,Z3821⟩,⟨(R u85 Z1156 85),Z2064,(R u57 Z2926 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z300,(R Z4098 u60 60),Z300,Z300⟩,Z1511,Z2387,Z3395⟩,⟨(R Z718 u74 74),(R u101 (R u65 Z1703 65) 101),(R Z2615 u59 59),Z3658⟩,⟨(R u92 Z1017 92),(R u101 Z1936 101),Z2803,Z3861⟩,⟨(R Z1205 u20 20),Z2170,(R u121 Z3027 121),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4011 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1217,(R (R Z2194 u44 44) u59 59),(R u92 Z3087 92)⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1516,(R Z2404 u15 15),Z3434⟩,⟨(R Z723 u74 74),(R u36 Z1728 36),Z2623,Z3666⟩,⟨(R u92 Z1033 92),Z1957,Z2813,Z3875⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4030 u20 20),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u57 (R u27 Z1251 27) 57),Z2255,Z3155⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4140,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1545,(R u79 Z2426 79),Z3521⟩,⟨(R u79 Z812 79),Z1809,Z2674,Z3749⟩,⟨Z1076,(R u101 Z1996 101),Z2851,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4049,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2343,Z3231⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4158,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,Z1583,(R Z2485 u128 128),Z3574⟩,⟨Z901,(R (R u36 Z1842 36) u44 44),(R u101 (R u85 Z2736 85) 101),Z3782⟩,⟨(R u85 Z1110 85),Z2031,(R Z2885 u64 64),Z3948⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,(R u85 Z1481 85),Z2369,Z3323⟩,⟨(R u79 Z660 79),(R u92 Z1638 92),Z2586,Z3619⟩,⟨(R u27 Z953 27),(R u37 Z1906 37),Z2790,Z3827⟩,⟨(R u85 Z1168 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z2936 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1221,Z2201,Z3105⟩,⟨⟨(R u79 Z346 79),Z4128,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1525,Z2411,Z3445⟩,⟨(R u79 Z756 79),(R u106 Z1758 106),Z2639,Z3677⟩,⟨(R u21 Z1048 21),(R u37 Z1961 37),Z2824,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4035,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1282 u91 91),(R u37 Z2281 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4145 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1550,Z2437,Z3528⟩,⟨Z819,(R Z1814 u100 100),Z2680,Z3758⟩,⟨(R u21 Z1080 21),Z2009,Z2855,Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4070,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1431 92),(R Z2350 u42 42),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u27 Z532 27),(R Z4162 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u79 Z1595 79),(R u57 Z2490 57),Z3579⟩,⟨(R Z907 u20 20),(R u37 Z1875 37),Z2753,Z3787⟩,⟨Z1129,Z2051,Z2908,Z3954⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,(R u85 Z1493 85),(R u106 Z2373 106),Z3331⟩,⟨(R u10 Z690 10),Z1659,(R Z2592 u122 122),Z3639⟩,⟨Z968,(R u37 Z1911 37),Z2794,Z3831⟩,⟨Z1182,(R u106 Z2145 106),(R u121 Z2940 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,Z2217,(R u57 Z3117 57)⟩,⟨⟨(R Z378 u16 16),Z4132,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1533,(R u79 Z2415 79),Z3491⟩,⟨(R u79 Z773 79),(R u36 Z1771 36),Z2644,Z3716⟩,⟨(R u85 Z1061 85),(R u37 Z1972 37),Z2837,Z3883⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4041,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2310 101),Z3192⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4150,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1557,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3551⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1825 36),Z2688,Z3762⟩,⟨(R u21 Z1085 21),Z2019,Z2863,Z3916⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2358,(R Z3261 u128 128)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),(R Z4166 u60 60),(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,Z1608,Z2541,Z3608⟩,⟨Z923,(R u101 Z1890 101),Z2767,Z3810⟩,⟨(R u21 Z1140 21),(R Z2058 u100 100),(R u57 Z2923 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z293,Z4095,Z293,Z293⟩,Z1503,Z2382,Z3341⟩,⟨Z706,(R u37 (R u1 Z1678 1) 37),Z2604,Z3653⟩,⟨(R Z983 u91 91),(R u101 Z1933 101),Z2798,Z3839⟩,⟨Z1197,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z2944 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4026 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1235,Z2221,(R u121 Z3138 121)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,Z1541,Z2420,Z3501⟩,⟨(R u79 Z805 79),Z1782,Z2648,Z3722⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),Z2841,Z3896⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1339 u74 74) u122 122),Z2329,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z4154,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,(R u27 Z1566 27),Z2479,Z3568⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1837 36),(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨(R u85 Z1106 85),Z2026,(R Z2880 u64 64),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4078,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u21 Z1452 21),Z2365,Z3318⟩,⟨(R u79 Z645 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2565 u58 58),Z3615⟩,⟨Z929,(R u101 Z1896 101),Z2771,Z3823⟩,⟨(R u85 Z1157 85),(R u57 Z2076 57),(R u57 Z2927 57),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4099,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1512,Z2388,Z3399⟩,⟨(R Z719 u74 74),(R u101 (R u65 Z1704 65) 101),(R Z2616 u59 59),Z3660⟩,⟨(R u92 Z1020 92),(R u101 Z1937 101),Z2804,Z3866⟩,⟨Z1213,Z2181,(R u121 Z3028 121),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4012 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1218,(R (R Z2195 u44 44) u59 59),(R u92 Z3088 92)⟩,⟨⟨Z336,Z4125,Z336,Z336⟩,Z1518,(R Z2406 u15 15),Z3436⟩,⟨(R u79 Z752 79),(R Z1737 u42 42),Z2626,Z3668⟩,⟨(R u92 Z1035 92),Z1958,Z2814,Z3876⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4031 u20 20) u60 60),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u121 Z1268 121),(R u106 Z2261 106),Z3158⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1546,(R u79 Z2427 79),Z3522⟩,⟨(R u79 Z813 79),Z1810,Z2675,Z3752⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),Z2852,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4065,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2344,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u12 Z521 12),Z4159,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u79 Z1587 79),(R Z2486 u128 128),Z3575⟩,⟨Z903,(R (R u36 Z1843 36) u44 44),(R u101 (R u85 Z2742 85) 101),Z3783⟩,⟨(R u85 Z1111 85),Z2045,Z2898,Z3951⟩⟩,⟨⟨⟨Z179,Z4087,Z179,Z179⟩,(R u85 Z1484 85),Z2370,Z3325⟩,⟨(R Z669 u69 69),(R u92 Z1643 92),(R Z2588 u122 122),Z3620⟩,⟨(R u27 Z954 27),(R u37 Z1907 37),Z2791,Z3828⟩,⟨(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z2937 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,Z2205,(R u57 Z3106 57)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,Z1529,(R u79 Z2412 79),Z3449⟩,⟨(R u79 Z763 79),(R Z1761 u100 100),Z2641,Z3680⟩,⟨(R u21 Z1052 21),(R u37 Z1969 37),Z2829,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1288,(R u37 Z2284 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1551,(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨Z823,(R Z1815 u100 100),Z2682,Z3759⟩,⟨(R u21 Z1081 21),Z2011,Z2856,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4071,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1433 92),(R Z2351 u42 42),(R Z3258 u128 128)⟩,⟨⟨(R u79 Z551 79),Z4163,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u79 Z1599 79),Z2511,Z3589⟩,⟨Z920,(R u37 Z1879 37),Z2764,Z3789⟩,⟨(R u21 Z1130 21),Z2052,(R Z2909 u128 128),Z3955⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,Z1496,(R u106 Z2374 106),Z3333⟩,⟨(R Z695 u16 16),(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3641⟩,⟨Z969,(R u37 Z1913 37),Z2795,Z3832⟩,⟨Z1190,(R u106 Z2154 106),(R u121 Z2941 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4021 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1226,Z2218,(R u57 Z3118 57)⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,Z1536,Z2416,Z3495⟩,⟨(R u79 Z774 79),(R u36 Z1773 36),Z2645,Z3718⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),Z2838,Z3884⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u92 Z1315 92),(R u101 Z2311 101),Z3193⟩,⟨⟨(R u12 (R u10 Z470 10) 12),(R Z4151 u60 60),(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u27 Z1558 27),Z2462,Z3563⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1828 36),Z2691,Z3763⟩,⟨Z1102,(R u36 Z2022 36),Z2869,Z3917⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2359,(R Z3262 u128 128)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4167,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R (R Z1627 u16 16) u28 28),Z2560,Z3610⟩,⟨Z924,(R u101 Z1891 101),Z2768,Z3816⟩,⟨(R u21 Z1142 21),(R Z2059 u100 100),(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4096,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1504,Z2383,Z3378⟩,⟨Z707,(R u101 (R u65 Z1692 65) 101),Z2607,Z3654⟩,⟨(R Z986 u91 91),(R u101 Z1934 101),Z2799,Z3840⟩,⟨Z1202,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R u121 Z2945 121) u122 122),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4027 u20 20),Z35,Z35⟩,(R u57 (R u27 Z1239 27) 57),Z2222,(R u121 Z3143 121)⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,Z1542,(R u79 Z2421 79),Z3505⟩,⟨(R u79 Z806 79),Z1785,(R u36 Z2650 36),Z3724⟩,⟨(R u85 Z1069 85),(R u101 Z1987 101),Z2842,Z3899⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u27 Z1352 27),Z2332,(R Z3209 u122 122)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u27 Z1571 27),(R Z2482 u128 128),Z3569⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1839 36) u44 44),(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨(R u85 Z1107 85),(R u36 Z2028 36),(R Z2881 u64 64),Z3944⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4083,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1470,(R u106 Z2366 106),Z3319⟩,⟨(R u79 Z647 79),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2567 u58 58),Z3616⟩,⟨Z930,(R u101 Z1898 101),Z2773,Z3824⟩,⟨(R u85 Z1158 85),(R u57 Z2080 57),(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4100,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1513,Z2390,Z3417⟩,⟨(R Z720 u74 74),Z1712,(R Z2618 u59 59),Z3661⟩,⟨(R u92 Z1023 92),(R u101 Z1938 101),Z2806,Z3868⟩,⟨Z1214,Z2188,(R u121 Z3036 121),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4013,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1219,(R Z2196 u59 59),(R u92 Z3098 92)⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1519,(R Z2408 u15 15),Z3437⟩,⟨(R u79 Z753 79),(R u106 Z1755 106),Z2630,Z3670⟩,⟨Z1038,(R u37 Z1959 37),Z2815,Z3877⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4032 u20 20),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u121 Z1271 121),(R (R Z2274 u76 76) u100 100),Z3168⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1547,(R u79 Z2428 79),Z3524⟩,⟨Z817,Z1811,Z2677,Z3755⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),Z2853,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2345,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4160,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1588,(R Z2487 u128 128),Z3577⟩,⟨(R Z904 u20 20),(R (R u36 Z1844 36) u44 44),(R u101 (R u85 Z2745 85) 101),Z3784⟩,⟨(R u85 Z1112 85),Z2046,(R Z2906 u128 128),Z3952⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4088,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1487 85),Z2371,Z3327⟩,⟨Z671,(R u92 Z1644 92),(R Z2589 u122 122),Z3632⟩,⟨(R u27 Z956 27),(R u37 Z1908 37),Z2792,Z3829⟩,⟨(R u85 Z1171 85),(R u121 Z2102 121),(R u121 Z2938 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4017 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1223,Z2211,(R u57 Z3111 57)⟩,⟨⟨Z372,(R Z4130 u60 60),Z372,Z372⟩,Z1530,Z2413,Z3458⟩,⟨(R u79 Z771 79),Z1765,Z2642,Z3684⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2830,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1293,(R u37 Z2287 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z455 u74 74),Z4148,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1553,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3546⟩,⟨(R Z829 u76 76),(R u36 Z1819 36),Z2684,Z3760⟩,⟨(R u21 Z1082 21),(R u36 Z2016 36),Z2858,Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1435 92),(R Z2354 u42 42),(R Z3259 u128 128)⟩,⟨⟨(R u79 Z556 79),Z4164,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1601 u91 91),(R u121 Z2516 121),Z3591⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),Z2765,Z3791⟩,⟨(R u21 Z1131 21),Z2053,(R Z2910 u128 128),Z3956⟩⟩,⟨⟨⟨Z288,Z4092,Z288,Z288⟩,Z1500,Z2375,Z3337⟩,⟨Z701,(R u37 (R u1 Z1672 1) 37),Z2594,Z3649⟩,⟨Z972,Z1931,Z2796,Z3833⟩,⟨Z1191,(R (R u106 Z2164 106) u122 122),(R u121 Z2942 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4024 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,Z2219,(R u121 Z3132 121)⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,Z1539,(R u79 Z2417 79),Z3496⟩,⟨(R u79 Z775 79),(R u36 Z1774 36),Z2646,Z3719⟩,⟨(R u85 Z1064 85),Z1983,Z2839,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1316 92),(R u101 Z2317 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4152,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u27 Z1560 27),Z2466,Z3564⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1831 36),(R Z2694 u100 100),Z3764⟩,⟨(R u85 Z1103 85),(R u36 Z2023 36),Z2872,Z3941⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4076 u60 60),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1447,(R u106 Z2361 106),Z3263⟩,⟨Z618,(R (R Z1628 u28 28) u64 64),(R Z2562 u58 58),Z3613⟩,⟨Z925,(R u101 Z1894 101),Z2769,Z3820⟩,⟨(R u21 Z1144 21),(R Z2060 u100 100),(R u57 Z2925 57),Z3960⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4097 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1507,Z2385,Z3384⟩,⟨Z713,(R u101 (R u65 Z1698 65) 101),Z2613,Z3656⟩,⟨(R Z988 u91 91),(R u101 Z1935 101),Z2802,Z3854⟩,⟨(R Z1203 u20 20),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u121 Z3026 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4028 u20 20),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u57 Z1245 57),(R u106 Z2250 106),(R u121 Z3144 121)⟩,⟨⟨Z405,(R Z4138 u60 60),Z405,Z405⟩,Z1543,(R u79 Z2424 79),Z3517⟩,⟨(R u79 Z807 79),Z1791,(R u36 Z2653 36),Z3742⟩,⟨(R u85 Z1073 85),(R u101 Z1988 101),Z2849,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4047 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u27 Z1358 27),Z2333,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R Z4156 u60 60),(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R Z1577 u15 15),Z2483,Z3570⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u36 Z1840 36) u44 44),(R u37 (R u21 Z2719 21) 37),Z3778⟩,⟨(R u85 Z1108 85),(R u36 Z2029 36),(R Z2883 u64 64),Z3946⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4084,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1475 85),(R u106 Z2367 106),Z3321⟩,⟨(R u79 Z648 79),(R u92 Z1633 92),Z2579,Z3617⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),Z2776,Z3825⟩,⟨(R u85 Z1159 85),(R Z2086 u42 42),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩⟩,⟨⟨⟨Z333,Z4101,Z333,Z333⟩,Z1514,Z2394,Z3432⟩,⟨Z721,(R u36 Z1724 36),(R Z2619 u59 59),Z3663⟩,⟨(R u92 Z1026 92),(R u101 Z1939 101),Z2811,Z3873⟩,⟨Z1215,(R (R Z2191 u44 44) u59 59),(R u121 Z3037 121),Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
