import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2677677 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1548461) (lf 1153060608667254972) (lf 141838207991812)) (node (lf 10268876933) (lf 14027448519) (lf 3318163) (lf 10268876933)) (node (lf 1368103) (lf 123160269373646) (lf 1368103) (lf 1368103)) (node (lf 16174686383) (lf 1080994217999302828) (lf 16174686383) (lf 16174686383))) (node (node (lf 1543577607) (lf 17248542897) (lf 17249018081) (lf 1543577607)) (node (lf 3691175943) (lf 1728595) (lf 126453501706256) (lf 3691175943)) (node (lf 26391030841380) (lf 1876069) (lf 26391030841380) (lf 26391030841380)) (node (lf 12550840499) (lf 62129655382064) (lf 12550840499) (lf 12550840499))) (node (node (lf 22541666230281) (lf 127007486173319) (lf 3227941) (lf 22541666230281)) (node (lf 84122707067016) (lf 16711950553) (lf 1474612) (lf 84122707067016)) (node (lf 7315234853) (lf 56631426072614) (lf 7315234853) (lf 7315234853)) (node (lf 103366241058964) (lf 2056371) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 927837190414786694) (lf 15906513101) (lf 3227973) (lf 927837190414786694)) (node (lf 158336117121040) (lf 16980353243) (lf 126458870415456) (lf 158336117121040)) (node (lf 11879702695) (lf 136905372803301) (lf 11879702695) (lf 11879702695)) (node (lf 4501284810151336230938) (lf 8389615707) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 1409359877) (lf 16980091061) (lf 8188182622) (lf 1409359877)) (node (lf 12147957909) (lf 16040714439) (lf 3309933) (lf 12147957909)) (node (lf 56628540203047) (lf 53332555735073) (lf 56628540203047) (lf 56628540203047)) (node (lf 11879686289) (lf 7584211023) (lf 11879686289) (lf 11879686289))) (node (node (lf 4764917767) (lf 140750240579760) (lf 3187075) (lf 4764917767)) (node (lf 10268893319) (lf 1728659) (lf 100065759117336) (lf 10268893319)) (node (lf 792726454291169416) (lf 130307766132933) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 837769598330101906) (lf 1007699) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 92919001325701) (lf 181425459019852) (lf 3309863) (lf 92919001325701)) (node (lf 155037179535378) (lf 136354476007576) (lf 123157516910646) (lf 155037179535378)) (node (lf 15906250925) (lf 9076870068535266394310) (lf 15906250925) (lf 15906250925)) (node (lf 34088551858198) (lf 16712130791) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 10403111059) (lf 14832738445) (lf 3342663) (lf 10403111059)) (node (lf 29139809902597) (lf 16980386013) (lf 126459138850916) (lf 29139809902597)) (node (lf 11745419407) (lf 1941613) (lf 11745419407) (lf 11745419407)) (node (lf 1548349) (lf 16980599003) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 4228309039) (lf 141304224751857) (lf 11074084997)) (node (lf 12147925125) (lf 1712209) (lf 3342703) (lf 12147925125)) (node (lf 127005338443943) (lf 53332488618016) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174686353) (lf 132507192058031) (lf 16174686353) (lf 16174686353))) (node (node (lf 13355786375) (lf 178125984538628) (lf 3293443) (lf 13355786375)) (node (lf 12282159239) (lf 120960373522580) (lf 126454038577176) (lf 12282159239)) (node (lf 163831125229612) (lf 1062977070778040484) (lf 163831125229612) (lf 163831125229612)) (node (lf 32988906012708) (lf 679987) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 13758505101) (lf 14631420108) (lf 3309867) (lf 13758505101)) (node (lf 103364428988556) (lf 14967070875) (lf 138550679928886) (lf 103364428988556)) (node (lf 15906349229) (lf 9076870068535266164902) (lf 15906349229) (lf 15906349229)) (node (lf 1107989974220161190) (lf 141303956185305) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 29138736029715) (lf 6376005711) (lf 3260747) (lf 29138736029715)) (node (lf 99517413531813) (lf 6510338139) (lf 136355548954736) (lf 99517413531813)) (node (lf 8781505959783715618958) (lf 68726792429613) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1423205656064114732) (lf 68726792364093) (lf 1423205656064114732) (lf 1423205656064114732)))) (node (node (node (lf 11074183301) (lf 12819292335) (lf 17249050865) (lf 11074183301)) (node (lf 30238247673863) (lf 12396644407632502292496) (lf 83572547584016) (lf 30238247673863)) (node (lf 127005875298439) (lf 1153045214430691536) (lf 127005875298439) (lf 127005875298439)) (node (lf 3959857203) (lf 62129789829200) (lf 3959857203) (lf 3959857203))) (node (node (lf 1122313) (lf 1630279) (lf 3211543) (lf 1122313)) (node (lf 17593863946260) (lf 6308905030) (lf 100066832859176) (lf 17593863946260)) (node (lf 12483674284) (lf 56631493189671) (lf 12483674284) (lf 12483674284)) (node (lf 103366241173668) (lf 2023635) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 11745239183) (lf 7315497029) (lf 3277119) (lf 11745239183)) (node (lf 122058542629014) (lf 1567305453124927564) (lf 1966192) (lf 122058542629014)) (node (lf 7449485359) (lf 128108608659625) (lf 7449485359) (lf 7449485359)) (node (lf 9076653868811560468630) (lf 136905708339416) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 10268876947) (lf 5302181903) (lf 3260753) (lf 10268876947)) (node (lf 125906229502117) (lf 6510338127) (lf 125906229502117) (lf 125906229502117)) (node (lf 62125695639569) (lf 132507057823917) (lf 62125695639569) (lf 62125695639569)) (node (lf 16980091067) (lf 68726725247036) (lf 16980091067) (lf 16980091067))))) (node (node (node (node (lf 1106053) (lf 16980091053) (lf 8255299679) (lf 1106053)) (node (lf 1253525) (lf 14966989007) (lf 3309923) (lf 1253525)) (node (lf 30239724216359) (lf 1843297) (lf 30239724216359) (lf 30239724216359)) (node (lf 11879686313) (lf 1135039063399170220) (lf 11879686313) (lf 11879686313))) (node (node (lf 2617319431) (lf 12752224432) (lf 17248952545) (lf 2617319431)) (node (lf 10256632912558071889926) (lf 745555) (lf 131951059927056) (lf 10256632912558071889926)) (node (lf 22542538801160) (lf 59380406698020) (lf 22542538801160) (lf 22542538801160)) (node (lf 12148170899) (lf 141303419363561) (lf 12148170899) (lf 12148170899))) (node (node (lf 92918464454791) (lf 13826056326) (lf 3309861) (lf 92918464454791)) (node (lf 118757524684948) (lf 15101272217) (lf 123157382692916) (lf 118757524684948)) (node (lf 7315365933) (lf 60480052314150) (lf 7315365933) (lf 7315365933)) (node (lf 1499191) (lf 1859763) (lf 1499191) (lf 1499191))) (node (node (lf 792713258540826760) (lf 14832738501) (lf 3211591) (lf 792713258540826760)) (node (lf 1351717) (lf 1810651) (lf 131956428636256) (lf 1351717)) (node (lf 12819243183) (lf 136905372803241) (lf 12819243183) (lf 12819243183)) (node (lf 16845873339) (lf 8389615675) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 2483101701) (lf 16980091053) (lf 8188182590) (lf 2483101701)) (node (lf 12147925125) (lf 13893165199) (lf 3211631) (lf 12147925125)) (node (lf 56628540137479) (lf 53332622934096) (lf 56628540137479) (lf 56628540137479)) (node (lf 16174686381) (lf 7584210991) (lf 16174686381) (lf 16174686381))) (node (node (lf 4765048839) (lf 17181425840) (lf 3195139) (lf 4765048839)) (node (lf 12282175639) (lf 120960776290500) (lf 1245208) (lf 12282175639)) (node (lf 1044931881915957412) (lf 128108474179749) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1482805) (lf 1007667) (lf 1482805) (lf 1482805))) (node (node (lf 756683911430455428) (lf 1695949) (lf 3162411) (lf 756683911430455428)) (node (lf 1269907) (lf 6376104027) (lf 125356540198966) (lf 1269907)) (node (lf 12684992677) (lf 9076870068535266394278) (lf 12684992677) (lf 12684992677)) (node (lf 30239925518358) (lf 16712130743) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 12013756563) (lf 15906480269) (lf 3162443) (lf 12013756563)) (node (lf 55528894308389) (lf 1810637) (lf 131956697071716) (lf 55528894308389)) (node (lf 16040452263) (lf 68727060930661) (lf 16040452263) (lf 16040452263)) (node (lf 68723570860085) (lf 16980598971) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13221568645) (lf 1432179320012849198) (lf 141304224751841) (lf 13221568645)) (node (lf 1237015) (lf 62128917192783) (lf 3252619) (lf 1237015)) (node (lf 127005875314855) (lf 1153045214564942040) (lf 127005875314855) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 131407143362735) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 11208351879) (lf 15369609413) (lf 3326211) (lf 11208351879)) (node (lf 1253401) (lf 120960776175764) (lf 131951596797976) (lf 1253401)) (node (lf 1433773) (lf 1044961022799544484) (lf 1433773) (lf 1433773)) (node (lf 32988906012692) (lf 67076786634802) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 11610988677) (lf 6241787981) (lf 3326251) (lf 11610988677)) (node (lf 120958896783508) (lf 1810525) (lf 1835104) (lf 120958896783508)) (node (lf 15906218125) (lf 9076870067985174806694) (lf 15906218125) (lf 15906218125)) (node (lf 1107989974220161174) (lf 1153058410315186392) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 29138736029701) (lf 7449747535) (lf 3293515) (lf 29138736029701)) (node (lf 99517145063557) (lf 6510338139) (lf 138554572243056) (lf 99517145063557)) (node (lf 1450033) (lf 13429734148748914294828) (lf 1450033) (lf 1450033)) (node (lf 12685107381) (lf 68727664902236) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 13221666949) (lf 1564855) (lf 17249050849) (lf 13221666949)) (node (lf 1677910023) (lf 12396716465226540220432) (lf 100065222246416) (lf 1677910023)) (node (lf 819750800968704134) (lf 6913040483) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 3557187603) (lf 62129789829168) (lf 3557187603) (lf 3557187603))) (node (node (lf 22541666164743) (lf 6912860231) (lf 3244315) (lf 22541666164743)) (node (lf 13745371906056) (lf 6308904982) (lf 1376296) (lf 13745371906056)) (node (lf 4094042157) (lf 61029808136231) (lf 4094042157) (lf 4094042157)) (node (lf 103366241173652) (lf 2023603) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 13892722831) (lf 7315628109) (lf 3309887) (lf 13892722831)) (node (lf 122058542596238) (lf 1567320846287716428) (lf 2031736) (lf 122058542596238)) (node (lf 4228243495) (lf 136905372803303) (lf 4228243495) (lf 4228243495)) (node (lf 1531963) (lf 140754200363224) (lf 1531963) (lf 1531963))) (node (node (lf 10268876947) (lf 7449862223) (lf 3178845) (lf 10268876947)) (node (lf 125906229436549) (lf 778331) (lf 125906229436549) (lf 125906229436549)) (node (lf 11879702697) (lf 139104396091565) (lf 11879702697) (lf 11879702697)) (node (lf 12685058221) (lf 1153060609606910172) (lf 12685058221) (lf 12685058221))))) (node (node (node (node (lf 1204359) (lf 2072765) (lf 8255168575) (lf 1204359)) (node (lf 99516071190661) (lf 14027448463) (lf 3342691) (lf 99516071190661)) (node (lf 30239321546759) (lf 53332690051153) (lf 30239321546759) (lf 30239321546759)) (node (lf 97318390276241) (lf 1957999) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 4764803079) (lf 140750240579760) (lf 1157563659344281824) (lf 4764803079)) (node (lf 10268893331) (lf 679955) (lf 92369177608216) (lf 10268893331)) (node (lf 26391030841352) (lf 55531914428452) (lf 26391030841352) (lf 26391030841352)) (node (lf 12550856883) (lf 141303419347177) (lf 12550856883) (lf 12550856883))) (node (node (lf 92919001325703) (lf 745549) (lf 3211559) (lf 92919001325703)) (node (lf 118757524684936) (lf 16711884953) (lf 126455917625396) (lf 118757524684936)) (node (lf 11879686309) (lf 128108608413863) (lf 11879686309) (lf 11879686309)) (node (lf 34638307581975) (lf 1728691) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 936845489248256136) (lf 15906480325) (lf 3227975) (lf 936845489248256136)) (node (lf 29140078370853) (lf 16980386013) (lf 136354475212896) (lf 29140078370853)) (node (lf 16040468655) (lf 1080992019110461608) (lf 16040468655) (lf 16040468655)) (node (lf 12550824091) (lf 1007707) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 2483200005) (lf 1564735) (lf 8188051518) (lf 2483200005)) (node (lf 1220741) (lf 14966972559) (lf 3244399) (lf 1220741)) (node (lf 10847144907794660253702) (lf 53332622934048) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11879653521) (lf 7449927759) (lf 11879653521) (lf 11879653521))) (node (node (lf 10134560903) (lf 17181409456) (lf 3227907) (lf 10134560903)) (node (lf 100615582834823) (lf 120960776290452) (lf 123155503644696) (lf 100615582834823)) (node (lf 1044931881915957384) (lf 130307497435301) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 33538661834773) (lf 811091) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 9731940485) (lf 1794253) (lf 3195179) (lf 9731940485)) (node (lf 1532059) (lf 6241869907) (lf 126456051843126) (lf 1532059)) (node (lf 11611185293) (lf 8781695141208057757862) (lf 11611185293) (lf 11611185293)) (node (lf 34088551759894) (lf 16577781943) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 7748434236364146507923) (lf 1695823) (lf 3195211) (lf 7748434236364146507923)) (node (lf 55528088969221) (lf 2072797) (lf 131956831289446) (lf 55528088969221)) (node (lf 16040583343) (lf 68727060930637) (lf 16040583343) (lf 16040583343)) (node (lf 68723570810925) (lf 138555311210682) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 11074117765) (lf 12819325111) (lf 17249050873) (lf 11074117765)) (node (lf 30238247673875) (lf 62128917192781) (lf 3187075) (lf 30238247673875)) (node (lf 127004935774343) (lf 1153045214564942032) (lf 127004935774343) (lf 127004935774343)) (node (lf 1466419) (lf 131957436039342) (lf 1466419) (lf 1466419))) (node (node (lf 13355901063) (lf 15369543813) (lf 3350935) (lf 13355901063)) (node (lf 18143619768341) (lf 6376022039) (lf 138548666662936) (lf 18143619768341)) (node (lf 1532077) (lf 1892455) (lf 1532077) (lf 1532077)) (node (lf 29140413874196) (lf 2056439) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 918828891648401540) (lf 7315529805) (lf 3178813) (lf 918828891648401540)) (node (lf 120958896734348) (lf 68725987057755) (lf 1867876) (lf 120958896734348)) (node (lf 3288719399) (lf 132506789404901) (lf 3288719399) (lf 3288719399)) (node (lf 1107986125593821334) (lf 140754200477928) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1243006692703223812) (lf 6375989319) (lf 3342667) (lf 1243006692703223812)) (node (lf 125906229469349) (lf 6510338127) (lf 138555109113976) (lf 125906229469349)) (node (lf 62125695688745) (lf 13429788191944442740780) (lf 62125695688745) (lf 62125695688745)) (node (lf 1548475) (lf 68727664902204) (lf 1548475) (lf 1548475)))) (node (node (node (lf 13221798021) (lf 1564847) (lf 141303956250849) (lf 13221798021)) (node (lf 3691192343) (lf 123709085573265) (lf 1179664) (lf 3691192343)) (node (lf 1384489) (lf 194620404039779) (lf 1384489) (lf 1384489)) (node (lf 3691405331) (lf 508967238280806448) (lf 3691405331) (lf 3691405331))) (node (node (lf 13745036271621) (lf 6912794631) (lf 3178785) (lf 13745036271621)) (node (lf 17593863946248) (lf 5503500310) (lf 123156577386536) (lf 17593863946248)) (node (lf 7315267629) (lf 60480052543558) (lf 7315267629) (lf 7315267629)) (node (lf 99517749035156) (lf 2056419) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 11745222791) (lf 14027432133) (lf 3326271) (lf 11745222791)) (node (lf 999903581216882830) (lf 15101305051) (lf 2064508) (lf 999903581216882830)) (node (lf 7449468967) (lf 132506789404841) (lf 7449468967) (lf 7449468967)) (node (lf 4228358203) (lf 2056315) (lf 4228358203) (lf 4228358203))) (node (node (lf 1220755) (lf 7449731087) (lf 3277149) (lf 1220755)) (node (lf 810742502202318980) (lf 778319) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 132503030849705) (lf 139104127590605) (lf 132503030849705) (lf 132503030849705)) (node (lf 1548469) (lf 1153060609606779068) (lf 1548469) (lf 1548469))))) (node (node (node (node (lf 9798992004) (lf 12685058221) (lf 7449862207) (lf 9798992004)) (node (lf 10268876933) (lf 14966972615) (lf 3178861) (lf 10268876933)) (node (lf 56628540153895) (lf 53332690051105) (lf 56628540153895) (lf 56628540153895)) (node (lf 132503030833321) (lf 7584211047) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 2617434119) (lf 17181425852) (lf 3162371) (lf 2617434119)) (node (lf 100615582834835) (lf 1794259) (lf 98966247473176) (lf 100615582834835)) (node (lf 26391030824968) (lf 59380406452260) (lf 26391030824968) (lf 26391030824968)) (node (lf 12282388627) (lf 1007715) (lf 12282388627) (lf 12282388627))) (node (node (lf 84122371432581) (lf 745551) (lf 3227943) (lf 84122371432581)) (node (lf 118757524668552) (lf 136904298930329) (lf 1490998) (lf 118757524668552)) (node (lf 11879686285) (lf 127008828350631) (lf 11879686285) (lf 11879686285)) (node (lf 34088551858214) (lf 1126035161941164210) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 1543675923) (lf 13758931085) (lf 3293511) (lf 1543675923)) (node (lf 55528357437477) (lf 1843421) (lf 138553498501216) (lf 55528357437477)) (node (lf 12819226791) (lf 1117024664621465768) (lf 12819226791) (lf 12819226791)) (node (lf 16845856923) (lf 1007675) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 4630683653) (lf 4228341815) (lf 7382745150) (lf 4630683653)) (node (lf 1482901) (lf 8781650092566125265038) (lf 3285391) (lf 1482901)) (node (lf 10847144912193109417990) (lf 53332622835744) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16174686377) (lf 13503521126143398363182) (lf 16174686377) (lf 16174686377))) (node (node (lf 11208302727) (lf 1613893) (lf 3252619) (lf 11208302727)) (node (lf 12282159251) (lf 118761350267028) (lf 125354526933016) (lf 12282159251)) (node (lf 1044931881915941000) (lf 1062977070778040516) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 33538661720085) (lf 811059) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 11611021453) (lf 1794255) (lf 3244331) (lf 11611021453)) (node (lf 1794203) (lf 8255152219) (lf 131953610063926) (lf 1794203)) (node (lf 15906218149) (lf 9076843046387410583718) (lf 15906218149) (lf 15906218149)) (node (lf 855784546461073558) (lf 2039929) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1220629) (lf 5436465223) (lf 3244363) (lf 1220629)) (node (lf 10773348923201055662084) (lf 1826911) (lf 138553901154406) (lf 10773348923201055662084)) (node (lf 16040452239) (lf 68727060930605) (lf 16040452239) (lf 16040452239)) (node (lf 1423171021246464044) (lf 2072701) (lf 1423171021246464044) (lf 1423171021246464044)))) (node (node (node (lf 13221601413) (lf 1564859) (lf 141304224686305) (lf 13221601413)) (node (lf 1677910035) (lf 62128917192721) (lf 3219847) (lf 1677910035)) (node (lf 127005875364007) (lf 1153045214564909264) (lf 127005875364007) (lf 127005875364007)) (node (lf 3691421747) (lf 1974385) (lf 3691421747) (lf 3691421747))) (node (node (lf 13356032135) (lf 125358017388676) (lf 3178773) (lf 13356032135)) (node (lf 18143619768329) (lf 6375923735) (lf 98967321215016) (lf 18143619768329)) (node (lf 1532079) (lf 61029808365639) (lf 1532079) (lf 1532079)) (node (lf 32988905898004) (lf 2023651) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 9731956871) (lf 6241755205) (lf 3211583) (lf 9731956871)) (node (lf 104463940632718) (lf 68725987057741) (lf 1884262) (lf 104463940632718)) (node (lf 4228259887) (lf 136904835916005) (lf 4228259887) (lf 4228259887)) (node (lf 1107989974220062870) (lf 140754200477912) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 1243022085866012676) (lf 7449731143) (lf 3178833) (lf 1243022085866012676)) (node (lf 99517413499013) (lf 794719) (lf 99517413499013) (lf 99517413499013)) (node (lf 62125695672361) (lf 139104396091621) (lf 62125695672361) (lf 62125695672361)) (node (lf 16980091067) (lf 68727664771132) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1105927) (lf 12819292335) (lf 17249018097) (lf 1105927)) (node (lf 3691175955) (lf 132506252353741) (lf 123154966773776) (lf 3691175955)) (node (lf 22542605918217) (lf 15504023779) (lf 22542605918217) (lf 22542605918217)) (node (lf 12282405043) (lf 62129789599792) (lf 12282405043) (lf 12282405043))) (node (node (lf 22541666164741) (lf 1468229558850871302) (lf 3178789) (lf 22541666164741)) (node (lf 17593863929864) (lf 6308806678) (lf 131952670539816) (lf 17593863929864)) (node (lf 4094009381) (lf 60480052543526) (lf 4094009381) (lf 4094009381)) (node (lf 846776247694688404) (lf 2056403) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 13892968591) (lf 14832771277) (lf 3350935) (lf 13892968591)) (node (lf 53328528744465) (lf 139103322218715) (lf 125359358771296) (lf 53328528744465)) (node (lf 7449600047) (lf 136904835915945) (lf 7449600047) (lf 7449600047)) (node (lf 4094124083) (lf 1024123) (lf 4094124083) (lf 4094124083))) (node (node (lf 12147925139) (lf 4058707078566841466894) (lf 3293533) (lf 12147925139)) (node (lf 1026915284316102788) (lf 15101321423) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11879702673) (lf 139104127590573) (lf 11879702673) (lf 11879702673)) (node (lf 16980091061) (lf 1139548160517701820) (lf 16980091061) (lf 16980091061))))))
set_option maxRecDepth 65536 in
private def p2677677 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13de11d82f50571 0x75a27cc2ed07fd 0x7020e7c1cf0776 0x1032045c08b01e6) (w 0xea420641d787be 0x13f6133805489f7 0x4c41088103038d 0x10bc21f844f01de)) (q (w 0x4213842d0852 0xeec1e1834a887f 0x14061c3840a89ff 0xab41bb801b046d) (w 0xa9c1f483fb0556 0x14161d882ba8a07 0x141e1fd83bf0559 0x4e2284c1970391))) (q (q (w 0x11b210bc217043a 0xb0c269450b892e 0x143e1d484088a1b 0x10e405145118572) (w 0x10e61dd81ba8147 0x6d2289c1830271 0x2242604515832e 0x114424084728a2f)) (q (w 0x6ea28cc1310492 0x1a28dc07f0346 0x9f4288451d80fe 0x3c40e0427984f2) (w 0x7fe0ff83fc84fb 0x114e098843508a5 0x4e2288c3af0649 0xbb4156451f87d6)))) (q (q (q (w 0x148e0a281388a43 0x149608983cd06a1 0x149e04782090375 0x8b2294c3690801) (w 0x1032295c18f0832 0x1144098452d87ca 0x103e1c3840e88a3 0x4be0c180f1025d)) (q (w 0x6ca297c0910a39 0xf7c1fb4531832e 0x59c0b082228a67 0x14de07581b08a6b) (w 0x35c14382d10601 0xbdc15c42d181b6 0x924285848a8603 0x65c0e3448b871e))) (q (q (w 0x113c249842c8a17 0x83406d45398002 0xbdc15f840d0126 0x53c1c1453b87be) (w 0x12d229ec32f0666 0xa1c1ea84150a76 0x8e401b82430516 0x48225ac3450792)) (q (w 0x4040e5453b81d6 0x150611a853c8a7f 0x4e22a1c1970361 0xc920fcc1f90416) (w 0x10d4219420b81d6 0x10ce0d1806c864b 0x10d610683dd0819 0x89a2a2c1a50271))))) (q (q (q (q (w 0x27415f4547842a 0x152e0cb81ca8a93 0x85a2a4c2f70a91 0x1536116822b0402) (w 0xf522a7c297061d 0x154e1a285518792 0x10b6217842d0001 0x10be0b381610449)) (q (w 0x155626a836b09b1 0x74a2abc0410179 0x6e22a2c1170a8a 0x68c0034559833e) (w 0x4e22adc1bb0116 0x834205455d8222 0x14e629c81308abf 0x131a227c44f0261))) (q (q (w 0x9222b0c4bb0226 0x7cc09c446f88de 0x156e2ad8563840e 0x6ea2b2c3c1037d) (w 0x52c0dd45678032 0x1ae03581a88ad3 0x20d4c3ab0819 0x88a213c429084e)) (q (w 0x6428e44298436 0x67c2b185590376 0x15ae04e82bc8a3b 0x14722b6c093057d) (w 0x156c08d451d822e 0x15be03980be8ab7 0x15c603782d30559 0x156a2a9c4150aa5)))) (q (q (q (w 0xdc29781130222 0x156e11a83328a5f 0x59c0b081fd0445 0x59c28e811a82cf) (w 0x13420b3c0370a5e 0xdc121451d8a92 0x15ce06580d28a5f 0x3341f6806b078d)) (q (w 0x93c145828701ba 0xa84049820d0a5e 0xbdc18082bf03ae 0xd1c1e482390a3a) (w 0x1ae0b38553096a 0xb4206ec2390ad9 0xa2c17b80dd0436 0x59e18180370486))) (q (q (w 0x1aa145c2f70619 0x69c1e3406b82ce 0x32c03641678552 0xaa40d3806d80fa) (w 0xd1e16283d88197 0x1ae03583450792 0xfca25ac0cf01a5 0x7941e3451d86d6)) (q (w 0x7b41fa41e583ce 0x5a403041e786de 0x14be1c5840880c3 0xaca1e9c2c107a5) (w 0x2ac0e94553845e 0x6d41d783228adb 0x15de16083d68aeb 0xcf615e83ad0679)))))) (q (q (q (q (q (w 0x8ac113817f0ac5 0x19602c80648af3 0x15da2bdc3870811 0xc7c1a7457d8842) (w 0x15622bfc3c906ae 0x12722b3c19f0ace 0xf2c2bb45818082 0x7d410081388b07)) (q (w 0x68407f81b883eb 0xa241ca4201826a 0x161e18f834a8b0b 0x8ac116821903e9) (w 0x4e40fa85468b13 0x151e2c4818b0302 0x10222c5c0890379 0x62c10b458d87be))) (q (q (w 0xfd22c7c227045a 0x8e41a9459186d6 0x4c1574593870a 0x165e0438595818e) (w 0xf622ccc0130565 0xf6a2cdc3c906ae 0x2240dd459d86b6 0x85c0b0822a8b3f)) (q (w 0x85a0b0c1fb0ac6 0x1686113822d0312 0x85c0bf805902e1 0x16840fd856302c2) (w 0x168e08b81d082c3 0x10022d2c2150271 0x33406945a785ca 0x148e0b185228b53)))) (q (q (q (w 0xaba2d5c031069d 0xe1c2c645ad8112 0x16c61e181b88b5f 0x22d9c2610631) (w 0xf7c1f94325864a 0x16de08c81d48b6b 0x6f22dcc0fb0379 0x8340e745698ad2)) (q (w 0x16f61c3839a8b77 0x16fe1b483dd07fd 0x170626c81790939 0xab22e1c2170455) (w 0xee42cb45c585ca 0x171e10d81ce8b2f 0x102a2e4c0ab0185 0x62c11645cb87be))) (q (q (w 0x53407f41fb83f6 0x5c27e4015802a 0xce0198060829b 0x15b2030c3cb07a9) (w 0xf342a244fd8796 0x9e617e82788a8b 0x2218c4310001 0x112c09840018856)) (q (w 0x4c622681308857 0x922225c46b0491 0x11c4124444d88da 0x11b6239824888d7) (w 0xc72124c4750491 0x120c18e4471890a 0x10ae24a842a863b 0x2225c4950895))))) (q (q (q (q (w 0x125c0984001892e 0x113624b844c8263 0x111a220c4930881 0x124c23044478926) (w 0x1196249846488c3 0x11aa239c48f08f1 0x1204233446b891e 0x11d6240847e88cf)) (q (w 0x11b2218c4810861 0x117c22e446d8902 0x117e2a281ce88bb 0x15d2126c24d0a05) (w 0x3ac193447981d6 0x3ac28881b088ff 0x66c0cc85388903 0x120e0db81b301d2))) (q (q (w 0x2b605680a7000d 0x44c242c3cd069d 0xe040a883fc891f 0xacc13283bf0927) (w 0x12561728507055a 0x1a249c49307f5 0x10409344978552 0x6242d2417982f2)) (q (w 0x140e116822702fe 0xac2283c2190455 0xeac29b4511845e 0x640dc45458b22) (w 0xfca00cc2010342 0x147a0dcc323074e 0x52620083fd0292 0x660d080190375)))) (q (q (q (w 0x6260c4817f0271 0x14b204ac0950859 0xa54124420185e6 0x6740e4451f8526) (w 0x15b610d81d28a5b 0x3fa2bac3b10391 0x23c1564145828a 0x16fc20445cd85da)) (q (w 0x4140e545bf8732 0x17461f382128b9f 0x13c03145d388ba 0x26404a405780ae) (w 0x2561ef859080c7 0xab204cc45503dd 0x83411441ef80de 0x99c00b82368b23))) (q (q (w 0x23c06a85d58562 0x17661f183f68baf 0x5660ab81590815 0x11da007c00f064d) (w 0x67c0dd44778896 0x109c21b80768bb7 0xa6014834080ef 0xa2191c31b0645)) (q (w 0x3b40074029804e 0x91c122829a801f 0x95c12d832681db 0x6fc1e083fc848b) (w 0xa6e1f3840c84af 0xbe418782730811 0x177600e80068683 0x72a2efc00d0245))))))) (q (q (q (q (q (q (w 0x83420645e1823e 0x17961f3840a8bc7 0xdca2afc3850abd 0xe3a1b9c46d0912) (w 0x45c1a544898922 0x23c2ed45e78722 0x9541f945e983fa 0xabc131823684ab)) (q (w 0xbcc23745eb855a 0x5b42b145ed85f2 0x5862d081610af2 0x15e60c581810271) (w 0x12722f7c1fd0381 0x23c0df416182c2 0x17ce1f083f28be3 0xd3c1a4816b0235))) (q (q (w 0x14602880d48beb 0x6ea2d1c21f0b45 0x8da2fbc08f0ac6 0x42c0e545f984ca) (w 0x1144227843100c6 0x17ee19682b08217 0xaca2fec36b0735 0xf342db45ff85ca)) (q (w 0x18061e285ac8b6f 0xf5a2d5c02f0b55 0xa5c1d04603882a 0x181e05480c48c0b) (w 0x182600e832b01fd 0x182e061802d018d 0xcc207fc56901fd 0x16d21bcc37901f2)))) (q (q (q (w 0xd6c1ea460d86d6 0x1ac1a5460f8792 0xc7c198406b8692 0x184e1b083d48c23) (w 0x18561ab831f065d 0x1aa30bc1190afd 0x18661e48357063e 0x186e1e4835707a9)) (q (w 0x9fa30ec3890811 0x624116427984f2 0x15a62b4860884ff 0xc4a304c1890445) (w 0x6c156461f8842 0x68c2ee401b8556 0xac40d1c1c10376 0x188616283d68bbb))) (q (q (w 0xff230fc2c70c3d 0xa1406d4623840a 0x81420040db862e 0x189622080ee850b) (w 0x98e1568263055d 0x153a313c09d0391 0x20c290454f81be 0x18ae10b82228c53)) (q (w 0xfea316c1fd01a5 0x97413082ab077e 0x20c061425d84be 0x18be08981d484c3) (w 0x72a318c0930b8d 0x5ec28946338a0a 0x18d61e681d08a27 0x18de10782110a31))))) (q (q (q (q (w 0x52c31cc01d01f9 0x1fc219414b865e 0x14140e444338552 0x173c077463b813a) (w 0x113c21884410142 0x5041fc463d88a2 0xaf21fcc1ed0362 0x18fe05081cb0056)) (q (w 0x16b2320c26f047d 0x67c2934643858a 0x168e1e685a28a4f 0x161a322c36b0371) (w 0x143c15d4587822e 0x191e02080be8a1f 0xf6a0dec3c50379 0xbdc2bd4649858a))) (q (q (w 0xbdc204464b87be 0xa24121464d87be 0xafa328c34b0c9f 0x2743194653816a) (w 0x195e0d281d08cab 0xe02294c1e90a51 0xac2135c26b02a6 0x1bc2a94381877e)) (q (w 0xa0e14183188aa7 0xc0216dc25305b5 0x9be1a0826f0752 0x143a1a0c3cd0b0d) (w 0x24c1e182bf0b26 0xbdc1e681cf03a2 0x164e02480c68b0f 0x932035c3c900d5)))) (q (q (q (w 0xedc1a8424d85c2 0x3ac28a42e1869a 0x82e18d820a869b 0x100412b83bf0bf5) (w 0x23c10482ed07fa 0xac400e85f886a3 0x7fc12b8401077e 0x7fe176808f0412)) (q (w 0x35212bc5810955 0xa429c426b84d6 0x6c40ab81dd00ce 0x142c0e58121036a) (w 0x6c2014c107032e 0x65c01481210276 0x240da4029820e 0x41c09181970052))) (q (q (w 0x8c2014c0eb0636 0x11c41d9415788c2 0xc6e08381ca8463 0xeec2d685690b15) (w 0xb1404483d70772 0xf5e08386328777 0x77e0ee81df038d 0x7600e832b046d)) (q (w 0xaea195c09d0175 0x6740e54461812e 0x3fc2c5419d813e 0x5ec31540ff8112) (w 0x2240fe81c101e2 0x11405480c08a73 0x68429c81388ad3 0x7f40e080f10376)))))) (q (q (q (q (q (w 0x178c11145398112 0xa0e14183128b17 0x10222d6c3a90c39 0x8fa2fdc3e505f6) (w 0xbf428c446988d2 0x94c186461d85f6 0x2040034659861e 0x1124086407980f2)) (q (w 0x11ac23e40818862 0x13fc0ea42db85b6 0x3bc218844288d7 0x11f619282488887) (w 0x196e0e583af067d 0x42608482110a15 0x4aa32ec0eb0369 0x35232fc12d0022))) (q (q (w 0xb620a9c15302a2 0x110a225c44b08f6 0x110e0d881b3001a 0xe2420482710731) (w 0x28e00080a288f7 0x1402317c3cd0c5d 0x90c1a9450187be 0x189e0cb86268cc3)) (q (w 0x90a331c2f703ad 0x68c30040318062 0x68e044860b0376 0x18062378465047d) (w 0x71e0cb8107038d 0x146214cc4770531 0x41c2a5447786de 0x41c29d4665813a)))) (q (q (q (w 0xeee1dd83da8ccf 0x11a20e6c4070399 0x7a404a4469864a 0xd4c06e81d88cd3) (w 0xec42b540dd879a 0x18e4197466b8396 0xa941d9432f8662 0x19b604f82ba8c73)) (q (w 0x15aa2bec3c90af9 0x18822bac09d0aea 0x3ac191466f8796 0x19ce1ef83f48ce3) (w 0x6c233ac063089d 0xe3420446778332 0x2bc036467985f2 0x492036c2a9034e))) (q (q (w 0x41421641a782b6 0xb2c1f9467b889e 0xb5428f42cb87c2 0xc921f0c30d061e) (w 0xfd233ec0970136 0x14621f1c3e303d6 0x4042e343f58276 0xe9c287833f0126)) (q (w 0x1a062bd867f870e 0x27401280230cd5 0x9616485208047 0xdb41f982530731) (w 0x106c174828484a7 0xe6617382b285d3 0xe1c2bd83a7067d 0x10ac22a81f0874f))))) (q (q (q (q (w 0x109c21b807483e3 0x56c0af833e80eb 0xec04d80ba867f 0x115616783b2886f) (w 0xae4335c2770b19 0x190415c468385fa 0x49c0aa810e8d0b 0x4ec0f8410f8246)) (q (w 0x4ee0af82128247 0x89a0aac3dd0af5 0x74a0f8c3fd086a 0x74e1da83dd0bc6) (w 0x49a21ac0090bbd 0x922004c009001a 0x39421f43e587ca 0x103221fc0eb032e))) (q (q (w 0xe722efc3e703ba 0xe760ba812502ba 0x113a2f1c31d0765 0xdd20bbc17702ea) (w 0x7ac33b437584b6 0x40401c81248cef 0x41c2028230824b 0x178a118c1cb0392)) (q (w 0x14b2201c403070e 0x19c0514405813e 0x14b605280068147 0x178e0ae815b0b95) (w 0x18fa04cc42b0131 0x144c111463f832e 0x8542894687842e 0x141a10ac22d044e)))) (q (q (q (w 0x8540fb81f90a26 0x141e1b58326842b 0x5f60be81870271 0xffa2d2c21f0b49) (w 0xf0c247468982a6 0x334343468b8c5e 0x152346c0d30d0f 0x3441118269031a)) (q (w 0x15634382170d1a 0x85a068c41b0429 0x9a6113822d0306 0x80c0fb85130b85) (w 0x9a620d81f784d2 0x170e05780b1000d 0x151a346c38b0815 0x7e4344468f8846))) (q (q (w 0xf0c0ec821f0b4a 0xd743454689877a 0x174e0ad85d28d17 0x8a2077c0ef0369) (w 0x2bc00346918af2 0xd7c328834e8d27 0x1a5e2c2834a8d2b 0x57c04cc1430131)) (q (w 0xc6018812c8287 0x16141448139030e 0xd7c27f848f02da 0x7540d283c3039e) (w 0x2a400341878796 0x9f402a41d5814a 0xd2a02ac1fd0116 0x10c02b408b8722)))))))) (q (q (q (q (q (q (q (w 0x15e1bf81388087 0xf6a13ec0450c0d 0xe0a1c8c363083a 0xfea303c33104ca) (w 0x4e2249c4930b66 0x6ec0e081a101e2 0x61402145b38ac6 0x6161b684768087)) (q (w 0x13fc144817d0061 0x44c317868b034a 0x5f61c282e08063 0x195a170c1130d29) (w 0xc2a110c5130442 0x87c0ec44778d0a 0xb861e582e089ff 0x11f2289c35f07b5))) (q (q (w 0x5f223ec23d0476 0x634214417d8472 0x1a160bd81488caf 0x4e201ec03d0add) (w 0x7641e181a50116 0xc5a045c3cd0b4a 0x8f419e4317858e 0x85c113456f8136)) (q (w 0x10fe074843e8d17 0xc520b1c1630291 0x17d2140c2870502 0x37c2ab42878c9e) (w 0x155e06f8646862b 0x43c093844702ed 0x6dc29484788beb 0x191e1bd82168a53)))) (q (q (q (w 0x1a42327c697069d 0x1a141144691842e 0x36e17f80da8d0b 0x11aa34ac37b0271) (w 0x4040be446b879a 0x18461aa861082fb 0x31234bc5a508bd 0xfac02b46998156)) (q (w 0xfec1de832e80af 0x1a7621f81b08d37 0x100205ec03b0179 0x15e0fc83fd00ae) (w 0x6c227fc11709fd 0xf3427f469f81ca 0x1982350c3c109ff 0x17602f805d02de))) (q (q (w 0x17202fc3cd0bcd 0xf040e9405d82d2 0xc61ae803082d3 0x17e20b7c3b70d11) (w 0xac419685dd0006 0x6ec1e083ff078a 0x82404781c105da 0xca400d823683a7)) (q (w 0xee4155826507b6 0xed417283fb0582 0x7fa00dc4130aee 0xfac34a41ff86a2) (w 0x8260fc83fd0802 0x9961f482df0925 0xaae1da83c103b1 0x6d216fc1050c01))))) (q (q (q (q (w 0x52c308432981d2 0xef41fe414b863e 0xd460758528865b 0x2e21aec19b0369) (w 0xb3415c43b7812e 0xfee233846d0c82 0x1542209c09b0575 0xbb41424493882a)) (q (w 0x8a40bf8148850b 0x14a403281f88a53 0x136424e821b0322 0xe417b830f0522) (w 0x147a032c557017e 0x11a418082a3064a 0xa4617b830f0526 0x2fc05c803f012e))) (q (q (w 0xb4c19a8065086e 0x1682032c4bb0516 0x155c145c49b040a 0x8a2032c0650972) (w 0xc0610282090302 0x45c1e082f701b9 0x8a40a483fd02ca 0xbb410d8205065a)) (q (w 0x19603280df0516 0x37619a829109b1 0x3720b2c26f061d 0x2fc05c803f012e) (w 0x102206ec419086e 0x177c1d581a90276 0x2c22d81b7036a 0x84149829107f6)))) (q (q (q (w 0x2e41868659061e 0xbdc25f83b7017e 0xcd420c80dd096e 0x177c2fa402180ca) (w 0xa8c28f40dd836e 0x120a09dc30b08ee 0xe841ce81770bbe 0x121c09d830906ea)) (q (w 0x109c192842d08c6 0x3a407582f70002 0xfbc17b80dd01ca 0x37626c84c1066a) (w 0x37209dc19503b1 0x10dc20c8097016e 0x11a2010c0650042 0x143c152806584ee))) (q (q (w 0xcd417b82bb057e 0x10dc01080bb007e 0x45c09d40218976 0x80c0fc81b30b4a) (w 0x4e205bc3cd03d2 0x8425540dd822e 0x43e074810e8043 0x136026808d01a9)) (q (w 0x141415e827508d1 0xaaa09dc3b10336 0x8a41fe8149022e 0x5de01084d28293) (w 0x24c10d80b70291 0x14a205bc41b05ca 0x16920a4c41b05ca 0x95c0a484d506fe)))))) (q (q (q (q (q (w 0x6cc07581e90b4e 0x2ec01f813b036a 0x10dc20d8335016e 0x2de0bb84bb0982) (w 0x4ee11381630459 0x1324172841b040a 0xd4a05bc021016e 0x94408b83930502)) (q (w 0x12bc1bf837d0272 0xda41f583e908f2 0x129c2d3832d07fa 0xb9420d83cd094a) (w 0x2dc2548205095a 0x44c0c340218042 0xb8401a848e816f 0x157c1a5414986be))) (q (q (w 0xffc1de83dd0556 0x22e1e6808b06f6 0x38c0db81e90851 0xe410a82210252) (w 0x44c1e686310176 0x130c10d85868073 0x8408980d10072 0xa1432383008073)) (q (w 0x58e20c812985da 0x6ca01cc039098d 0xf0c31a41778332 0x8e41c2820d06a6) (w 0xaec15f850f09f6 0x34425682f7079a 0x12a408986310226 0x202010c0210072)))) (q (q (q (w 0x4c42224039854a 0x8c09f81dd021a 0x72c195853102b6 0x2740cb85150c4e) (w 0x18cc0be850e8047 0x178401140d18a92 0x130404e81970a2a 0x8601083350656)) (q (w 0xe203ec07d0ae5 0x18ec31982bb0422 0x2740684039813a 0x8425540d185ee) (w 0x5f601582be8043 0x9420c3c0a10396 0xd40e741a98466 0x814176813a83f3))) (q (q (w 0x26c05a82908277 0x14a205ac07100e6 0x3540a9814d0b4a 0x106c269414d840a) (w 0x2d415d41538276 0x1bc16485210542 0x106c26c833505ee 0x4ec01081530832)) (q (w 0x2d61e284fe8043 0xe0205ec09b0179 0x106c17483fd029a 0x13020a6c2ed040a) (w 0x81434240218042 0xa8401282e50836 0x72c08e80810c7e 0x8441068197013a))))) (q (q (q (q (w 0x39431e40258c4e 0x106c113408181d6 0x104304849e82a7 0x5cc0698127019a) (w 0x88c082843f05da 0x192093c153097a 0xbdc2a4850f030e 0x83c0128205024e)) (q (w 0x1bc31381cb041a 0x1c40398197013a 0x18cc0be8038804b 0x105409d4039813a) (w 0x202010c02100cb 0xa8c15d4081832e 0x19b209dc2fb024f 0x842554153854a))) (q (q (w 0x28c15282ba82fb 0x19c03a40a380ea 0x844081850a80cf 0x856041817c8407) (w 0x106c24a82830351 0x171415385ff05ca 0x6a60be82150586 0x54c118815b08a5)) (q (w 0xa9404f819d080a 0x4fc0cb834d087e 0x173a04fc5150a62 0x65c04f80a18142) (w 0xad42188402813f 0x177c0e48405020a 0x27c10781df0bca 0x65c28a834d01d2)))) (q (q (q (w 0x4fe0d484d2813f 0xa0c126829f04a1 0x105c16182e50632 0x6a60be813f033b) (w 0x77e1fe86a10411 0x14c15880b50271 0x99c1584017802e 0x13e412083bf04a2)) (q (w 0x5bc1d283a306a6 0x5c00381190116 0x34c06680cf03be 0x7a404180cb01aa) (w 0x1bc2884017879a 0x2d6286817c8117 0x3ac2408553036d 0x7ba065c4bd09be))) (q (q (w 0x38c1ff81b7077e 0xddc1aa86110296 0x2d417680170196 0x5e0be80ab0062) (w 0x1a42018c4530911 0xff420083eb06f6 0x184205ac1e905da 0x14dc07184df06ee)) (q (w 0x7dc25e80b50362 0x5c26481970832 0x5f200bc13f0352 0x4fc00b84c3033a) (w 0x2d60cb8536802f 0x180a045c08b08fd 0xee431440cb858a 0x188a067c2c50196))))))) (q (q (q (q (q (q (w 0x14fc1a7413f85da 0x5be16283ba8297 0x12320cec22f08fd 0x97412841a9888e) (w 0xb94161831904ca 0x7be161828283bf 0x8142d3837f0d15 0xb940f781de83ef)) (q (w 0x12ec33884c083bf 0x1d4091800883df 0xbdc10185df02a6 0xa12091c1970142) (w 0x83c34e420986d2 0x8560cb80a102a6 0x6c4050829b087d 0x8560cb8153042a))) (q (q (w 0x7c2045c08b06a1 0x7c6176820505ee 0x15ea03ac15300e9 0x15ea118c40f0ba2) (w 0x92420783a70ba6 0x93605585c68473 0xbdc10a8123013d 0x48e08c8634813f)) (q (w 0xe9a10ac1730b21 0xd9c34d4257820e 0xf3c19a85bd06d2 0x7360e6865484bb) (w 0xe1c12e82150815 0xdfc1ee801709c2 0x7c4271840107fa 0x22c26f82050252)))) (q (q (q (w 0x4fc1b484c3077e 0x12f4176828503fe 0xefc2ea408b83e2 0x20c13580d509f2) (w 0x13e20f8c20505da 0x35413580150aca 0xf40764015811e 0x3b60b484f8807b)) (q (w 0x520b4c03f0cf9 0x59200ac20505da 0x56c118421585ee 0x143a118c3a7081e) (w 0x57c1c7425d838a 0xea427d82658812 0x2742f484c684cf 0x9ae26b84ab02fa))) (q (q (w 0xc0c045841909b1 0x15ec33f84c684df 0x17ec11c428184ae 0x8e61c3825709ee) (w 0x13402780ad0d2d 0x3b212bc08301aa 0xa5c1d080ab06d2 0x131c12b85c1093a)) (q (w 0x74c26b84c1013e 0xfbc14082ed040a 0x12ec13783970166 0xea411c409f85ee) (w 0x16fa076c2f70af6 0xbdc1c380ed052a 0x5f415085cc81db 0x3b413584d70576))))) (q (q (q (q (w 0xb24176820505ee 0x10641e784bb09b2 0x22e04f83030116 0x1a04fc3870bf5) (w 0x34c03e868700a6 0x20c102856901aa 0xc92029c08b05da 0x129a076c07300e2)) (q (w 0x974207423983a6 0x58c25983a7070e 0xbdc0d5817d0962 0x8e6029823900a6) (w 0xcec13381a90219 0x22c08e850f04ee 0x27415f802b0576 0x15604780548353))) (q (q (w 0x43411f84670891 0xea40d485ad0af6 0xafc15d815b0056 0x22c08e863b0c66) (w 0xae17b8239013a 0xf2086c0530955 0x115c22c800108e6 0x25c1d981990426)) (q (w 0xae40af83370136 0xb3c10085fb0576 0x19640b282db0546 0x4341f7830f061a) (w 0x17ec22640018056 0xa4c118838708ae 0xac18786590002 0x5f426b40018982)))) (q (q (q (w 0x74c17b800100a6 0x1c021862a8003 0xbb4026807d031a 0xac04582050936) (w 0xae086800101be 0x81429586570945 0x43400080df0116 0xf601586810056)) (q (w 0xf425082050cad 0x14c045817d05ee 0xac086800101be 0x12c2000c02b0a4e) (w 0x4269402b82fa 0x1bc0a684c6807b 0x130426a83510052 0x534266402985ca))) (q (q (w 0xd44015806f004a 0xa426284e903be 0xf41728163079e 0x106c01e81f70976) (w 0xf420d81ff007a 0x26c11e82be804b 0xae15284608053 0x9601282690079)) (q (w 0x15d419e8407057d 0x400b4043813a 0xf420d81ff004a 0x5e20a84da8003) (w 0x9626b81ef09a9 0x9201ec4110251 0x7fc00080170412 0x5f200bc001002e)))))) (q (q (q (q (q (w 0x4a40ff802583e2 0x540124053802e 0x560298419002e 0x5e1f3820f0819) (w 0x72a012c1030cf5 0x1c4039802500c6 0xdc08d4053832e 0x15e201bc34b0692)) (q (w 0x3741a9408b83e6 0x7b434f4097863e 0x1d603a80a281bb 0x1672051c3570665) (w 0x4f409040df883a 0x112a073c0e70646 0x98c11b410384b6 0x46e16a85f2821b))) (q (q (w 0x104a094c25f0625 0xb6421882a305f6 0x53623a807300e2 0xd3c1a4816b0729) (w 0x89c291822c82cb 0x6361b5847882d7 0x16e20d4c2c30731 0xaa40f241df833e)) (q (w 0x189c03b41e58866 0x7415741ef880a 0xd7200ec1c104c6 0x190a0f8c07101d6) (w 0xc42086c2c5021a 0xf1400e41f385ae 0x7fe210858283ef 0x8261e5841f0c25)))) (q (q (q (w 0x31a0bfc17f03e9 0x92008c0870022 0x15e4212402583d6 0x28e18f80a2845b) (w 0x30a0d4c0830351 0x4c24b4231858a 0x6a430580c7055a 0x6f42ca423785ce)) (q (w 0x107c2ce40118022 0x8e620f860e837b 0x15342c7818103e9 0x16240bf8502847b) (w 0x95e132840c82ff 0x7741f981430b19 0x50e1ef81d70a66 0x84a12dc0870b31))) (q (q (w 0x10342c6815f0bbe 0x976236845b07be 0x35a12fc3c103a1 0x5b40ec40338066) (w 0xf3408b834104cb 0x78c03f85da84cf 0xc7c1e682a9078e 0x1fc0df41e3833e)) (q (w 0x4e407c833102a2 0x78c0cf831f022e 0x544328848482a3 0x1618f83cd000a) (w 0x17da0a8c55b000d 0x78e18f805f033e 0x54600380fb02a1 0x1418f834b0232))))) (q (q (q (q (w 0x99c2c24269879a 0x54408c8485006a 0x9a4002819f063e 0xd4349400583c6) (w 0x3ec07c85a503b2 0x87c0e84151833e 0x141a283cd033e 0x5442f841d98ac6)) (q (w 0xf340028345033e 0x45c132400583b2 0x67c1e68139012e 0x81c0df4097800a) (w 0x67c0f2809701f2 0x2bc18f83cd00fe 0xfb41278394812f 0x158c07c8558815f))) (q (q (w 0x4641a9816d0b4a 0x48c002831f079a 0x2440ef4005833e 0x1604b8005000e) (w 0x163204bc1dd0131 0x15b204cc1d702be 0x22408641238796 0x92417d8256821b)) (q (w 0x150a0a8c3e50922 0x6fe0f686730282 0xf520ecc44b0b69 0x2140e041df883e) (w 0x78e13a866a810b 0x79613982710b19 0x56e0ad815f0685 0x592058c0b10b6d)))) (q (q (q (w 0xcec28741658486 0x27402182f7043f 0x4b4097855c8087 0x90c01a82d0825f) (w 0x1614144805d02da 0x27417b83d680bb 0x99e10d84fc84cb 0x166c08683c501fd)) (q (w 0x2e40b480be81ff 0x92428f81f28173 0x2fe1f082f505e2 0xfda086c2f70131) (w 0x25e1ef85b5012e 0x5a616b82550615 0x18dc245810701cd 0x10e021863281cf))) (q (q (w 0x7620e6c09d0399 0x18742fd82fd06de 0x94c10782110b1a 0x22c11541d98b96) (w 0x702045c41f044e 0x87410b856301f2 0xc7c1aa837883e7 0x1d60c380748423)) (q (w 0x19ba0c3c2e30969 0x142a10ec4d9083e 0x2d40f48225041a 0x12ec083866702e6) (w 0x2d40b784c0816b 0x13541b181bd09ae 0x131c20f83db06c2 0x2d616284d9043a))))))))) (q (q (q (q (q (q (q (q (w 0x107c0fd82170115 0x151a045c4c109b2 0x99426b416f883e 0x12ec26c816f098e) (w 0x5be26c841f0c1e 0x63c115820d0cc5 0x5be26c841f02de 0x13640b7803d09b9)) (q (w 0x135a01ec0b50956 0x65c04e80df0636 0x134c16083910976 0x136405a803d0956) (w 0x160c263408b8116 0x107c01e84d30116 0x5a431b403d89b2 0x22e1ef81bf03ae))) (q (q (w 0xaca05ac1eb0bb1 0x37e16983f1033a 0x35a0b7c00109e5 0x18e206bc0d9051a) (w 0xb40e740d98336 0x1a3c26c402f805e 0x1a5c0c582228337 0x13020c5c21b0156)) (q (w 0x115c109419d8bd2 0x19cc0a081b683f7 0x7d42d4414183da 0x2120c0c1810af2) (w 0x4c40fd40f781ee 0x6de20f83948263 0xd5c18f86070145 0xd5c24941fb81fa)))) (q (q (q (w 0x166c16084c8843b 0x87432684d0844b 0xc7c112806b070a 0x7e430b406b86ae) (w 0x1c422141f98232 0x52405b421d8366 0xf240578166816f 0x7ec09a8133063e)) (q (w 0xe0c19740af800a 0x89618f80b68293 0x185c2a080af000d 0xc7c0db85850496) (w 0x2be30d841506ae 0x5b42bf81f90485 0x2be05781170726 0x3f4125800302c9))) (q (q (w 0x1854051853d029e 0x28e1ab831f0792 0x93c09a83ed02cd 0x4641218149000e) (w 0xd2c1a48233046a 0xc7c1e480af0146 0x1054104800506ae 0x1ac112806b0c36)) (q (w 0x7441e180b6800b 0x882035c1130792 0xd7c03081130792 0x4b4016869280c3) (w 0x18bc08980610cbe 0x5b42c2848f0786 0x1a4a016c35f00d6 0xd7c08980610cbe))))) (q (q (q (q (w 0xb4292846b006a 0x1a016c35f0226 0x131a030c04d00fa 0x1bc06f402d805a) (w 0x1ae07581b908f2 0x151203ec2d30a39 0x2c4003406b80d6 0x168c2b185670a36)) (q (w 0x1426a40a3833e 0x1c0348696815f 0x354069804d009e 0x1c4216801f00fa) (w 0x113c0c6806f00e6 0x127417b83df0a5e 0x5e40f481ed03d6 0x3ac01084dd0a8a))) (q (q (w 0x136426380b3015e 0xf14133401f8356 0x3ac193822f055e 0xf2406584dd06d6) (w 0x75c08c85ba80d3 0x21c03d80ad000e 0x32c26e82f700d2 0x135425583c9058a)) (q (w 0x29c023800680d3 0xb1411880c70c16 0x51c0c940478106 0x7d4111804d01aa) (w 0x7c034404d811a 0x12ec26c8005098e 0x28c260401f805a 0x96a00fc4c7003e)))) (q (q (q (w 0x31c02583f305a6 0xb1402380830c16 0x5426e836b07be 0xb426384d909be) (w 0x5600f857d000a 0x86c091804d0b85 0x8bc15883c50b46 0x1bc25e80eb0a0e)) (q (w 0x3ac0dc847905a6 0x131c05184c1097a 0x137c26c836b005a 0x162be8005003e) (w 0x54002817d09cd 0x15f400f84c70146 0xf240ef40058472 0x7e2108512802b))) (q (q (w 0x49a016c1d30981 0x5ec095404785e2 0x23c2f7404b8222 0x30a034c4c1009b) (w 0xd1c255406f8a5a 0xf4a03ec35f0792 0x224008408d8842 0x1302008c4c101fe)) (q (w 0x4a418b4089811e 0x7b401240a3858e 0x180c26e40258362 0x12ea053c3c9058a) (w 0x135401e801100d6 0x166c0de807d0aaa 0x6ea008c0a7058a 0x1ae0fe808f03ee)))))) (q (q (q (q (q (w 0xf62008c0110955 0x1ae26083c900d6 0xde1a58535006d 0x15401b805d0295) (w 0xf240fe809d0386 0x65400280110472 0x23c0fe81bb0786 0x5e424f40378982)) (q (w 0xd7c1e884bd04fe 0x8e42718011006e 0x68402680e300d6 0x130404781fd0376) (w 0x1fc08a8006806f 0x16c42d9864f0122 0xda025c04b0ac6 0x4ba01bc06b0582))) (q (q (w 0x4dc0bd83c30b56 0x146c2d981bb000e 0x12c07981fd011e 0x13041e4823906be) (w 0x12ec18a81608097 0xdc03584c107a2 0x27401b80d10022 0x61201bc0050022)) (q (w 0x12c01b404d8712 0xdc0d58020806f 0x1972010c0110166 0x940e5404b80e6) (w 0x107c11e4025832e 0x7e160801e80ab 0x7e00f80d109a5 0x176008800506be)))) (q (q (q (w 0x65c02581f10049 0x17425d80eb013a 0x1760088005006e 0xd5c035c3c90119) (w 0x7ec099864e80fb 0xdc0d580210006 0xf2418f8357050e 0x186429f80050386)) (q (w 0x65c08e807d09a6 0x14008809d006e 0xe02e84d5072e 0xd5c001801f0975) (w 0x174002801109aa 0x3ac03880248007 0x137200fc65d0096 0x13ca001c0210006))) (q (q (w 0x8600180210472 0xc068835b09b1 0x12fa025c0050022 0x176001835b06be) (w 0x3742988053089d 0x1ac271407d832e 0x560258003002a 0xd5c02e801f09d5)) (q (w 0xdc0cb801506b6 0xc0028011013a 0x7f426040038042 0x461648262800b) (w 0x560eb863704b9 0x92200fc3df03b1 0x5641cf402184a6 0x25410e40378716))))) (q (q (q (q (w 0xf7c0f381eb0332 0x1760d184c08097 0x1302035c2070981 0x6ec260407f81e2) (w 0x23e0e084c0811b 0x1302048c0f30981 0x3d426040a78342 0x2c607c84c0815f)) (q (w 0x130205bc0fb0981 0x175c26040198032 0x34631684c08197 0x130206fc5390981) (w 0x167c26040e38872 0x7600e84c081e3 0x1302042c0850981 0x3dc26040f383e6))) (q (q (w 0x3de10884c081eb 0x19d207cc0630175 0x3ee0cb81cb0406 0xca207ec20f087d) (w 0x83c07d40ff80e6 0x3ee07480e50a16 0xb2c0ee815907e9 0x172c339847b0736)) (q (w 0x4461ef82530b1a 0x196a08ac2c3046d 0x7a083c107039a 0x4f4339401f8c9a) (w 0x39607281ed0242 0x19542a4821f0071 0x46603982f7013a 0x972083c09d020d)))) (q (q (q (w 0x2f4076412182d2 0x143a05cc0bf0172 0x27410940bf85ee 0x544151845d0576) (w 0xbac02841238916 0x142c013850880a3 0xe3417e8278804f 0x15c41fb412783ca)) (q (w 0xce06b80328253 0x3d2057c0af0975 0x2dc042406b80d6 0x10942bc858a810b) (w 0x23c07880a702d6 0x13d41ef82f70606 0x143205bc4e5005a 0x88c106805d0cc6))) (q (q (w 0x23c0a2800109ba 0x15e4000842481af 0x2343158227014e 0x23c06b80b101e6) (w 0x64116408f81be 0x85c31582270002 0x37c047806b010a 0xb1400e4019816e)) (q (w 0x3c41e280e3068e 0x176161805c803b 0x1402e801d0031 0x7602284ba8033) (w 0x12ea00cc5170031 0x1372022c1970636 0x9f4003405d819e 0x1ae162807b010e))))))) (q (q (q (q (q (q (w 0xb142c9860b00dd 0xbc03c406b80d6 0xb1426485c90d32 0x9440ea80da805f) (w 0x187c051859705ba 0xbbc01784210aee 0x17428085af041a 0x4a4298402f858a)) (q (w 0x15dc11381e90772 0x71c10684d30842 0xf7c1628019005e 0x193403584bb00ba) (w 0xc26b805d070e 0xc02a84ec805f 0x165c2f5405d805e 0x18841dc82c50106))) (q (q (w 0x1ae20f864906c2 0x133c00385930089 0x24c05580a50152 0xb1400c82610106) (w 0xbe035805d005e 0xc2022c0830229 0x34033403184f6 0xe2c0264027804e)) (q (w 0x17611d8126809b 0x12ea033c0e90101 0x1fc25d406b8306 0x1e60bd84ba80df) (w 0x12ea03fc18f0975 0x12425d408186b2 0x21604884ba8093 0xd92043c1130975)))) (q (q (q (w 0x21c1a7408f823a 0xc1c2c64091879a 0x5040984093870a 0x5c13b81228147) (w 0x434326854902d2 0x2a61ef82f70cc6 0x1cc05d800b0369 0xc1401b85188017)) (q (w 0x2c61ef82d705f2 0x2de001802f0961 0x1694121803508bd 0xce42a540358122) (w 0x2461d6809d0ad6 0x98406380130159 0x4e16181a90106 0x5d42fe815d0a75))) (q (q (w 0x14c40f58066815b 0x7ac0bb40678a2a 0xa617b80288177 0x1e00e8049000d) (w 0x1a00ec2cd08a9 0x1452024c0c7014a 0x2419540a5823e 0x642544009807e)) (q (w 0x33e0cb80dc818f 0x113a06bc019095d 0xfe428c40db81f2 0x33401940dd8896) (w 0xff4217825e8067 0x15e20a80570432 0x37e0f581ed089d 0x314061807b000d))))) (q (q (q (q (w 0x62c02f81f480f7 0x1a2a02fc31f06aa 0x1462061c54d00d6 0xe4c01a40c584b2) (w 0x21c327834b0266 0xd618f8081079a 0x1632040c14d0639 0x4c2043c38905fa)) (q (w 0x38e17d81d70132 0x8f2074c0d90215 0x1e40fa40f18846 0x4e2061c54d0186) (w 0x1c060406b80d6 0x6440198578800f 0x86c05581cf0446 0x2ac03680068067))) (q (q (w 0x105406140078106 0xff2036c00309de 0x814176841502aa 0x1b426984dd05ee) (w 0x194277406d89b6 0x131a032c4db0006 0xf52079c4d304ca 0xed40798057011e)) (q (w 0x8141768415027e 0x136c03684dd0006 0x136c01784ab00ca 0x12403d405789b2) (w 0x15c00d84dc8093 0xb5405a401b89b6 0x136c00184d680af 0x2c023847c80cb)))) (q (q (q (w 0xac0cb809d0a92 0x192c269406d85ee 0x6e26c801b00ca 0x30a017c02f0955) (w 0x1ee26d801b0842 0x19603d866500c9 0x136c00d81ff098d 0x15426d802f00ca)) (q (w 0xbdc021401b89b6 0x10e0418048805f 0x7a024c1190045 0x18c21d4055880e) (w 0x78417985090192 0x341f38017041e 0x65c0d980710a86 0xe2417c840880c7))) (q (q (w 0x1ee031807c80cb 0x16408b809302e1 0x8a40f481f50a66 0x69c34640598436) (w 0x2ec06d407d82ea 0x111c087842c811f 0x69403c806a8127 0x1ae10d81d10446)) (q (w 0x14040a0815b0261 0x26c02540c38176 0xf7c0f3813b01c6 0x75c01885ca8193) (w 0x62424c40318262 0x7b41b8867281b7 0x12342f6825681e7 0xf8c08180b481eb)))))) (q (q (q (q (q (w 0x18e0f5806281f3 0x83c33b80270391 0x178c29d4027832e 0xcaa081c3df02b2) (w 0x29604e854b014a 0x42e26e80010035 0x80402680b10b69 0x28a026c5cb03ae)) (q (w 0x189433b40a38176 0x54098846f012a 0x5a40f380650192 0x75c051807307be) (w 0x85200ac10d05ee 0x2c617b81e30ca6 0x2c424580570245 0x75c0b480a3002a))) (q (q (w 0x12417b810d0c9a 0x14ca00ac10b07be 0x10b412480df05aa 0x1b4051807301da) (w 0xbdc01581d702d2 0xf7c0148679021a 0x5608580150053 0xd4035866909a9)) (q (w 0x135c2b084c7079a 0x1260118035872e 0x15e269819b098d 0xe2011c0230092) (w 0x1cc01a862700aa 0x8e08580150046 0x8c26c80f109a5 0x2c0744023802a)))) (q (q (q (w 0x24408481bf041e 0xf7c0cb8627013a 0xebc00580ee806b 0x114c061833f056e) (w 0x924025844101da 0x94c2b7836b08de 0xe1c2d781e70222 0x1741ef8501013e)) (q (w 0xd402b400b806a 0x5408580230016 0x5607680208017 0x4ec15c809b047d) (w 0x8612382fb0546 0x3ea011c05301bd 0x13201ac08f023e 0x18c01140398262))) (q (q (w 0xd428a402380f6 0x65c07f81bf0406 0xc8c10080c4806b 0xc409886790416) (w 0x3ac08180f30cee 0x8c01a403187be 0x24a011c203037e 0x11c406c8431007e)) (q (w 0x1144229844f0a02 0x79c21b80bb0146 0x94c14c403587be 0xe2c01b82fd0082) (w 0x38c01a809900fa 0x6341ef81e70176 0x11ec07180dc806b 0x18340f581ad048a))))) (q (q (q (q (w 0x151407580ad06d6 0xde1ef81e70606 0xdb404f80810039 0x66405a83e301f2) (w 0x136200ec0870606 0x29401a403f81e2 0x5e407040358606 0x10b433980bd035e)) (q (w 0x10ac2278185087a 0x1cc04383df03ce 0xec00a404180e2 0x38c020807d0716) (w 0xf7c0f38037003a 0x9200ac303010e 0x189c050809d01fa 0x1cc0388015032e))) (q (q (w 0x42c005803f006a 0x122c2328020802b 0xa4058816901ea 0xf7c086864d05ee) (w 0x12740c48058803b 0xe42a7842503b6 0x741cb81e70172 0x75c26b84c70146)) (q (w 0x43417b80290046 0xf3c1ef801509a6 0x2c08583ef0036 0x134c022800b8956) (w 0x761618042802b 0x1d2003c0070015 0x6c4006800b0166 0x1092006c1970366)))) (q (q (q (w 0x7a4111822700fe 0xf3c0eb800d041a 0x3600d82f70606 0x131a00ec01d09a5) (w 0x6c000801d001a 0x6c00084dd0016 0x9c05d4007800e 0x22a006c00b0166)) (q (w 0x71402382bf03c6 0x113c033842d086a 0x198c17b800d02a6 0x65c05080cf0406) (w 0x131c0858015000e 0xf3c212817e801b 0x61c0288250802b 0x39416a8372803b))) (q (q (w 0x404339853300ba 0x17c12681e909ae 0xf7c17b81690066 0xc84003800d09b2) (w 0x86269810b0016 0x2ac12681250181 0x20c003800d0b82 0x32011c3970016)) (q (w 0xe5c00d8001002a 0x135200ac0210046 0x340e184dd0062 0x134c003801b0002) (w 0xb5c0ab4021802a 0x191423c800f01be 0x3ac2a280ad0a0e 0x426e84d50aaa)))))))) (q (q (q (q (q (w 0x841cb80070036 0x32000c4d3002a 0x600580010026 0x2bc03440078032) (w 0x604114400b8002 0x3600082e7000a 0x3e000802d09b9 0x421180890019)) (q (w 0x400c84aa801b 0x33430280da8027 0x8a4069818502e6 0x22400282d305aa) (w 0x109400b820d012e 0xbdc331810d00ca 0x12cc1ef83ef0606 0x7200ac0010032))) (q (q (w 0x1a200bc001000a 0xbc05440198002 0x85c006401b813a 0xa3c1c98138801b) (w 0x16c0668241009e 0x18406a82ff053a 0x14173801701a2 0x134a00bc0010112)) (q (w 0x135c05480f7001a 0x4083800f09b2 0x7340b482de801b 0x27405f854905ee) (w 0x101c015401d87be 0x24195807703de 0x7342e08581020a 0x135c269801f002e)))) (q (q (q (w 0x34043801d072e 0x3c083809d0276 0x26009800b0002 0x131a005c0010339) (w 0x26000819d0012 0x222006c0010119 0x405340138002 0x8600080ca802f)) (q (w 0x50a002c0010009 0x404b40238002 0x9e0008084804b 0x35a014c00100dd) (w 0x4063402b8002 0xb6002800c8003 0x4e403c80050c55 0x14014800d002e))) (q (q (w 0xb2006c0130032 0x58c26e40298026 0xb40b784f0805b 0x9c1e285ea805b) (w 0x2400c80130052 0x39a00cc0070592 0xa84008402782be 0x9c136868304a2)) (q (w 0x940b4818705aa 0x16340af80050026 0x1c17b802b03ae 0x2400c802d07be) (w 0x131a003c02d0036 0x1e01e80070016 0x46004800b0995 0x11ec04a811b0241))))) (q (q (w 0x4e1b583df05ee 0xe5c00580150001 0xb541c4801c8003 0x99417b8023003e) (w 0x1c00780010032 0x400980108003 0x2da000c00f000e 0x1822008c2f70b5e)) (q (w 0x12840028029002e 0x9943318315041a 0x44001809d001a 0x16bc00584cc801b) (w 0x3c0008003001a 0x6269800705ee 0xb9c01483c50041 0x8009000a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2677677 : (runProg 5 (evenMask 217) (s2677677,get4 s2677677 0) p2677677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h52 h58 h59 h63 h64 h78 h79 h92 h96 h100 h106 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u43 := (R (R (R Z4104 u36 36) u100 100) u107 107)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2677677 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 (R u78 Z1540 78) 96),(R Z3210 u122 122),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u78 Z496 78),(R u101 Z1985 101),Z3756,(R u78 Z496 78)⟩,⟨Z936,(R (R Z2429 u107 107) u127 127),Z936,Z936⟩,⟨(R u96 Z1217 96),(R Z2802 u117 117),(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1641 96),(R u96 Z3309 96),(R u1 Z90 1)⟩,⟨(R u43 Z532 43),Z2064,Z3911,(R u43 Z532 43)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2541,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1268 121),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z158,Z1810,Z3491,Z158⟩,⟨(R (R Z612 u80 80) u92 92),(R u106 Z2261 106),(R (R Z4038 u36 36) u100 100),(R (R Z612 u80 80) u92 92)⟩,⟨(R u21 Z1083 21),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2941 121),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1934 101),Z3635,(R Z349 u69 69)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u106 Z2361 106),Z4134,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1156 85),Z2684,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R Z1470 u157 157),(R u57 Z3111 57),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u78 Z1545 78),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u1 Z37 1)⟩,⟨(R u106 Z501 106),(R u101 Z1996 101),Z3816,(R u106 Z501 106)⟩,⟨Z954,Z2450,Z954,Z954⟩,⟨(R u96 Z1222 96),(R u63 Z2814 63),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R Z1656 u80 80) 96),Z3318,(R u1 Z103 1)⟩,⟨(R u79 Z543 79),(R u121 (R u106 Z2100 106) 121),Z3924,(R u79 Z543 79)⟩,⟨(R Z1036 u92 92),Z2579,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1282 u81 81),(R u57 Z2924 57),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z181,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3505,Z181⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z2274 u100 100) u107 107),Z4056,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1106 85),Z2641,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z3027 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1940 101),Z3651,(R u65 Z443 65)⟩,⟨Z897,(R u78 Z2371 78),Z4141,Z897⟩,⟨(R u85 Z1167 85),Z2753,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1500,(R u121 Z3137 121),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z1571 63),Z3301,(R u65 Z64 65)⟩,⟨(R u106 Z505 106),Z2011,Z3825,(R u106 Z505 106)⟩,⟨Z969,(R (R (R Z2461 u44 44) u64 64) u176 176),Z969,Z969⟩,⟨(R u96 Z1228 96),Z2839,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1734 u33 33) u36 36) u42 42),Z3325,(R u65 Z118 65)⟩,⟨(R u79 Z555 79),(R (R u106 Z2168 106) u122 122),Z3933,(R u79 Z555 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2589 u122 122),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2928 57),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z288 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3524,(R u78 Z288 78)⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z2317 101),Z4063,(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1111 85),Z2645,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R Z1389 u92 92),Z3095,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z462,(R u37 Z1960 37),Z3666,Z462⟩,⟨Z920,(R u43 Z2383 43),Z4162,Z920⟩,⟨Z1180,Z2771,Z1180,Z1180⟩,⟨(R (R Z1524 u14 14) u32 32),Z3178,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 Z1584 96),(R u96 Z3305 96),(R u65 Z69 65)⟩,⟨Z520,(R Z2033 u36 36),Z3895,Z520⟩,⟨Z982,(R Z2487 u80 80),Z982,Z982⟩,⟨(R u57 Z1242 57),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z141,Z1765,Z3424,Z141⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z4018,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2610,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2937 121),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1911 37),Z3610,(R u79 Z334 79)⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z2351 u14 14) u42 42),(R (R Z4110 u36 36) u100 100),(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1133 21),Z2677,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1393,(R (R Z3102 u92 92) u122 122),Z1393,Z1393⟩⟩,⟨⟨(R u78 Z486 78),(R u37 Z1971 37),Z3692,(R u78 Z486 78)⟩,⟨Z927,(R u63 Z2390 63),Z927,Z927⟩,⟨Z1201,Z2792,Z1201,Z1201⟩,⟨(R u78 Z1536 78),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1541 96),(R u63 Z3225 63),(R u65 Z19 65)⟩,⟨(R u106 (R u78 Z498 78) 106),(R u101 Z1986 101),Z3773,(R u106 (R u78 Z498 78) 106)⟩,⟨Z941,Z2435,Z941,Z941⟩,⟨(R u96 Z1219 96),(R Z2803 u117 117),(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 Z3310 96),(R u1 Z91 1)⟩,⟨(R Z533 u15 15),(R u57 (R u43 Z2076 43) 57),Z3914,(R Z533 u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),Z2890,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z173,(R (R (R Z1813 u97 97) u100 100) u107 107),Z3495,Z173⟩,⟨(R (R Z614 u80 80) u92 92),(R u106 Z2262 106),Z4041,(R (R Z614 u80 80) u92 92)⟩,⟨(R u21 Z1085 21),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1341,(R u121 Z2943 121),Z1341,Z1341⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1936 101),Z3644,(R Z400 u80 80)⟩,⟨Z883,(R u106 (R u78 Z2362 78) 106),Z4137,Z883⟩,⟨(R u85 Z1157 85),Z2691,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u85 Z1482 85),(R u57 Z3112 57),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u78 Z1546 78),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u1 Z38 1)⟩,⟨(R u78 Z502 78),(R u101 Z1997 101),Z3820,(R u78 Z502 78)⟩,⟨Z956,(R (R (R Z2456 u44 44) u64 64) u176 176),Z956,Z956⟩,⟨(R u96 Z1223 96),(R u63 Z2815 63),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z3319,(R u1 Z104 1)⟩,⟨(R u79 Z544 79),(R (R u106 Z2164 106) u122 122),(R (R Z3928 u36 36) u100 100),(R u79 Z544 79)⟩,⟨(R Z1037 u92 92),Z2583,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1288,(R u57 Z2925 57),Z1288,Z1288⟩⟩,⟨⟨(R Z190 u100 100),(R u101 Z1889 101),Z3517,(R Z190 u100 100)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z2278 37),Z4057,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1107 85),Z2642,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z3029 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1941 101),Z3661,(R u65 Z449 65)⟩,⟨Z898,(R u106 (R u78 Z2373 78) 106),Z4144,Z898⟩,⟨(R u85 Z1168 85),Z2764,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1507,(R u121 Z3138 121),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1574 u15 15) u32 32),Z3302,(R u65 Z65 65)⟩,⟨Z512,Z2019,Z3854,Z512⟩,⟨Z971,(R Z2484 u80 80),Z971,Z971⟩,⟨Z1231,Z2851,Z1231,Z1231⟩⟩,⟨⟨(R u65 Z126 65),(R u106 Z1755 106),Z3327,(R u65 Z126 65)⟩,⟨Z565,(R (R u106 Z2169 106) u122 122),Z3936,Z565⟩,⟨(R u85 Z1060 85),(R Z2591 u122 122),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z290 78),(R u37 Z1907 37),Z3525,(R u78 Z290 78)⟩,⟨(R (R u78 Z720 78) u80 80),Z2329,(R (R Z4105 u36 36) u100 100),(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1112 85),Z2646,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1390 u92 92),(R Z3099 u122 122),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z473,(R u37 Z1961 37),Z3668,Z473⟩,⟨Z923,(R u63 Z2385 63),Z4163,Z923⟩,⟨Z1182,(R Z2776 u53 53),Z1182,Z1182⟩,⟨(R u96 Z1527 96),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 (R u79 Z1585 79) 96),(R u96 Z3306 96),(R u65 Z70 65)⟩,⟨(R u43 Z521 43),(R Z2034 u36 36),Z3902,(R u43 Z521 43)⟩,⟨(R Z983 u81 81),(R u57 Z2490 57),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u57 Z1245 57),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z149,(R u43 Z1782 43),Z3445,Z149⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R Z4022 u36 36) u100 100),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),Z2613,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z2938 121),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1913 37),Z3611,(R u79 Z335 79)⟩,⟨(R (R u79 Z775 79) u80 80),(R (R Z2354 u14 14) u42 42),(R (R Z4111 u36 36) u100 100),(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1140 21),Z2678,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1447,(R (R Z3104 u92 92) u122 122),Z1447,Z1447⟩⟩,⟨⟨(R u106 Z489 106),(R u37 Z1972 37),Z3742,(R u106 Z489 106)⟩,⟨Z929,(R u63 (R u43 Z2394 43) 63),Z929,Z929⟩,⟨(R u96 Z1213 96),Z2794,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1537 96),(R Z3205 u122 122),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u78 Z1542 78) 96),(R u63 Z3227 63),(R u65 Z25 65)⟩,⟨Z499,(R u101 Z1988 101),Z3774,Z499⟩,⟨Z944,Z2437,Z944,Z944⟩,⟨Z1220,Z2806,Z1220,Z1220⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R Z1654 u92 92) 96),(R Z3311 u127 127),(R u1 Z92 1)⟩,⟨(R u79 Z539 79),(R u57 (R u43 Z2080 43) 57),Z3922,(R u79 Z539 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),Z2896,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z175,(R u37 Z1875 37),Z3500,Z175⟩,⟨(R (R Z616 u80 80) u92 92),(R u106 Z2265 106),Z4043,(R (R Z616 u80 80) u92 92)⟩,⟨(R u85 Z1103 85),Z2630,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1358,(R u121 Z2944 121),Z1358,Z1358⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1937 101),Z3645,(R Z404 u80 80)⟩,⟨Z894,(R u106 Z2367 106),Z4138,Z894⟩,⟨(R u85 Z1159 85),(R Z2696 u100 100),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u85 Z1490 85),(R u63 (R u57 Z3117 57) 63),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1553,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u1 Z43 1)⟩,⟨(R u106 (R u78 Z503 78) 106),(R u101 Z1999 101),Z3821,(R u106 (R u78 Z503 78) 106)⟩,⟨(R Z959 u17 17),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u96 Z1225 96),(R u63 Z2823 63),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z3321,(R u65 Z116 65)⟩,⟨Z546,(R (R u106 Z2166 106) u122 122),Z3931,Z546⟩,⟨(R Z1040 u92 92),Z2586,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1294,(R u57 Z2926 57),Z1294,Z1294⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1891 101),Z3519,(R u78 Z284 78)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z2281 37),Z4058,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1108 85),Z2643,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z3040 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z455,Z1958,Z3663,Z455⟩,⟨Z899,(R u106 (R u78 Z2374 78) 106),Z4150,Z899⟩,⟨(R u85 Z1170 85),Z2767,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1518,(R (R Z3155 u117 117) u127 127),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1580 96),(R u96 Z3303 96),(R u65 Z67 65)⟩,⟨Z515,Z2025,Z3866,Z515⟩,⟨Z972,(R Z2485 u80 80),Z972,Z972⟩,⟨Z1235,(R (R Z2856 u117 117) u127 127),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z129 65),(R u106 Z1758 106),Z3328,(R u65 Z129 65)⟩,⟨Z566,(R u43 Z2183 43),Z3938,Z566⟩,⟨(R u85 Z1062 85),Z2594,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2935 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1908 37),Z3598,(R Z296 u69 69)⟩,⟨(R (R u78 Z723 78) u80 80),Z2332,(R (R Z4106 u36 36) u100 100),(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1130 21),Z2674,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1391 u92 92),(R (R Z3100 u92 92) u122 122),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R u37 Z1969 37),Z3670,(R (R Z481 u14 14) u42 42)⟩,⟨Z924,(R u43 Z2387 43),Z4165,Z924⟩,⟨Z1189,(R Z2778 u53 53),Z1189,Z1189⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u96 (R u79 Z1587 79) 96),Z3307,(R u65 Z71 65)⟩,⟨(R u43 Z522 43),Z2046,(R (R Z3906 u36 36) u100 100),(R u43 Z522 43)⟩,⟨Z989,(R (R (R Z2511 u17 17) u33 33) u53 53),Z989,Z989⟩,⟨(R u57 Z1251 57),(R (R Z2882 u52 52) u184 184),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z152,(R u43 Z1785 43),Z3469,Z152⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z4025,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z2939 121),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1932 101),Z3612,(R u79 Z343 79)⟩,⟨(R u79 Z776 79),(R u106 Z2356 106),(R (R Z4112 u36 36) u100 100),(R u79 Z776 79)⟩,⟨(R u21 Z1142 21),Z2680,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u21 Z1449 21),Z3105,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R u37 Z1974 37),Z3746,(R u106 (R u78 Z492 78) 106)⟩,⟨(R Z930 u81 81),(R u63 (R u43 Z2399 43) 63),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1215,Z2796,Z1215,Z1215⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z3207 u122 122),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u78 Z1543 78),(R u63 Z3231 63),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u106 Z500 106),(R u101 Z1995 101),Z3810,(R u106 Z500 106)⟩,⟨Z945,Z2439,Z945,Z945⟩,⟨Z1221,(R u63 Z2811 63),Z1221,Z1221⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z3317,(R u1 Z102 1)⟩,⟨Z541,(R u121 (R u106 Z2096 106) 121),Z3923,Z541⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1277 121),(R u57 Z2923 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z178,(R u37 Z1879 37),Z3501,Z178⟩,⟨(R (R Z617 u80 80) u92 92),Z2268,(R (R Z4053 u36 36) u100 100),(R (R Z617 u80 80) u92 92)⟩,⟨(R u85 Z1105 85),Z2636,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R u121 Z2945 121) u122 122),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1938 101),Z3649,(R u1 Z408 1)⟩,⟨Z896,(R u106 (R u78 Z2368 78) 106),Z4139,Z896⟩,⟨(R u85 Z1166 85),(R Z2698 u100 100),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u85 Z1493 85),(R u63 (R u57 Z3118 57) 63),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z1566 63),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z44 1)⟩,⟨(R u106 (R u78 Z504 78) 106),Z2009,Z3823,(R u106 (R u78 Z504 78) 106)⟩,⟨(R Z962 u17 17),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u96 Z1226 96),(R Z2829 u53 53),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1712,Z3322,(R u65 Z117 65)⟩,⟨(R u79 Z550 79),(R (R u106 Z2167 106) u122 122),Z3932,(R u79 Z550 79)⟩,⟨(R Z1041 u92 92),(R Z2588 u122 122),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1305,(R u57 Z2927 57),Z1305,Z1305⟩⟩,⟨⟨(R u78 Z287 78),(R u101 Z1895 101),Z3521,(R u78 Z287 78)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z2284 37),Z4061,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1109 85),Z2644,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1388 u92 92),Z3052,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z459,(R u37 Z1959 37),Z3665,Z459⟩,⟨(R Z906 u17 17),Z2382,Z4152,(R Z906 u17 17)⟩,⟨(R u85 Z1171 85),Z2768,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R Z1521 u14 14) u32 32),Z3158,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 (R u79 Z1582 79) 96),Z3304,(R u65 Z68 65)⟩,⟨(R u43 Z516 43),Z2031,Z3868,(R u43 Z516 43)⟩,⟨Z980,(R Z2486 u80 80),Z980,Z980⟩,⟨(R u57 Z1239 57),Z2859,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1761 u97 97) u100 100),Z3412,(R u65 Z130 65)⟩,⟨Z570,(R u43 Z2188 43),Z4017,Z570⟩,⟨(R u85 Z1066 85),Z2606,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2936 121),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1910 37),Z3608,(R u79 Z331 79)⟩,⟨(R (R u79 Z771 79) u80 80),Z2343,(R (R Z4107 u36 36) u100 100),(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1131 21),Z2675,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R Z1392 u92 92),(R (R Z3101 u92 92) u122 122),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R u37 Z1970 37),Z3689,(R (R Z484 u14 14) u42 42)⟩,⟨Z926,(R u63 (R u43 Z2388 43) 63),Z926,Z926⟩,⟨Z1195,Z2790,Z1195,Z1195⟩,⟨(R u96 Z1530 96),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨Z88,(R u79 Z1596 79),(R u96 Z3308 96),Z88⟩,⟨(R u43 Z528 43),Z2051,Z3909,(R u43 Z528 43)⟩,⟨Z992,(R u121 Z2516 121),Z992,Z992⟩,⟨(R u121 Z1265 121),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z155,(R (R Z1788 u33 33) u36 36),Z3488,Z155⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z4030,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1081 21),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1339 u122 122),(R u121 Z2940 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1933 101),Z3613,(R u79 Z346 79)⟩,⟨Z795,Z2358,Z4133,Z795⟩,⟨(R u21 Z1144 21),Z2682,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u21 Z1452 21),(R u63 (R u57 Z3106 57) 63),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u106 Z495 106),(R Z1983 u167 167),Z3747,(R u106 Z495 106)⟩,⟨(R Z932 u81 81),(R u79 Z2417 79),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1216 96),Z2797,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1539 96),(R Z3209 u122 122),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2677677 ok2677677)
