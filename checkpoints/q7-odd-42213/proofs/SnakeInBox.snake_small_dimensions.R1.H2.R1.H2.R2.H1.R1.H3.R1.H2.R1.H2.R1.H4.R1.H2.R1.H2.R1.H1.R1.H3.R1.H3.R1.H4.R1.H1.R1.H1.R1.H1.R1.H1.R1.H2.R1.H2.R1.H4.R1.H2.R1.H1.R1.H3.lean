import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2511231 : Store4 := (node (node (node (node (node (lf 57349) (lf 9076626847213796245654) (lf 1153045214430625952) (lf 3342703)) (node (lf 47832446984199) (lf 1459221259950268482) (lf 110016824868412175078228012) (lf 15771959336)) (node (lf 1368103) (lf 7449731143) (lf 141303956185273) (lf 138553498501216)) (node (lf 11611185293) (lf 1810525) (lf 3326211) (lf 11611185293))) (node (node (lf 2617434119) (lf 1548349) (lf 1062977070777794724) (lf 126453501706256)) (node (lf 1794203) (lf 15503777927) (lf 140203773452495) (lf 16912449588)) (node (lf 100617059360903) (lf 62128917192783) (lf 17114816731) (lf 1925232)) (node (lf 16040452263) (lf 16980386013) (lf 3162411) (lf 16040452263))) (node (node (lf 9739988966106397196292) (lf 8523341871) (lf 9076870067985174806694) (lf 15435874328)) (node (lf 999903581619536014) (lf 12175328519692063703106) (lf 1007715) (lf 15033172035)) (node (lf 101716168335497) (lf 1728595) (lf 69827243532351) (lf 101716168335497)) (node (lf 7583703081) (lf 123710025195735) (lf 3293509) (lf 7583703081))) (node (node (lf 44533509398537) (lf 4161241136) (lf 1007723) (lf 15436374118)) (node (lf 1466531) (lf 14027432133) (lf 1728691) (lf 17047249022)) (node (lf 1925293) (lf 51682885550102) (lf 141304359002361) (lf 1925293)) (node (lf 33538661834789) (lf 9371954918371161194702) (lf 3293521) (lf 33538661834789)))) (node (node (node (lf 9518817198302440767492) (lf 12416630952) (lf 8634112179769926238370) (lf 3277179)) (node (lf 14429642887) (lf 1876165) (lf 1067481769849749676) (lf 139649252048936)) (node (lf 56627600613383) (lf 4058707078566841466894) (lf 136905708339384) (lf 15772450916)) (node (lf 1433647) (lf 1567320846287716428) (lf 3293449) (lf 1433647))) (node (node (lf 11208302727) (lf 4094074925) (lf 61029808136231) (lf 136349106503696)) (node (lf 12684845197) (lf 13356277897) (lf 1144045712696983758) (lf 117659958689846)) (node (lf 1384489) (lf 53331750395921) (lf 68727664902236) (lf 16913358972)) (node (lf 1450033) (lf 16980353229) (lf 3309867) (lf 1450033))) (node (node (lf 11342520455) (lf 12819325111) (lf 16712016103) (lf 16643981336)) (node (lf 53328528744465) (lf 1794255) (lf 811059) (lf 15435874371)) (node (lf 128105521225897) (lf 1761491) (lf 69827176415294) (lf 128105521225897)) (node (lf 97318524493969) (lf 140202833862871) (lf 3293511) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 4026925088) (lf 2056427) (lf 16644333688)) (node (lf 55528357437477) (lf 14832738501) (lf 16712130775) (lf 14362173526)) (node (lf 1925307) (lf 1108007568553951382) (lf 141304291885304) (lf 1925307)) (node (lf 4026966052) (lf 53332689952801) (lf 3277149) (lf 4026966052)))) (node (node (node (lf 2483101701) (lf 4094124083) (lf 59380406698020) (lf 92368640737296)) (node (lf 17593863946248) (lf 56630687883271) (lf 62129856897103) (lf 14362001460)) (node (lf 88859811084653856798556166) (lf 14027448463) (lf 8389615707) (lf 139653278580836)) (node (lf 4228243495) (lf 16980353243) (lf 3293467) (lf 4228243495))) (node (node (lf 13355901063) (lf 11658900734477227950124) (lf 60480052314150) (lf 11274616856)) (node (lf 990895282853200012) (lf 127556637982856) (lf 62129856946257) (lf 12214689846)) (node (lf 26391030841380) (lf 15101206735) (lf 141304224653533) (lf 16912449648)) (node (lf 7583703087) (lf 53332690001999) (lf 3277117) (lf 7583703087))) (node (node (lf 9731956871) (lf 140200551833775) (lf 136904835899561) (lf 426019)) (node (lf 1843361) (lf 1053962173398220994) (lf 2023651) (lf 1925315)) (node (lf 8560118009301034107016) (lf 14765670596) (lf 141304358756543) (lf 8560118009301034107016)) (node (lf 1466419) (lf 17114603743) (lf 3244363) (lf 1466419))) (node (node (lf 369322658980085779) (lf 680003) (lf 62129722662957) (lf 100066832859176)) (node (lf 55528894341157) (lf 14832738445) (lf 17114783927) (lf 138552827412566)) (node (lf 4094042157) (lf 1794139) (lf 3162371) (lf 4094042157)) (node (lf 30239925518358) (lf 53332622835744) (lf 3244383) (lf 30239925518358)))) (node (node (node (lf 1105927) (lf 8254906427) (lf 1062977070778040516) (lf 13087408144)) (node (lf 17593863946248) (lf 15503843527) (lf 69826438291535) (lf 876596)) (node (lf 127005338443943) (lf 16040845519) (lf 114248139091603012690067514) (lf 136354877866086)) (node (lf 7449600047) (lf 16980386013) (lf 3211559) (lf 7449600047))) (node (node (lf 22541666164743) (lf 4228341815) (lf 9076870068535266394278) (lf 1597464)) (node (lf 855771900466610318) (lf 745549) (lf 62129789829200) (lf 138550679928886)) (node (lf 97318121824421) (lf 14027432081) (lf 1153060609606779068) (lf 139654889193596)) (node (lf 3288702993) (lf 69825364418639) (lf 3350935) (lf 3288702993))) (node (node (lf 11745222791) (lf 4228358193) (lf 1925227) (lf 1597603)) (node (lf 319523) (lf 7315529805) (lf 2056403) (lf 16644595832)) (node (lf 10994736881380318609442) (lf 52232641372183) (lf 9445881521099733975230) (lf 10994736881380318609442)) (node (lf 3959873587) (lf 140202699579599) (lf 3178833) (lf 3959873587))) (node (node (lf 30238247673863) (lf 1728707) (lf 68726792429645) (lf 123156577386536)) (node (lf 125905692598437) (lf 5436465223) (lf 2039929) (lf 15033262176)) (node (lf 4094009357) (lf 8255168603) (lf 3252619) (lf 4094009357)) (node (lf 105015777091735) (lf 1013431976714698912) (lf 3342701) (lf 105015777091735))))) (node (node (node (node (lf 155653) (lf 9076653869361651826838) (lf 1859683) (lf 3252619)) (node (lf 10256632912558071889926) (lf 1459208065340948484) (lf 139104127590605) (lf 11275206696)) (node (lf 30239724216359) (lf 5302181903) (lf 140754200477928) (lf 139653010145376)) (node (lf 15906218149) (lf 68725987057755) (lf 3350935) (lf 15906218149))) (node (node (lf 4764917767) (lf 4094124085) (lf 1892455) (lf 9664552976)) (node (lf 1319067) (lf 127007486173319) (lf 140203773452463) (lf 17046683700)) (node (lf 127005875364007) (lf 53331750412305) (lf 2072701) (lf 16643981419)) (node (lf 16040583343) (lf 16980353229) (lf 3195179) (lf 16040583343))) (node (node (lf 9740061023700435124228) (lf 69823216705591) (lf 136904835916005) (lf 876568)) (node (lf 999903581216882830) (lf 1679555) (lf 1007699) (lf 15033983072)) (node (lf 128105521160359) (lf 6107619411) (lf 69826438225983) (lf 128105521160359)) (node (lf 62125695639569) (lf 140202833862875) (lf 3342661) (lf 62125695639569))) (node (node (lf 6493974569610265067656) (lf 4161241120) (lf 1941739) (lf 1335403)) (node (lf 1859747) (lf 14832771277) (lf 1126035161941164210) (lf 123159664394326)) (node (lf 1433763) (lf 135804653068487) (lf 141304359002337) (lf 1433763)) (node (lf 32988906012708) (lf 1843297) (lf 3342673) (lf 32988906012708)))) (node (node (node (lf 1335431) (lf 16644513974) (lf 1876069) (lf 3342715)) (node (lf 14429905047) (lf 15369609413) (lf 1135037413930401964) (lf 12214255668)) (node (lf 56628540203047) (lf 14027448519) (lf 140754200363192) (lf 15301738596)) (node (lf 3288719399) (lf 15101305051) (lf 3211543) (lf 3288719399))) (node (node (lf 13355786375) (lf 8389107765) (lf 60480052543558) (lf 138548129792016)) (node (lf 1319053) (lf 127557309087940) (lf 1144045712696983726) (lf 123157516910646)) (node (lf 26940786663461) (lf 62128917192721) (lf 68727664902204) (lf 17046683755)) (node (lf 3288719401) (lf 1826911) (lf 3326251) (lf 3288719401))) (node (node (lf 11342585993) (lf 140200551866551) (lf 136904835915945) (lf 16912449560)) (node (lf 6509830169) (lf 1925327) (lf 679987) (lf 15436636262)) (node (lf 128105521160329) (lf 1794259) (lf 69826371108926) (lf 128105521160329)) (node (lf 97318390276241) (lf 15101321431) (lf 3342663) (lf 97318390276241))) (node (node (lf 7674638256168252850312) (lf 1597507) (lf 1941613) (lf 16912769148)) (node (lf 29139809902597) (lf 15906480325) (lf 16712130743) (lf 15772336214)) (node (lf 1053944579064430754) (lf 1108003719927611542) (lf 141304291885280) (lf 1053944579064430754)) (node (lf 1499191) (lf 53332555735073) (lf 3293533) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 4094124059) (lf 55531914428452) (lf 9664102416)) (node (lf 17593863946248) (lf 12027664488512300269574) (lf 62129856897071) (lf 15033172020)) (node (lf 88859811120685952352403462) (lf 14966972615) (lf 8389615675) (lf 15435915366)) (node (lf 3154436111) (lf 1810651) (lf 3178789) (lf 3154436111))) (node (node (lf 13356032135) (lf 16980091067) (lf 128108608643271) (lf 426008)) (node (lf 14966546583) (lf 127557309087880) (lf 62129856946225) (lf 15772074038)) (node (lf 22542538801160) (lf 14027448465) (lf 141304224653501) (lf 17046683760)) (node (lf 62125695688721) (lf 69825498701911) (lf 3211583) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 17114325175) (lf 15638241449) (lf 1335348)) (node (lf 15100813457) (lf 1679437) (lf 2023635) (lf 917571)) (node (lf 385069) (lf 1761367) (lf 140203773386943) (lf 385069)) (node (lf 3691421747) (lf 140202699612375) (lf 3260747) (lf 3691421747))) (node (node (lf 1237015) (lf 811075) (lf 68727060930637) (lf 11274838056)) (node (lf 55528894275589) (lf 15906480269) (lf 16577781975) (lf 139652339056726)) (node (lf 7315267629) (lf 6376104027) (lf 3187075) (lf 7315267629)) (node (lf 34088551759894) (lf 53332488618016) (lf 3318163) (lf 34088551759894)))) (node (node (node (lf 1543577607) (lf 12819341499) (lf 1062977070778040484) (lf 117657408552976)) (node (lf 2147688456) (lf 13893165191) (lf 69826438291503) (lf 1925172)) (node (lf 100616656707719) (lf 16040714383) (lf 17114833147) (lf 138553901154406)) (node (lf 4058562945784431820814) (lf 1843421) (lf 3227943) (lf 4058562945784431820814))) (node (node (lf 13745036271621) (lf 8523341883) (lf 8781695141208057757862) (lf 14362001432)) (node (lf 999887088542466190) (lf 745551) (lf 62129789829168) (lf 139650191573046)) (node (lf 101716168335525) (lf 123709085556881) (lf 1139548160517701820) (lf 101716168335525)) (node (lf 7583703085) (lf 12913153249393756520526) (lf 3178821) (lf 7583703085))) (node (node (lf 13892706439) (lf 4228358177) (lf 893035) (lf 14362632278)) (node (lf 417827) (lf 6241755205) (lf 2056371) (lf 16912449603)) (node (lf 1433773) (lf 51682885648454) (lf 9445881521099197104318) (lf 1433773)) (node (lf 3691405331) (lf 14967038159) (lf 3211601) (lf 3691405331))) (node (node (lf 47830433718279) (lf 1859779) (lf 68726792429613) (lf 125355600674856)) (node (lf 94569275629730) (lf 6376005711) (lf 141303956300009) (lf 15772418144)) (node (lf 7315365933) (lf 6376087579) (lf 3260675) (lf 7315365933)) (node (lf 7010591510958326464662) (lf 1153045214564941984) (lf 3211631) (lf 7010591510958326464662))))) (node (node (node (node (lf 155655) (lf 9076653868811560468630) (lf 6913040483) (lf 3187075)) (node (lf 10256777044238822162438) (lf 1679557) (lf 139104127590573) (lf 136350717116456)) (node (lf 56628003282983) (lf 7449862223) (lf 1153058410315186360) (lf 126459138850916)) (node (lf 15906349229) (lf 68725987057741) (lf 3178761) (lf 15906349229))) (node (node (lf 4765048839) (lf 8389107771) (lf 61029808365639) (lf 15771762704)) (node (lf 1269901) (lf 127008023044231) (lf 131407143362735) (lf 12214362166)) (node (lf 127005875298439) (lf 62127843434513) (lf 68727732019261) (lf 16644923512)) (node (lf 16040452239) (lf 1810637) (lf 3244331) (lf 16040452239))) (node (node (lf 92918464454791) (lf 69823216672815) (lf 15638257893) (lf 1925144)) (node (lf 1318945) (lf 1794253) (lf 1007667) (lf 15301640259)) (node (lf 101716705222821) (lf 5839151123) (lf 69827176546398) (lf 101716705222821)) (node (lf 7583703057) (lf 15101321435) (lf 3211591) (lf 7583703057))) (node (node (lf 7674566190327676371080) (lf 34088887386144) (lf 1958123) (lf 1925283)) (node (lf 1351717) (lf 15906513101) (lf 17114800375) (lf 125358687682646)) (node (lf 1925295) (lf 1108007568553951430) (lf 141304358969569) (lf 1925295)) (node (lf 4026966066) (lf 53332690051153) (lf 3277139) (lf 4026966066)))) (node (node (node (lf 1597575) (lf 16644513960) (lf 59930162520101) (lf 9663873040)) (node (lf 118209782145159) (lf 1630279) (lf 1957999) (lf 548916)) (node (lf 56628540137479) (lf 14966989007) (lf 2056315) (lf 136354743648356)) (node (lf 4228259887) (lf 139103322218715) (lf 3277079) (lf 4228259887))) (node (node (lf 11208351879) (lf 8389107757) (lf 60480052543526) (lf 139647641436176)) (node (lf 1548449) (lf 114362498449544) (lf 1076488969238724782) (lf 125356540198966)) (node (lf 22542605918217) (lf 12396644407632502292496) (lf 68727664771132) (lf 17047576702)) (node (lf 62125695688745) (lf 53332690034775) (lf 3178801) (lf 62125695688745))) (node (node (lf 11611021453) (lf 17114325179) (lf 15638257833) (lf 17046683672)) (node (lf 6509830161) (lf 1794243) (lf 67076786634802) (lf 1925187)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 141304358985967) (lf 8560081976655523119240)) (node (lf 97318457409704) (lf 140202833862863) (lf 3162443) (lf 97318457409704))) (node (node (lf 7674638256168252833928) (lf 565315) (lf 68727060930661) (lf 17046986878)) (node (lf 55528894308389) (lf 13758931085) (lf 17114783975) (lf 14362214486)) (node (lf 1417261) (lf 1108007568553853078) (lf 141304291852512) (lf 1417261)) (node (lf 34088551858214) (lf 53332622934096) (lf 3342685) (lf 34088551858214)))) (node (node (node (lf 4630814725) (lf 8254890043) (lf 59380406452260) (lf 100065222246416)) (node (lf 2147688470) (lf 12027736546106338197510) (lf 69826572574799) (lf 15301640244)) (node (lf 100617059377319) (lf 16040714439) (lf 8523833435) (lf 15772467302)) (node (lf 7449468967) (lf 16980353243) (lf 3227941) (lf 7449468967))) (node (node (lf 7305658333200028598407) (lf 16980091053) (lf 135805189808295) (lf 12214255640)) (node (lf 14966546575) (lf 127557309071496) (lf 62129856716849) (lf 12214730806)) (node (lf 26391030841352) (lf 123709085573265) (lf 1153060609606910172) (lf 138555109113976)) (node (lf 3288703017) (lf 69825498701903) (lf 3277119) (lf 3288703017))) (node (node (lf 11745239183) (lf 17114325167) (lf 16712016041) (lf 12215148598)) (node (lf 15100813457) (lf 5436448837) (lf 2023603) (lf 1597552)) (node (lf 483375) (lf 52232641470535) (lf 9445881521099734106334) (lf 483375)) (node (lf 3959857203) (lf 14967070935) (lf 3293515) (lf 3959857203))) (node (node (lf 30238247673875) (lf 1614019) (lf 68727060930605) (lf 13087604776)) (node (lf 88253503491431971867082756) (lf 8707854109071898083468) (lf 16577781943) (lf 125359358771296)) (node (lf 4094009381) (lf 6241869907) (lf 3195139) (lf 4094009381)) (node (lf 105015777091763) (lf 123710025113761) (lf 3178861) (lf 105015777091763)))) (node (node (node (lf 2617319431) (lf 16845889723) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 155037179789339) (lf 15503909063) (lf 110620845065368920025317422) (lf 917556)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 16980599003) (lf 139653412798566)) (node (lf 11879702671) (lf 139103322218701) (lf 3309863) (lf 11879702671))) (node (node (lf 22541666164741) (lf 4228309039) (lf 9076843046387410583718) (lf 15033171992)) (node (lf 999903581619568790) (lf 876623) (lf 62129789599792) (lf 14362001475)) (node (lf 97318121824393) (lf 15101206673) (lf 1153060608667254972) (lf 97318121824393)) (node (lf 62125695672337) (lf 12913288357932669026382) (lf 3195205) (lf 62125695672337))) (node (node (lf 1187857) (lf 4228259873) (lf 909419) (lf 15033720928)) (node (lf 1351843) (lf 7315497029) (lf 1859795) (lf 16913031292)) (node (lf 1417379) (lf 51682885648406) (lf 9445881518900173848766) (lf 1417379)) (node (lf 12550856883) (lf 17114587351) (lf 3244369) (lf 12550856883))) (node (node (lf 47832447000599) (lf 1613893) (lf 110016382146554406048989228) (lf 126455112319016)) (node (lf 125355601207458) (lf 7449747535) (lf 141303956299961) (lf 15033303136)) (node (lf 11879686285) (lf 14967070875) (lf 3293443) (lf 11879686285)) (node (lf 9076653869361651925158) (lf 9445746397716005126304) (lf 3285391) (lf 9076653869361651925158))))) (node (node (node (node (lf 548871) (lf 136901614297257) (lf 15504023779) (lf 3219847)) (node (lf 12282159239) (lf 15369609413) (lf 139104127393965) (lf 138549740404776)) (node (lf 56628540153895) (lf 7449731087) (lf 140754200477880) (lf 15301697636)) (node (lf 15906218125) (lf 1567305453124927564) (lf 3227913) (lf 15906218125))) (node (node (lf 10134560903) (lf 68723570860085) (lf 56631493189671) (lf 9664593936)) (node (lf 1548443) (lf 8486466157489704943750) (lf 140203773255855) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 68727731888189) (lf 16912449643)) (node (lf 8781505959783715618958) (lf 2072797) (lf 3260715) (lf 8781505959783715618958))) (node (node (lf 9731907719) (lf 11732696719070832541742) (lf 128108608659625) (lf 917528)) (node (lf 2214797329) (lf 1695939) (lf 811091) (lf 15302418532)) (node (lf 101716168319113) (lf 12470404365078690807826) (lf 69827176546366) (lf 101716168319113)) (node (lf 91882494582086001678942224) (lf 123710025162959) (lf 3227975) (lf 91882494582086001678942224))) (node (node (lf 7674638247921714299016) (lf 4161142816) (lf 1925347) (lf 1335408)) (node (lf 29140078370853) (lf 14027432077) (lf 16712130791) (lf 126458199326806)) (node (lf 1532067) (lf 999917328870719638) (lf 141304224751841) (lf 1532067)) (node (lf 3557179428) (lf 53332690051105) (lf 3178845) (lf 3557179428)))) (node (node (node (lf 13020446854) (lf 4228358203) (lf 59380406698052) (lf 10939924496)) (node (lf 18143619768329) (lf 56630687948871) (lf 69826572574823) (lf 1597492)) (node (lf 88858040197222780681601030) (lf 16040730831) (lf 8523849851) (lf 138553766936676)) (node (lf 7449485359) (lf 15101305051) (lf 3293463) (lf 7449485359))) (node (node (lf 11208417415) (lf 68723570810925) (lf 56631426072614) (lf 1335320)) (node (lf 1548429) (lf 1044949476048404616) (lf 1144045712696787118) (lf 126456051843126)) (node (lf 26940786647049) (lf 12396716465226540220432) (lf 68726725247036) (lf 16643981424)) (node (lf 3288719377) (lf 69825498701915) (lf 3178813) (lf 3288719377))) (node (node (lf 13758505101) (lf 12819292335) (lf 16712016101) (lf 11275624488)) (node (lf 1319057) (lf 1925339) (lf 2056439) (lf 1597547)) (node (lf 8560118005452542083208) (lf 1728709) (lf 141304358887647) (lf 8560118005452542083208)) (node (lf 97318457409680) (lf 15101321423) (lf 3195211) (lf 97318457409680))) (node (node (lf 5570224147) (lf 581699) (lf 62129722662989) (lf 11274715176)) (node (lf 55528088969221) (lf 15906611405) (lf 17114783959) (lf 136353804124246)) (node (lf 3288703013) (lf 9076798001593970114710) (lf 141304157634784) (lf 3288703013)) (node (lf 34088551858198) (lf 53332622934048) (lf 3211615) (lf 34088551858198)))) (node (node (node (lf 306264566675865605) (lf 4228341811) (lf 130307766132933) (lf 9664225296)) (node (lf 1677901832) (lf 14430101703) (lf 69826572574767) (lf 15435874356)) (node (lf 96218610196615) (lf 13893165199) (lf 8523833403) (lf 15435956326)) (node (lf 4228243471) (lf 15101305037) (lf 3309861) (lf 4228243471))) (node (node (lf 1122313) (lf 1564735) (lf 9076870068535266394310) (lf 548888)) (node (lf 14966841499) (lf 630851) (lf 62129722499121) (lf 136351656640566)) (node (lf 26391030824968) (lf 15101206733) (lf 1153060609606910140) (lf 139654620758136)) (node (lf 62125695672361) (lf 69825364451415) (lf 3326271) (lf 62125695672361))) (node (node (lf 13892722831) (lf 1144019321196298414) (lf 1117020816129425576) (lf 1335363)) (node (lf 303139) (lf 6241787981) (lf 2056419) (lf 16643981379)) (node (lf 876591) (lf 47834326425623) (lf 9445881521099734106302) (lf 876591)) (node (lf 3557187603) (lf 17114587355) (lf 3342667) (lf 3557187603))) (node (node (lf 47830433718291) (lf 1630403) (lf 62129722466349) (lf 117659019165736)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 16577650871) (lf 126458870415456)) (node (lf 7315234853) (lf 8255152219) (lf 3227907) (lf 7315234853)) (node (lf 101717107957927) (lf 1153045214564942032) (lf 3309933) (lf 101717107957927)))) (node (node (node (lf 4764803079) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 125353990062096)) (node (lf 1532059) (lf 14430036103) (lf 110621361574202983892762670) (lf 16643981364)) (node (lf 127004935774343) (lf 1712209) (lf 16980598971) (lf 917611)) (node (lf 16040468655) (lf 15101305037) (lf 3326247) (lf 16040468655))) (node (node (lf 22541666230281) (lf 8523341879) (lf 9076870068535266164902) (lf 15301640216)) (node (lf 999903581619568782) (lf 745539) (lf 62129655382064) (lf 14362894422)) (node (lf 128104984289447) (lf 1008921229322190992) (lf 2089087) (lf 128104984289447)) (node (lf 3288670225) (lf 12913288357382577635406) (lf 3227973) (lf 3288670225))) (node (node (lf 44532435656713) (lf 4094042145) (lf 876643) (lf 15302156388)) (node (lf 1368227) (lf 7315628109) (lf 1859763) (lf 17046683715)) (node (lf 1532077) (lf 47834259308566) (lf 9408965512754617893054) (lf 1532077)) (node (lf 102266796662946) (lf 17114587343) (lf 3260753) (lf 102266796662946))) (node (node (lf 47832446984211) (lf 55530505150469) (lf 110016824881924623630434348) (lf 11275165736)) (node (lf 125355869642914) (lf 6375989319) (lf 136905775456441) (lf 136354475212896)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 3318163) (lf 15906250925)) (node (lf 9076653869361651925142) (lf 1153045214564843680) (lf 3309935) (lf 9076653869361651925142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd6a28cc4610a31 0x14ea39dc28f0762 0x1cfe110873d874e 0x7ee0fd84d50405) (w 0x1522101c50f0a91 0x113415747418986 0x13bc1ec83648e87 0x91408181ec8e8b)) (q (w 0x164c2d280f702b2 0x15c42bb85730af2 0x137c21c45938012 0x123c2a3474789aa) (w 0x1d2e26281ee8e93 0x1d361e783c505a1 0x7ba3a7c4cb06b9 0x146c29a475183a6))) (q (q (w 0x1d5627783688ea7 0xd9e1b384d306d9 0x1d4a1b6c4e50a11 0x1a8435187578ac2) (w 0x101421547598d3e 0x1d7630385ce8eb7 0x140a3afc51b0a71 0x94c0fd47618ac2)) (q (w 0x13c412981fe8ec7 0x1d9e14e836a8ecb 0xd6c3b4c4c30a89 0x1db614283508ed7) (w 0xd9a3b7c51b0a6d 0x8fc2a44771853e 0x1dd61cc83f68ee7 0x7b23bbc5630ebd)))) (q (q (q (w 0x79a0c9c1970326 0x11ac29d419783a6 0x1bca3bdc3810ef3 0x14223bec4e509d2) (w 0x1e0622a877f89d6 0x14da2bfc57f0b1d 0xa2434a458f89b6 0x16a42f985d48f07)) (q (w 0x141a3c2c1590582 0xc1c3b5478789d6 0xa7c00743038606 0x1dae11b81fe860f) (w 0x16ae0ac85830b55 0xd6a3c4c4f103fd 0x1324209478b8e82 0x1e3e28f816a8f1b))) (q (q (w 0x1e4615882e10565 0x1b6633486d9001d 0x19323c9c29f06d5 0x4540fd47958a36) (w 0x92e125816a8f2f 0x1e6627285610a09 0x14f2183c277060d 0x14542a4479b88d6)) (q (w 0x134c27082008f3b 0x1e860e882008f3f 0x141a2d4c5a902b1 0xe643bb47a389ca) (w 0x1e9e247854a8f4b 0x7a23d4c74106b9 0x11b429747ab81da 0x1ebe0e981e48f5b))))) (q (q (q (q (w 0x9a23d8c1c104cd 0xd241b447b3818a 0x1ede287852c8f6b 0x7b23dcc23f04cd) (w 0x3b40f147bb847e 0xc4c1be83e08f7b 0x9a21bec0c10172 0x10723dfc1c5019a)) (q (w 0x131429647c18512 0x1f1613b800e8f87 0xd6a3e3c03301be 0x1d742fd47c98766) (w 0x1dca2fdc49d0582 0x1f363dd87cb898a 0x15523e7c1d303d9 0x180c2bb47d18a36))) (q (q (w 0x122a3e9c0090b4a 0x1f5620c841d0306 0x12fa3ebc0ed0261 0x136c2af47d988d6) (w 0x1f76115852a8fb7 0x7b23efc1d303c5 0x130420847e184b2 0x1f960e084be8fc7)) (q (w 0x1f9e050839506fd 0x5aa3f4c4830831 0x104a119c233046a 0x160c2c047eb81da) (w 0x160e0ee816a8b03 0x138a3f6c23f0f9d 0x8ac13147ef8a3a 0x9a23f9c0cb0fe3)))) (q (q (q (w 0x1fde06587f58456 0x14aa3fcc1d303e1 0x33c30b47fb88ea 0x1ffe0e087f48ffb) (w 0x22400c32b07e1 0x2f22bbc5790aee 0xfc04c4579813e 0x201603980949007)) (q (w 0x37c091858303fd 0x77410e84e28b07 0x48c06f816b0b06 0x46608c816a843b) (w 0x5623e9c7d302b1 0x13240f645a58b4a 0x2026260840e900f 0x1cc22e8c5d10581))) (q (q (w 0xdfa405c7330ac2 0x14841eb880d8142 0x204601b809a901f 0xfc2409c1c10fad) (w 0x121420d48158196 0x20662628548902f 0x15c62b985710011 0xd822b9c07d06bd)) (q (w 0x284168481b80e6 0x207e28d8556903b 0x140a410c23703e5 0x12d41f8482389ce) (w 0xd7c26581f0904b 0x94c2af482780fa 0x20ae0e287f49053 0x9a2416c23704c5)))))) (q (q (q (q (q (w 0x1f0c0f2482f838a 0x206e146881a8f87 0x7fa418c3b307dd 0x704134483383a2) (w 0x19dc1d98688906b 0x20e626281e4906f 0x14aa41dc46d0a51 0x9a241ec475045e)) (q (w 0x1cc1af483f837e 0xb043ae85ee9083 0x210e0e282648ebb 0x2072422c4970a89) (w 0x1d3406080bd062e 0x8ac0f240bd84ee 0x1074175841a903b 0x21262648410908f))) (q (q (w 0x131c215484b83ce 0x1aa427c35f109b 0x123c2a2485180aa 0x110c203843c90a7) (w 0x128c0b5485589ce 0xd341e0836490af 0x216e1a4836a90b3 0x10b242ec3d10ab1)) (q (w 0x181c2de485f880a 0x218622785088b7b 0x218e01880330401 0x1e12432c315095d) (w 0x10ba433c4990936 0x11242844869898e 0x21b6247885e90d7 0xe74437c3370801)))) (q (q (q (w 0x21ce235853690e3 0x1d3243ac50f0a89 0xfea3a6c68f0d36 0x21e61e08877871e) (w 0x142243dc46d0a55 0x69a43ec4e70886 0x48c0fe41a780aa 0x21a6434835e90ff)) (q (w 0x14f210fc09f043d 0x14dc39448818732 0x2216015843c9107 0x10f2443c48f10e9) (w 0x13cc220488989da 0x16062c080089117 0x302446c50f0a51 0x144035488f80aa))) (q (q (w 0x92e128824a9123 0x7ea449c48f0979 0x12ea44ac101046e 0x12342af4897891e) (w 0x7040df86269133 0x2276202842e9137 0x1cc218ec0570639 0x14d244fc62b0386)) (q (w 0x143c2a348a1882e 0x156c267855c9147 0x77e07081de8ab7 0xa9a254c4650951) (w 0x1194256427784ee 0x12ae23284aa854f 0x49a204c27b0811 0x1194257412781be))))) (q (q (q (q (w 0x12262318488895b 0x3ea245c4630915 0x37407e40fb81ba 0x3fe06e80fe81fb) (w 0x1422257c4e90a05 0x1194432455d89d2 0x120622d848090cb 0x11f223fc45b08fd)) (q (w 0x364087447d88b6 0x44e06c8112821f 0xd1a06cc0d90221 0x9b4140411184e2) (w 0xa4e13782928503 0x3d214ac26f0529 0x9b414140f581ae 0xd1e22e849e8507))) (q (q (w 0x3da24ec45d0939 0x139c43540f781ae 0x1e061038780893f 0x2f22c1c4f50b05) (w 0xee418140bd81a2 0x219e22e88668607 0x164a10ec4f50439 0x15f4004459381ae)) (q (w 0x15d62ba80088afb 0x562004c57b0011 0x168c0ac457b8b42 0x5662d381588b43) (w 0xb022d1c5cd0581 0x174c16045a78b9e 0x173e2ea82c08b9b 0x442160c5d70581)))) (q (q (q (w 0x182428c41118bca 0x146630585188ba7 0x168a2bdc6050af5 0x181c2ba45a38c0a) (w 0x168630385a08aeb 0x161a2d3c6070b4d 0x180c2ca45878c06 0x166e301859a8b2b)) (q (w 0x171a2dfc6030b7d 0x17f42ef45c78c06 0x262fe80088bab 0x17320acc5fd02b1) (w 0x17cc2c445cd8bfa 0x16462f985908b13 0x17222e0c5f30b81 0x17cc2f045c98be6))) (q (q (w 0x177e2f985ea8baf 0x173a2bec5f30af9 0x16e42db45cf8be6 0x167e2dc859e8b6f) (w 0x3a2dcc6d1001d 0x9e400742c7858e 0x9d613a800e84f3 0x3a2f0c6cf001d)) (q (w 0x9ec007426b84d6 0xb0e161800e84f7 0x3a166c2cd001d 0x1b1c00745e58cea) (w 0x17ce36e800e8bd7 0x3a2fec6e1001d 0x1afc00746038daa 0x181e353800e8c0b))))))) (q (q (q (q (q (q (w 0x3a304c6cb001d 0x1b0c007460b8c72 0x19d6347800e8c73 0xb42007c619001d) (w 0x3416846198cb2 0xb463328618801b 0x10222dcc6650b71 0x198c2f0440981c6)) (q (w 0x9ae32b826a8bc3 0x179213dc0e304f5 0x197c2f545e58c9e 0x17ce33585f28bd7) (w 0x180a2fec66d0bf9 0x196c30246038cce 0x181e32a86068c0b 0x182a304c6610c11))) (q (q (w 0x197431c460b8c5e 0x18e632986748c33 0x7ea007c60f001d 0x13240f345838b06) (w 0x1966076884a8c1f 0x78a33ac0ed0829 0x1f4a347c0ed0f1a 0x3ac353c1d703aa)) (q (w 0x1b6235fc1e903ca 0x10f2361c725001a 0x1b2e08e86c789ea 0x1224367c1850a71) (w 0x5cc16e87848da3 0x1b56208841308b6 0x1b7634e848f0d2d 0x14d2370c1c504cd)))) (q (q (q (w 0xd4417586d18da2 0xe643a9878d8a36 0x212e08e84388fa7 0x1ffa435c3a70a71) (w 0x13143de48a58196 0x12342a348a790f6 0x22a626b850d0882 0x14a2455c22104d1)) (q (w 0x1e3a456c4110982 0x1e3e29e853902fe 0x1562457c4e90a0d 0x123425d48b18a36) (w 0x40409848b388d6 0x1d42bb48b581ca 0x123c083842c916f 0xebc3ce48b9880a))) (q (q (w 0xc8419382c08f3b 0x22f623782c09177 0x22fe45d85150a89 0xdaa460c46f0971) (w 0x41c42f48c389b2 0xfcc3bd84be918b 0x231e2d982468ef7 0x232622d845d0975)) (q (w 0x14741ea834d0fcd 0x214004858c869b 0x232e2ff83468fcf 0x17de2e785f70901) (w 0x1d4466c1db03dd 0x23460898130919f 0x1b7c207846b0edd 0x234e13682730d8a))))) (q (q (q (q (w 0x4da46ac4cb03dd 0x5642d848d7806e 0x179c1c445b18462 0x11ac39e48d98b46) (w 0xab246ec4bb11b7 0xa5c3a248df8536 0x23861c886c28e8b 0x1b0a471c3a30ed9)) (q (w 0x10aa472c3db07aa 0x7b2473c405091e 0x342fe48e9898a 0x11c44848eb8e5a) (w 0x23b623584b89123 0x23be028804d00c5 0x23c622d845d0971 0x1ed245bc079116d))) (q (q (w 0xf743da48f38116 0x1dc247ac4f70116 0x11b420747718112 0x9cc36286db11ef) (w 0x143c43d48f984da 0x1e4e044879291f7 0x1b6247ec19904cd 0x41421648ff9122)) (q (w 0x22436c49018926 0x6340c785469207 0x6340c588e9120b 0x241e2d185d891d3) (w 0xa741b24909865e 0x5cc23f490b89e6 0x69e12781a6921b 0x23ca487c2531161)))) (q (q (q (w 0x117c20848f389ee 0x244e264842e9223 0x11e416a88090a51 0x20262eb832e88f3) (w 0xfba48ac40d0999 0x8c21749178196 0x63c0c5885e9233 0x247620284109237)) (q (w 0x247e17f83050855 0x2462490c5c30505 0xb5414149198042 0x2496202840e9247) (w 0xae615d82b9065d 0x249e16d82df0829 0x248a494c08b0409 0x16ac2fc492b8b7a))) (q (q (w 0x1512486c45b121a 0x1522496c46108ba 0x10da497c23b0a2e 0x101448c4931853a) (w 0x24d61ee855e9267 0x151249bc46b0a69 0x24e61da83f105fa 0x14aa488c45b1221)) (q (w 0x98a49dc47b02e2 0x1f8c49d493d8476 0x48c102447b88f6 0x24ee00685ea8fc7) (w 0x4da49fc56f0ab1 0x7c24a0c0ef007a 0x8dc2a44943825a 0x251e1da8548928b)))))) (q (q (q (q (q (w 0x252622d845f081d 0x24f24a5c5170a8d 0x6d42d4493d844a 0xe9c378494d8356) (w 0x1bac0068604929f 0x23fe06788fe92a3 0x98a4a9c5b5048d 0xdaa4aac2250472)) (q (w 0x255e27b829f011a 0x14ea470c3a911c1 0x1f2c0f749598a3e 0x256e26c83508f97) (w 0x242a4aec2d90a51 0xa74159490b8692 0x258611f820292bf 0xfba4b1c0e90829))) (q (q (w 0xebc2e749658702 0xebc2e84967876a 0x12342a54969876a 0x25b619483f292d7) (w 0x119423485550e59 0xdbc26e843c92df 0x1c84006860292e3 0x25d6288852892e7)) (q (w 0xd924bbc22d04d1 0x1f2a4bcc29707b6 0x1fbc16847cb847e 0x1fbe13d87c501c2) (w 0x4c2204c4670811 0x21ca4bdc0e5020e 0x2242fe48738442 0x21fe127887e92fb)))) (q (q (q (w 0x1d824bfc05100c5 0xc3c256498189ca 0x261648d82669307 0xa4a48fc91f07e1) (w 0xdc0a64987804a 0x8f408581ec9313 0x22dc08681f09317 0x26362d485a50afa)) (q (w 0x263e17e82f90855 0x9cc207491f923e 0x744266499184da 0x26560dc82689327) (w 0x1f1e21b87c70871 0x1cc0fd499789ca 0xf3c19883fe9333 0x26762b385069337))) (q (q (w 0x12ea4cfc5650f45 0x13c440f49a188da 0x26961d5835a9347 0x22124d3c4170da1) (w 0x8ac3d648858052 0x26a619584be8f5b 0x22324d5c32b07e5 0x21c2f2488d88da)) (q (w 0x26be0178126935b 0x139c22184070f8d 0x26ce24a85449363 0x23da181c3030611) (w 0xa741554309880a 0x26de13e8350936b 0x22c24dcc34906a1 0xa241a849bb89ca))))) (q (q (q (q (w 0xe0c1d683ee937b 0x9c41378572937f 0x270e20384e29383 0x2524e2c22b114d) (w 0x69406049c78196 0x272e06983f89393 0x2736138826f0f91 0x24c24e7c31f07f1)) (q (w 0x13cc1b5493189e6 0x9cc13687ea93a3 0x27560c180fa93a7 0x156a3b3c4f30ecd) (w 0xa7415849d787a2 0x9c428684cc93b3 0x101c3e049db84e6 0x277e144842093bb))) (q (q (w 0xc4e1b4831306d5 0x26ea4f0c4e906d1 0x112441149bb8ac2 0x27964e686c093c7) (w 0x279e07281a90299 0x6fc13349e98202 0xa74224879093d7 0x27b61cd83fa8f23)) (q (w 0x140a4f7c4431045 0xffa4f8c56509ca 0xd241b249f381a6 0xd94018836893eb) (w 0xd24274879293ef 0x27ee175848893f3 0x27f6274834913ed 0x1d22292c525081d)))) (q (q (q (w 0xc6425649ff847e 0x280e06883fa9403 0x2816138826f06b5 0xfda4ffc50f13fd) (w 0xfda503c31f0756 0x1f40f74a09879e 0x283614484189417 0x18da507c1070fd9)) (q (w 0xd244714a119382 0x285606488009427 0x138a50bc3db0ee1 0x47c4444a1983a2) (w 0x1dc2444c2a1080e 0xcdc1fc4a1b8796 0x287e1cd83fc943b 0x1d9a510c3d107f9))) (q (q (w 0x341354a238692 0xf3c1fc4a258d9a 0x28a611f8260944f 0x1ebc11089db0a75) (w 0x136429a49db83a6 0x28ae17082e506a2 0x1fea516c04f0161 0x3441fc47fb845a)) (q (w 0x7ba518c39f145f 0x1f4519c1d3047e 0x9cc137842a946b 0x27ce1e889f2946f) (w 0x28da51cc44b0a11 0xb8c5154a37891e 0x28ee0e084bc9457 0x289251ec04f00d9)))))))) (q (q (q (q (q (q (q (w 0xe941c9826b142e 0x1af4144834906a2 0x1a324e0c6a51382 0x23e44c8846b13b6) (w 0x270436286d30d4a 0x1b4c4e088f9074e 0x23e614c82b28d4b 0x26e2352c6a50c6d)) (q (w 0x275420c49c18512 0x276e26e841d13ab 0x8123ecc7d90a75 0x13dc1024a1784a6) (w 0x28fe2b08506944b 0x1d4a520c39906a1 0x802521c3990ac6 0xeac1fc4a45823a))) (q (q (w 0x29261e48554948f 0x3ea525c59b0225 0x13c44144a4d8302 0x285e2788a16949f) (w 0x10ac080848d0fb6 0x1d3c0f847db885e 0x294e0cf84ac94a3 0xb0252ac4ed086d)) (q (w 0x1e1252bc2df06e6 0x43a121c243048a 0x2966215842f032a 0xc7252dc4070d95) (w 0x8cc4ac431d8666 0x34305495982d6 0x8ac2404a5d8c8a 0x158c42e4a5f81da)))) (q (q (q (w 0x3242ec4d909a6 0x268a530c331066e 0x1d3c0f749a38496 0x5aa532c07d14c7) (w 0x14e429a81850436 0x1a9e35381e48437 0x1db252dc44714b5 0x29a626e8a67872e)) (q (w 0xc6e0d2831b054d 0x19a535c2f90529 0x21fa033c06b0156 0xeac1ae40ab89ea) (w 0x1da41ae487f8abe 0x29b601f809a8ed3 0x242a537c3990a69 0x13743e04a718756))) (q (q (w 0x29d6110853a94e7 0x9a41c08a7788d6 0xcac06683f3097e 0xeac2ad4a79838a) (w 0xeac4294a7b891a 0x143c1d9885294fb 0x143c1d9854494ff 0x2a0e1d987729503)) (q (w 0x1062420c28d1081 0x1f45284a8585ca 0x2a261038508950f 0x8843cd4a8b89d6) (w 0xbcc0c384888f37 0x35c06d81e6830f 0x88443540d78ca2 0x194628d886a81b7))))) (q (q (q (q (w 0x1002428c1c910a1 0xb5c1c4486b861a 0x245e1d98916951b 0x24e417c84c30f91) (w 0x87e0ee821e951f 0x296a548c0cb04d1 0xd244f04a93853a 0x28fe2728a3e93c3)) (q (w 0x295a3e3c4e70f8d 0x158c3e94a5788b6 0x17de22d85f68fa7 0x297a4f5c0c713d5) (w 0x133c4544a5f82ea 0x11ee0b7847a9153 0x24fa4bbc1bb12ed 0x134421f4a9589da))) (q (q (w 0xb5c23c443b8876 0x1a1402486d8887f 0x2a5e076819688f3 0x12223f5c4050fd5) (w 0x16fc1414a9985e6 0x3cc0f34a9b8ba2 0x42401c8132953b 0x2a7e2b187d08213)) (q (w 0x2a8627582070a09 0x1002551c2eb0a79 0x1dc1af4aa5867a 0x13c44874aa7868a) (w 0x83c10881ec921f 0x634403842c9553 0x1f404b4807831e 0x2ab60cf89829557)))) (q (q (q (w 0xd7249dc7091275 0xeb41a18aaf80ee 0xa0c2dd85a30ae2 0x17bc1de4ab181ae) (w 0x76c0f843bd8b4e 0x6541a34ab380fe 0x2ade251843a956b 0x157a55cc46d1239)) (q (w 0x119442b4abb8946 0x11fa42bc4ed0882 0x11fe209840f02ee 0x2af6312800d001d) (w 0x1f42435c86b07f5 0xe8429d4abf8ac2 0x62c0ca84bc9583 0x26ce26189b29587))) (q (q (w 0x2b1619883cd07f9 0x1e12563c0c71329 0x104c20882dd08e2 0xa7442c4ac981ae) (w 0xedc2a2485989e6 0x1d2c2a34acb8a2a 0x2b3e2e58294959b 0x35c1db83b90f09)) (q (w 0x2b4e2b1890e95a3 0x2b561f882d707dd 0x1afa433c0d710cd 0x35c36a46bf81ae) (w 0x15c606b85708dab 0x15d2004c0d70011 0x35c2c0457581ae 0x15de06b85768b03)))))) (q (q (q (q (q (w 0x16a22bec0d70af9 0x35c2d545a981ae 0x169606b85a48b57 0x16822bdc0d70af5) (w 0x35c0ac45a181ae 0x1f9e06b87e682b3 0x25323c2c0d70f09 0x35c2d8494d81ae)) (q (w 0x243606b890c8b63 0x263245bc0d7116d 0x35c121498d81ae 0x35e06b86a68487) (w 0x362353c4511515 0x17a256bc57d0b3a 0x1b9a2e6ca8d0b9a 0x16a22f4c6e513ba))) (q (q (w 0x167408749dd8afa 0x6e43c24a8d8afa 0x111c21c41b99212 0x19da56cc407023a) (w 0x1ab256dc6e501da 0x15c42c24add81da 0x15f42cb45858086 0x16942cd810e8b2f)) (q (w 0x2afe2728abe95bf 0x1862570c3b90a95 0xb02571c6fb001a 0x13242164ae58b02) (w 0xba45514ae783e2 0x2a8e07681e685d3 0x462574c4db0a69 0x179c1c3411981be)))) (q (q (q (w 0xbec25c45e78b46 0x35a575c4950a8a 0x7a403d801102de 0x254a576c0950136) (w 0x3c40f1495382b2 0x47c152843c95df 0xeb42e84af189e6 0x63c24e4af38762)) (q (w 0x2bde125855e95eb 0x1d22522c4f51489 0x74c5054af98a1e 0x2bee08e84409417) (w 0x2bf623184690a6d 0x118c57fc4451419 0x1cc5114b0188ce 0x212e27a884a9607))) (q (q (w 0x2c162e885c70529 0x2c1e0e9810703d9 0x1ca2584c0ed1275 0x118c5064b0b95fa) (w 0x123c4d04a0d88ce 0x2c3e0838134961b 0x107a588c1fd0d65 0x241c1964b138512)) (q (w 0xecc1dc82d9120f 0x225c3b484bd1596 0x2c563668459091e 0x2c4a58bc4e910c1) (w 0x287a589c46708c6 0x2c6625e83ab063e 0x1fe258dc4750f09 0x2c7e03e8b1d820e))))) (q (q (q (q (w 0x29be234846314dd 0x2c8639684e50aad 0x41c09880ed0d35 0x2a1a591c4f10d66) (w 0xa344734a87820e 0x7f44d781fe964b 0x1acc04581fa935f 0x28362298a0c964f)) (q (w 0x155a594c4ef1269 0xa3421d4b2b89da 0x2b3e2c08ace965b 0x110440dc81b0409) (w 0x1cf43944b2f89ea 0x7c426585729663 0xa3441386b29667 0x10e421b8101023a))) (q (q (w 0x119423389310dd6 0x209e5808708886f 0x24c623184690a69 0x118c0b080fb0835) (w 0x4e420d4b0188ce 0x2cd603f835c8273 0x5940b0844d0399 0xacc19e81ce966f)) (q (w 0x2cee1cd83f89673 0x2cf60b281610399 0x119423483ab1051 0xecc03e87ca9053) (w 0x8841158b0a967f 0x2d0606586449617 0x212a5a1c73f04c1 0x99a425c46708ca)))) (q (q (q (w 0x1acc11f8b459682 0x6a459b872d1096 0x7b25a3cb3d0df6 0x1f3c34d41ed9032) (w 0x157c21c82370202 0x212c3598b4709da 0x119c2328469166e 0x23542b94b47967a)) (q (w 0x2b04394457380fa 0x98411088d58456 0x2d260d4846308d2 0x8fc39684ed0abd) (w 0x2d2e2328469046e 0x2d2c5a38b490d35 0x11a41158b30968f 0x1a6c598c22108c6))) (q (q (w 0x235434d4b4984c2 0x2d361a48a4091ab 0x2d1c3598b371095 0x8fc3c54b47967a) (w 0x16823c5c4ed0e5a 0x364564859902ea 0x125424b84c10a2a 0x24bc2a587730042)) (q (w 0x8fc0f687cb1452 0x108c0d486cd08b2 0x1c245a383ab0252 0x2d3e59e8721088e) (w 0x2bea3e6c7cd0e59 0x2bee233846509ea 0x10ec42b8b4f0e59 0x5a4332846502c2))))))) (q (q (q (q (q (q (w 0x2cf457d86b308ce 0x4fc52a87cc969f 0x2bec3598b4f0202 0xeac59e846708ca) (w 0x10dc32247cd968e 0x2cf43e68b37086a 0x10d43c58438886b 0xa7442586eb0d66)) (q (w 0xeac3e6828d166e 0x119c2328b3d168e 0x130c4298720886b 0x1bac21a871506b6) (w 0xd8e1d5828d06c6 0x1e2e0b281611671 0x1e2e3c580490b71 0x2b7c3e6c22915dd))) (q (q (w 0xb2c3c583e094ab 0xb2e1b1853f059e 0x152c167c48f0e41 0xb2c27b86b3047e) (w 0xb2e21a87150756 0x1c842b68af91105 0x1c5427c846308d2 0x1e121b1c53f086a)) (q (w 0xb640bd898f1316 0x252c26284c10a2a 0x123c3a48897097a 0x1c540d486cd08b2) (w 0x19121f0c23f086a 0xf84390478b818e 0x2c521f0c1a91452 0x152c260842b06b2)))) (q (q (q (w 0x6a4390848f0e92 0x99a441c4350e2a 0x1bac44181a90f16 0x1e2e1f086b309ee) (w 0x10d438a81a91629 0x2c5602885b895df 0x1c8457780730182 0x191406280c70c4a)) (q (w 0x2cde0d48269046e 0x14ec37d8381122d 0x11a411587291582 0x2cdc34d822108c6) (w 0x13dc375878b0c8a 0xb2e16583e10d66 0x78a1f0cb310f5d 0xf8434d478b9662))) (q (q (w 0x1cb41f0c4f10d66 0x74c58842cb8596 0x3940a281e303a2 0x2cc413082370836) (w 0xb2c0d4846708c6 0x8fc49a872c828b 0x11a41e4855e926b 0x13841b44b1188ca)) (q (w 0x1acc04583cb040a 0x1bec588872d1452 0x98413482371682 0x2cde16581a91662) (w 0x1ec42f847115bd 0x1c84577848f112e 0x19145988269018e 0x116411d823f0482))))) (q (q (q (q (w 0x10d438a81290352 0x2d3e1e8855e968f 0x11a411b8b470e5a 0x1744414b4788ca) (w 0x14f42b1872d039e 0x88411587290742 0x5940b08b4704c2 0x9a25a3c1a908c6)) (q (w 0x2d1c37d8b311682 0x5143848b370dd6 0x7ca0a2c2cb0352 0x8dc49a42cb86b2) (w 0x104249ac46508d2 0x1a6a59bc17502f6 0x13bc3964145828a 0x292249ac935047e))) (q (q (w 0x2926232846909de 0x9825a3c3a70a69 0x8ac34d4b518456 0x2d560cc878496a7) (w 0x99a5abc1a91691 0x244c3dd4b598196 0x3ac09b4913820e 0x2d761ee86ea96b7)) (q (w 0x21a6148808110d1 0x5940b081450399 0x2d7e1298556828b 0x2d1611b81a91689) (w 0x11a45a283e10aad 0x1cfc13443e188ca 0x118c23484550ade 0x5840e683e30352)))) (q (q (q (w 0x5141f08b4102ca 0xcb449585da87c3 0x12fc00a82d5131e 0x10140d48411081e) (w 0x1c2423684350e2a 0x734394805d08a6 0x5842b18721039e 0xf8437d814502ca)) (q (w 0x119411b89d69257 0x1bec4958b57131f 0xf442aa43e187c2 0x115459e492b89ca) (w 0x8fc59349d7828a 0x23541b14b27846e 0x275c392846308d2 0x98411083e10e5a))) (q (q (w 0x6a459e8149164e 0xd8e1f0872d028a 0x220c57782371331 0x73c0e6805d0292) (w 0x5140b281610e42 0xd8c37583e10e5a 0xd8c44186ea828b 0x5840b281cf00ba)) (q (w 0x1acc11f83e10e5a 0x5161f0872d028a 0x8fc48982cb03d9 0x4f409341cf820e) (w 0x4fc09c41278052 0x4e60a2846708c6 0x2ce209ec4f10aa9 0x4040b0889d051a)))))) (q (q (q (q (q (w 0x51409f8165024e 0x4e438484350e2a 0x16ac30042cb967a 0xefc1aa84cc86c7) (w 0x9942f78219042e 0xdcc11085a70f0a 0x11a41f983f10ef6 0xc040d486cd08b2)) (q (w 0xacc18f885f0926 0x1ca4207846f08e2 0x49c158827d11ee 0x1bec44e828d02ca) (w 0x514080813f0596 0x4e438484050e42 0x2d0421a8715167a 0x217a093c2cb0df6))) (q (q (w 0x4e43848127059e 0x1c540a28101167a 0x124c3c24127886a 0x4fe2ae86ea8273) (w 0x51623384630835 0x2472165c4eb0a05 0x8fc59042cf81da 0xefe2328469046e)) (q (w 0xefc50584af0dd5 0xb2c34d86450d66 0x1194234892a8597 0xf86287852a877f) (w 0x10d628484eb0d65 0x152a2aac0151561 0x17be1d9855d847e 0x1f1c38a848f086a)))) (q (q (q (w 0x1cb4390846708ca 0xb2c2b386fb0ac2 0x2cc441a413f827e 0x1acc103869b0d02) (w 0x1f1c38a848f0bde 0x1cb4390846708ca 0x1bec32280cb0ac2 0x10d609f82cb0ace)) (q (w 0x1bac1a487930b71 0xb2c09f84fd086a 0x1c544ff86b2827f 0x8fc3a48720886b) (w 0x139c27587150d66 0xdb4396850f0a12 0x138a1b6c13f0e52 0x5a4234834103be))) (q (q (w 0x157c1d5835d08ce 0x11a403e8a0b046e 0x98a392c6b308ca 0x1acc39286eb126a) (w 0x8ac4528681040e 0x13f409f87290d36 0x1bec065872106da 0x220e32282cb0aca)) (q (w 0x1c52433c38310cd 0x8ac43d48d593fe 0x1cb428789138d36 0x1c8409f87291106) (w 0x1acc21c88d49257 0x51458082070276 0x1cb4390892b0e12 0x1ca41b684fd1106))))) (q (q (q (q (w 0x119c23282cb027e 0x51607281e8827f 0x1a02165c449027d 0x1aca1b6c13f08aa) (w 0x123c28384eb118a 0x1c841b68a3f0e5a 0x113c38484490e2a 0x29fc39644fd827e)) (q (w 0x1c8427e87290f46 0x1bac09f84490e2a 0x1e8e452869a89fb 0x13f42b0872906da) (w 0x1e2a441c6450e42 0x26bc0e8869b01da 0x17bc13386b3046e 0x70409481650196))) (q (q (w 0x123c227870906da 0x4fc22487150e42 0x13ec441872d0c8a 0x59609f86eb09fa) (w 0x158439487a30c89 0x1c840b288af06da 0x404593826689f7 0x1c24065869b0fae)) (q (w 0xe04455853a89fb 0x13f4322478b87de 0x7040b284fb0e5a 0x4fc227872106da) (w 0x11c4237878482cb 0x13f63ff869a89f7 0x1c821dfc565077d 0x1ca428787091226)))) (q (q (q (w 0x1bec1df872d133a 0x22e435947a382ca 0x1e8c27384eb0e2a 0xefc396872106da) (w 0x113c38481650df6 0xefc37d4165827e 0x1a6c3928b5c86db 0x13fc396896f040e)) (q (w 0xefe09f81650a02 0x1c841df87b10d01 0x1cb42ab82370196 0x11a409f850109fe) (w 0x1cb41b6816508ca 0x118c5a3436d8c8a 0x4fc0b2850108d2 0x112c1038434877f))) (q (q (w 0x1c841b68165027e 0x1a6a21ac3bf0e52 0x13f434044ff8fea 0x1c841df8729086a) (w 0x214c1d589ec89fb 0x2c2c54886fb0a1e 0xb2c38a85010d36 0x1ca421a86810382)) (q (w 0x5941b68721077e 0x191427e80c5027e 0x5960e08260827f 0x78a165c8b70b49) (w 0xf2c1fc436d83aa 0x17d221ac39b077f 0x6d409b44fd8af6 0x2c54035472581d2))))))))) (q (q (q (q (q (q (q (q (w 0x2c4a3d1c127006e 0x252a441c16101f6 0x176c2d088b98476 0x11c417c8105065a) (w 0x220c38488e710be 0x123c44b84bd05b2 0x1c8434081c108b2 0x291a441c645018e)) (q (w 0x1a3c34d48d5867a 0x14542a4825b0506 0x12542d587850b86 0x12f4238846f092e) (w 0x25043668459097e 0x1c84322892f0382 0x15140ca85aa9227 0x1e8c28a8725026a))) (q (q (w 0xcb42ed85e30b4e 0xcf406286cd08b2 0x24bc06386250df6 0xbe44d9835a8bc7) (w 0xb5433a869a8e4b 0x244c39285e308de 0x111438488d50bc7 0x1bac38a87210382)) (q (w 0x31c312833d077e 0x1bec06286450742 0x1c840e085e28ceb 0x189419e83bf0dd6) (w 0x31432283a1018e 0x2c043848a470df6 0x1a0419e88830cea 0xe840638625018a)))) (q (q (q (w 0x2b022f1c6fb0c8a 0x9a4110846308d2 0x70437d85e30ceb 0x80a2f1c7210d02) (w 0x125c21f878506e6 0x2bac294822504b6 0x11b443d84bb097e 0x143c3fd86cd08b2)) (q (w 0x1e8e39081c1104e 0x1c542478b1910a5 0x1a040e080c50f46 0x15a427f850f0e42) (w 0x14fc0e085e30e52 0x4fc39086810df6 0x178e01f832c89ff 0x1c54390846d104d))) (q (q (w 0x209e390848f0f47 0x24c2441c33d07f1 0x14fc1f783810ada 0x1ca4065813f07c6) (w 0x1fac38a48d58c8a 0x1a6c2df82831216 0x11644a0846f12d2 0xeac39086450d9a)) (q (w 0x2702489c3b30dd6 0x244c384892b874e 0x23541d986eb0e52 0x1c8434084ff0382) (w 0x24c648587149227 0x23cc3594969912e 0x1bac0e0896892df 0x244c46a83ab0766))))) (q (q (q (q (w 0x2356390868109fe 0x143c39088530f45 0x228c121896e8f47 0x11d43668459104e) (w 0xebc1d5872108e6 0x1e8c1d986eb076a 0x1e8e1168784876b 0x11641018845041e)) (q (w 0xe141c18aeb0d9a 0x1c841da85290a56 0x123c49848278a1e 0xecc1f286eb0972) (w 0xed429488270756 0x1c8427f88d50a1e 0x1cb42318a42876b 0x2d3a413c3b509ff))) (q (q (w 0x11a45a7484584a6 0x1c5246ac23708ca 0x13c427686b3150e 0x13bc58848d591aa) (w 0x8dc46a86eb1227 0x19143408b4911ab 0x2c4a498c3b50e5a 0x13b4359871512f6)) (q (w 0x2d224b4c68109e2 0xeac4b4855f046e 0x1c2423284691262 0x1ca41da872d08da) (w 0x1a040e08721104e 0x235439649318e42 0x1bec3408645076a 0x25be5a9826091ab)))) (q (q (q (w 0x1bec413872911aa 0x235639086810382 0x15dc26287fb0b49 0xf401c8ab303e2) (w 0x8e4587807d020e 0x13b437586b30e2a 0x6642af84ef09e2 0x11642328469046e)) (q (w 0xeac1da872d0d9a 0x1a0432284bb11aa 0x1bec41387291262 0xdcc29448d58e42) (w 0x25bc39449318a22 0x70446a86fb104e 0x29d2413c6810e42 0x32c3c548d58702))) (q (q (w 0x209c322846308d2 0x25a459187088f17 0x15bc2ab8b2b0e2a 0xed4396846508d2) (w 0x4fc413868107c6 0x22ea3c5c78b046e 0x25a61f783f10706 0x25be03b807b0b01)) (q (w 0x209c322878b16b1 0x6640bb85a88f17 0x76445d842d097e 0x7c42be85810992) (w 0xf401c81311566 0xeb403e8b0f020e 0x13b437586b30e2a 0x8dc2af84ef09e2)))))) (q (q (q (q (q (w 0x1b3422c846508d2 0x1a0432283b50e5a 0x1e2c1d58721104e 0x766413864516b2) (w 0xed628982270a55 0x1c8434081c103b1 0x1c54226884a83b3 0x12f43c5c48f0d03)) (q (w 0x2bea413c1d90e42 0x212e1ad8715051a 0x1c8428a834310a6 0x1164483497b83b2) (w 0x225c34049078d9a 0x1c94483899985b2 0x76439080c7104e 0x8fc359864512f6))) (q (q (w 0x13d456c8708904f 0x12543c2871508de 0x12fc25e817b091e 0x1c84366845908ca) (w 0x8a434d449583b2 0x241c4cc8784920f 0x209c13484950e4a 0x1c84366845912f6)) (q (w 0x1acc11d824103b2 0x158c4c74495847e 0x1bec24a872d104f 0x1acc247884a892b) (w 0x1c84532854b0e82 0x1cb2483c64503b2 0x118c24a89071486 0x189224ac7290df6)))) (q (q (q (w 0x31406380c1162a 0x241e32283cb0116 0x19d24c7c2d90901 0x24d43598729120e) (w 0x11a45a14675846e 0x1254375867508c6 0x10b224ac7290df6 0x1da4260807b15be)) (q (w 0x1a0433ac48f10a6 0x4a439084590476 0x241e0f5864503b2 0x209c396823f0d66) (w 0x1d0433a884a904f 0x4a43908459125e 0x19140ec8a650d66 0x6ec0d8882709fe))) (q (q (w 0x1ed227fc7290e42 0x19d627b808b0796 0x152a413c9350d66 0x1e2e39081d90f16) (w 0x362425c5631491 0x1acc0f6874b0042 0x123c2d085990f16 0x11642a4854b125e)) (q (w 0x6c40dd81d90252 0x212c39688270e42 0x1e2e0b887848e97 0x125427f874b0dd5) (w 0x241a24ac7290df6 0x143c12086b30ff6 0x2d3a27fc72112c2 0x8dc232846909e2))))) (q (q (q (q (w 0x1bec24a84ff0e5a 0x12ec23987848e97 0x1fec38a8429051e 0xf4426183431696) (w 0x294411e836106ba 0x1d2c359807d0472 0x1c8437d86cd08b2 0x125427f872d0c8a)) (q (w 0x209e03e809489ff 0x9743a589078d66 0x211227fc64509fe 0x1d2e278846508d2) (w 0x80c532872d0d66 0x191424a86fb09fe 0x1c54226843a89ff 0x764390846510a6))) (q (q (w 0x1a02422c4c30202 0x143c39081d910a6 0x13dc11b8b110e5a 0x125427f86eb0df6) (w 0x80c3a5872c8d03 0x1a0634084950df6 0xd244ccc9f70b71 0x214c38a84f30796)) (q (w 0x13fc37586fb0a1e 0x244c39684950e42 0x13fc37586fb046e 0x10de22684369227) (w 0x1ed40398a1903dd 0x119c23483490f6b 0x9824cec4ef0792 0x1cb24d7c22d0376)))) (q (q (q (w 0x125437d8203133a 0x1a0435984ff0dd6 0x13d421b44959226 0x1a0632281d909ff) (w 0x32c489c8bb07e1 0x1ec0c8810f0b3e 0x123c2608769085a 0x25ec340871510a6)) (q (w 0x76409486cd08b2 0x1c8424a864503d6 0x191421b81d88d03 0x12f40b984b892f7) (w 0x2b7c087859f1176 0x10b42158191004a 0x123c26085150a2e 0x13dc4bd871510a6))) (q (q (w 0x1b3422c86810dd6 0x12540f581d90252 0x942aa46818e42 0x101442f840f0856) (w 0x15563668459123a 0x12d425b8a0d0e12 0x1bac29d822104d2 0xe0456a846308d2)) (q (w 0xfc40ec832107de 0x125439086450196 0xd244ab85b8896f 0x10dc38a84b712f7) (w 0x764340872d09e2 0x236225bc7290c8a 0xfc456a83430642 0x1164065835d07de))))))) (q (q (q (q (q (q (w 0x1f424a87210d9a 0x161c2d2499d8c8a 0x267449a86ea8b0f 0x98a25bc4b70d66) (w 0x11a406583ef11aa 0x1ca4322849508c6 0x13cc21b44b7896e 0x15bc2ab44378e2a)) (q (w 0x11a439684f1046e 0x12541f1813f08ca 0x1a0634084b70a46 0x13c4232846916bd) (w 0x148c1f1856f0e5a 0x12dc24a86810406 0x1fcc34d4681827e 0x14a41c2855491ab))) (q (q (w 0x10a4147870908da 0x1cb442b8715141a 0x40414684c3108a 0x1f4528836106ba) (w 0x119c0b4866502c2 0x125432284b703b2 0x58634086b30e42 0x12dc0ec8887086d)) (q (w 0x58437587210c8a 0x5a4594872c82d3 0x1bac2328469046e 0x191424a88d502c2) (w 0x158c09e4161896e 0x12f209ec46508d2 0x1c84062825d139e 0x5a61cc81610756)))) (q (q (q (w 0x884366845915d9 0x11a41cc84630a76 0x9040b482690d36 0x4f439686450a86) (w 0x14ec11081610756 0x5a6234839908c6 0x13143a484ff0e29 0x8840b4869b03ca)) (q (w 0x4f439683990a76 0x764390846308d2 0x1bec39481610756 0x282c34d413d8c8a) (w 0x29bc2b1872d047e 0x1ca4322813d0d66 0x1144bf413d8df6 0x31c31280af0b72))) (q (q (w 0x7643228127018a 0x49e27b8998815f 0x1acc0b4c23f04c5 0x14ec11080af024e) (w 0x212c39683990692 0x118c234813d0dd6 0x1bec39481610756 0x1cb42788828815f)) (q (w 0x7459941278766 0x1ed209ec07d003e 0x88457e856d09de 0x119c234893504c6) (w 0x32c1f181610756 0x1acc09f83490c8a 0x1bac093890683b3 0x49e32280cb02c2))))) (q (q (q (q (w 0x2bc093897b03b1 0x16842cc40af8e52 0x14ac23985e6824f 0x143c1dc83b70f6e) (w 0x1b3422c874b0e5a 0x1c8437586fb02c2 0x76634d80af0456 0x8ac0ec87af0d65)) (q (w 0x12e20ecc69b015e 0xb5e239852905ae 0x2072093c12701b1 0x25ec359843783a6) (w 0x76634d81d9015e 0x118e396856f0ab5 0x119e120823b0b51 0x150c41e82d712ce))) (q (q (w 0x58436684590a1e 0x8dc2318721015e 0x148c0b083ab08ca 0x4fc05781d907c6) (w 0x76434d87f30d36 0x43a057c0af0c8a 0x4040f9413f8b3e 0x766260842c82c3)) (q (w 0x1e1222cc48f10a6 0xe144b64463875a 0x436086886888cb 0x11a60c881990859) (w 0x9843e7812b03c5 0x3fc0a6412b83a6 0x173c07485a8892b 0xe403d8096896f)))) (q (q (q (w 0xc1417d84bc89ff 0x155606386e0860b 0x21d22dcc3d115a5 0x14413b46258602) (w 0xc5e157806b062e 0x44a322c0d30801 0x4ce09981370316 0x14ec332c50d0a89)) (q (w 0x1a6e289852a8d03 0x7ca359c4b90e3d 0x12fa366cacd0852 0x1d9435146eb838a) (w 0x13d4278871c8df7 0x16e435147098402 0x1c5634586a10d26 0x1c8611480f103d1))) (q (q (w 0x10ea394c5b90c69 0x89434d472d92d6 0x1ed60e088c88e97 0x207614781050f09) (w 0x1e9a414ca4b0b49 0x10f2422c459112a 0x25140ff484b824a 0x133242bc4cf0a1a)) (q (w 0x7a2434c46108be 0x152a464c0e70452 0x39c2c948d5892e 0xd22c9c0ed03a6) (w 0x83c2a4490780a2 0x16e438845178a2e 0x81249ac6ad0dea 0x6b42d2494589e2)))))) (q (q (q (q (q (w 0x89c1b641b7836e 0xddc10a851886db 0x25b6262852892d7 0x23aa4bdc2210289) (w 0x293420f497f8a3a 0x38406f81fc9333 0x13b42518a9e933b 0x233603f88cc9367)) (q (w 0x5aa4e7c48501f5 0x2bc2c1416b815e 0x876057821c8b07 0x1f52119c0af0465) (w 0x2bc05e47d5815e 0x92e057824a817b 0x323c7c0af0f1d 0x2bc10d400d815e))) (q (q (w 0x268e05789a28437 0x25624ebc0af14c1 0x2bc57b4959815e 0x2be0578118941b) (w 0x7ea08cc17511a1 0xbfc1de48d1810e 0x292611e85a89433 0x1932121c2430779)) (q (w 0xcc447547298e52 0x343044a4b866e 0x29460068638949b 0x2962530c25502d5) (w 0x8ac29749199232 0x29be26281e294cb 0x16a253ac00d0be5 0x14b2543c2230452)))) (q (q (q (w 0xc6c0604a9f94de 0x13b412a8aba9563 0x2aee246855a9567 0x98a569c80f12e5) (w 0x16e43384aed844a 0x9240b54aef8d0e 0x16401a4249849e 0xf5c5714117822e)) (q (w 0x2bee00685e495ef 0x99a57ec00d0c0d 0x1b2a580c23d0362 0x1862585c609089a) (w 0x9ec5854b0f810e 0x2c4624b85469617 0x13d452d886515b1 0x2b660bb81e294b7))) (q (q (w 0x119c2a384b304c1 0x143c115852b107a 0x9242bc816a9627 0x2c5648282608af3) (w 0x272258cc4970975 0x1b2c21c8865049e 0x47442f86409393 0x166c2e84b218202)) (q (w 0x1b62593c10f1647 0x94410d4b29810e 0x2cae03d857c84a3 0x1d7a598c31b017d) (w 0x13ac51c4b338ac2 0x205e07c88169673 0x1b0a59ec3cf0d85 0x1144774b4187ae))))) (q (q (q (q (w 0x2d0e242816a91df 0x2d1620d82eb0915 0x23ba51cc4e71471 0x2a405f48ef8396) (w 0x2c6e2398b1a8153 0x2d1e25f82fd0975 0x5260a5814900d5 0xf7c0a5c4a70abd)) (q (w 0x1354270880f0d86 0x2d261d08a0289ab 0x2d025a5c4a10d85 0xe745284b4187be) (w 0x90458a439d871a 0x2d3e0d88b18962b 0x9da5a9c28d06b5 0x2d5e15882b50616))) (q (q (w 0x157a5aec96f0581 0x2b7a5afc0c10636 0x134420e4b618482 0x218e43187c496c7) (w 0x11f25b2c0870be5 0x3244d5447d89fa 0x26ae063882e89fb 0x296c5b3c24f0409)) (q (w 0xa344d24a5b823a 0x280e1e88a02934b 0x2b96148828f15c9 0x1b825b4c8650d95) (w 0x114c4444b6b819a 0x2db602b806a9113 0x7940f3822901ed 0x2dbe2be846681ef)))) (q (q (q (w 0x26a252dc4f514b5 0x8e45244b71838a 0x128c12a881e9493 0x243c39b4b7389da) (w 0x20025bac3ab0766 0x81c3c34b77819a 0x1ec148884e8f0f 0x2dee0dd8ade96f3)) (q (w 0x2df61eb83df15f9 0x164a5bfc2330a71 0x1cc422459381d6 0xc64458484586ba) (w 0x200a2abc51b0aae 0x32453648038192 0x4dc2cd81b69703 0x1e6c32c41338266))) (q (q (w 0x113c28141b783d2 0x2e0e0d2837c8f37 0x273e20c89cf0839 0x1925c2c4a30871) (w 0x2e0c21e4b8780ae 0x7740fb874702d6 0x2e2626088529707 0x13b40b580af1709)) (q (w 0x1fa614387e8815f 0x5aa5c2c1230465 0xe5429d421f843e 0x93453043958a3a) (w 0x19963328538849b 0x243a530c2a7103d 0xf1457d4b8b8756 0x28261988a08971b)))))))) (q (q (q (q (q (q (q (w 0x18c050805711d5 0x1224026817f0162 0x6740e64b8f819e 0x13c243806d00ca) (w 0x6760678b8f0672 0x5ac256804d170d 0x23aa5c3c0cf1306 0x67c252806b0672)) (q (w 0x147c3e38b87034a 0x6741ca853b09ae 0x676224866d019e 0x2e0a1cac2490b05) (w 0x12961ca824909be 0x23ae01f80c70135 0x25ca5c1c57d150d 0x2e1e48783d707be))) (q (q (w 0x87a5a1c51f1685 0x87e29d84850492 0x2e3e24183a90a69 0x123424789b10c81) (w 0x2e4e16c85f69723 0x1d325cac0390131 0xe745cbc3fb10e2 0x2dcc119439d9336)) (q (w 0xb94368499b8a72 0x14e45a1853c9733 0x155c5304b438466 0x2e665cc853494c3) (w 0x12f25b3c12316cd 0x6c45434b9b8a86 0x2e7e1d08b42973b 0xbd209cc4910271)))) (q (q (q (w 0xa1c1d48339009e 0x39c0f142878906 0x9243f1895883c7 0x13d45b343a989ea) (w 0x25ae293896a8fc7 0x243221ac0d10869 0x13c4506490d82e6 0x25c62798970941b)) (q (w 0x2c12567c26f159d 0x116c58d4b0584de 0x13ee22d84fa9637 0x4e2572c26f15c9) (w 0x42c403413988ba 0x215e26d8856900f 0x1c9240ec26f1039 0x136c26a472585f6))) (q (q (w 0x2b264888ac889ab 0xd4417589a70a15 0x133c1cc853509a6 0x23ba283c5670a0e) (w 0x95426a450b819e 0x87e119821e89ab 0x86a477c56713c5 0x12f2458c8b11366)) (q (w 0x165c07a49a79726 0x147c40b816a81eb 0x27222cbc21f09ae 0x8124d9c11d09ea) (w 0x2cf24e4c4cf09b6 0xc442564b3d878a 0xd408b82b30876 0x15e2188c2a1023e))))) (q (q (q (q (w 0x52a2bcc249111e 0x265a0a5c3df04aa 0x223e20384430942 0xff25b3c33507f9) (w 0x20e25c9c0d1167a 0xcc4513483984b6 0x134426f81fe944f 0x2e8e15087c49743)) (q (w 0x123410282370a95 0x1cc21e843b09be 0x13d43e4835d051a 0x21c2fe4ba58766) (w 0x2ea60638094974f 0x14e25d5c00d04f5 0xee45674bad89ae 0x2ec611181e4975f))) (q (q (w 0x24325d9c0731465 0x32c04d490d8446 0x6de07681b6976b 0x1a14386869f074e) (w 0x6725dbc4f50a06 0x88401b862d074e 0x1c443d5809b11d6 0x75c0f3419d8196)) (q (w 0x25342338b589773 0xfba5ddc2230452 0x15f415b82bf0712 0x2eec01c803d0bbe) (w 0x2ee43d5892d0136 0xecc065852301da 0x15f446484669777 0xf401c8bb916b2)))) (q (q (q (w 0x2efe2338266977b 0x2efa5e0c0770129 0xf45de80e70afa 0x32c5e081c10072) (w 0x2ef61148bbe81cf 0x1c2c073c0e70135 0x6745dd86c50e0e 0x4942f2419d8196)) (q (w 0x2efe4d684f5040a 0x1f1c0ad88650879 0x2efc26f84a503ee 0x184411b80cf135a) (w 0xf8c27a803b16b2 0x129603d809483ef 0x32c5de81f70af9 0x7de344867f0ce6))) (q (q (w 0xd4c41b88190d11 0x964543857d153a 0x19fc33981f70362 0xd4c2528bc10d06) (w 0x3cc06b41f78196 0x9043e3c72103d2 0x32c25281f704c6 0x7de344867f0ce6)) (q (w 0x173c535837506b5 0x2e745de44a58b92 0xdd403d835c94d7 0x26a5dec5cf094a) (w 0x14240ce867b03ee 0x7de06584f50ac2 0x146c39f846b0cb1 0x1c342b687ab0e7f)))))) (q (q (q (q (q (w 0x7de1f181f70d0a 0x119c08980e90261 0x15f42ce8b590482 0x1a642118039007a) (w 0x1a8c34e81c10d1a 0x2f0e1908bbc977f 0x32c5e08bbf0135 0x1a7c33786950ac2)) (q (w 0x6720fbcbb703ee 0x19a432786530ac2 0x1bf20cecbb703ee 0x29aa0fbc72f11de) (w 0x1b043818bb78afa 0x1cda5dfc7ab0df2 0x23bc39186d7176e 0x26c01c803d177e))) (q (q (w 0x2ede07687ab1772 0x2efe38688ef0de9 0x204c2a584971051 0x7a4111822904b6) (w 0x70409b80ed0072 0x14342a3482981da 0x2f1632c846b0a76 0x2f1424b84fb0cb1)) (q (w 0x7a4110822304b6 0xe9c41483b70772 0x23bc37c86c10e06 0x20a25e2c0ed0846) (w 0xe6419e83f90756 0x1c8c37f87370c52 0x108c5db80c5178a 0x8843d2482991d6)))) (q (q (q (w 0x1d842dc86fe978b 0x13d40fb8bbf1052 0x1d862b3850283ef 0x1a4a414c6850cf2) (w 0x20a40fb869f0ec2 0x1cda0cec4f5033a 0x1c345dd87ab0e7e 0x112434241f78892)) (q (w 0x1a7a0fbc1f70e7f 0x7de0fb88298892 0x2ac47f84870399 0x238c02784e105ea) (w 0x3141fc8b3d050a 0x2eda055c33d0732 0x18a405587ab178a 0x1c3439786ff11d6))) (q (q (w 0x1cfc0fb8449041a 0xe640628b968157 0x674055882883ef 0x67600e81128157) (w 0x16842cc8813026e 0x8a413382410e7f 0x70407687ab0446 0x16842cc819c9053)) (q (w 0x20a4599864c833b 0x190c3d58221074e 0x152c24b873e9053 0x1eac111822904b6) (w 0x70407684230766 0x146c2b0899a8e7f 0xe9c39f864d11ff 0x190c31784231052))))) (q (q (q (q (w 0x1cfc3b0863c8e7f 0x6440ce473f89ea 0x1eac13382230452 0x1474368419d8382) (w 0x191c224873e9053 0x192431986310c7e 0x11243cc40ab8156 0x141c3558bbb0d76)) (q (w 0x1ab434586350412 0x2ae05586b70ce2 0x39a39fc289139d 0x111439f40e78196) (w 0xcd41fc4799880e 0x2ae3cc80aa9337 0x21c4e7c047120d 0x1cca5cbc1250542))) (q (q (w 0xe0448b83ef1716 0x9a409781e8976f 0x2eee1d98856825f 0x88429c851b0e66) (w 0x2540398bb7025e 0x118a5dbc69d0136 0x245c1f7819911a6 0x11ac24283810976)) (q (w 0x14dc29c83270642 0x7fc0b684db0ef6 0x8dc10780730b06 0x8845ac80950f6a) (w 0x13d45db81c104d2 0xe9c3af86ba88c7 0x253454382670482 0x1dc2be82210446)))) (q (q (q (w 0x26c04a803d025e 0x1a9434586b109fe 0x2e2c344446388c6 0x1d4a29bc91707de) (w 0x14d2367c51b0d9e 0x1a245dd8539030a 0xe5429b83810d9e 0x193c338809500e6)) (q (w 0x2ac27c820d08c6 0x19642f544638196 0x87c23585378c72 0x8d426d81250e7a) (w 0x160c0ff81fb02b6 0x13e410684f5133a 0x38406f82008ebf 0x2e2e129856c91a7))) (q (q (w 0xe9c1f18bb78ebe 0x13e404a807308c6 0x19643854bbf8156 0x23f425d4bc58d3a) (w 0x11ac2be85a90362 0x14ec00882230d06 0x74426d81e703ca 0x8d40b6867f0ce6)) (q (w 0x15b247ec64f072a 0xf8c27c88fd0eca 0x79411b883291fb 0x1dc1d388fc9067) (w 0x26c04a801b00e6 0x118c1068bbf0cde 0x2f12231c0ab09f2 0x2a3c1f848fd8f32))))))) (q (q (q (q (q (q (w 0x6443eb86ac977f 0x2a1c4a682670f32 0x1ac4338812f0446 0x1dc5e3c57d0d16) (w 0x13fc04d8095007a 0x118e23186a50ce2 0x4ce09981d503cd 0x273e09282a1139d)) (q (w 0x118a5e4c1d10409 0x6141ca44638196 0x15b431785390a6a 0xecc5dd83ef0702) (w 0x2f2e1f184f90c9a 0x11ac24286590c7d 0x88411b873d0b06 0x191c0e0826904ce))) (q (q (w 0x160e3188bcb0a36 0x33430689cf0c15 0xc045aa45838b06 0xd843b483430e82) (w 0xecc4978ad506ba 0x2f2e043860a96ab 0x13e4319820d0b06 0x11ac25886808b07)) (q (w 0x2f36222843c8d03 0x2ac23185830c69 0xe6419e864488c7 0x2f122c1c7030c5a) (w 0x87413384850382 0x11ac0ff8201046e 0x14e429e84d909b6 0x4bc11084f5175a)))) (q (q (q (w 0x26c039820d074e 0xcd450f464589f2 0x8dc2aa861101a6 0x1a0c57d81ff0756) (w 0x121c26d851d10ae 0x1a241cc88810a72 0x2ba43b54a1f8b72 0x287c110818504c6)) (q (w 0x191433c83950732 0x13d4106807311a6 0x273c2fe464589f2 0x94c3af476b8c5a) (w 0xcb23afc3a70ed6 0x15f439282b7856e 0x24b453587e50bae 0x215c29d846b11fa))) (q (q (w 0x189c06888828ed7 0x15f415b8a3a91fb 0x99c23385430bae 0xee447e81c10f6a) (w 0x2324097876b0756 0x8343af853f0ada 0x4ba15bc4f9074e 0xfc01e82b70442)) (q (w 0x26c03d807700e6 0x2e74133412f8c8a 0x19ea15bc46704c6 0x4430787990826) (w 0x1a0c15b857d0026 0xe54577816d0d12 0x4bc339867f0cf2 0x1dc23185230136))))) (q (q (q (q (w 0x83403988d300f6 0x4be27a80ab09f2 0x119c13381c10d39 0x5b404d803d0afa) (w 0x1a643468715072a 0x1ec469812f0cde 0x118c291807300ee 0x13d405584f9041a)) (q (w 0x19c401e8bc6825f 0x6c03b812f0d4a 0x1b3a097c09b012a 0x234c3818395074e) (w 0x1214388464589ea 0x22043bb8395036e 0x1d7e1cc84f511a6 0x1c2449a81231685))) (q (q (w 0x7940f481d101da 0x19141cc875f0442 0x191627a88d30846 0x56c0db8b430de9) (w 0x13d44698395074e 0xc7c3f28bc48e13 0xeac10e83fd090a 0x136426d88570402)) (q (w 0x22045d6853908d6 0x80210ec39909ea 0x8840f281d1170a 0x3143228709043a) (w 0x13e410684f511a6 0x80426d821e843b 0x13e41d38bb68c8b 0x40432289348e13)))) (q (q (q (w 0x56c09b813501da 0x234c39983950382 0x3b4385464589ea 0x74426d81e7043e) (w 0x56c30181250402 0x1d7e27a88d3072a 0x11ac3628b4f1705 0x136c130853b043e)) (q (w 0x4040fd8201046e 0x4dc09a80eb01da 0x56c3af81c10f6a 0x8d427a88d3072a) (w 0xe642b18645072a 0x13e410688d30e12 0x13fc231821d09ea 0x1cc097808f00ee))) (q (q (w 0x273c31c46458156 0x1cc32280c70c26 0x1e6429b4645825e 0xd7a29bc88108d6) (w 0x132c0eb874f175e 0x160c29b822103ca 0x2c3c21180870b72 0x13fc0978463043a)) (q (w 0x191404b803d007e 0x234c1ca421d8156 0x2d41fc439589ea 0x13419e80650162) (w 0x79c08087a0816b 0x187a29bc0ed1026 0x14dc1cc8799016a 0x13d401f80370ebe)))))) (q (q (q (q (q (w 0xe5411a83950732 0x31427c820d0e12 0x79c0278b08816b 0xf14059874f0162) (w 0x289c19e83f90756 0xfc1cc8799001e 0xd7c17f8ace8167 0xe5626581d70e9e)) (q (w 0x79411080870165 0x87405a8b0f072a 0x13fc09780c508c6 0x108c3228097007a) (w 0xd0447140b38156 0xfe41d5874d06ba 0x1a4c3098399067a 0x191404b803f0166))) (q (q (w 0x2ce09780c508c6 0x18444d689cf0bc9 0x2ce09780b3018e 0xe543cc8add03cd) (w 0x19c4211808f007a 0x3ac2be408f8d16 0x62409986bf150e 0x6dc3568b9f0d6a)) (q (w 0x1ac432a86a50846 0x19c434588c90732 0x2b0c16c8a5e816b 0x119c0898261169e) (w 0x15d42be85f90b32 0x1aec09a80eb12de 0x1ad42b181c10266 0x23c04b8077016a)))) (q (q (q (w 0x1ac435584ff1192 0x2cc35286710d16 0x23e2118463025e 0xf3c059c0570181) (w 0x101c22287c0816b 0x304186806a8227 0xa2c20f412f80ae 0x1e6431f41338906)) (q (w 0x13d431886330a6e 0x13e410686471796 0x23e055808f0c6a 0x2ce2055c44b1541) (w 0x2ac5ba421d840e 0x81c2a48736872b 0x1cc4e48a45046e 0x146c28684db023a))) (q (q (w 0xe5629c8395138e 0x2d2a231c44b1511 0x15b45a0855f101e 0x13542b64537890e) (w 0x15f4079870d0266 0x14dc0b58189150e 0x14ec0f381e501ca 0x74426f84e103ba)) (q (w 0x1c8c27a82051392 0x1ec5c586690dae 0xe5408e807300ee 0xe560d889528267) (w 0x87406581330129 0x812099c08f074e 0x7940e88805105a 0x1916529814c8a6f))))) (q (q (q (q (w 0x14da384c805142d 0x884065811d09ea 0x2142099c08f0266 0x118c37f4537819e) (w 0x4ce04784f50266 0x23c099821d0d3d 0x139c22585028267 0x1d7e0d887c688c7)) (q (w 0x160453580f303d1 0x1ab41b882c10b9e 0xa64144828515fa 0x185402582b3056a) (w 0xfc4400831f0642 0x1aec35886a515aa 0x279c0f4476b8d6a 0x112c03d876a8f43))) (q (q (w 0x1aec1d980cb1782 0x32c2318561012a 0x4cc35b868b0d56 0x159c0554133811e) (w 0x147447186c28157 0x238c05e446389b2 0x81426f84e10d96 0x14e429a81850492)) (q (w 0x47427a8a0908c6 0x2f61cc80ab0cd2 0x10e436587e310c9 0x13d429c8bad09b6) (w 0xc2c2204185823a 0x121c3618b931306 0x14744e487e30492 0x14e45d6853d09b6)))) (q (q (q (w 0x118e2dc866909ea 0x15e40a4833b1679 0x2ac59480bc8293 0xe645948462817b) (w 0x19a40a4879688c7 0x2ca402a824f01a6 0x26ac3148233046a 0x2f439784630442)) (q (w 0x2f60558669023a 0x4a436c84790621 0x2ae0558b290156 0x294c0a4c15b0929) (w 0x2ae2b180aa82b7 0x2aa231c9830871 0x1d82055c0bd089a 0x1adc05ec4e70896))) (q (q (w 0x2ae04781330156 0x9a404d81a91311 0x96c2a387028267 0x272403980950196) (w 0x1b2c24688650346 0x14e45d6850d0872 0x194408e84f5074e 0x1b2c4208184890f)) (q (w 0xe9c29c8bad0a36 0x121e24381e50996 0x19741198b0f0fc5 0x74407281330196) (w 0x121c11081e503d2 0x20140c24487823a 0x32c35189170702 0x1dae1eb8a50892b)))))))))) (q (q (q (w 0x243c29c82ef07be 0xbbe24a851b0ede 0x2ef424ac1bb08cd 0x2b54190826904c6) (w 0x108c1d9891707e2 0x77438447978196 0x29441d186cf02d6 0x243c5b983df07ae)) (q (w 0xbbc11087970d46 0x194c349869d0196 0x47424386990d1a 0x4ce0a2813285df) (w 0x3940a6817f0e79 0x137c0ee81e7015e 0x146c08e81d101c2 0x4ca243c11d142e))) (q (q (w 0x1cc01b84870442 0x47406580950136 0x186426f88848e13 0x47427a8a17090e) (w 0x132c4d24797961e 0x8cc0f28ab3156e 0x1c2432e87970442 0x18e2384c51b023a)) (q (w 0x29e43cbc6130a16 0x285c26f81dd015e 0x1a4c34e80cb100a 0x15b428d87090ca6) (w 0x2ac177811d09f2 0xab811e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(6,119860593524871),(7,9664774160),(51,936845489248256136),(71,1139537710592745526),(84,8191210156570828718221),(85,626467786099344736572586508313),(89,8191286718314249896081),(90,8301967182756507205777),(94,1139547610426384553),(107,262463237818372264577114095620),(108,10847144907794660253702),(109,140754468945981),(115,2576145826152753919770855920181273),(122,163423802844818829279664062468),(123,10773348928149529100292),(125,11544101029),(126,15302197413),(127,15302230181),(132,463893304023654407),(134,56630687752199),(135,10846928735012546469894),(136,1801489334743490578),(137,15504023716),(139,7305698876042572267655),(140,5963280981679716535897700746731526),(147,262474118076930293647676858374),(149,279256165937225769),(151,62568921720526574835605640),(153,70123933284775933010771993),(156,279808000370424893023302664236),(158,391843405828792327),(159,15089679871965743341574),(162,11073454133),(164,70126110045675856715890824),(165,1148555360443424943),(172,1806001728584532012),(173,5152323844792412880237849145032840),(176,91813382119446),(178,62126568210473),(180,69823015346208),(181,102266259734690),(194,42540448223624421556536233460097163414),(195,15906668685),(201,30239925592079),(203,3691421732),(206,18777495628450219165481131884666945545),(211,8781474434586324025489),(219,9445872497398072647721),(220,18611342099260499994968268333337944110),(231,572013783363805225),(236,67627347927078),(239,12483739827),(241,270245118056177705),(246,572008833883758630),(251,1153060607927681057),(253,855785096552431766),(257,69827377741886),(269,77380587633858430155210914),(270,136904701305001),(271,76473782494107423305220258),(281,139100905914530),(289,17614218290707897049534109230584750124),(292,105015642783906),(293,1148522920622260386),(294,140200551743650),(296,633902378470293655521213210786),(309,1097795),(314,13221773446),(315,1035945575865442438),(316,14161297542),(317,1859718),(320,178127595208773),(321,178125984538628),(323,139103590523025),(329,1468220762757849094),(330,1468229558850871302),(339,131407076245678),(347,122106193763037304437702688),(348,1513271053555212304),(352,15053020595190753755202),(353,13758644358),(355,13892862086),(357,2150098843603716468584700197396484),(358,14698168454),(359,486445391383273513),(360,119860593524899),(363,563017031214809165),(372,1153060606586691772),(385,38387453479846891496267846),(386,62128782958640),(387,14430036130),(388,563012082741321796),(392,76775349875203586548367495),(393,1108003719927685270),(395,4706088545150464891001834642219144),(397,16040902799),(398,1071978770998018193),(419,13503584176538181550126),(422,16980336855),(433,1652879341253935148),(435,122060220711062),(438,68723436593188),(446,628941247698974383220416757902),(458,311995045965313444841175523372),(462,1153060607928565812),(468,5132034007245998791142273891713174),(474,68726724976693),(478,311992929976338370547801489474),(479,1013430876867526816),(496,69827377856572),(516,15436906723),(538,15101255888),(539,8389058613),(541,1071984270166769830),(543,68726255394893),(556,572019281996005414),(561,628947897455209185316995186854),(562,563003284902903825),(563,1819524075560099884),(564,56631426015279),(572,136348636741672),(573,68726255132717),(574,277331515939669825596911108140),(575,110016824881920225047052356),(576,13429788191944442740780),(579,42374274389747917952725324454444466229),(580,130307430383788),(581,138554371571884),(586,14905541230839514783793),(590,13503521126143398363182),(591,16711999672),(594,551275048751903001356574278560723528859654),(596,139654017630414),(597,139654017630382),(598,139654017433774),(599,140754200363223),(603,17614319690372888063741565640026431525),(618,77078171576397250046582904),(637,279807395833728110513388732462),(638,508960090381033489),(639,47831507476487),(643,139104932864184),(645,95119098388615),(651,69825297096763),(652,15053110685878018850874),(658,4612240016713468903485),(667,936844941103079560),(682,62126567923729),(683,9445881522749001294014),(685,1153061708313116862),(686,69826371108919),(696,1751936540138848260),(697,391851654649405465),(698,1769950938648330244),(699,1787965337157812228),(700,67102135271651103980306577),(701,1751958533056086060),(702,1823994134176776196),(703,3318039),(704,1842008532686258180),(705,9445877019141319950352),(706,19948751844240868136501252),(707,1193512179262144556),(708,3318025),(711,1153060608666992819),(712,3318043),(713,21103644531929143198848045331077283846),(714,3252517),(715,626467786025539745885078233250),(717,3252519),(719,3350823),(720,1769972931565568044),(721,14352044320389790793794),(722,1783483730447679532),(723,14499618272979467206722),(724,1819512527466643500),(725,1842030525603495980),(728,37480611392548597437677612),(731,3350847),(732,140204712927415),(734,3219781),(735,3252549),(736,3318085),(739,3252551),(740,3318087),(742,307041169708493862060008505410),(743,14942340130748496445506),(744,14610298737421724516418),(745,14757962780698666025018),(746,3285329),(747,3318097),(751,3318109),(752,1097835),(753,831924723608170158328480210953),(754,11275386920),(755,32040076413534073967444034),(756,8560253110688288637014),(757,15301918820),(759,572017632325853239),(761,16912531580),(763,307042076661112988414421516332),(765,2271904730338006202848682145497134),(766,17046749310),(769,1097840),(770,14362394710),(771,12214911030),(772,15436136550),(773,1097752),(775,6644211748),(780,15033483360),(786,572025878461669447),(796,1097780),(802,628945781834912238386288033928),(808,140754603188412),(812,59380406329385),(818,77380587498732844852559966),(826,15101255863),(832,626464157735029014700755763281),(839,454900949786730537),(845,68726724984891),(850,1491011),(851,136904567087273),(857,60480388161616),(863,262463237818372264577114382342),(865,1117012568181407864),(867,8560329705973257527462),(869,8560329705973257527465),(870,4685936904520669257750),(871,1153061709319733421),(872,9445872513899271258316),(874,2048766033420227578026672261546020),(876,16644096120),(878,126452360929332),(880,62126567981073),(885,62129655382033),(893,6789226075723526029364),(906,567521729212497972),(912,6778429485),(914,572019280922157135),(916,1139534409239019544),(918,70126220825214540153864254),(925,463924093772251215),(926,139105000063164),(927,1139538264443338920),(928,69825297276990),(929,8523332619641111781512),(930,140202162667727),(931,1071984270166614182),(932,572024230469492798),(933,8389492795),(934,123710025072692),(935,51682885394454),(936,34088551882774),(937,1153061709319864540),(938,1148539965200285846),(939,1148557009912430812),(940,8707854063986484903988),(941,60480052568134),(942,12950091770787864870978),(943,279806489139255303253973671942),(944,1139547611433074913),(945,1148519072331514006),(946,1148519072331612310),(947,127008023134358),(948,572017632124526614),(949,1148540514352070708),(950,14765670605),(951,1153061709319864508),(952,14899929223),(953,69827176415287),(954,1153060607929073872),(955,1148557008301686972),(956,1139548159443697773),(957,626473224678613065226743316512),(958,136905774579798),(959,136904768422071),(960,16711606441),(961,13221265460),(962,262470492037476332793191841836),(963,140754199961769),(964,9408695262688423854230),(965,2150158270771006118243477641109550),(966,77380661434354872207769810),(967,77380587498732848208527522),(968,1121523315238346888),(969,135254360342663),(970,139105066270744),(971,95119097626640),(972,139103724937384),(973,140754200477925),(974,69825498669118),(975,950360688727212182),(976,70123933284817714922561585),(977,2535563670948496279326199804018734),(978,140204712927420),(979,572019281996005438),(980,572008835561537558),(981,55529364168745),(982,563012082607030325),(983,4026982453),(984,62126568054816),(985,10805018672),(986,7584178217),(987,69827377725500),(988,69822679744544),(989,69822679760934),(990,454896551270432809),(991,62128917020689),(992,127558718603428),(993,68725651243061),(994,13355991174),(995,32040260759361126771572742),(996,572010484829143110),(997,69825297047574),(998,55528894382125),(999,34088551882790),(1000,9445881522749001547998),(1001,1148557008503054546),(1002,9298203974172413624516),(1003,454892702644117542),(1004,76473782453557429774450736),(1005,5172623582532897940802930366758982),(1006,68727664902197),(1007,32989040255012),(1008,274749817195208742),(1009,1040432131183337622),(1010,62129655382057),(1011,25994340335139282386731012),(1012,1139538264443338957),(1013,463926291520200745),(1014,69822679785510),(1015,76473634834578745536864390),(1016,68723637919776),(1017,563003283896442905),(1018,68723033899040),(1019,563003283292422169),(1020,30240126844950),(1021,68727664943149),(1022,10805075984),(1023,563012079385387040),(1024,508960090515308561),(1025,436871705521209361),(1026,10133700633),(1027,56628540219439),(1028,14942367147398458343440),(1029,1157562001888608368),(1030,1126021967399051474),(1031,140202498285778),(1032,9194176537),(1033,508962286787174438),(1034,53332622835737),(1035,9335097462319832473769),(1036,69825297104947),(1037,609126650398519927660924878935),(1038,17614360255194815450199064448174727207),(1039,9445881522749001547966),(1040,105007051751446),(1041,140754200363239),(1042,4169464113549619372064),(1043,47832447057945),(1044,9445872501804106473676),(1045,563012079385313297),(1047,62126433763345),(1048,572010485164728352),(1049,74355727132360018768658485),(1050,62126433837088),(1051,9371909852130196578344),(1052,67624193400865),(1053,563017031214735452),(1054,563017031214342189),(1055,32988100558865),(1057,508940846780121105),(1058,455617247499249268558897274962),(1059,1044961022799618212),(1060,59380406312996),(1061,74357498236005667501957255),(1062,60480052420678),(1063,495452589698629654),(1064,7674633757517434462344),(1065,572024230469492830),(1066,1121523316177813670),(1068,127008694296791),(1069,135254360244374),(1070,1148557008301613246),(1071,60480052568102),(1072,136905708314808),(1073,9076694401758298259618),(1075,21104030009139818081447655068085469228),(1076,7181320242),(1077,1153045214430617760),(1078,572019281996062758),(1079,1153045214430601376),(1080,1153060607928934560),(1081,1153060609605869629),(1082,69827377872990),(1083,1153045214564933792),(1084,1153045214363574432),(1085,563017031214735420),(1086,136904701681848),(1087,631424986976139899957829845014),(1088,1153060608667295932),(1089,1013431976714305681),(1090,9076843046387410083975),(1091,572025879736934494),(1092,1148544913941799047),(1093,8781690634858913120422),(1094,572025879736918108),(1095,1148554809681158351),(1096,936845490254913671),(1097,572019281995890736),(1098,828762946816958503),(1099,572019282331623472),(1100,9408965512753543889007),(1101,9664077865),(1102,56631627399206),(1103,1134986279256465449),(1104,77380587633865579531305157),(1105,69827377872958),(1106,4612194978515151822873),(1107,4612194980714644938793),(1108,9261305965378909757502),(1109,12683968544),(1110,563009333827960868),(1111,140754200223928),(1112,42540468506039465927846805389405028514),(1113,131407545245744),(1114,91820294275113),(1115,14647012062339038109700),(1116,8523726907),(1117,123314603042287727034376258),(1118,1010193228233142062752431980610),(1119,8275537589216073184804686313168962),(1120,508967237811044429),(1121,1130538760830238870),(1122,495452590638030889),(1123,14462814841979846180910),(1124,3557138473),(1125,14905536726140107472942),(1126,47832917008403),(1127,34088551653395),(1128,855785096552431751),(1130,572019281391763503),(1131,75319768064036),(1132,37480611536681379444654146),(1133,139104999669869),(1134,9335178504565552955440),(1135,936862535100989575),(1136,1139547059999326328),(1137,16980263117),(1138,1117015317564457080),(1139,572019281996062790),(1140,69822679752751),(1141,2751668241),(1142,130299712094288),(1143,139104932913377),(1144,7584178256),(1145,14899929271),(1146,17114521783),(1147,563012082607079492),(1148,1044962121103302792),(1149,572025879736918076),(1150,1013431976713912336),(1151,9408979025202297667746),(1152,508963389318750249),(1153,136353871487096),(1154,69827176046639),(1155,7305658333200229924999),(1156,277330608654923736974124138512),(1157,15503966423),(1158,307042983687456032970898808878),(1159,1153061709319749815),(1160,7181475876),(1161,1010193228122421062065237540896),(1162,4501496501875354517541),(1163,572010485164728345),(1164,88859848212345678522023959),(1165,56631627227183),(1166,59380540940324),(1167,463924644199129120),(1168,224305472905220),(1169,178126320082948),(1170,59380540940356),(1171,55531578957860),(1172,9076766462650871070886),(1173,16980418775),(1174,8523702366),(1175,8523595835),(1176,68726725271643),(1177,56631627014151),(1178,9335079391288017813558),(1179,1153060609606778989),(1180,572024229395554336),(1181,1026940575633997924),(1182,69827377455136),(1183,631425591586668726653887955134),(1184,454889953395154949),(1185,2029367050631890780169),(1186,9408695262138332397718),(1187,572024229395554366),(1188,7181475908),(1189,69826370846779),(1190,1819512527466668073),(1191,121510397182038),(1192,981902380337037398),(1193,38085074311363111413989420),(1194,68723436609568),(1195,118211594346631),(1196,9335115471767049961634),(1197,16846127300),(1198,563017029805285453),(1199,1044962121573073032),(1200,69827377741879),(1201,486444289656987689),(1202,121502545199136),(1203,122408425186410819356295234),(1204,1010196855158174857030877593632),(1205,1837537925454864445),(1206,68726725247027),(1207,15089828501747556081668),(1208,70126220933327874010955926),(1209,119860593524848),(1210,68726725247067),(1211,68727060406304),(1212,135254360342735),(1213,12684927029),(1214,139652406370430),(1215,9372085538152712339582),(1216,140204713124072),(1217,139654017458350),(1218,463926291117498400),(1219,1468220762757849127),(1221,56628540227631),(1222,144296838723706290810476723457673614475268),(1223,13429788191944442781740),(1224,7248584771),(1225,98414478770258),(1226,32988368994321),(1227,9408961004756541432034),(1228,8707894651363544858765),(1229,8302034753246746378385),(1230,1107989974287311011),(1231,140204444491960),(1232,563012083211083824),(1233,77380661434355418943291554),(1235,20605326119331164229889256190315462700),(1236,508966138030718993),(1237,62126433706001),(1238,100616589467688),(1239,68727060545581),(1240,136905171460325),(1241,5152306513329557715096040509800598),(1242,1044962121573073092),(1243,14765670469),(1244,14765711556),(1245,1148557009912316094),(1246,15369732306),(1247,563003285842878496),(1248,15369732311),(1249,9224480049372071608498),(1250,563012082606710825),(1251,6509764630),(1252,1130507972356915350),(1253,1013431976714698897),(1254,69825498636355),(1256,1040449725517054102),(1257,55529833930793),(1258,8560320698773868445861),(1259,123709689569415),(1260,1044962121572974728),(1261,1044961021792911528),(1262,262463237744553761983627837444),(1263,129757943210148),(1264,136904097587350),(1265,17181909223),(1266,123153825849411),(1268,8560050433308336906277),(1269,34087612129297),(1270,140752589668512),(1271,140754200355045),(1272,140204444549345),(1273,1153061707440586897),(1274,135254830145734),(1275,1108007568553951367),(1276,16711868551),(1277,130307430326444),(1278,136904097587335),(1279,572025879736934455),(1280,139654017573038),(1281,140754602959068),(1282,6308945987),(1283,1153045214429700177),(1284,140752589652175),(1285,391847256133115929),(1286,77078245444448234050519202),(1287,572013781216305193),(1288,5839020087),(1289,16980304077),(1290,508960090515251217),(1291,1148518522240155798),(1292,311992929976338370547667230786),(1293,15101255815),(1294,1013431976714674336),(1296,9445881507354093682848),(1297,15503909014),(1298,7932955736241568268438),(1299,123709823770784),(1300,69823015346224),(1301,140754468610253),(1302,8117490733720645353617),(1303,123709958095056),(1304,123709957996749),(1305,69822679785494),(1306,572004985123282969),(1307,69826572509251),(1308,136904701313193),(1309,62129789599785),(1310,7674768869354546274440),(1311,140204713124024),(1312,139103322128580),(1313,140204713017569),(1315,1013430876397371487),(1316,1819512527802261548),(1317,1144038015041675390),(1318,1035947774888738918),(1319,1148555359906676919),(1320,119860593524788),(1322,17614319611137471145937248689284505606),(1323,15053034108739421585474),(1324,88859848212345678522023942),(1325,76775312972715938335236246),(1326,119860593524760),(1328,77380661434359820144066734),(1329,423386197889835030),(1330,68726725247029),(1331,15101214925),(1332,15235555533),(1333,122106193763037304974647328),(1334,22542136057873),(1335,67623992074276),(1336,15503908959),(1337,127558718480548),(1338,1135026966690889852),(1339,1139548159443050557),(1340,1139548152262303761),(1341,1153061705090981983),(1342,1004372544080191591),(1343,4686036006804967399511),(1344,572025879535558743),(1345,572024229395619895),(1346,8560320698774741164228),(1347,1819512527668027438),(1349,136904768413865),(1350,163424407381515613988601249796),(1351,4685909891720273322016),(1352,53330340872217),(1353,1040457422433869993),(1354,631425591586668718407550746814),(1355,55529028624425),(1356,130307430121613),(1357,32039854985043497856811012),(1358,55528894382085),(1359,563000534983155748),(1361,55528894382121),(1362,1153045214430232721),(1363,47833453633555),(1364,33539064520742),(1365,47832447000584),(1366,139654017458353),(1367,423386199231766547),(1368,8818579617206003564694),(1370,13503584176538181550119),(1372,563012082741321764),(1373,1153061707239112815),(1374,981897982155816976),(1375,1148557009912447198),(1376,1139548160517742780),(1377,62127776063527),(1378,9445881507354093674656),(1379,32988368936977),(1380,2292162378722577750530310229311524),(1381,69826371084375),(1382,572017629976780822),(1383,3763487110841554223108),(1384,2576128491667288936085707345477676),(1385,9408830384972439847024),(1386,53332622811168),(1387,252559716987521837668862312452),(1388,490925348289396781),(1389,8412679160296561352741),(1391,262460819745340580137078677510),(1392,572017631654699070),(1393,1008926177124515936),(1394,262474421489161483201370275844),(1395,495452587550883862),(1397,572024230469533775),(1398,68723637968928),(1399,9408852879875328360488),(1400,8560329705974398263431),(1401,119687567288493311217205314),(1402,13503521126143398363185),(1403,9408848406517774909536),(1404,572025879736934462),(1405,981897982156013608),(1406,981897982156128310),(1407,129757876101346),(1408,62126098341920),(1409,15503908887),(1410,32040297760945562395926534),(1411,463904850171043881),(1413,891813342875795558),(1414,4686036006804967432240),(1415,123157584470112),(1416,572024230469156911),(1417,14905541237437054664757),(1418,69827176136751),(1419,136904567349432),(1420,572019282331172911),(1421,309519165997544756919495245870),(1422,463901001746030614),(1423,3800421122591875735577),(1424,6752269531131325227032),(1425,10884056434532395089986),(1426,896286152419237989),(1427,17614096554156082120619037040904036358),(1429,122406949266701350246432772),(1430,1071984270166507591),(1431,4827785482278566801817606686490711),(1432,8818579617206003564698),(1433,1148557009912299708),(1434,423386199232012307),(1435,55531914371117),(1437,123709957996704),(1438,1117016417612955768),(1439,572010484828921881),(1440,1148554259388268664),(1441,9445872502353861918882),(1442,76170886956420411942076580),(1443,62129655373872),(1444,140754468741342),(1446,139103322169540),(1447,69826572550191),(1448,68723637919792),(1449,109407715909714),(1450,314468810091766577251578282006),(1451,8560325195776425787526),(1452,53330475089945),(1453,238717171281231877),(1454,2150158273491163044391430960373764),(1455,631424986976103888759909777558),(1456,2576128481994812368921111155761158),(1457,1112516666678870180),(1458,138550747259004),(1459,77379554490089513927573649),(1460,628945781835024859714194620585),(1461,62128917037073),(1462,7674777876553801015432),(1463,314468808947960346194156240900),(1464,62129655521297),(1467,62128917299217),(1468,495452589698260999),(1469,2292174746032384111998074867736582),(1470,1148540514217672758),(1471,9445872513898734010530),(1472,53329065615377),(1473,262463237855265752722788368388),(1475,9445881522746182525040),(1476,572019281996046430),(1478,8302039249149591093288),(1479,1153060609606852813),(1480,9187509942848597123096),(1482,184665178586136583),(1483,127005875118215),(1484,9445872513899271258321),(1485,4685981953712290521136),(1488,1022421581367271574),(1489,15503777954),(1490,574474000446755190729370951762),(1491,139650258886782),(1492,1677901841),(1493,124809201172684),(1494,1153060608063275196),(1496,3959857202),(1497,83021651173429),(1498,6509764616),(1500,3557064723),(1501,75866884406878309532311639),(1502,551275048751903001356574278560723528859673),(1503,4685909895568966672416),(1505,4516054727946639440464956991503511061453619225),(1508,9076653868810755031091),(1509,12282159128),(1510,9076838541688271585446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2511231,get4 s2511231 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2511231 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123421d87471035 0x130c3a08545046e 0x2be27a83b3174a 0x8cc25181c9034d) (w 0x2dc26b89b283bb 0x60c058c0b10a76 0x6a40a680ff0302 0x81452d823704ce)) (q (w 0x2de068811d09ea 0x1b2c07283150c89 0x74426f874703ce 0x183c20940ff823a) (w 0x2da177c0110026 0x88401b80ff0732 0x25404d80730266 0x2da421c40b7823a))) (q (q (w 0x128e556843a8267 0x104c20882dd15a1 0x13240f088191622 0x2b2c45e4645898a) (w 0x169424b8b4f15c2 0x191454e896f0aee 0x1ec03b87210446 0x19143af82608c8b)) (q (w 0x142c2fe464580f6 0x1c26336862d0492 0x142c23584110c3d 0x26cc26b827b1582) (w 0x13240f088190756 0x188c30b86448ebf 0x118a40dc61f0c4e 0x60429d806d09ae)))) (q (q (q (w 0x47427a814d0306 0x197a036c04b0396 0x198c0c0c6670c8a 0x206c03682490cae) (w 0x296c38482370fc6 0x1b608e84f5040a 0x2c60bf817d0161 0x3940f4875f03cd)) (q (w 0x1c2411b80b1029a 0x38c09940b1823a 0x25c01b80b10492 0x8143f18a5b00da) (w 0x1b627a811d0732 0x3fc36588850f89 0x2c627a80e109be 0x195c33181810cd9))) (q (q (w 0x53401b80970466 0x7a413080e50352 0x296c03682370442 0x13d408e82050fc6) (w 0x1f14365406d8162 0x3fe04380b184f6 0x13d407181630265 0x3fc0364133823a)) (q (w 0x2dc06280c70266 0x29c05c406d8b72 0x1f8c053c747034a 0x34411a82330492) (w 0xe643298185023a 0x21c31c40b78b72 0x9242aa879681ff 0x47427a8205046e))))) (q (q (q (q (w 0x2902099c69d0ca6 0x14ec4d9874d05d6 0x4cc26d84df09c2 0x4ce06885b90732) (w 0x8cc12480a70751 0x3440998533046a 0x2dc1cc8653023a 0x2ac047806d01fe)) (q (w 0x29e54387c680db 0x904055c25b0f8d 0x25403b8b2a816f 0x4ce0f28a9d04b6) (w 0x5f6131849504d1 0x1b6047844d00d9 0xad41e2828515f9 0x60619e83f9144e))) (q (q (w 0x13140eb8b111705 0x6160f481e704b6 0x31c01b81810c29 0x113404a8097018a) (w 0x4c20941818732 0x26c26481e10753 0x2dc3e381330afa 0x1914231c24108ce)) (q (w 0x1dc35886a50d6a 0x1256356872100f6 0x13b42b183d11161 0x54c54344ed8a36) (w 0xc4215bc2b702fa 0x26f42698607110a 0x1aec24a840700e6 0x60432a839909da)))) (q (q (q (w 0x12920c0c68b089a 0x12561d982b70642 0xecc1f88ad50d6a 0x1ac43528423122e) (w 0x14ce065809500f6 0x1ab453c82ef0b09 0x181a177c6b50d4a 0x1dc09482ef1112)) (q (w 0x14cc35d851b00f6 0x1aac06580950136 0x23c036868b0302 0x21c024831080db) (w 0x18bc0588181889a 0x1ca429f8635089a 0x241a058c08f00da 0x11340574311808a))) (q (q (w 0x97c3ec4533823a 0x7540f245b98442 0x18d45e584868cab 0x183402581dd090f) (w 0x18d408e862f019a 0x121a0eec44d0c9a 0x1e8413444878442 0x29e4306804b090e)) (q (w 0x18d4323851b023a 0x14cc32681dd089a 0x23c058863d0c6a 0x15ca036c06d0c66) (w 0x1f4566848d165a 0x13b2047c07d02c2 0x271c34980b18732 0x1a8c0b0c65300fa)))))) (q (q (q (q (q (w 0x8fc226808e83bb 0xdc226814e811f 0x3940f88aab0202 0x77403e81d3032e) (w 0x13e40f5820b011e 0x21a42d0408f80da 0x36456b8599068a 0x4409e8175041e)) (q (w 0x7c455587af0322 0x1a940e981971416 0x250c09ec07d03d6 0x53e03e81d3032e) (w 0x1a8c19e8a470f95 0x271c0b086930732 0x184c03e8095018a 0x2aac0a7866f007e))) (q (q (w 0x23e0368423011e 0x256404f8a2d0911 0x27e0e581c902d6 0x1cda0a7ca3500d9) (w 0x2f40b0c66909da 0xe9c47f40bd8732 0x271c37f865d0e06 0x5bc13441cb80fa)) (q (w 0x72a0eec22903d2 0x1b4047814f017a 0x53e4e38692817b 0x1a7c273844b0ec2) (w 0x23c036807d017a 0xe645198160817b 0x271c37f416180fa 0x82424f807d02c2)))) (q (q (q (w 0x23c05e806d03d6 0x824283814e82c3 0x23c34f807d03d6 0x23e03680bd02c2) (w 0x65452e82d30f09 0x151c15183b70772 0x143428e88a90ee6 0x8fc32181eb0d4a)) (q (w 0x2d3c09340bd8202 0x2f4560846b0c8e 0x20403f85930c16 0x1e943268a330fda) (w 0x190c0f586a50846 0x1fe11482230442 0x143428d8a830c99 0x33c04f8150817b))) (q (q (w 0x44c53c860d0096 0x2f43178647089a 0x2f611083a70c7a 0x18c454b81130c7d) (w 0x3943d7807f017a 0x1b40f5820b032e 0x2b5a03fc08f0c66 0x112c10440bd953a)) (q (w 0x139c0f585070ec2 0x2040ca80bc829f 0x108c51987ed119a 0x8fc0e981eb0d4a) (w 0x2a8c31f40818c7e 0x152c5c88080817b 0x18f4094823f0766 0x2e4405e40818c8e))))) (q (q (q (q (w 0x18c411f81d30a96 0xecc31986470102 0x1b403f814f0c7a 0xe9c5bf4081811e) (w 0x74c06d81e4817b 0x19342b0851b0c66 0x23c03f806d0102 0xb44006827480db)) (q (w 0x2f0c15b407f8516 0xecc0658ad5125a 0x32c1d9891707e2 0x23e06582628103) (w 0x2e5206dc0731129 0xd0c484414f80f6 0x200c1ae87690602 0x20320b0c3b306c2))) (q (q (w 0x72e1d3851d0696 0x9a4131823b1299 0xa2e543826883e3 0x293a151c3df157d) (w 0xe8c5284301891a 0xd0c1ae44878722 0x289a299c3b709db 0xd1459a459381a2)) (q (w 0x91408187ce8cd3 0x11ac18f87e48207 0x1842365c5350802 0x192394c1c1038a) (w 0xc3c006474780a2 0x21243de430f85c2 0x1d7e1a583508e9b 0x5642e947978722)))) (q (q (q (w 0x174e2788b7c82b3 0x86a3d0c8c50d15 0x1ef212ac51b04aa 0x1e960e982cf10e6) (w 0x1f6608388211375 0x19e437a82cf0ded 0x3ec20f481b8d26 0x20b61e181ca9043)) (q (w 0x21061c883a315c5 0xb3e31882cf0c7d 0x2aea42bc27506a1 0x1f42b9884f046e) (w 0x21ce19883f690cb 0x2902444c33707ed 0x133c3b0489589b2 0x147445087969163))) (q (q (w 0x14e420b88949143 0x9e220bc3991102 0x2e3c44ac00d05a2 0x22f603f8a4109b2) (w 0xe6429c84171161 0xe640568776882f 0x21941d583609163 0xf5c49d486580fa)) (q (w 0x1b437b48c587be 0x24cc2658a5491a7 0x250e0e887bc91ff 0x1d324a6c1ab04cd) (w 0x14e43a9822108d6 0x18fa3a6c51b01da 0x9044a649598196 0x20861448820929b))))))) (q (q (q (q (q (q (w 0x1a244c4c1b70d45 0xa443e349a58e22 0x12d4036867d0eb6 0x19ec33f86830cde) (w 0x98c134818d0ce6 0x1eac34e49b387e2 0x19c24e7c1c10e16 0xb4c27885cf1492)) (q (w 0xec41d686d10ab2 0x26cc0dd851b0756 0x19cc33f86830d12 0x98c11b8269139e) (w 0x1d4c4d249b38442 0x18cc1678640934b 0x32c4d2846b00da 0x173a167c3a71366))) (q (q (w 0x5f425a89a59596 0x273c341417d84d2 0xfc456a8a8f02fa 0xecc49689cd04d2) (w 0x279e06586309367 0x1eac4ac4a1f9366 0x26cc516c0cb0c66 0xb3e1678221143e)) (q (w 0x12941a180230f91 0x5b45aa84670f0a 0x19c4597812302d6 0x1dcc11b848d0cfa) (w 0x147c2a4854510a6 0x2eb45a784db0a1a 0xe043408a8f0a72 0x19cc1f783f115aa)))) (q (q (q (w 0x48e497867f0c9e 0x1944344883713ce 0x1cca0b5c3530d06 0x2624388416d8ca2) (w 0x12ea28fc5390a36 0x26262fb87850332 0x147e0b583a70a3d 0x287e38581b70d39)) (q (w 0x12942d8859d0231 0x1f241ae8023092a 0x214c2e681198686 0x15243b98259143e) (w 0xe0454785390a1a 0x25341f783f115aa 0x27340b585231366 0x147c1d9892f125a))) (q (q (w 0x152412d8a2c892b 0xe9c1d985390a1a 0xb3c0b5851f092a 0xb3e286893682d7) (w 0x125642984c31089 0x1ad2261c95b0a71 0x2e3c34e8b870f5e 0x5ac11087330a36)) (q (w 0x21160838ae68a3f 0x2b542338a8f1011 0x6d40df826307e2 0x1c7c11083b304d2) (w 0x32c32341b58d06 0x6d628f81b51013 0x155c57d83710b99 0x1ebc241867109e2))))) (q (q (q (q (w 0x8dc1c083210ea6 0x98c1f783f115aa 0x19cc11085230cde 0x209c318451f8cfe) (w 0xeac4878671126f 0x6d40b586890a3e 0x116411d8ade8a3f 0x98c5bc81b10376)) (q (w 0x24dc0408269091e 0xecc33f86730cde 0x20d428f88350c62 0x207a28fc1b50442) (w 0x12ec246855b0ba6 0x1ebc3a9846b0906 0x32c3268633074e 0x8840e08261046e))) (q (q (w 0x225c4c784bc8ba7 0x1254320490f891e 0x28a431a806d041a 0x18c40e085d30766) (w 0x8840da851f0196 0x2eea0dac16b09f2 0x191c0b08073041a 0x14e428687730d6a)) (q (w 0xfbc56a83f10702 0x1a0c38f86d309f2 0x20240da816d0766 0x5b6328868882c3) (w 0xe0425d8a7b07dd 0x146c3b7853908d6 0x168458f88c6892b 0x1a8c0c4871d0452)))) (q (q (q (w 0x19341d38b4300da 0x83c11b84950cda 0x1ed40e0883504ce 0xe9c3ca8538892b) (w 0x5ac0b684950196 0x48a0b6c161036a 0x462091c9e70766 0xc8434085cd112e)) (q (w 0x2b541f8823f0702 0x20d44a6826707de 0x24bc4e681c10a46 0x190208cc3b3125a) (w 0xecc332848f0f32 0x48c1d381190196 0x5ac0da816102da 0x268c3d786aa8233))) (q (q (w 0x11ac34984bb091a 0x88432e87530d9e 0x19e437e87030382 0x225a091c3a70232) (w 0x20820b0c853059e 0x225c235853509ae 0x6dc37a806d0dee 0x70409182350d26)) (q (w 0xe9c08c86790dfa 0x48c32887028247 0x2b2c564416b8232 0x5b62478405020a) (w 0x234a0dac48f1089 0x7040b5846b112e 0xe9c29e86790dfa 0x292208cc1230232)))))) (q (q (q (q (q (w 0x48e13482630376 0x5ae06788910bc9 0x7340238121120d 0x88439e817f0bca) (w 0x19c40b581a904d2 0xd74146807300fa 0xc842e6834306b6 0x2b541f783f1063e)) (q (w 0x1a0c33f86730a46 0x46427c856d0a36 0x2d7a0bfc0cb07c6 0x19c42788253135a) (w 0xeac067806d104e 0x184431880cb02fe 0x15b4341851b14f2 0x7361f1811909f2))) (q (q (w 0x1ef211ac8db1239 0xf44b742cf83aa 0x147e01e809a892b 0x174e248828f0eb5) (w 0x1caa328c2210f55 0x1ed438f4681925a 0x247425288ca8ea7 0x66432c85b101d2)) (q (w 0x14ec011846b0976 0x884107835b06ba 0x173441a82670686 0x18dc291838107d6) (w 0x2a1c16740e98382 0x1f944098ac309f6 0x129623787e4859f 0x1dbe4098191150d)))) (q (q (q (w 0x25bc1f98803065d 0x168c16088d90bb2 0xb5420a47738a3e 0x1c5a16ac3f305b2) (w 0x1eac0368221046a 0x146c0e6869d01da 0xf8c08c84f90ada 0x2b3c4918924846b)) (q (w 0x11ac01180770b86 0x14ec1ad835d12de 0x3a411083431282 0xfc441a838111b2) (w 0x704502852307de 0x2a8c0e881fc81d3 0x40431a84f104a6 0x18cc1068813152e))) (q (q (w 0x1d4c11a80e90196 0x15b428d853f039a 0x3a61f1811909f2 0xbf43ad806d0e2d) (w 0x191c06583f105f2 0x8d6036864083fb 0xc842e983f10196 0xc9c25241fd83fa)) (q (w 0x2b540658647094b 0x3a60e681fd01d2 0x1b4c32380cb0ee5 0x1dbc31941fd8ea6) (w 0x258a3b9c6370b9e 0x1dbc491823108e2 0x168c2e785bf0b5e 0x83c1d683b115e6))))) (q (q (q (q (w 0x16be4e9868c8463 0xfcc3b989410461 0x23640e0883504ce 0x1d4c1d881fd0b5e) (w 0x148c07483ad039a 0xfa416786328463 0x16bc2e782310196 0x7343a9852303fa)) (q (w 0x3a607483ad0762 0xb520fec0ed0d39 0x191c06581fd124e 0x3a60e680e9094a) (w 0x16820fec3b3177d 0x91c2d986950452 0x23641a1835d00fa 0x1b14383852307de))) (q (q (w 0x1a52118c20f0a7e 0x8c41d685cf150e 0x11ac25d81990c7e 0x8843bd873d0642) (w 0x1b14383883504ce 0x256428d870b0382 0x46427c856d039a 0xfca118c0e907c6)) (q (w 0xc9c3f282df12b2 0x734074870b0462 0x39446b82ae81d3 0x7361448113088a) (w 0x1332041c1d70105 0xccc57d4217842e 0x49421d42318672 0xd041438ad2859f)))) (q (q (q (w 0xbe4191835b0c4e 0x226c13442d585ee 0xbd439e804f0442 0x52c4b9807f0906) (w 0x1f435a84f1043e 0x17341b8834306ba 0x1c7c323851b05aa 0x148c341856d0cce)) (q (w 0x3a41f1811909f2 0xfbc1c08a0515aa 0x184216ac3f1063e 0xb54195863102fe) (w 0x161c020417f87e2 0x4d4098801102ea 0xa340e686410852 0x5d401e80168083))) (q (q (w 0x16842ba828102f2 0x1f412385b30b7a 0x12ec0cc804100ee 0xd741ad846b0046) (w 0x88410783430a76 0x1ed441a82670b9a 0x14fc28d817f0382 0xb5419583210ada)) (q (w 0x2b545028381063e 0x13e429183ef07e2 0x3a420583e30232 0x3041298670802f) (w 0x15c04a807300fa 0xeac0e5828715f6 0x1a0c53c8611019e 0xd4c31888370a36)))))))) (q (q (q (q (q (q (q (w 0xcba020c01701d2 0x23642ec83f31702 0x15e38f86d30b46 0x1ad4278814b043d) (w 0xb4c4b9809500fa 0x146c1d381cb00ae 0x148c2b686670c8e 0xec41d583e309f2)) (q (w 0x41c55a4057875a 0x17fc12381310976 0x54c0ba817b0b6e 0x83c4c488bb0b9e) (w 0x12142bc4131864e 0x1ff41af873d00e6 0x1a9432b82710c2e 0x1dec53c813104de))) (q (q (w 0x15b413382210a36 0x15c0e087b5106a 0xecc1d883ad0082 0x13e429180170756) (w 0x3a420583e30232 0x4840438762802f 0x1afc12d8b070c6a 0x6432186370312)) (q (w 0x96c58340419192 0x10410f86350f5e 0x1b4319820d0c82 0xe9c2b6851b0c16) (w 0x46427c86310c5e 0x5c06580e907c6 0x1062478aca802f 0x175454389950571)))) (q (q (q (w 0x162c2c6857f0b42 0x116c22e86b280af 0x4c619988f881d3 0x5e62e78a870245) (w 0x5fe25c82df11b1 0x73603280a5017d 0x109421387e10975 0xe241a1835b099a)) (q (w 0x177c235864712d6 0x8a4543873d0b56 0x2b543d782210446 0x146c29f852307de) (w 0x74c320898b0c86 0xccc5b6427180da 0x6a430680cf0096 0x297432384bf14f2))) (q (q (w 0xfcc46c82d305be 0xa06321851b0a46 0xa04323832702f1 0xeac1d883ad0396) (w 0x190c320898b04e2 0x74c0f586a5002e 0x1f44e3417980da 0x241a0bcc17904e3)) (q (w 0x404039834316a6 0x298c2d588bb0c16 0x88c11485b90f9e 0x12c32387af04b6) (w 0x190c28d86a5002e 0x19044c580cd0c1a 0x32c1d381eb03a6 0x1eba140c06d02f2))))) (q (q (q (q (w 0xa041f486470b72 0x146c0bc80cb074e 0x5fc1f941798c66 0x5e6138817882ff) (w 0x152c1ad84290469 0xecc11f81ed0e82 0x5e613881790c9a 0x40421389931289)) (q (w 0x114c14482ae83db 0x9a40f0891c846b 0x285a140c4b50962 0x13340e882811642) (w 0xa3411a863f080a 0xddc1ae835b00e6 0x183402585cd0686 0x146c3238a790642))) (q (q (w 0x190c31b80170a46 0x1b432081790c6a 0xfbc1f8831f15aa 0x15c04184cc8573) (w 0xd6c12084250046 0xddc3ce8acb06ba 0xfc431b85cd0686 0x24bc5df8ad507de)) (q (w 0xadc24789a48047 0xae43268bbf0046 0x148c036864115aa 0x18cc321863702f2) (w 0x131c1aa842a8047 0x2b0c09f8a5680af 0x99a041c3f30972 0x167c08781b10322)))) (q (q (q (w 0x1062041c0831176 0x114c144831f11da 0x10b431f8403046a 0xa34148808310be) (w 0xec432186370252 0x84041413f875a 0x15c09f835f0862 0x190453c860d0096)) (q (w 0x18dc00b812900da 0x12341d683b10c86 0xeac323851b149e 0xecc32681790c6a) (w 0x4e425d40238046 0x16e439e832708d6 0x88412f82230452 0xd743a7834303ca))) (q (q (w 0x18cc03686410c6e 0x8c1d386470a36 0x13c3a3860a80af 0xf5c1ef8a5d0672) (w 0x94c278851b16be 0x1cc02b40838096 0x5e431a80170106 0x8c066860d018a)) (q (w 0x9740b0405780da 0x1934323856d0f4e 0x13e4036864100ae 0x15e01183a707c6) (w 0x13c41298bcb16bd 0xeac1d9864d0a36 0x8c062806d00ae 0x1ad2011c1790c6a)))))) (q (q (q (q (q (w 0xa14157405782f2 0xf7c0a0814312e6 0x12340e8855f142e 0x13c4202885f099a) (w 0x124301408384a6 0x13340e88764827f 0x8d438584050106 0xdc41bb81ed027e)) (q (w 0xa3414783570b9a 0x1cc129871f063e 0xd0c48f85cc8107 0x20c1ad8143898e) (w 0x281402b871f012a 0xfc41f7851b15aa 0x15e29180170046 0x1ec09482ef0135))) (q (q (w 0xd0c2e6408380ee 0x8d414682b986b6 0x1ac430a804b0106 0x28140bc80170a46) (w 0x29e41f7831f15aa 0x20e01183f10642 0x133216ac11b0621 0xa06202885f0502)) (q (w 0xb5630f82d50bd5 0x124177c04b001d 0x7b414082d5046a 0xd5c12985cd06ee) (w 0xc7c00b8523051a 0x1cc190851b14f2 0xc8456a8a050572 0xfc41f780950106)))) (q (q (q (w 0xa0628d85230046 0x10b4129835703d9 0x118422e845f0856 0x25403980830502) (w 0x15e28d802300ae 0x8cc528809f1479 0xdc45af885107be 0x2b5450285cd019e)) (q (w 0x194c1f78381063e 0x12c1f8832109e2 0x1a7428d8a790c26 0x1a6404a825300e6) (w 0x2462041c68b0a46 0xd6c26383431646 0x2540418235051a 0x29e419086130096))) (q (q (w 0x146c02b86990d3a 0x1b40bc80170252 0xfc418f8ad5140a 0x3cc1d440578046) (w 0x248c23f40838136 0x20c2c085c30bf2 0x4fc11a41ed880a 0x7b418f828d0e16)) (q (w 0x5c04a807b00ee 0x8c50283f115aa 0x1442fe413f8a46 0x2144119878f00ce) (w 0x19b4316804b019e 0x15b42e6837710a6 0x1cec1ad813f0656 0xf8c27c85230286))))) (q (q (q (q (w 0xc7c56a8a05002e 0x1a041f7838107e2 0x15b412c8160827f 0x7f434e817d0f4e) (w 0x15c340813f0d46 0xfc450283e309f2 0x15e1f7838115aa 0x27c03380511615)) (q (w 0x21441468233043e 0x17341a180cf06b6 0xc8419586210096 0x5c291851b0e2e) (w 0xfc418f8ad5140a 0x5e435783ef0702 0x1b402b86610e26 0x2b2c120849c80cf))) (q (q (w 0x2ef42ff85cd0f3a 0x19c38e81fd0102 0x2b5402b87130d2e 0x148c50283f107de) (w 0x246202bc06d0046 0xd644b780110c1e 0x2362033c0950136 0x5fa040c3ad0762)) (q (w 0x19a09fc3ad0762 0x22ec09f40678b3e 0x1c2a0a1c067075a 0x25cc253821f124a) (w 0x1ad43338a4f0396 0x20416982db05be 0xeac0bc85230702 0xb020bec51b00ae)))) (q (q (q (w 0xc6c0e6406780ce 0x94c527804b019e 0x19c19486b50c4e 0x4a40be83f3063e) (w 0xeac0368179002e 0x8c02b83ad0762 0x1ccc38f86d30a36 0xc5a033c0570766)) (q (w 0x114c1448afd0666 0x1ab402580cf0396 0x24940d48a4f0c2a 0xb6c16f82d3097e) (w 0x1b41a983f30102 0x123428d8a790756 0x8c02b80670286 0x148c00b812902f2))) (q (q (w 0x12d42e7828a82fb 0x124c0be81cd864e 0x5c09485230286 0x15c1d683b102f2) (w 0x2520bec0670046 0x117c21581ed86b2 0x8c02b817d08ba 0x18b408a81a682fb)) (q (w 0x6a40e284530b2e 0xb7c49284bf0e22 0xfcc1c0808105b6 0x50c24686bb0cda) (w 0xecc094872b0a46 0x1cac0a18493039a 0x5c094852302fa 0xeb41d883b302f2))))))) (q (q (q (q (q (q (w 0x19e033802300ae 0x94c215851b1131 0x1a9413986df09e2 0x87c04f408184de) (w 0x33c428806b0466 0x50e18f804b074e 0x1a7453c8613027e 0x146c2af848d0636)) (q (w 0x1a6432984f104a6 0x204033868b0d46 0x1b40bc80170a46 0x19e02b83b30756) (w 0x29e4310814302fd 0x157c246831b0e2e 0x1c7427882530a36 0x1abc38986c90cc2))) (q (q (w 0xecc1d883ad00ce 0x148c03680570756 0x1f0200bc179002e 0x4c20a405788a6) (w 0x32c00b40678022 0x4ec10240178046 0x8e26f84d11742 0x20606e80e300ad)) (q (w 0x4fe291886515dd 0x1ddc36582210f65 0x25fa0a1c1c10a36 0x21ac20086cb1456) (w 0x239c34441798732 0x22e20bec6830cf6 0x3b42e9816d091e 0x22e440e416d8fae)))) (q (q (q (w 0x9a402f813682ff 0x176c0bd8177065a 0xb6439285a70bee 0x70456588971476) (w 0x1d3434b405f891e 0x7361cc871d0ac6 0x28820c2c1850339 0x1f94134831f018a)) (q (w 0x158c3bb846b0442 0x6760e083991486 0x158c5cc88b10801 0x9ce1cc826f8a36) (w 0x2e64146834f0555 0x146c2b1813f0fa6 0x1554196413f8732 0x173c2d384670bb6))) (q (q (w 0x12ec25e847108de 0x289c1428b8c8503 0xcf406982ab07f2 0xa3456582810e52) (w 0x4fc344817d091e 0x13e422b867b0ba6 0xe64341867f0ce6 0x4fe31880170cf2)) (q (w 0x5f62b1825510b9 0x107c29d897b0cdd 0x289a12ac4dd09b2 0x2bec394828b81a6) (w 0x9542358483112e 0x26f43cb817d0d12 0x1a0c1cc813f0512 0x4fe00b86790c9e))))) (q (q (q (q (w 0x18f20bec4c908d1 0x194429d4255802e 0x1a4c40d846b0573 0x4fc2b6851b0dea) (w 0xe9c08c84f9002e 0x176c2f1813685ab 0x1c942fb85a702ee 0x2b2c44b84bd05b2)) (q (w 0xd2c40742f9891e 0x52c1438ae30623 0x8cc13480c70c3a 0xc5e28d865d0442) (w 0x197410f814b15ed 0x2834194c4f10a36 0x120c24284bb091a 0x13c418b853b08d6))) (q (q (w 0x5c32e8b1f0d56 0x15b4349851b0382 0x5c37e811909f2 0x4fc12a82d5074e) (w 0x5845038a3a8233 0x7040a1864d091e 0x4fc08c83990c8e 0xcc44eb827685ab)) (q (w 0xdc3cb82b50562 0x3b43f5813704fa 0x11c4237817e84ef 0x225c473885f1596) (w 0x1d4c0e086a30dba 0x5fe2b1835304ee 0x18fc09f81c10232 0x13e422b82d50c8e)))) (q (q (q (w 0x58450384bc85ab 0xac1554161891e 0xe6450f402b856a 0x160c0628a6c862f) (w 0x7040a1816102f2 0x50e1cc8017062e 0x6ac4e782dd1219 0x3b43f58277123a)) (q (w 0x115c09f83530a46 0x1a74385811909f2 0xb540bf814282c3 0x70408c84f908ae) (w 0x1c420bcc13f02c2 0x5840bc86c500be 0xb543a981430ac6 0x46409f80170a46))) (q (q (w 0x58650489728287 0x5840e087b30d95 0x130c29a82210906 0x26f426c82890f2e) (w 0x4fc08c81430732 0x1934321805e82c3 0x5c29186370c8e 0x21c102405f8816)) (q (w 0x180c127812102f3 0x1ad40bfc667043e 0x1e7a0e7c733039e 0x87c5d385fd0242) (w 0x9de26c866d0d76 0x9da16aca3705f1 0x1a8c27c8b1f041a 0x1d4c0e781c105aa)))))) (q (q (q (q (q (w 0x13840b0856300be 0x102c4de84d309b2 0x4fc08c83990286 0x61202fc0170a46) (w 0x3b440981370072 0x1a5c0e08941146a 0x19f438281cd0c82 0x1bdc38b87130d92)) (q (w 0x7fa08cc01700be 0x87c13c824f010e 0x13e451a820d0d5e 0x138426c84d30cc2) (w 0x67438e8399137a 0x19f438b81190c82 0x1a5c02f80170dee 0x75c2ba405f80be))) (q (q (w 0x150408784cd0b32 0x11bc593411988d2 0x2b3209fc4b91586 0xd643d3414386b2) (w 0x50c3d3416191ce 0x28ca0a1c48f11ce 0x9cc326823f02c2 0x19320b0c6470c7e)) (q (w 0xe6411f818584de 0x5bc00a80f4833b 0x88448e892504c2 0xe64521877708d6) (w 0x3d40a1864c81eb 0x191c0b0819d119a 0x17c094810d0c7e 0x61207ac2550c6e)))) (q (q (q (w 0x18ca0a1c2550732 0x90456f8ac901e2 0x190c31b81290476 0x99453b889682c3) (w 0x314069860d038a 0x1e9c28683ab07f2 0x4fc18f81610e92 0x174c42f8acb0522)) (q (w 0xe6431b812911ce 0x4fe24784050c86 0x2b7c27d81bb112d 0x174c42f8acb0522) (w 0x90411d848f11ce 0x18fc09f864682c3 0x95402f80f50286 0x8fc366857281eb))) (q (q (w 0x131452a413f80fa 0x217c3ad85450522 0xd6a0a1c2410476 0x616214836111fe) (w 0x1d6c148872115bd 0x90411d854310be 0x24cc03b89dc833b 0x20643d4849b0f9a)) (q (w 0x206454e854b125e 0xd143e68b6e839b 0x29a0e7c35d0e9e 0x73c03b81ff8afa) (w 0x50c0c2842f0522 0x8ec202813f125a 0x2dc04141438482 0x7320a1c1430002))))) (q (q (q (q (w 0x96c0f24185925a 0x21fa0e6c82703a6 0x2a320e7c34500ee 0x99642f875b0522) (w 0x91c1a18219042d 0x242bb85b50ba2 0x1ec1488360842f 0x2b8c16982168433)) (q (w 0x153c1ef83d7039e 0x13c411b86f90d82 0x2aba0e7c7030d56 0xc041324217868a) (w 0x1c0c36081cf04df 0x73e355840508d2 0x73c055c0ab0105 0x11a42e98219042e))) (q (q (w 0x1b0437c81cd080a 0x4ce0eb8132839f 0x167409980ab04c9 0x217c3ad8291021e) (w 0x73a16ac40508d2 0x123440f855f0756 0x73435584f105aa 0x1c0c28d86f90d82)) (q (w 0x5c0948693046e 0x5c5058692839f 0x1b0410b81fe85ab 0x1b0413742f98df2) (w 0xdec0ac426f8d56 0x1f3426681e50426 0xd1403b81d700e2 0x148c17c83ab04de)))) (q (q (q (w 0x146c37c84050252 0xcb42dc41598e06 0x29c3e3827f0bae 0x56407980830826) (w 0x174c37c86c1080a 0x1bf42aa87030a36 0x9941d5830082b3 0x56400280010432)) (q (w 0x1c0c28d86c10252 0x8cc46e40018d56 0x40c481b10926 0x146c16a865d074e) (w 0x1a4c00b86fd0e06 0x600b86fd039e 0x13320acc1cd01e9 0x76c43483bd06f2))) (q (q (w 0x16ec2b883450cd2 0x249416980150506 0x158c23586d1123a 0xe6420280171486) (w 0x1a8c2e9810d1422 0x146c35140158d3a 0x17c0008159002a 0x4cc053401581ea)) (q (w 0x1cac202846903fe 0x227400e8096821b 0x432099c07b0522 0x9cc39581330156) (w 0x17c000840508d2 0x11ac52140ab81ea 0x1c52086c6df1322 0x5405580170a46))))))))) (q (q (q (q (q (q (q (q (w 0x3d402f8001021a 0x2ae11087c6802b 0x1442858a9900c5 0x1cf404f85fd008a) (w 0x11606a866d0732 0x11411981890155 0x19b4395810d0266 0x11639985550c5a)) (q (w 0x17f408d87091391 0x1aec2aa8045174e 0x450582730e66 0x5600a80f500be) (w 0x400a82730d45 0x24d2000c0f500be 0x1c443bb82210f5e 0x1a5400b86f50732))) (q (q (w 0x2ac29c40018002 0xa0428683a71236 0x239c56585470522 0x15b424781610ba6) (w 0x13e436086f90dfa 0x4fc29f8129002e 0x1c7c0ce8142802b 0x462022c405027e)) (q (w 0x24b414880f306aa 0x584473885f1222 0x101409f8045091e 0x27e51b86d2808b) (w 0x1c2055c71f0155 0x2742be834500ee 0x88c079807183c2 0x29c3e384110b22)))) (q (q (q (w 0x1014055873d08d6 0x23f204ec1330e3e 0x29e48d8267018e 0x2a1c36a859100e1) (w 0x20c13382630446 0x9242858627018e 0x180c08d80871392 0x1ad4333871f080a)) (q (w 0x4fc0538133013a 0xee41d580150732 0x4a40228185076e 0x246c56f4015813e) (w 0x131423087cd0502 0x1d2442f894b0522 0xedc00a848f11ce 0x5c02281850772))) (q (q (w 0x5604f813f0252 0x4a434e869902c1 0x2dea022c09f027e 0xa4423082811236) (w 0x1d24565885f1296 0x1a7424785d311ce 0x4a400b8015008a 0x116200ac09f027e)) (q (w 0x6ec56f843103da 0x123c09f870704d2 0x116120823b0e16 0x12a403483190151) (w 0x7240d38055063e 0x31c12e861f097a 0x8841198115008a 0x1ab432f853f0252))))) (q (q (q (q (w 0x8dc385848f027e 0x26c00880d6808b 0x96412e81bb03d2 0x90439e846b112e) (w 0x17ac08d80871392 0x1c2c383809f008a 0x1bd4068813f0d5a 0x17c07a8001002a)) (q (w 0x187a022c237002e 0x1e9c2aa83ab1106 0x1bd41cc80d1008a 0x1c2c2478b79002e) (w 0x3d4000805f002a 0x3d400080150d2a 0x11dc44b400180be 0x2b7c2cc81bb0b4e))) (q (q (w 0x164c52e4015821e 0x26f43cb84dd0fd2 0x9541cc828908a6 0x15a022c00100be) (w 0x8a02ac9bd09ba 0x114c20c8421161e 0x1a60e68a0a8047 0x120c19481cb15c5)) (q (w 0x94c10f80230296 0x197428d84f10512 0x5c03486ab074e 0x1874025853680e3) (w 0x225c25c81c5063e 0x8c23586fd091e 0xa242298597049e 0x1a435580710e06)))) (q (q (q (w 0x1a4c00b865d074e 0x7545d84023802e 0x22f44588ac480e3 0xe642b182890f2e) (w 0x402f80450046 0x292c0a382b48107 0x26f402a879704ee 0x1a4041828908a6)) (q (w 0x11400080230732 0x13840bf405580be 0x1ad44de84d309b2 0x96448740838732) (w 0x1c42bd81e50bea 0x8a456c8896813b 0x13043a4809d0376 0x1c400a842d0992))) (q (q (w 0x269c5a7409d891e 0xaaa053c1530362 0x23c418f828908a6 0xa3414780a7013a) (w 0x28d4094840b109e 0x2a62478acb16f2 0xd64053892d0139 0x2762478acb051e)) (q (w 0xee4055c2410029 0x130422f8b890e92 0x1c404e84310856 0x123c5bc8acb0152) (w 0x15451a809f0106 0x8c20581290a46 0x156022805f0002 0x209c351856303ed)))))) (q (q (q (q (q (w 0x5c29187150046 0x184c19e82348107 0x2541468037018e 0x5204ec84f012e) (w 0x29c22c892d125e 0x123c565828f06b2 0xee411d80aa802b 0x130422f8b890e92)) (q (w 0x27400a84310856 0x1a742478b791596 0x154041813f013e 0x8c20581290a46) (w 0x6022805f0002 0x9cc37b40158c82 0x438e80170002 0x2dc1d587a88047))) (q (q (w 0x2ea4310850b0af2 0x198438986c9012a 0x118a022c0870032 0x64022864500ee) (w 0x34438b87210c12 0x1b2402f8a350d5e 0x1c1400b86f70e26 0x1a5c00080150046)) (q (w 0x1fa400640158002 0x289c3cb84dd04f2 0x3441448453137a 0x1bdc1cc866100be) (w 0x1b40008015002e 0x561cc81b68003 0x122200bc12502f1 0x3b4488402385d2)))) (q (q (q (w 0x113421e40458e0e 0x2a4c33f4055853a 0x1ba438987070ea6 0x2d34393405f8d62) (w 0x9f4230845b0fba 0x12c3a140839292 0xc7c1958623053a 0x20c37c871f01d2)) (q (w 0x1d4c33f894904fa 0x1a64389805f0dd2 0x20e3ee869880bf 0x43a04ec1110999) (w 0xa4c2e5859f0ea6 0xaf4215842d004a 0x17c22f845d02ae 0x29e1d5854a80bf))) (q (q (w 0x14aa054c08b06cd 0x11ac3ee40ab9636 0xf141c583f8816f 0x3d61e7899a81d3) (w 0x1f52086c50f0fb9 0x26f45cc410f89a2 0xfdc1a5838d0a3a 0x38c2714111871a)) (q (w 0x10cc204411581c2 0x4ce0ec85468233 0x13cc1b284dd0881 0x50e13a8b4c827f) (w 0x52e19d800d05a2 0xc420a9c4cf1185 0x114c21041598726 0x23413a41618512))))) (q (q (q (q (w 0x5fe2a984ac82f3 0x14f429d851b0ad9 0x67611781e2830b 0x245c56a83830581) (w 0x91c28789390766 0x32c2d585a10b66 0x7400f842e834f 0x242200ec9330132)) (q (w 0xd9200fc1af0362 0x12020d7c7c504f2 0x23020e4c5ab0bf2 0x110c20e41cd864e) (w 0x131405b8420839f 0x8ac0f481e501ca 0x37c071843c816f 0x76e32d84f3053a))) (q (q (w 0x7861ec83d314a1 0x222a0f1c0010d21 0x151a0f6c0e301be 0xd2408a41f7847e) (w 0x13942b08a60822b 0x84e1c2852883ff 0xd4208ac51b0229 0x1d741dd42338736)) (q (w 0x9561e489f4848f 0x7b212cc23f1599 0x1ebc30341ed853a 0x9961ed82d084bb) (w 0x243208ac4ef0229 0xe7c50e426f8382 0x9961ea826484e7 0x1f0213bc39710dd)))) (q (q (q (w 0x374423427f889e 0xa0620d848b01c6 0x38411f89290c0d 0xa4611b80df0016) (w 0x38c06e815d0501 0x1e141da86528503 0x198c32b8529070a 0x7b418c890a857b)) (q (w 0xebc23788d883db 0xfc41f984b90bd6 0x193c19580c90102 0x181c18e81b5001e) (w 0xd941b384f700e6 0x12ac317848f04ca 0xbdc14b81ed0c12 0x148c331865702c6))) (q (q (w 0x45433683491426 0x20600580010c0a 0x14744e0856d0da1 0x45404082d10722) (w 0x430283e31426 0x10aa040c00b0db2 0x25d20dac42d130e 0x149c0f241ed8706)) (q (w 0x6b415e4265898a 0x4e425c84bb0642 0x29941c18265107a 0x11ac24582d3076a) (w 0xa2430485e5083e 0x3740ae811300ae 0x204335865701c6 0x15e32f800b0c72))))))) (q (q (q (q (q (q (w 0x11b42f286590ca5 0x2c040866b00ae 0x18e411b87f28273 0x1d43028607144a) (w 0x19c5b8858500ee 0x25404d80730036 0x195c06f80e10196 0x19ac02b846d0c5e)) (q (w 0x4e4094800b0102 0x206227828080af 0x4e607988491539 0x6b607180dd04fd) (w 0x76e224806d03b5 0x6a40e282ef0299 0x37606f80dd0016 0x20d4327845504d2))) (q (q (w 0x194a132c0cb00ae 0x99633582650456 0x8dc11f81ff0cd9 0x115406e427f82c6) (w 0x37602b81c10c9e 0x2d620edc1db00ad 0x76c06e805704fe 0x3745ac427f84ca)) (q (w 0xa44073865a81bb 0x81c33686390bca 0x37411b899d03fe 0x76c13f860709d6) (w 0x195c0b1800b04ca 0x15e31780570cc6 0x140a06ec22b11f5 0x159427281db88aa)))) (q (q (q (w 0x15c32e80dd0cda 0x19ac31c89c50c9e 0xe6c50141ff8016 0x20432f42658aca) (w 0x2b4435408183fe 0x5431c41ff917a 0x6b400585e50bd6 0x15c32e80810ace)) (q (w 0x220401184c2802b 0x81c12e40238732 0x8c1108639002a 0x141c005815d035a) (w 0x15c32e80810ace 0x3840458a16802b 0x13cc02a402381be 0x19ac115825c80ab))) (q (q (w 0x2862040c00b0002 0x14ac1af837308e6 0x1314265874f0a5a 0x1cc29f86630cae) (w 0x13c40708253040a 0x4335822b0102 0x15c00a86d90c72 0x8ac0f2800b01be)) (q (w 0x1b6431c80010cd6 0x2a92040c00b002a 0x197406983810ad2 0x19b43db89ab001e) (w 0x18bc11580570102 0x1b6431c80010cd6 0x181a00ac00b002a 0x8ac00587af0046))))) (q (q (q (q (w 0x5430281150cd6 0x2702011c00b0c72 0x2c00a86050736 0x1982040c0570cba) (w 0x11b425c848f1216 0xc7c1e580810bd6 0x19b402b865d086a 0x8c00580150c0a)) (q (w 0xb4419d83be8103 0xe841a680d1016a 0x28cc2aa8073001e 0x58c3038257047e) (w 0x181402b865d02ce 0x18e4011866d002a 0x18bc00580810cd6 0x15c32e83cb11e6))) (q (q (w 0x2e00580150c0a 0x50a00ac4e906c9 0x2be42fe40238016 0xd9427984ef0c12) (w 0x17cc00582790f8a 0xdaa011c3cb0046 0x15e00582790f8a 0x2b8c040c0cb14b9)) (q (w 0xb0c16382cd0046 0x8fc2fe40238016 0x2d627b84ef0c0e 0x8fc303808b06d5) (w 0x2c13c87c50bfa 0x2b8a06fc023016a 0x2d406f808104aa 0xb1c3e282cd0046)))) (q (q (q (w 0x2602011c00b0586 0xf740d7408188aa 0x2b8a05ac00b09de 0xeac1e5854b104a) (w 0x172417f829281bf 0x252c26085a90856 0x182424787a70e92 0x1e406f836f09e6)) (q (w 0x6ec0d8809500e6 0xb342f0823f04ce 0x9e416182c70f8a 0x17f401183530016) (w 0x22c02b4023816a 0x2974011860709ee 0x2c16182c7059a 0x15e22787d48047))) (q (q (w 0x2a8a05ac39b1379 0x15c2f5846d12da 0xe04161827b0a46 0x2c13a827906a2) (w 0x15c1d385f280af 0x2c13c827506a2 0x2c13c885680af 0x453285f281bf)) (q (w 0xb0c163802312a2 0x7a2070c00b059a 0x50e07281158456 0x24ec070846b083e) (w 0x42f9827b138a 0x1b6406f838104ea 0xb1c011895100ae 0x15e00582cd0586)))))) (q (q (q (q (q (w 0xcfc0648811055d 0x1a40d340e1801e 0x12fc23d818f0fe6 0x12c157831f0972) (w 0x9d413585e101c2 0xed457185e50f8a 0x254400085f308da 0xb3416182c70046)) (q (w 0x1dc2c240698016 0x101404d8095003a 0x2b8c135805d0196 0x1a422686090272) (w 0x17cc23680570bca 0xb1c01189510002 0x1b6400582cd0586 0x6f41d8878480bb))) (q (q (w 0x12fc1f883830366 0x32419584fd08ca 0x1a402e800e80d3 0xed413585e115c6) (w 0xb1c011895108da 0x13e400582cd0586 0xac4025833e801f 0x3c2f5405d8556)) (q (w 0x42f9860b08a6 0x9d402e84550db2 0xb3401189510f8a 0x179400582c3058e) (w 0x18e406f839b00ae 0xd0c498835a801f 0x17654287d480af 0x1a620284691309)))) (q (q (q (w 0x275c06fc00f12e5 0x11c3a340e1866e 0x58e066883e82bb 0xfca0b3c4c10a59) (w 0xa2407e41ad870a 0x1ce41158a9e835f 0x6ce1c080e5074e 0x3f20d7c1af06a1)) (q (w 0xa244ed41bd889e 0x3f607e81af037a 0x1f7a0d7c7370366 0x7045a841b38456) (w 0x65c3c086ba837b 0x1cdc35181af01ca 0x9564ab85fc835f 0x1a8c1a481970d76))) (q (q (w 0x694256425781ca 0x9761d38350834b 0x45607281150d45 0x5ee0bd817304d1) (w 0x1bcc00081150e71 0x59a08ac1af04ae 0x101c0e741678702 0x1fe1ea807e835f)) (q (w 0x1c020e7c4c10a49 0x1a5212bca3f133e 0xcd4528416182c2 0xeac4b0426b8676) (w 0x9ee473869684eb 0x13940f581db0411 0x1a8451f86a10ac2 0x158422784ae84ff))))) (q (q (q (q (w 0x20410442818d42 0x1a842b088af0103 0x138c08c836a8523 0x139414881f503f2) (w 0x158445784af0a36 0x46614083490d42 0x155c1e98a1314a1 0x158427281191376)) (q (w 0x1e343ac41198d42 0x1a842b0853f09f2 0x18e4043894483eb 0xa9c0d0827f0d16) (w 0x207c0fa84e10892 0x13942ab84871302 0x1a2a0fac6a10ac2 0x15843c381f984fe))) (q (q (w 0x1f431942818d42 0x1a2a148c6a10fb2 0x19bc14882a784a6 0xc6425086970502) (w 0x121c0fa81190d22 0x1a8424382a30d42 0x1b3c12581f88233 0x158432981f50232)) (q (w 0x94c2ab41198d42 0x7d62b084e5090e 0x92c4dd85570ed5 0x7d43ac86cf0906) (w 0x13e408c827f0d16 0x1584272853f0ca6 0x3441ce41198d42 0x20d20fac6a10ace)))) (q (q (q (w 0x259433281f98442 0x32c34e83ab0497 0x1a441d9824a84ff 0x1a8c350827f13c2) (w 0x92e065869d0232 0xdf213fc087001d 0x11c02882b3019e 0x2ddc18f86130c72)) (q (w 0x1a4c34e8633102a 0xd24183836a8503 0x99c11b82808523 0x140414886910766) (w 0x1a4c065827f0496 0x13ac319865303ea 0x46435186dd0412 0x92e337869d0382))) (q (q (w 0xa2439f84dd04b9 0x22c148425d889e 0x92c03686910503 0x1a8410484eb0ca6) (w 0x1a743c980228497 0x1e9a011c4e90692 0xecc22c4291847e 0x8dc13f81fa8547)) (q (w 0x1a2c15181010f4e 0xecc24f86970522 0x141c34981190d46 0xa0213fc6a10496) (w 0x1a543d082818ca6 0x9fc34884e9162e 0x127c34b869d0dba 0x464351866f0496)))))))) (q (q (q (q (q (w 0x1a4c36e85ee8497 0x8c348806d03ea 0x1a8412587810d16 0x1a2a011c1190d46) (w 0x100c20c4119847e 0xa7413d41f58512 0x123443a424b851a 0x9fe1d2835084f7)) (q (w 0x29420f0c1e10ea9 0xfca155c33110b2 0xccc3498613019a 0xe0418f8a510662) (w 0xfca157c39305c6 0x2cc42af42bd8196 0xa9e03e82a6858f 0x582166c4e913e9))) (q (q (w 0x1baa0b0c46b08da 0xcf434a861308da 0xb46157831f137a 0xb561ea83db14a1) (w 0x8c34f892b03c5 0x2a40f142e98a46 0x2a629180230d3e 0x1cc05482590d15)) (q (w 0x8c34f81e306ce 0x78c12583ab0a46 0x8c34f82e90d2a 0x13dc14040a98a46) (w 0x148c011869f03c6 0x92c2ae868a8497 0x2c0c3e540a98152 0x1a2c0f180a90dba)))) (q (q (q (w 0x92e29180230d3e 0x2a436e829d06cd 0x148c011869f03c6 0x4fa12cc24b0756) (w 0x96403981f30202 0x1a2c11f824b0756 0x2a436e829d091a 0x148c011869f03c6)) (q (w 0x2a451186dc827f 0x148c011869f03c6 0x1a7c0f1813f0116 0x242a054c5230046) (w 0x2a4351813f87ba 0x148c011869f03c6 0x158c19e89f283e7 0x96640286328497))) (q (q (w 0x964065824b0d25 0x2a435181c50c26 0x92c30942598c66 0x92e06580c70d26) (w 0x1a41078b370b61 0x964125826704d2 0x7cc34b84050c66 0x148c17486950d32)) (q (w 0x7820f9c0a90d46 0x1a7c0f183491426 0x1a8c0f985230046 0x2bc2054c69d0152) (w 0xfea0f0c407088e 0x27420f9c3ff055e 0xa1413f424b854a 0xa7c1b382d504b3))))) (q (q (q (q (w 0xa0631c80890692 0xa7e16689fd0f89 0x1e8a044c0890495 0x152443a81990a2e) (w 0xe4c40642a58a1e 0xb5611f808e859b 0x156410d81a30fa1 0x2a4350421b8a36)) (q (w 0xbbe247813285d3 0x205a0bcc1791445 0x6ba17cc407088e 0x5040a3843d0552) (w 0xaa62738407089e 0x6763fd84c50339 0xc4604d8011032d 0xbd20aec33902b9))) (q (q (w 0x4c14143179332 0x289c1e28a748507 0x3541cd8aa4863b 0xcbe00086da8653) (w 0xcfe27a82a11095 0x180a005c00b0ccd 0x6ec4a94345801e 0x13d400b41bb8362)) (q (w 0x101c27a8bcc802f 0xd141508345024a 0xbb41738316869f 0x9fa176c2f105e6) (w 0xe4c1a8427f89c2 0x8340fd42f18696 0xe2c1cb8afa85e7 0x1a7447b86a086ab)))) (q (q (q (w 0x158c10d43578d2a 0x2bd4474836286d7 0x80c0cc887486c7 0xdce1cc884086df) (w 0x22220bfc1a302fd 0x159c20b41a3872e 0xb361a582cc86ef 0x52a1bcc3911141)) (q (w 0x116c0e4414b866a 0xaae19b82aa8393 0x7a19ac0cf0af1 0xa9200fc1b902ae) (w 0x116c0414157925a 0x6e618e83f88107 0x8bc1f081770fbd 0x84410781ee854b))) (q (q (w 0x576027815c83df 0x2cec139833d1579 0xe6c513815907a2 0x1aec47386ac8423) (w 0x100443c814a84e7 0xefa18ec0d50742 0x1b9c1d080d50296 0x4373834d0002)) (w 0x52e18e85670e32 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(4,1805979735667294212),(5,163),(6,119860593524871),(7,1097841),(10,1121518367436062918),(11,1040435979809603719),(14,3800484196624749502471),(15,2271892346101135253292024943034417),(17,16711122996),(21,127557309071495),(32,572019281995980887),(34,125351506649129),(42,1040455773166313638),(43,563009333156831302),(46,9298203974172413665476),(47,7181353014),(51,59380405968901),(52,56631627210784),(54,16980435031),(56,483381),(63,1031446924644434117),(64,1148557009912012982),(65,8389607531),(68,127008023134343),(71,53330475188249),(78,120897083408419149878542354),(79,8523669571),(83,122604070223934),(84,2072628),(85,2535603291981519605144082547425326),(87,70126220757660545743331415),(88,1148557008704381090),(89,8191286718314249896081),(90,15369773266),(91,1044961020785696821),(94,1153060609606402210),(107,262463237818372264577114095620),(108,10847144907794660253702),(109,828762940978290711),(110,572025879736918069),(111,119860593524870),(112,123709689569486),(115,2576145826152753919770855920181273),(116,123709756670112),(122,1013430876330262673),(123,10773348928149529100292),(125,11544101029),(126,136903962984613),(127,12282159156),(129,571987392802971689),(132,463893304023654407),(134,69827377856565),(135,9298271529816292950212),(136,1153060607929073883),(137,15504023716),(138,17047003262),(139,7305698876042572267655),(140,100064081469492),(145,14905478176593353826336),(147,262474118076930293647676858374),(149,279256165937225769),(151,62568921720526574835605640),(152,1044962121035686024),(153,572017632728301606),(156,59380406329349),(158,3763527634444456624153),(159,17114652887),(161,11073986613),(162,11073454133),(164,70126110045675856715890824),(165,9335088452920816050278),(167,391835709717291015),(169,138003139313814),(171,314474552378742799696000467005),(172,2089179),(173,5152323844792412880237849145032840),(174,112710680453255),(176,6235738155979778138164),(177,53330340814865),(178,62126568210473),(179,121504424288316),(180,69823015346208),(181,936845490791784488),(182,2576145825246207129012473715621929),(188,1040449724644516002),(189,7315234848),(190,56629077106735),(191,131406606483647),(192,1144041311227420807),(194,9335169523762027266236),(195,15906668685),(201,30239925592079),(203,3691421732),(206,563012079385419817),(209,140752589668557),(210,139654017433743),(211,170158797699022534937651541083285717614617),(214,563003285104599072),(215,1121523316177797284),(217,68723168157732),(218,12027772588649064611918),(219,9445872497398072647721),(220,76170628661461088227033212),(221,38085332759437676372213809),(222,563012079989465129),(228,37480722248663321169739820),(229,16980361435),(230,508967237811183693),(231,563017580164972605),(236,67627347927078),(237,140754200477865),(238,3557138464),(239,12483739827),(240,1040457422433755271),(241,139102583201844),(246,68726725288027),(247,33539064520726),(248,14905541226988136898592),(249,1153045214564450356),(250,129757943210083),(251,69827176546359),(252,103911432462368),(253,855785096552431766),(254,572010484829118496),(255,77380587539285588706017469),(257,69827377741886),(264,140202833346576),(265,563017030879158349),(267,51682885181459),(268,463922444504342535),(269,77380661434359819607441570),(270,136904701305001),(271,76473782494107423305220258),(280,981899629007347752),(281,15101214916),(282,1031438677166071944),(289,17614218290707897049534109230584750124),(291,262472306053458114634320543810),(292,105015642783906),(293,1040449725516660871),(294,140200551743650),(296,633902378470293655521213210786),(298,1144032516946452606),(299,1148554806526181472),(300,1720525),(302,139104932896936),(306,17114800353),(309,1013429776952729652),(311,307042075775538654741461844009),(312,53332152868889),(313,76775202080543825650565174),(314,122604070346807),(315,140752589529248),(316,14161297542),(317,131400163369054),(319,13758922931),(320,1761332),(321,178125984538633),(323,139103590523025),(325,123709823770769),(328,572019281996005431),(329,1468220762757849094),(330,1468229558850871302),(335,136904097587362),(337,4685981958111478079526),(338,572025875844210733),(339,9408699712952944762903),(340,9187519006127777194121),(341,1040455223410827316),(343,14832771124),(347,14905541230839514701856),(348,76473782525632615192895529),(350,53332488618009),(352,15053020595190753755202),(353,13758644358),(355,631424986976103888759909777562),(357,2150098843603716468584700197396484),(358,16779034843),(359,8781695141206178586759),(360,8301980703998400667700),(362,572010483016982553),(363,563017031214809165),(372,1015860),(374,1031448573240475789),(375,572019281995743270),(376,1794244),(377,9150440845105727586454),(380,1139537714687090857),(384,1148555358832615535),(385,38387453479846891496267846),(386,62128782958640),(387,14430036130),(388,563012082741321796),(391,1076480171736342663),(392,247727118711201797),(393,1108003719927685270),(395,584376917884791654870345613480),(397,16040902799),(404,17181712529),(407,68177841807427),(410,8191178622027722571921),(415,1044962122311065735),(418,134),(419,13503584176538181550126),(422,16980336855),(423,15504023735),(426,1013431426019033128),(427,1135032457000157236),(433,21103766337815877488496731572041818156),(435,122060220711062),(437,77078356160943125211873442),(438,68723436593188),(439,69827377741871),(441,139103053660256),(443,1139547610292166844),(444,1153060608466002139),(446,628941247698974383220416757902),(458,311995045965313444841175523372),(496,69827377856572),(538,15101255888),(539,8389058613),(541,1071984270166769830),(543,68726255394893),(563,1819524075560099884),(564,56631426015279),(572,136348636741672),(574,277331515939669825596911108140),(586,123615875086324775648419849),(591,16711999672),(593,76775349875225580002484390),(598,139654017433774),(603,17614319690372888063741565640026431525),(618,77078171576397250046582904),(630,51683154124822),(638,508960090381033489),(639,47831507476487),(643,139104932864184),(652,15053110685878018850874),(655,22542136057861),(665,69825095983126),(682,62126567923729),(683,9445881522749001294014),(685,1153061708313116862),(699,1787965337157812228),(701,1751958533056086060),(702,1823994134176776196),(703,3318039),(704,1842008532686258180),(706,19948751844240868136501252),(708,3318025),(711,1153060608666992819),(714,3252517),(717,3252519),(719,3350823),(720,1769972931565568044),(721,14352044320389790793794),(722,1783483730447679532),(723,14499618272979467206722),(724,1819512527466643500),(725,1842030525603495980),(728,37480611392548597437677612),(735,3252549),(736,3318085),(739,3252551),(740,3318087),(743,14942340130748496445506),(744,14610298737421724516418),(747,3318097),(751,3318109),(754,11275386920),(755,32040076413534073967444034),(756,8560253110688288637014),(757,15301918820),(759,572017632325853239),(761,16912531580),(765,2271904730338006202848682145497134),(766,17046749310),(770,14362394710),(780,15033483360),(786,572025878461669447),(796,1097780),(810,4027015221),(812,59380406329385),(826,15101255863),(839,454900949786730537),(845,68726724984891),(850,1491011),(851,136904567087273),(863,262463237818372264577114382342),(865,1117012568181407864),(867,8560329705973257527462),(871,1153061709319733421),(872,9445872513899271258316),(876,16644096120),(878,126452360929332),(880,62126567981073),(893,6789226075723526029364),(912,6778429485),(918,70126220825214540153864254),(930,140202162667727),(931,7674566190327542120583),(933,8389492795),(935,51682885394454),(936,34088551882774),(939,1148557009912430812),(941,60480052568134),(943,14765744324),(944,1139547611433074913),(947,127008023134358),(948,572017632124526614),(950,14765670605),(952,14899929223),(954,1153060607929073872),(955,1148557008301686972),(956,1139548159443697773),(958,136905774579798),(959,136904768422071),(960,16711606441),(961,13221265460),(962,262470492037476332793191841836),(964,9408695262688423854230),(965,2150158270771006118243477641109550),(968,1121523315238346888),(969,135254360342663),(971,16980336836),(973,140754200477925),(974,69825498669118),(975,950360688727212182),(978,633901773896041289189075361833),(979,572019281996005438),(981,55529364168745),(982,563012082607030325),(983,4026982453),(984,62126568054816),(987,69827377725500),(988,69822679744544),(989,69822679760934),(990,454896551270432809),(991,62128917020689),(992,127558718603428),(993,68725651243061),(994,13355991174),(995,32040260759361126771572742),(996,572010484829143110),(998,55528894382125),(999,34088551882790),(1002,9298203974172413624516),(1003,454892702644117542),(1005,5172623582532897940802930366758982),(1006,68727664902197),(1007,32989040255012),(1009,1040432131183337622),(1010,62129655382057),(1011,25994340335139282386731012),(1012,1139538264443338957),(1013,463926291520200745),(1014,69822679785510),(1015,76473634834578745536864390),(1016,68723637919776),(1017,563003283896442905),(1018,68723033899040),(1019,563003283292422169),(1020,30240126844950),(1021,68727664943149),(1023,563012079385387040),(1024,508960090515308561),(1026,10133700633),(1027,56628540219439),(1029,1157562001888608368),(1035,9335097462319832473769),(1041,140754200363239),(1043,47832447057945),(1044,9445872501804106473676),(1045,563012079385313297),(1046,140204712927451),(1047,62126433763345),(1048,572010485164728352),(1049,74355727132360018768658485),(1050,62126433837088),(1051,9371909852130196578344),(1052,67624193400865),(1053,563017031214735452),(1057,508940846780121105),(1060,59380406312996),(1062,60480052420678),(1065,572024230469492830),(1066,1121523316177813670),(1067,120960373244038),(1068,127008694296791),(1069,135254360244374),(1072,136905708314808),(1073,9076694401758298259618),(1075,21104030009139818081447655068085469228),(1077,1153045214430617760),(1078,572019281996062758),(1080,1153060607928934560),(1081,1153045214564942031),(1082,69827377872990),(1083,1153045214564933792),(1085,563017031214735420),(1086,136904701681848),(1088,1153060608667295932),(1090,9076843046387410083975),(1091,572025879736934494),(1094,572025879736918108),(1095,1148554809681158351),(1097,572019281995890736),(1098,119860929085644),(1099,572019282331623472),(1103,1134986279256465449),(1105,69827377872958),(1106,4612194978515151822873),(1107,4612194980714644938793),(1108,9261305965378909757502),(1109,12683968544),(1110,563009333827960868),(1113,131407545245744),(1114,91820294275113),(1115,14647012062339038109700),(1116,8523726907),(1117,123314603042287727034376258),(1119,8275537589216073184804686313168962),(1122,1148543264271990884),(1124,3557138473),(1127,34088551653395),(1128,855785096552431751),(1130,572019281391763503),(1132,37480611536681379444654146),(1135,936862535100989575),(1136,1139547059999326328),(1137,16980263117),(1138,1117015317564457080),(1139,572019281996062790),(1140,69822679752751),(1141,2751668241),(1143,139104932913377),(1146,17114521783),(1147,563012082607079492),(1149,572025879736918076),(1152,508963389318750249),(1153,136353871487096),(1154,69827176046639),(1157,15503966423),(1161,1010193228122421062065237540896),(1162,4501496501875354517541),(1163,572010485164728345),(1166,59380540940324),(1167,463924644199129120),(1168,224305472905220),(1169,178126320082948),(1170,59380540940356),(1173,16980418775),(1174,8523702366),(1175,8523595835),(1176,68726725271643),(1180,572024229395554336),(1181,1026940575633997924),(1182,69827377455136),(1183,631425591586668726653887955134),(1184,454889953395154949),(1185,806199862663487529),(1186,9408695262138332397718),(1187,572024229395554366),(1189,69826370846779),(1190,69822142816288),(1191,121510397182038),(1192,981902380337037398),(1193,38085074311363111413989420),(1194,68723436609568),(1195,118211594346631),(1198,563017029805285453),(1199,1044962121573073032),(1203,122408425186410819356295234),(1204,1010196855158174857030877593632),(1207,15089828501747556081668),(1208,70126220933327874010955926),(1211,68727060406304),(1212,135254360342735),(1214,139652406370430),(1216,140204713124072),(1217,139654017458350),(1221,56628540227631),(1222,144296838723706290810476723457673614475268),(1227,9408961004756541432034),(1232,563012083211083824),(1233,77380661434355418943291554),(1236,508966138030718993),(1237,62126433706001),(1238,100616589467688),(1239,68727060545581),(1240,136905171460325),(1242,1044962121573073092),(1243,14765670469),(1244,14765711556),(1246,15369732306),(1247,563003285842878496),(1248,15369732311),(1249,9224480049372071608498),(1250,563012082606710825),(1251,6509764630),(1252,1130507972356915350),(1253,1013431976714698897),(1254,69825498636355),(1258,8560320698773868445861),(1259,123709689569415),(1260,1044962121572974728),(1261,1044961021792911528),(1263,129757943210148),(1264,136904097587350),(1265,17181909223),(1266,123153825849411),(1268,8560050433308336906277),(1269,34087612129297),(1270,140752589668512),(1271,140754200355045),(1272,140204444549345),(1274,135254830145734),(1275,1108007568553951367),(1276,16711868551),(1277,130307430326444),(1279,572025879736934455),(1280,139654017573038),(1285,391847256133115929),(1287,572013781216305193),(1289,16980304077),(1290,508960090515251217),(1291,1148518522240155798),(1293,15101255815),(1297,15503909014),(1299,123709823770784),(1300,69823015346224),(1301,140754468610253),(1303,123709958095056),(1304,123709957996749),(1305,69822679785494),(1306,572004985123282969),(1308,136904701313193),(1311,140204713124024),(1316,1819512527802261548),(1317,1144038015041675390),(1318,1035947774888738918),(1319,1148555359906676919),(1320,119860593524788),(1323,15053034108739421585474),(1324,88859848212345678522023942),(1326,119860593524760),(1330,68726725247029),(1331,15101214925),(1332,15235555533),(1333,122106193763037304974647328),(1335,67623992074276),(1336,15503908959),(1337,127558718480548),(1338,1135026966690889852),(1342,1004372544080191591),(1343,4686036006804967399511),(1344,572025879535558743),(1347,1819512527668027438),(1349,136904768413865),(1352,53330340872217),(1354,631425591586668718407550746814),(1355,55529028624425),(1357,32039854985043497856811012),(1358,55528894382085),(1363,47833453633555),(1364,33539064520742),(1365,47832447000584),(1368,8818579617206003564694),(1370,13503584176538181550119),(1372,563012082741321764),(1379,32988368936977),(1381,69826371084375),(1384,2576128491667288936085707345477676),(1386,53332622811168),(1389,8412679160296561352741),(1391,262460819745340580137078677510),(1393,1008926177124515936),(1394,262474421489161483201370275844),(1397,572024230469533775),(1398,68723637968928),(1400,8560329705974398263431),(1401,119687567288493311217205314),(1402,13503521126143398363185),(1404,572025879736934462),(1405,981897982156013608),(1406,981897982156128310),(1407,129757876101346),(1408,62126098341920),(1410,32040297760945562395926534),(1414,4686036006804967432240),(1416,572024230469156911),(1417,14905541237437054664757),(1418,69827176136751),(1420,572019282331172911),(1421,309519165997544756919495245870),(1422,463901001746030614),(1423,3800421122591875735577),(1426,896286152419237989),(1433,1148557009912299708),(1437,123709957996704),(1438,1117016417612955768),(1439,572010484828921881),(1440,1148554259388268664),(1441,9445872502353861918882),(1442,76170886956420411942076580),(1443,62129655373872),(1444,140754468741342),(1446,139103322169540),(1447,69826572550191),(1448,68723637919792),(1451,8560325195776425787526),(1452,53330475089945),(1453,238717171281231877),(1454,2150158273491163044391430960373764),(1456,2576128481994812368921111155761158),(1457,1112516666678870180),(1458,138550747259004),(1459,77379554490089513927573649),(1461,62128917037073),(1467,62128917299217),(1472,53329065615377),(1473,262463237855265752722788368388),(1479,1153060609606852813),(1483,127005875118215),(1484,9445872513899271258321),(1485,4685981953712290521136),(1488,1022421581367271574),(1489,15503777954),(1493,124809201172684),(1497,83021651173429),(1498,6509764616),(1500,3557064723),(1508,9076653868810755031091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2511231 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x438c85670651 0x29320a5c14b0dce 0xe8443583fb078a 0x1b9c00087190ace) (w 0x4441988a4c863b 0x159c515831d07ea 0xc7637380010e32 0xc741bdc0d10801)) (q (w 0x438c83a10ace 0xe261e5831d8dce 0x8fc357438d9692 0xd9c320808b0aaa) (w 0xd341fc8a4d0616 0x52c31083a101a2 0x158c38e8717063a 0xf04526414b871a))) (q (q (w 0x52e18e814b078e 0xe2451882e11699 0x18920a5c31d0296 0xbec43a42e185fe) (w 0x434342fb85fa 0xd361e28876863b 0x28e439887a70e35 0xa7a1b3c3ab047e)) (q (w 0xe361e483898cd6 0x2a2c35c8a350045 0x95c325873908aa 0x95e378868707c6) (w 0xd9c00a828d0eb5 0x1cc41c68739091e 0x19d435c40158692 0x1c3c51c871b002a)))) (q (q (q (w 0x95c274850908a2 0xf2c1c440158d0e 0x1bc451a86a084af 0x192c10386b904ae) (w 0x1ce200ac687002a 0x82200ac01504ca 0xd9e094825783d6 0xe6c0dc815d0be5)) (q (w 0x23ac31580d3067a 0x8ca00ac0150c96 0x1faa069c28913b6 0xe3c1bf41b984fa) (w 0xe2c4de42338142 0xe6c517437f8696 0x326064862a8713 0x28629080a1058d))) (q (q (w 0xb1e29083d70ab1 0x1ac1eb82e714e9 0x18e09780630182 0x7ac35283111705) (w 0x271c03c86a100d7 0x8fc46782d50e4e 0x4be06587b911d2 0x22a414c800d0fdd)) (q (w 0x14e426784d90a3a 0x22ec2b683f30702 0x169c30082d315ea 0x40406c85990b3e) (w 0x85455488b9128e 0x13e41f1812f0b62 0x5c43ce82210a7e 0x1a944e3807900d6))))) (q (q (q (q (w 0x233c3dc88e903d6 0x108c06582d5047e 0x1e1458d821281b3 0x228c112894706c6) (w 0x1a9421180d90a1e 0x8fc3ce88e903d6 0xb5406587b902e2 0x1e4035869681b3)) (q (w 0x233c3dc88e9138e 0x36406582d5047e 0x1e614d82b280d7 0x36604a84950135) (w 0xeb416088bb0359 0xdba097c9690762 0x22d421c41718766 0x6b622284070226))) (q (q (w 0x123436e82a1059d 0x18e406986951342 0x1e04337869d0382 0x27c435180a90d42) (w 0x143c3fd40d38d3e 0x73c1f5883a8427 0x664141826704c2 0x16ec55a8347026a)) (q (w 0x7b42e785a30bfe 0x704236868d0d32 0x856174843f05fa 0x3bc2888a9b039d) (w 0x11b4456883b0a5e 0x25044b785ca81df 0x18cc00c829506ba 0x18e41ba80571262)))) (q (q (q (w 0x11b434686990bce 0x104202bc1c105d2 0x13042888199096e 0xbf434d887b04c2) (w 0x1f9421f81c11342 0x15c07741cf88da 0x268417e853f042a 0x1a443f2843f0382)) (q (w 0xba42368697027e 0x1a4a02bc68d0d32 0x10fc3c2838306f6 0x1f9458c8381063e) (w 0x84c3a58aeb111a 0x15c35185690a1e 0x148c346869909f2 0x15e0e082e908da))) (q (q (w 0x49421d848d1341 0x127c31c82a10412 0x70417481290892 0x15e02b869f0d2e) (w 0x2cea077c4491369 0x1704491413f867a 0x89411687e50b52 0x124c2368925039e)) (q (w 0x7044a0868d0d32 0x268417480570c66 0x1a420e7c1c105d2 0x73c34a42138502) (w 0x2d6210ac69d089e 0x16ac09742258362 0x8940658aed135e 0x89634c868d0046)))))) (q (q (q (q (q (w 0x4fa116c8270d15 0x184c13286a304ea 0x1a4c11680c5018e 0x8b6011868b044a) (w 0x8c13282030d45 0x1ec433742618756 0x184a116c22d0f02 0x98411680c7027e)) (q (w 0x4fc062822c827f 0x464351413f8c66 0x11543c0811993e2 0x34c08c422d827e) (w 0x1a5409f844f09f2 0x34e116866f039e 0x1a7208cc0d103e5 0x2942069c21301a6))) (q (q (w 0xabc18583390ebe 0xfc15a82b10c26 0x29ca09fc215006e 0x1a4a07ec35101fa) (w 0x4fe09f80d3176a 0x4fa0f9c9770b55 0x4fe34e81cf0f06 0x8940f9c23d03e5)) (q (w 0x11b43a587810d16 0x1a74097813f0cde 0x1a6434680cb0046 0x34c34982810d22) (w 0x89411c81f2842b 0x85434a86a70d16 0x1a7409f866f025e 0x1a44011868d0d32)))) (q (q (q (w 0x34c34980cb0502 0x34e0e7869c8047 0xf82011c0230c65 0x69c1c1815702f6) (w 0x24e410183ef15aa 0x143c065893d02e2 0x1a3434c813f8766 0x1a8c03686a103d6)) (q (w 0x1f544ed8a6682af 0x1a542038289088a 0x604211866f00ae 0x1b40ab869d0d26) (w 0x15e31982130c72 0x113419f84df142d 0x18e40438057023a 0x15c069866e80af))) (q (q (w 0x6b4459841881a7 0x1a740e084450512 0x101c02b866f09ea 0xff202bc0d30d2a) (w 0x1a841cd80d105a2 0x8c34f828103c6 0x1a84287869714fa 0xa040f185690d3a)) (q (w 0x34e29f80230d3e 0x1a4a0abc6dd1501 0x1a84348815701a6 0x8c34f828103c6) (w 0x80c1d5838881a7 0x8c34f81e30d42 0x4fc31941578502 0x1a4434c868d03d6))))) (q (q (q (q (w 0x1a7c14081e30d42 0x15c069413f8046 0x156c0678ab081a7 0x8c195856f0c26) (w 0xaf40c0c69d0d26 0x1a8c12980570152 0x1a3406c41a78d26 0x18cc47a86910196)) (q (w 0x12e20d6c0d30d46 0x123437d813b02c2 0x15642ad84db1392 0x6b4337869d0ade) (w 0x69c1c283e50582 0x1a84278868d0d32 0xec412980230152 0x18cc47a8691075a))) (q (q (w 0x58634980d30d46 0x32c0b0818107e1 0x1a4c31982530152 0x2a606986a300ae) (w 0x184c067815d0c71 0xfc4528869d0656 0x2a41d583df07ae 0x1a8c34986330196)) (q (w 0xdaa054c0ff01a6 0xe6c05441618732 0x10144db88f68303 0x6044de86950d3a) (w 0x2a41d581610d42 0x194c06986a309e2 0x2a20b0c0570d2e 0x13c43ed41818cea)))) (q (q (q (w 0x1cc15384c7034f 0x15c34b836106b6 0x3140638210835b 0xa3415680370136) (w 0x1a8c0b08691035a 0x2a4319818101a6 0x1a54202835682c3 0x584168869c835b)) (q (w 0x2a405a81ad04fa 0x1a5c0c081e30d42 0xf44011869f00ae 0x2a605480d30d46) (w 0x124014820d0f3d 0x3fc05480230c72 0xab41448456816b 0x194c10688630566))) (q (q (w 0x8c02b84e109a6 0xd2c31c89d7016a 0x9f40d640d38152 0xd7c14682ad046a) (w 0x8dc0ab86a3054e 0x275c069811b040a 0xd0427084d30c72 0x1a5c34886330696)) (q (w 0x2a41a481e300ae 0x2d407f80230d3e 0x2d608d863880af 0x3fc09f8a170d45) (w 0x15c34980a909c2 0x83437d40b5816a 0x13841ae8073027e 0x2a41a486910682))))))) (q (q (q (q (q (q (w 0x8c02b8693016a 0x1a8c129893e816b 0x134c05a83ab0766 0xd240f1869109b2) (w 0x1a4c011869f0152 0x25741f6405780ae 0x9c434840a9870a 0x18cc02b868b0502)) (q (w 0x31c41340b58d26 0x15c34586330d22 0x184c0ac826a81a7 0xe22069c0b501a6) (w 0x34c05a80ff87a2 0x2d415580d38d46 0x55e19e80b4827f 0xcc406880a114a1))) (q (q (w 0xf242aa8237066e 0x1a8c06984ef016a 0x55c30986330d3a 0x10d405a413f827e) (w 0x462069c13f01a6 0x8fc2b482030756 0x15c34582e90a46 0x8c069853f016a)) (q (w 0x15e18589508047 0xbfc21540b585ca 0xf0c1e6895081a7 0x4fe03a898c8233) (w 0x160028b05154d 0x24ea0abc0870bd5 0x24ea0b0c3c5079e 0x1ab20c0c3db07aa)))) (q (q (q (w 0x1cc0ab87111466 0x33c05f80b9118a 0x14401180a5009e 0x2cfc37240b98bd6) (w 0x2fe0b081810dea 0x2fc05d80730ea1 0x18fc052804f019e 0x8dc2f580510046)) (q (w 0x924356824d0e22 0x296026865f0172 0x8ca05cc1790561 0x1dc41a240bb878a) (w 0x42c403819a817f 0x42e12281930936 0xab20abc311116d 0xd12019c0330052))) (q (q (w 0x5dc0f4408d811a 0x5de56a88d882c3 0x1b8a0bcc0010dcd 0xe1443341818002) (w 0x11ac08686ba8327 0x205c35c80f90836 0x4360118443080e 0x2bf41a581df1385)) (q (w 0x43444789970a9a 0x3e40d7841b05d6 0x110c20384e702be 0x2d140d740f993de) (w 0x8a086c443080e 0x3a0a1c6b90286 0x57e03686a915e2 0x1ad422184070286))))) (q (q (q (q (w 0x50c0af810c8287 0x1ad407c8443080e 0x3e4104887c81f3 0x253454381f081f3) (w 0x3e20a1c57d021b 0x13143ee40f9869e 0x1b42b386e282bf 0x6b600a87008337)) (q (w 0xada0d7c96f025d 0xf5457e41cf92ce 0x24401b82b3061a 0xa74509890b00e6) (w 0x32c03686a91446 0x874355844b0c6a 0xac40ac830e83bf 0x47c024843b0566))) (q (q (w 0x77c2b58ba3001e 0x1ad4225800b1046 0x37435c41df843a 0x27c42b386bb0046) (w 0x3e4356844b1046 0x3760ef821d0d6a 0xcec20041df8412 0x77e0ef849e83c7)) (q (w 0x1a220afc15f03c9 0x289c00641f184ca 0x137453480d10176 0x1124007833f09ae) (w 0x1a0a05dc1df0736 0x540f9c22b0f56 0x2ec385802311de 0x1d9a05dc0dd01f2)))) (q (q (q (w 0x8461a48203811a 0x1bb403681f30e61 0x3e438580230422 0x192a0f9c1df01ba) (w 0x18fc31d89c500da 0x98c1ca87f48427 0x8ac0f2872103aa 0x1a1c4f1856b0a7e)) (q (w 0x18c433b80cb00da 0x37407c867f0cf6 0x85601181f30176 0x1af44e2806d0db5) (w 0x3a10ec0230d8a 0x23ac3158225972e 0x364097422d80da 0x8c3ff822c825f))) (q (q (w 0x2ee43f3422d8196 0xe401e80cb012a 0x8741168adb176a 0x8c0f980dd01f2) (w 0x854109821503be 0x84401181f301f2 0x88c3de403983be 0x271437841d583aa)) (q (w 0x1b410886e28427 0x19e401189c50e02 0x2ec0f980390dea 0xe607c80dd03be) (w 0x288a05dc0c70fe9 0x1242fe40dd92fa 0x77e150834481f3 0xd1408f84a30299)))))) (q (q (q (q (q (w 0x112408a81df0566 0x2a5c011414d81f2 0x45408987110072 0xe208ac14d0d12) (w 0x139c224850904ae 0x24e03e8092829b 0xe20f9c3ad09d9 0x11cc297421184e2)) (q (w 0xe210ec385042b 0xc3c159422d886e 0x47c119c2b10876 0x91600782a10092) (w 0x3a116c22d0045 0x1b431d83490112 0x224116864a8113 0x29c1b240898c8e))) (q (q (w 0x4044b840a7847e 0x8b651987ed00e6 0xad2124c5610435 0x275c13c424d8672) (w 0xa8444282b084af 0x9ae00587c484c3 0xbe013802f0465 0x2122006c00d01bd)) (q (w 0x3540f140df88e2 0x78e28a824681ab 0x1d5c10d84830231 0x3ea10dc5670cb6) (w 0x4ee18a88550276 0x74c2b087bb0229 0x8ce4f180230072 0x10ec4c1819f0291)))) (q (q (q (w 0xd1402482a10566 0x404224849f0412 0x158401c81eb0466 0x18620a4c40b13c6) (w 0x1bd443e820903c2 0x7ac4f185670336 0x2014125419b8072 0x1b941a4870b001e)) (q (w 0x2240cd80cb00da 0x1e5c4ec89508337 0xa243f482a90276 0x110c203806d0226) (w 0x26c410482f910fa 0xe40f5819b10fa 0x47c1a2413b8292 0x7ac10481df087a))) (q (q (w 0x112427385090072 0x66e27389788293 0xd940cd83d51755 0x67e26e84e7053a) (w 0xa84224827b0875 0x77c08f820883bf 0x77e1d5803903d6 0x153c104811f0875)) (q (w 0xe40f581df022a 0x1124273850913c6 0x2eac26b82cd0542 0xe4c42b41df8292) (w 0x13740718bab03be 0x8ac42140e38292 0x224108861b0196 0x71405d41df8046))))) (q (q (q (q (w 0x8dc0ef861d0177 0xacc098830d0abe 0x15ac250843b0282 0xe401181eb0412) (w 0x142426b813b0112 0x67c4f1844909ce 0x38e0a480e30532 0x22437e82110dd9)) (q (w 0x38e0718149033e 0x6b4098c2110de1 0x2240a4819f01c6 0x52612c80e38276) (w 0x2240a483490261 0x3ba098c13b035a 0x3be14289b905c6 0x15602a81410f21))) (q (q (w 0x9840a0826b0879 0x1124071849f050a 0x32c415413b89ce 0xce4108861b0dda) (w 0x154142813b056a 0x38c22480890046 0x52202ac49f0262 0x93202ac05509ba)) (q (w 0x26ac37e413b8096 0x187404480230456 0x38c22482850276 0x1560a680550262) (w 0xdfc21d815b0959 0xa8408f80490592 0x11244f8800f048a 0x282c37640e380aa)))) (q (q (q (w 0x82408a823f01c6 0xe40f5849f13e2 0x8c02a84490112 0xd240cd800c8073) (w 0xe402a885901de 0x15611581688073 0x1ad2044c8870d75 0x1ccc22a82751516)) (q (w 0x1c12071c01504ca 0x214c35786a711f6 0x143c07183ab0072 0x1dfc35d40ef802a) (w 0x3be22a826501de 0x3bc10380890d5d 0x99407183ab0072 0x8ac0114089802a))) (q (q (w 0x22600a808901c7 0x22400a84370045 0x3be47186d08113 0x134c1cc8115937a) (w 0x159c22a8503099e 0x27fc31a40898112 0x27fc35641318f02 0xe409886408277)) (q (w 0x68c4398a5c8263 0x6b42b383990222 0x191c04483e30262 0x1d7a098c2650c9a) (w 0x115415a8a4b0716 0x159c3ba414184ca 0x1c741f18309035a 0x4420a4c7330072)))))))) (q (q (q (q (q (q (q (w 0xc2400a41118ace 0x1c743998a4b0222 0xa2438881490072 0x994044814104fa) (w 0x1c2a07cc26501f2 0xa7a09dc7050276 0x95c15a41418016 0x526144837f137a)) (q (w 0x1b9a0a6ca350dd9 0x5360a689ff146a 0x21b458689e91571 0x4ec0a686b50d5e) (w 0xd1402481490046 0x4c401c800b0736 0x11540a0878101f2 0x21cc00640f98112))) (q (q (w 0x159c1cc81110346 0xf8c07c81ad0223 0x3c448e40898112 0x7bc2d840f988e2) (w 0x50616288288277 0xf7c059414d8722 0x26f412b83f88167 0xc640bf415b86fe)) (q (w 0x15dc033809a82ff 0x11b40f685d1000a 0x8ac53787dc800b 0x1064072802308d6) (w 0x111420382890226 0xc9c19080050cf6 0x108c33f86730196 0x19ec2038afe800b)))) (q (q (q (w 0x1f0a033c46b08da 0xa144dc819b8702 0x67e343802301c6 0xec308823102d5) (w 0x1d1a0b5c6730aee 0x184308804f019e 0x5ac57983f1063e 0xb4c33f86730352)) (q (w 0xdc03b8019058a 0x26c11580cb04d2 0x18c406585e5012a 0x67c34380230cee) (w 0xc4c1ea8afa809f 0x1861a484e913c2 0x22c33880550045 0xa7a02ac0cb00c2))) (q (q (w 0x154344864f07ba 0x156343804f0c62 0x18606180a30181 0x8dc1298a0b0ce1) (w 0xf7c2f2805b00c2 0x19dc0ac8afb0046 0x7740c98a8080b7 0x8c3f988310476)) (q (w 0x254039805b0d12 0xe433e86730cee 0x1a1c31880550196 0xf6c57d404f809e) (w 0x16e1c183ee80ab 0x1c9a051cb9b04cd 0x5bc53740c38002 0x8a40bd82690fba))))) (q (q (q (q (w 0x101424781b482d7 0x64e043860482f7 0x67e1c983a50019 0x1e2a0d1c44f0a09) (w 0x12ec498820f120a 0x21d445183e115d6 0x1b620efc50f05ae 0xcc407041e1808e)) (q (w 0x7b60788ab881c3 0xd120f7c3490e89 0x28cc09d420f9436 0x3209dc23f04c6) (w 0xd4418584dd0fd2 0xa2417882b50562 0x84454e86e48423 0x74c11586f1074e))) (q (q (w 0x84622a8a8b0d52 0x84610880490c09 0x8ce26889d516c5 0x1bc2122c22b129d) (w 0x113c21085310f86 0x51412283810512 0x3f412282330a06 0x1bc20a2c44f0512)) (q (w 0xd441c0853114ca 0x108426e850308d6 0xa2422787c116c6 0xbc417180568467) (w 0x14240a382b50562 0x15e1198289028a 0xad415880b50831 0x1d7c1a8814709ba)))) (q (q (q (w 0x1424119805701fa 0x1bb202bc0230512 0xae205ac5670426 0x14ea07ec35109b2) (w 0x1a3c0c982211392 0x8dc1d380fd04fa 0x2474080846b04ce 0x2b6c0e082130fae)) (q (w 0x32c10480390dce 0x8c33b80b50dc6 0x142428180570dca 0x1e1202bc6ed0c76) (w 0x220437840b59272 0x1bb207ec2210456 0x6643e74147891e 0x20d43974195832a))) (q (q (w 0x70c44942138d0a 0xccc46f41c38c52 0x91e1cc81808467 0x2252064c0c90c95) (w 0x8ac0af424b8696 0x341438568849b 0x38419480f501fe 0x1bfc314837f0736)) (q (w 0x31432480cb018e 0x143c429871881eb 0x8ce023823284af 0x1cd212cc48f0ed1) (w 0xd4423c83a70ffe 0x3d4397828909ba 0x7840b1862884c3 0x1f5411584530d0a)))))) (q (q (q (q (q (w 0xe941d386ff0e6a 0x58e13082890736 0x83410080930d6d 0x138401380490052) (w 0xd4400786ef09a6 0x1cbc14481631382 0x8c324803701ea 0xa614d86d8804f)) (q (w 0x120c39a822b0425 0xa41254093862e 0x3d44de84dd0126 0xad422982ad0046) (w 0x9c37f837f01c2 0xa637f839b0512 0x255411e89bf0f09 0x94c2ac40939416))) (q (q (w 0x24c35b83ef0756 0x43c26b856f12ee 0x1b5c14484530faa 0x192410a83e30e46) (w 0xa439787350046 0x364160409381ea 0x1c8c10a82f7075a 0x24c34283ef0dae)) (q (w 0xe9417b81ef0dde 0x1cbc07a8649033e 0x8ac1c087350052 0x2fa049c0230e6a) (w 0xe9441886ef11ca 0x1cdc1c0802901ea 0x1b5c09740938126 0x1cbc39a80f50e46)))) (q (q (q (w 0xa404989c10dde 0xd6a049c6850c92 0xec4248828f109a 0x8c05b8734821f) (w 0x24e144809308a6 0xdf44e480ad0a71 0x2d0c08b8059049e 0xf8c013800b0ada)) (q (w 0x46c04983a70052 0x137c3f484d480b3 0x16428d8a17043e 0x1cc03e86b70236) (w 0xe9c1a986490016 0x3d404a84530126 0x1a1202cc6d90c92 0x192407a80590a3e))) (q (q (w 0x94c18d806080b3 0x24ac3774061949e 0x1a1202cc09300b2 0xc7c19987190386) (w 0xac4156844508a6 0x23840f782970e6e 0x9c39782891382 0x3d404a41178126)) (q (w 0x4be039811b8c92 0x1820b1c3b304b1 0x4bc049806d0a36 0x1bbc08d807d0d6e) (w 0x1cda030c649022e 0x1dc2be8061056e 0x1c8c36b811b00f6 0x1bbc397805901ea))))) (q (q (q (q (w 0x1863248023022e 0x1cbc07a87231225 0x1b5c02c82170b02 0x24c03687190432) (w 0x45c37780610756 0xbb208dc6490052 0xbd411a820d1742 0xe8c24183f1063e)) (q (w 0xa3435b8b4104a6 0x7cc1ad807300fa 0xadc39b811b0686 0x9c07a87230512) (w 0x16410b857d0e5e 0x1b438c82190dae 0x1841d580930046 0x192401481170dde))) (q (q (w 0x146c2a88250804f 0x30401683448053 0xf444d6825305e6 0x7443c4402d81a2) (w 0x166106822b03ca 0x1a0a030caf90d05 0x2c6c0ef40c1891e 0x21d456583b90d06)) (q (w 0x90418e86730cfe 0xc7403080c10476 0xb6016867080c3 0x26aa060c39b0515) (w 0x3d618e863101c6 0x19dc06086110d06 0x209c01640c1841e 0x19dc27c80c50c62)))) (q (q (q (w 0xf441fc402d841e 0xb60608355005a 0x19c1d588870cf9 0x1a242b483e107ee) (w 0xd5400084f9005a 0xc74060868301c6 0x1842016c20f0cee 0x1a0c016833d01ea)) (q (w 0x17ea016c20f0cee 0x24bc1c187850ff6 0x19fc170891700c2 0x2a40b88a810ce6) (w 0x143c01686790766 0x142fd4067863a 0x1840fe83f10cfa 0x2a04339867f0196))) (q (q (w 0x143c1d980a902e2 0xd841a1807b063a 0x19e41d980670f92 0x1640114005805a) (w 0x1cc03e867104a6 0x1a2418e84f9012a 0xb433c80050196 0x22c1b440058c62)) (q (w 0x13bc11c867107ba 0xd244fb85e480b3 0x71a030c0050cee 0x2b5445d801f0646) (w 0x1841d5805b07e2 0x1642bd85ab0b5a 0x1fcc134818d02d6 0x13bc11586310196))))))) (q (q (q (q (q (q (w 0x19e4339867f0d12 0x1433b8349005a 0x5cc49e80b4803f 0x2c5413483850706) (w 0x8ac3db87dd0196 0x19e400f80598a1e 0x7e33f8673005a 0x18c2016c3d500a9)) (q (w 0x179200fc023003e 0x238c01680558ee2 0x19dc1a4801f0d0e 0x1f141b24005800a) (w 0x193c4718793005a 0x1434284e90692 0x19e41e58054803f 0x14342801f009e))) (q (q (w 0xee412080aa803f 0x214c45c85470082 0x143c00f86770ce6 0x1a1401c867d091e) (w 0x7c40718683000a 0x52016c0050d0a 0x14342802d0222 0x1562728248805b)) (q (w 0x19dc3388b3f0c61 0xe9c02a8689003e 0x1a140168679009e 0x1d1a030c64f000a) (w 0x33c1188335009a 0x26b45bb8611008e 0x1a0c00788370396 0xe9c02a801f00c2)))) (q (q (q (w 0x193c0168679009e 0x1a12016c0050d0a 0x19f2026c00504ba 0xb41d580390522) (w 0x18633880050d0a 0x1843448209147d 0x2d82030c0050d0a 0x3e4151854b1172)) (q (w 0x26b41024067891e 0x1b444fd812104fe 0xa43ab86cf017a 0x19c344851b0ac2) (w 0x19fc1d3800f0032 0x19f400f86770c9e 0x19ec01683ab0072 0x18427581eb009a))) (q (q (w 0x7e01180050d0a 0x14342856706f5 0x159c0a680e10732 0x1a14026801f0cf2) (w 0xb200fc683000a 0x1a14027867907a2 0x1a0a014c01f000a 0x19f40148689110e)) (q (w 0x1a1c01683ab0072 0x160028685003e 0x235200fc02515bd 0x5bc3ef40258482) (w 0x13042e281b48053 0xb64a585470b42 0x136482818b03b1 0x1d42027c49b1145))))) (q (q (q (q (w 0x2d9a010c7cf0042 0x840934061879e 0x2a62c0892080cf 0x104c208801308de) (w 0x2ae28f81428027 0x2d632387ff0c95 0x191c37e87f70e61 0x22e41208ad08183)) (q (w 0x123c57c888705ae 0xc0a071c50f0ff6 0x3d617d84990772 0xe437382ef0dd9) (w 0x4240554111847e 0x8dc0c981fa822f 0x7043eb810104ce 0x1437280230196))) (q (q (w 0x13ac430863b0dda 0x11ac455853c8237 0x2b6c280891d074e 0x7040a280570dca) (w 0x1bb431d80cb000a 0x8c27580390dce 0x225c37940578236 0x70401c86e70436)) (q (w 0xe6427580050dda 0x1b9208dc0570dc6 0x46e002811b0cb2 0x46c23580fd1069) (w 0x1b8c2b380050dda 0x1e6a07ec02300ae 0x15c371856709d6 0x50406a800c8237)))) (q (q (q (w 0x186c1d080610236 0x159c07e80c5018e 0x15e31d80570dc6 0x146c37287a50045) (w 0x41c08886f30ac2 0x1aa400280390dce 0x8240d1406180ae 0x44437985610efa)) (q (w 0x1401c86e7020e 0x15e03080570d52 0x155c1638b8f0019 0x1862b084e50a36) (w 0x158427281db00ad 0x4ec10888b681ab 0x5a411182290b4a 0x1ba429181d30216))) (q (q (w 0x32c01c86e70d7a 0x8c31d80890dc6 0x22602b80d50de6 0x35604280030085) (w 0x15c04487810d51 0x2260a8800480af 0x1207ec3b90485 0xb2a083c131114e)) (q (w 0x2b8a085c23d0472 0x78a088c3db07aa 0xd1208dcb5905b2 0x187200bc253002e) (w 0x18f2093c60d0196 0xd12066c0c7019a 0x83c3814087810e 0x4c600086a8825f)))))) (q (q (q (q (q (w 0x4ee1e983d90019 0x64a08cc3c90231 0xf2c08841418116 0x33606681268223) (w 0x572041c4610105 0x2c0ad4127819e 0x51622d847c8287 0x2a6a0a8c0391529)) (q (w 0x2c0a4415b84da 0x1360c7804c8293 0x2c52050c3d70141 0xa3c07a415d8a1e) (w 0x76202801c81eb 0x120b4c4550009 0x114c0024171888e 0x62e226800482e7))) (q (q (w 0x120c7c2070009 0x124002404b8096 0x47e08f80048093 0x3ea002c11d0009) (w 0x4a410640fb8252 0x4a60948208823b 0x106420e818301f5 0x2ae0a780aa81f7)) (q (w 0x53e115814f0d7d 0x4604b801103cd 0x60e1a489570db1 0x2a20c9c0010c95) (w 0x196437a40a99282 0x5a4227802308d6 0x6b44c083a70eae 0x70e236824c8347)))) (q (q (q (w 0x66c1a841c78dfa 0xac115805d09ba 0x71c37a844f0512 0x148c37f8023068a) (w 0x71e0b485088337 0x47e150811f0875 0x2e60c5829d0171 0x7662748b2510b5)) (q (w 0x3ea0c7c18f038d 0x29c35541c789ba 0x89c32a40318062 0xd7c17f835c814f) (w 0x13e120804e83b7 0x2d6a0c7c4eb031d 0x71c1a841df807a 0x320e3c44f0512))) (q (q (w 0x4fa0f0c34d079e 0x55c04a41e383ba 0x254a0abc1eb0d4a 0x5f605381e502fa) (w 0x101400e829314b1 0x55e0ab85a4803b 0x61625d846b0309 0xcb2096c12d032d)) (q (w 0x4641ff41ef968e 0x158c416887101c2 0x7c609383448233 0x2840f9c0b3001a) (w 0x1ae2043c08709e2 0x6ac0a740a184a6 0xc1c4fa414f82d6 0x2c2778a130276))))) (q (q (q (q (w 0x262c0f189c68357 0x1ebc11180cb03a6 0xc1a0f1c0cb0622 0xd2427783650016) (w 0xbc16141fb87ba 0xbe005829d1446 0x118422e81f700bd 0x151441c854a840f)) (q (w 0x4ac0108b828413 0x1cda081c103047e 0x2ecc0a9412b8356 0x60c07783070d6e) (w 0x15b40058349004e 0xe04095c12b0a7e 0x27e41a2415387c6 0x106a0a9c1530307))) (q (q (w 0x95c39b417182e2 0x240c1d583dd1446 0x54c39a872f017e 0xa1409d856a82a7) (w 0x6ae27481690a06 0x1fa0a9c18302a5 0x6e41a8407f87b6 0x15845c7813a8373)) (q (w 0x3bc005851b00aa 0x1561a4851b0ac2 0x1bda077c20f0de9 0x1fc37a413b8296) (w 0x7640468030841b 0x3bc38186fd091e 0xd1402a807f041e 0x13a41a4829f1372)))) (q (q (q (w 0xe0400580390276 0x1fac106403182a6 0xe41e5827d0dee 0x15600589b9053e) (w 0x26e402a83cb0355 0xe04018800b053e 0x83c37f403182a6 0x4aa018c1530062)) (q (w 0x1eb439a4055874e 0xc4013870d00aa 0x255c1a240318e5e 0x2c4d140558692) (w 0x236005821e80ff 0x2f2058c00b0161 0x2c05c40bd8016 0x60c10780308017))) (q (q (w 0xb7c16d840e8063 0xa3c47340b991b2 0x101402080b881df 0x24c47d870c8173) (w 0x24e39b822b0a46 0x34459d81cb01c1 0x152c1d583b30dfe 0x1c8c36b85cf08ce)) (q (w 0x1c34077848f01f2 0xc43778737004e 0xcf459e89ca8257 0xe644d581538c52) (w 0xb4c32481cd0dfe 0x2d820c1c0270e1a 0x2474216826701da 0x3e420280c7038a))))))))) (q (q (q (q (q (q (q (q (w 0x3c00c8153091e 0xe9c51a81cd0dfe 0xb4c23781830446 0x1c3432487230256) (w 0x1c6439b848f004e 0x1cd401886ef00da 0x1b438c80410e5e 0x1bbc39b872f0e6a)) (q (w 0x24c397412b8062 0x4e40ad40938256 0x69a095c46d0612 0xeac202807306b2) (w 0x192413886b68273 0x5c20a9c0310dde 0x2e5c1a2415b880e 0x54c3df862902e3))) (q (q (w 0x1bbc03687350456 0x60e38c872f0062 0x1b0a09cc2530271 0x18a406780b303e2) (w 0x23641b8872f142a 0x43c03987230dae 0xfbc01886ef0e5e 0xc0425c40b38196)) (q (w 0xb4c23783271682 0x271c12981390166 0xc437787350a36 0x2ce013870d0e5e) (w 0x2ae407981af138d 0x1b5c013870d0166 0xc4377872f0e46 0x19240a981830196)))) (q (q (q (w 0x38407f40278126 0x1bfc04980b382b2 0x140574027804e 0x2be07681168127) (w 0x3fe00289c902a1 0x140c26784d30229 0x5a44c0864a822f 0x2060408a3e8273)) (q (w 0x54638288fb0e39 0x54e35689ff0e21 0x1bc208bc169022d 0x8cc006405780ae) (w 0x28cc38e41838f2e 0x63c357898100fa 0x1c6c320803902d2 0x14542e741a78072))) (q (q (w 0x3bc05c83ee8357 0x49c0c182890d5a 0xecc3588a150c2a 0x2e606586a5167e) (w 0x2e40c782710d75 0x3c0b48981031e 0x1c0c51a86aa8173 0xc402b89810172)) (q (w 0x2e6013818f02d2 0xad41a884dd00b9 0x9c435c405d8512 0xaa077c1ad031e) (w 0xa241a283f3063e 0x69c05c80ee8057 0x2e6013803100ae 0x18d4326848f0bdd))))) (q (q (q (q (w 0x15c0d38139031e 0xc405c863d004e 0x3be0fc8b328173 0x19209cca6b0f55) (w 0x2e640c38053015a 0x15845998757017a 0x15f409c871d0a36 0xdc01f803d0c42)) (q (w 0x1c4c36481c1026e 0x3b45dc800f0032 0xe9c0e387050196 0xb4c0c140538072) (w 0x1fac2e1827d0506 0xfc01e862d0b02 0x1c440768bb9026e 0xf600c81c10dbe))) (q (q (w 0x71c01e88ab1665 0x32c0e08163001e 0x39a032c053074e 0x39e1d9892d139a) (w 0x48450b403d807a 0x20408a80bd09c2 0x71c01e851b0ac2 0x14c0328073001e)) (q (w 0x9c0188057074e 0x4c09b403d8172 0x1c3c20280ed1772 0x7040078019038e) (w 0x4e01c871b0db6 0x21a029c44f0055 0x9c01c80a1019e 0xfc31580658d72)))) (q (q (q (w 0x1c3c0768b1d026e 0x1ce4009838100a6 0x1c6c06581c102c6 0x9c01880570072) (w 0x1945c0862a8027 0x4c03e80e70e72 0xc40138057007a 0x5b437a40138172)) (q (w 0x7040d181c70e06 0xe437b80570d82 0x9c0d683a70062 0x1902009c0b90026) (w 0x14e013803d8072 0x16fc09b82830fd5 0x2474082846f0b4a 0x3b40ea80f90fae))) (q (q (w 0x7040e3892d0c7e 0x18f41d98027074e 0x9c02b80b900a6 0x18fa029c0130062) (w 0x193459982210f56 0x4c1d38053038e 0x4c32580270172 0x14e0bb83ee8027)) (q (w 0x1bf4138818f0d69 0x4c018805700cb 0x271c37e4081804e 0x2bc38540878026) (w 0x1b4c01c8717038e 0x1cc41d380cb0e3e 0x1c2c4a18204815f 0x2f411080610342)))))) (q (q (q (q (q (w 0x2ccc12986cf00fe 0x2bc399880b0a36 0x204043807300ee 0x1bf413886b509d6) (w 0x15c0098731074e 0x4c3238031004e 0x159c1d081168027 0xddc1bc81fe80af)) (q (w 0x1c42030c5670742 0x11ac0778897036e 0x100406280ad1102 0x1d84030814d01c2) (w 0xe840e0812909d6 0x159c01c83e30276 0x4c00a80570a0e 0x6dc385407f804e))) (q (q (w 0x1ad4275876100c2 0x141c02b836700fe 0x9c00a85670742 0x1241a240138026) (w 0x2d5c14d819e802b 0xa2400a805d0562 0x1e2024c1690072 0x15e093800d0666)) (q (w 0x1aa202ec22b0245 0x1aba030c031086e 0x1ab203cc0cb104e 0x1a942e7805d0256) (w 0xeb411580cb043a 0x3cc5ae405d8762 0x1ab455c810f012a 0x20c02e805b086e)))) (q (q (q (w 0x1a94030821d00f2 0xc4065818f0092 0x8ac29180270072 0x16e009819b0026) (w 0xc402d80650dd9 0x2294009405b804e 0x176009819b00b6 0x71c22783810055)) (q (w 0x1863d5870a8057 0x4c11580270056 0x16c02e86fd0196 0x1eb41f387f08057) (w 0xec41d685cf1492 0x190c31a821d03da 0xf431f822b0c6e 0xac31d818f0c7a))) (q (q (w 0xc400985230092 0x15c007405b804e 0x12e01381690096 0x12c066882f0c19) (w 0x8ac443864d02b2 0x9c015803d00b6 0x8cc066403d8026 0x71c0cf83450ffe)) (q (w 0xf44e2863f0512 0x191c0158013004e 0x8ec00f402b8056 0x3a4025403d8482) (w 0x34405d862d067a 0x8ac01c815113fe 0x148c024816913e2 0x4c013802b0062))))) (q (q (q (q (w 0x21b40f6803c8097 0x1ab435d827315f2 0x27c402586af0d62 0xc40b4818f0092) (w 0xac00985230072 0x2943a3403d804e 0x2ec30f833d008e 0xf40e389c501a2)) (q (w 0xe6c013800f0026 0x27c40a9403d8056 0xc40b4818f0092 0xac08386410a46) (w 0xe401e80130456 0x71c31f4039804e 0xf411581070072 0xac1cd80270026))) (q (q (w 0x191c51a87328073 0x5a40c789f10d6a 0xf40e38060807b 0xe6c01c86ed0456) (w 0x4c01380310056 0x9e0ae86be8027 0x40a015c1790e35 0x6f2018ca3300ea)) (q (w 0x7c216403992a6 0x6c4259801f8856 0x11d4264817d16a2 0x74400b403d83ca) (w 0x234200bc22b03ca 0x20cc0b24047824a 0x12e0a5871a8093 0x15e38e81fb0dcd)))) (q (q (q (w 0x16e35481fb0d75 0x17639c81fb0de1 0xac09e80930d71 0x1bda030c01306a6) (w 0x2a0437c404b8096 0x164355406588ba 0x1c0a03ac0830d4a 0x2d6203cc6e303f6)) (q (w 0x4fa026c04d0482 0x1caa03fc1d31316 0x1c02040c6e903f6 0x4c435c40878002) (w 0x8bc0b0815e8127 0x1ebc0ba8196814b 0x8a40148a28815f 0x7240f784be8053))) (q (q (w 0x4604280108173 0x79a00dc01b0135 0x6c04a40bb922a 0x200419580a28037) (w 0x6c06a40a3838a 0x12e205ec0950136 0x16ac0e481cf117e 0x28c05e40cd9172)) (q (w 0x1ac15b85890afe 0x1fb2051c0130196 0xd1206ac23f00ce 0x186a073c18b023e) (w 0x3be35480e982e2 0x3e6025848d01cd 0x11bc05d83250355 0x1bc25d84bd01ee))))))) (q (q (q (q (q (q (w 0x2140e2803b03ae 0x2542bf8589017a 0x1be2ca801b0136 0xeac05dc90b01dd) (w 0x3e403780c70412 0x1c42d485a501aa 0x55a037c0a30096 0x19c3e740a380e2)) (q (w 0x1c43d780a304b6 0x28e05886e280cf 0x16244a98b6b0179 0x2c606585a90afe) (w 0x35638881fb0dc9 0x2f2077c0710161 0x15fc2c489530dc2 0x3e603380710b52))) (q (q (w 0x3dc00c80030021 0x50410281d1068a 0xe02d84f5000a 0x4654e81411791) (w 0x1cc25d89c90ef1 0x1f1c04b822104be 0xd12021c0c70086 0xc00880430032)) (q (w 0x12340bf831906e6 0x13d402e80e70176 0x3e4063805b000a 0x16242bf859501de) (w 0x15c03885a90b4a 0x2c42001c06f00ce 0x90425e83050236 0x6c45a78497004a)))) (q (q (q (w 0x15b40fd82448023 0x814235858f0a76 0x12ec00284f51392 0x664110805b00e6) (w 0x2a445808095046e 0x13e41f180cb16b2 0x272012c1b10026 0x177419682bb0a32)) (q (w 0x103445b85810012 0x35416c81d3153a 0x12f4072846b02b6 0x233c0cb85550976) (w 0x8f40ca87510042 0x17401281b102aa 0xe6414e86e28013 0x11ac29d818b087a))) (q (q (w 0x272410284bb09be 0x1cc11082370332 0x6c404a826904ce 0x12b2010c00509ea) (w 0x2ec18c80550146 0x62401080c701ce 0x2402d805d004a 0xe001801100ae)) (q (w 0x25c426f87e31401 0x14363808b0876 0x1bb435a818b053a 0x201451140098e2e) (w 0x14fc03580088023 0x544af40098026 0x1bf40c5885901c2 0xc004804b0dda))))) (q (q (q (q (w 0x1bb40fd87328013 0x4606580108043 0xe00180090041 0x1ba40408a710a89) (w 0xc230845d0e26 0x1af400a800a8007 0x32004c6a50d92 0x242c1ed83d5005e)) (q (w 0x4041d5872c8017 0x9611f87ed045a 0xbe203833f0689 0xd2001c0090005) (w 0x54150811f034a 0xd140688a2716ca 0x28d404980050736 0x62c29f8061010e))) (q (q (w 0xd600983530056 0x1612017c18b005d 0xeac0e88a15153a 0x1cc03b80ff128a) (w 0x26c00d80950142 0xd4c0498005065e 0x1cc406583e30026 0x4c049802f0e1e)) (q (w 0x2cc043400586a6 0x1ce409e80050087 0xd4c000802b006a 0x1aba001c0130006) (w 0xd6057800580aa 0xd4005c18b0015 0x3942f440358006 0x8a43e687df0097)))) (q (q (q (w 0xac036818b0006 0x18600981d3006a 0x1aa41148ac701d1 0xac001806100da) (w 0x1bc2030c013006a 0x37c3e64067827a 0xbc387873101e2 0xac03080670126)) (q (w 0xe0098003006a 0xbe0cb80eb0061 0x1a941a9871300ae 0x1a94017403183d6) (w 0x1114022402f83d6 0xc414e8025005e 0xc01880dd0006 0x16002802583f6))) (q (q (w 0x83c00882030d55 0x1601280050692 0x65c37280e50225 0xbc0014011952e) (w 0x14015806d0dd2 0x2e5c30d40258026 0x94354834511d6 0x14015806d0006)) (q (w 0x1b400840258026 0xfc112861a8023 0x1bb405180cb0136 0x1b437980110d52) (w 0x140158003004a 0x4b455540118026 0x2aa012c07d0ff2 0xbe1d980cb042e)))))) (q (q (q (q (q (w 0x11c315823713d5 0x4740498345172e 0xac00184f9146a 0x4c00280110de2) (w 0x3641d88a568063 0x227c50a84fd1352 0x1bc436d862b0192 0x89400180050022)) (q (w 0x4437882710126 0x1cc400980050056 0xc439c80430022 0x4c00280110de2) (w 0x16061805e8007 0xa4131822300fd 0x1a94103823f1466 0x2040f1401183d6))) (q (q (w 0x7ac18886a50022 0x72015c3530196 0x75c07b8405123e 0x166c05e80850076) (w 0x16242bf85c90b2a 0x26c00d85a90b4a 0x32c03881dd012a 0xac1a9801b809a)) (q (w 0xd144ab86ac803b 0xc61a483a71382 0xc01580050039 0x15402d401d8026) (w 0xc1a9802b003a 0x2cfc1888010803b 0x400d80118196 0x4400280030026)))) (q (q (q (w 0x78a008c0030026 0x1ba200dc1eb0d4a 0x23406a40358186 0x32c058818900d2) (w 0x1c40ee86f30a36 0x41d3801b0196 0x24c00086ed0026 0x4400980350036)) (q (w 0x6e2008c003003a 0x761a48031074e 0xc9c190817b0199 0x123c41a84bd0452) (w 0xc608685c90382 0x440018a0f0039 0xbc01886ec803b 0x283c00280cb129a))) (q (q (w 0xcbc35e402f8026 0xc009801d005e 0xd2412a401d8022 0xd4c0fd802b00b6) (w 0x254c0cc81848057 0x99c11082290446 0xe9c37681c1106a 0xac01a801b0002)) (q (w 0x4c06583e309f2 0x460018011003a 0x765098111017d 0x126c08282410265) (w 0x152c26080d28057 0x8fc10381f7005a 0x296424c8292805b 0x16642d485c9003e))))) (q (q (q (q (w 0x4400e401f8b42 0xeec2e385f0803b 0x145421582ff036a 0x9042a3854b0982) (w 0x1c8400f402f8936 0xa40a3802c803f 0x5cc0a44029946a 0x1014038801e805b)) (q (w 0xd1400c802d0dca 0xa401a8399002a 0x4c00080130302 0x64000802e8033) (w 0xc008801d0026 0x7600086ec8033 0xcbc360820f0d79 0x154355401f8026))) (q (q (w 0xb6507820f0053 0x225c25e82d90171 0x7600e81c1091e 0x24409a80db04cd) (w 0x7401f80c7037e 0x232403885a90bae 0xb4049802b000a 0x2a2002c013141e)) (q (w 0x247416e87ab04de 0x3b43f581091772 0x474015801f000a 0xc00884f90032) (w 0x7ec09740058026 0x1ddc05681188033 0x60400082470de6 0x4400280130032)))) (q (q (q (w 0x6c02a86b8800b 0x4600280030e4e 0x7f402980410e61 0xecc39386db0196) (w 0xc00280110de2 0x27b413b81e08023 0x13e406885690033 0x4c380853f003b)) (q (w 0xd12008c0050022 0x18ac067806300a2 0x254c5ac85550352 0x1c439387390142) (w 0x32c04a807303ba 0x11a40b981f4803f 0x12ec5ac870f08d6 0x7c24981b100d2))) (q (q (w 0x1c9c00d80150196 0xc00280110e62 0x7e0598700802b 0x140088739002a) (w 0x1cc06781f2802b 0x5645c080950c56 0x2c7c39c80a10196 0x4402e8003002a)) (q (w 0x4439c801f000a 0x27340044003800a 0x16001808300b2 0xdb4289887b0095) (w 0x42c04c4011844e 0x22401b87f30622 0x2a4407281a902de 0x13e40f581b30416)))))))) (q (q (q (q (q (q (w 0x32c001822b0026 0x23c00881ba802b 0x8ac00586ed1522 0x15c0c580150006) (w 0x2600280090102 0x4f4005c0a712a5 0x20c548816b031a 0x2411580cb0fe6)) (q (w 0x277a002c003000a 0x15435e400982e6 0x20c1f1807500b2 0x6c0c6800b0023) (w 0x1fcc0418a9102d6 0x14001822b0196 0x27340328058802b 0x634005401f87c6))) (q (q (w 0x20c548816b0036 0x7c11580cb0fe6 0x160018005002a 0xa52005c0b30d75) (w 0xd0c299835b00f6 0x561c382bb076e 0x2c4c23985c90bbe 0x20c11587b707c2)) (q (w 0x1c1400b87108037 0x11ac23680e50012 0x8ac005824d03d2 0x1aac0b8861c8013) (w 0x26ac00d80090dee 0x27c07140098456 0x1c401e40178106 0x5c041822b049a)))) (q (q (q (w 0x52004c4370012 0x2942d585cb0bda 0xb7c0ae808300e2 0x5611587b707c2) (w 0x1bf400bc0b30e65 0x1400480150037 0x86406b40158006 0x296200fc2bf076e)) (q (w 0x7c3c28ae5000e 0x13240eb80f30b32 0x7940f485a1028a 0x13c0418071014a) (w 0xf8416f80f5146a 0x6c004822b0f6e 0xc0028009002a 0x14fc291801c800f))) (q (q (w 0xa2004c0030026 0x1400486e3086e 0x1bca00ac0070006 0x5403c820f0166) (w 0x62002c005000e 0x15a40e08269018a 0x148c27c822b0dda 0x1410780130a7e)) (q (w 0x15437140078006 0x1c21b80750022 0x8ac01340078006 0x101c22280fa8023) (w 0x13fc0528010802b 0x1c00489e500ca 0x84003c0050006 0x10b408980568013))))) (q (q (q (q (w 0x6640c884c901ca 0x5940f281e90072 0x294040822b086e 0xc05389c501aa) (w 0x260028009000e 0x5a008c0b30e21 0x4741004017800e 0x2cec1d5835d00e6)) (q (w 0xcc012800b01a2 0x3c26984e10682 0xdfc070839b137a 0x271427c80110512) (w 0x4c0038009000a 0x295a005c0170006 0x1cc2c0874f03b6 0x1240ef84cb03ae))) (q (q (w 0x13fc0af87c303ca 0x53a007c1c10456 0x1b4c37e80c10196 0x2400280030a46) (w 0x4600180830016 0x1b0438184f1001d 0x10dc452811d0d56 0x24003800b09f2)) (q (w 0xc00280110026 0x32002c6470007 0xf6c1ea819f0eda 0xc31d8349017e) (w 0x2621b8634800f 0x70c31f8289016d 0x1c00181930c8e 0x70c31f400b8026)))) (q (q (q (w 0xb5c07e400d82e6 0x123c4438041054a 0x190c31b8af90a1e 0x3e00980030326) (w 0x1c0c9800d0015 0x2e00186470026 0x36001820f0c79 0x271431f82890029)) (q (w 0x460c9800b0c8e 0xc009800d0c76 0x190c31b80e2802b 0x3431d81930c8e) (w 0xc00a86410026 0x24040b38142802f 0x674321895307a2 0x19044e2863f014e))) (q (q (w 0x6f400b864d002a 0x191c05a80c50456 0x18f4000800b0326 0x4c001800d0c76) (w 0x3c059864c8003 0x191c00a86410002 0xc31e800d0c76 0xc00880068003)) (q (w 0x8ac0be400d8026 0x7ac0ce8643037a 0x34320800114fe 0x4c00280070326) (w 0x64c00480030016 0x8c0018013000e 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h32 h44 h52 h58 h59 h64 h74 h78 h79 h96 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u78 (R u74 Z492 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z498 74) 78) 106)
  have u66 := (R u106 (R u78 (R u74 Z503 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z504 74) 78) 106)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2511231 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1391,(R Z2487 u108 108),Z3825⟩,⟨Z532,(R (R Z1733 u36 36) u42 42),Z2778,Z4029⟩,⟨Z936,(R u37 Z1970 37),Z3096,Z4139⟩,⟨(R u85 Z1108 85),Z2329,Z3327,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1500,(R Z2593 u122 122),Z3911⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1801 100),Z2849,(R Z4048 u90 90)⟩,⟨Z979,Z2019,(R u121 Z3143 121),(R Z4155 u120 120)⟩,⟨(R u85 Z1168 85),(R u78 Z2371 78),Z3517,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u32 Z1562 32),Z2646,(R Z3933 u76 76)⟩,⟨(R u79 Z775 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4085⟩,⟨Z1023,Z2064,Z3227,Z1023⟩,⟨(R u32 Z1200 32),Z2409,Z3639,(R u32 Z1200 32)⟩⟩,⟨⟨Z372,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R u121 Z2944 121),Z4102⟩,⟨(R u85 Z1064 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3291,(R u85 Z1064 85)⟩,⟨Z1293,Z2429,Z3694,Z1293⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1441 u76 76) u90 90) u96 96),Z2537,Z3870⟩,⟨(R u79 Z556 79),(R u106 (R u100 Z1752 100) 106),(R Z2802 u120 120),Z4033⟩,⟨Z946,(R Z1983 u167 167),(R (R Z3102 u108 108) u122 122),Z4143⟩,⟨Z1129,(R (R Z2354 u14 14) u42 42),Z3357,Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1511 32),Z2613,Z3915⟩,⟨(R u78 Z705 78),(R u100 Z1848 100),(R Z2853 u120 120),Z4055⟩,⟨Z989,Z2026,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4159⟩,⟨Z1182,(R u78 Z2375 78),Z3524,Z1182⟩⟩,⟨⟨(R u100 Z177 100),(R u79 Z1591 79),(R u100 Z2681 100),(R Z3937 u76 76)⟩,⟨Z795,(R u101 Z1895 101),(R u57 Z2927 57),Z4089⟩,⟨Z1033,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1033⟩,⟨Z1214,Z2414,Z3649,Z1214⟩⟩,⟨⟨Z403,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4012⟩,⟨Z896,(R u101 Z1936 101),(R u121 Z3028 121),Z4127⟩,⟨(R u85 Z1073 85),(R Z2219 u108 108),(R (R Z3312 u96 96) u120 120),(R u85 Z1073 85)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2444,Z3746,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1452 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3900⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z1785,Z2812,(R Z4040 u90 90)⟩,⟨Z959,(R u101 Z1988 101),(R u57 Z3111 57),Z4147⟩,⟨(R u21 Z1140 21),(R u106 Z2361 106),Z3447,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1525 u14 14),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3922 u76 76)⟩,⟨(R u78 Z721 78),(R (R u100 Z1868 100) u108 108),Z2862,Z4059⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z2042 100),Z3198,(R Z4163 u120 120)⟩,⟨(R u32 Z1191 32),Z2387,Z3602,(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z331 79),Z1597,Z2688,(R Z3983 u90 90)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4094⟩,⟨Z1041,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3247,Z1041⟩,⟨Z1235,(R u79 Z2418 79),Z3665,Z1235⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u37 (R u1 Z1677 1) 37),Z2766,Z4018⟩,⟨Z901,(R u101 Z1940 101),(R u121 Z3038 121),Z4131⟩,⟨(R u21 Z1078 21),Z2276,Z3317,(R u21 Z1078 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z88,(R u21 Z1462 21),(R Z2588 u122 122),Z3905⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z1797 100),Z2823,(R Z4044 u90 90)⟩,⟨Z969,(R u101 Z1998 101),Z3129,Z4151⟩,⟨(R u21 Z1144 21),(R u106 Z2367 106),Z3500,(R u21 Z1144 21)⟩⟩,⟨⟨Z149,(R u32 Z1554 32),Z2642,(R Z3927 u76 76)⟩,⟨(R u79 Z771 79),(R u37 Z1875 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4063⟩,⟨Z1016,(R u100 Z2050 100),(R Z3207 u122 122),Z4167⟩,⟨(R u32 Z1196 32),Z2399,Z3613,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1608 32),Z2700,Z3992⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u121 Z2940 121),Z4098⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2188,Z3260,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1248 57),Z2425,Z3689,(R u57 Z1248 57)⟩⟩,⟨⟨Z520,(R u101 (R u65 Z1703 65) 101),Z2770,Z4025⟩,⟨Z922,(R u37 Z1959 37),Z3052,Z4135⟩,⟨(R u21 Z1084 21),(R u37 Z2290 37),Z3322,(R u21 Z1084 21)⟩,⟨Z1373,(R Z2483 u108 108),Z3817,Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1392,Z2488,Z3854⟩,⟨(R Z533 u15 15),(R (R Z1734 u36 36) u42 42),Z2796,(R Z4030 u120 120)⟩,⟨Z941,(R u37 Z1971 37),(R (R Z3099 u108 108) u122 122),Z4140⟩,⟨(R u85 Z1109 85),Z2332,Z3328,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1501 32),Z2594,Z3912⟩,⟨(R u78 (R u74 Z698 74) 78),Z1810,Z2850,(R Z4049 u90 90)⟩,⟨Z980,Z2020,Z3158,Z4156⟩,⟨(R u85 Z1170 85),(R u106 Z2372 106),Z3519,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1566,Z2675,(R Z3934 u76 76)⟩,⟨(R u79 Z776 79),(R u101 Z1890 101),(R u57 Z2924 57),Z4086⟩,⟨Z1024,(R u57 Z2076 57),Z3231,Z1024⟩,⟨Z1201,Z2411,Z3641,Z1201⟩⟩,⟨⟨Z400,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122),Z4124⟩,⟨(R u85 Z1065 85),Z2213,Z3293,(R u85 Z1065 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2435,Z3696,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1443 u76 76) u90 90) u96 96),Z2541,Z3872⟩,⟨(R u79 Z557 79),(R u106 Z1755 106),(R Z2803 u120 120),(R Z4034 u90 90)⟩,⟨Z954,(R u101 Z1985 101),(R (R Z3104 u108 108) u122 122),(R Z4144 u120 120)⟩,⟨(R u21 Z1130 21),(R u106 Z2356 106),Z3424,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1513 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u78 (R u74 Z708 74) 78),(R (R u100 Z1865 100) u108 108),(R Z2854 u120 120),Z4056⟩,⟨Z990,Z2031,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4160⟩,⟨(R u32 Z1187 32),Z2382,Z3525,(R u32 Z1187 32)⟩⟩,⟨⟨(R u100 Z186 100),Z1592,Z2682,(R Z3938 u76 76)⟩,⟨(R u32 Z796 32),(R u101 Z1896 101),(R u57 Z2928 57),Z4090⟩,⟨Z1035,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1035⟩,⟨Z1220,(R u79 Z2415 79),Z3651,Z1220⟩⟩,⟨⟨Z404,Z1659,Z2753,Z4014⟩,⟨Z897,(R u101 Z1937 101),(R u121 Z3029 121),Z4128⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2220 u108 108),(R (R Z3314 u96 96) u120 120),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1341,Z2450,Z3747,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1455 21),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3901 u90 90)⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1787 u36 36),Z2813,(R Z4041 u90 90)⟩,⟨Z962,(R u101 Z1995 101),(R u57 Z3112 57),Z4148⟩,⟨(R u21 Z1141 21),(R u106 (R u78 Z2362 78) 106),Z3488,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1536 78),Z2623,(R (R Z3923 u76 76) u90 90)⟩,⟨(R u79 Z763 79),(R (R u100 Z1869 100) u108 108),Z2863,Z4060⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z2044 100),Z3199,(R Z4164 u120 120)⟩,⟨Z1192,Z2388,Z3608,Z1192⟩⟩,⟨⟨Z332,(R u79 Z1598 79),(R u100 Z2689 100),(R Z3984 u90 90)⟩,⟨(R u79 Z812 79),Z1905,(R u121 Z2937 121),(R Z4095 u120 120)⟩,⟨(R u21 Z1044 21),Z2170,Z3257,(R u21 Z1044 21)⟩,⟨(R u57 Z1239 57),Z2420,Z3666,(R u57 Z1239 57)⟩⟩,⟨⟨Z512,(R u37 (R u1 Z1678 1) 37),Z2767,Z4020⟩,⟨Z903,(R u101 Z1941 101),(R u121 Z3039 121),Z4132⟩,⟨(R u21 Z1080 21),(R u37 Z2278 37),Z3318,(R u21 Z1080 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u85 Z1475 85),(R Z2589 u122 122),Z3908⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u100 Z1798 100),Z2824,(R Z4045 u90 90)⟩,⟨Z970,(R u101 Z2000 101),(R u121 Z3132 121),Z4152⟩,⟨(R Z1154 u151 151),(R u106 (R u78 Z2368 78) 106),Z3501,(R Z1154 u151 151)⟩⟩,⟨⟨Z152,(R u32 Z1557 32),Z2643,(R Z3930 u76 76)⟩,⟨(R u79 Z772 79),(R u37 Z1879 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4064⟩,⟨Z1017,Z2052,(R Z3209 u122 122),Z1017⟩,⟨(R u32 Z1197 32),(R Z2404 u15 15),Z3632,(R u32 Z1197 32)⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1609 32),(R u37 (R u21 Z2710 21) 37),Z3998⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),(R u121 Z2941 121),Z4099⟩,⟨(R u85 Z1060 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3261,(R u85 Z1060 85)⟩,⟨(R u57 Z1251 57),(R u79 Z2426 79),Z3690,(R u57 Z1251 57)⟩⟩,⟨⟨Z521,(R u101 (R u65 Z1704 65) 101),Z2771,Z4026⟩,⟨(R (R Z930 u66 66) u90 90),(R u37 Z1960 37),Z3083,Z4136⟩,⟨(R u21 Z1085 21),(R u37 Z2291 37),Z3323,(R u21 Z1085 21)⟩,⟨Z1388,(R Z2484 u108 108),Z3820,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1393,(R u57 Z2490 57),Z3866⟩,⟨(R Z538 u15 15),(R u106 (R u100 Z1749 100) 106),Z2797,Z4031⟩,⟨Z943,(R u37 Z1972 37),(R Z3100 u122 122),Z4141⟩,⟨(R u85 Z1111 85),Z2343,Z3351,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1504 32),Z2606,Z3913⟩,⟨(R u78 (R u74 Z702 74) 78),Z1811,Z2851,Z4051⟩,⟨Z982,Z2021,Z3167,Z4157⟩,⟨(R u85 Z1171 85),(R u106 (R u78 Z2373 78) 106),Z3521,(R u85 Z1171 85)⟩⟩,⟨⟨Z173,Z1571,(R u100 Z2676 100),(R Z3935 u76 76)⟩,⟨Z777,(R u101 Z1891 101),(R u57 Z2925 57),Z4087⟩,⟨Z1026,(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1026⟩,⟨(R u32 Z1202 32),(R u79 Z2412 79),Z3644,(R u32 Z1202 32)⟩⟩,⟨⟨Z401,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨Z883,(R u101 Z1934 101),(R u121 Z3026 121),Z4125⟩,⟨(R u85 Z1068 85),(R Z2217 u108 108),Z3296,(R u85 Z1068 85)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2437,Z3703,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1446 u76 76) u90 90) u96 96),Z2548,(R Z3895 u76 76)⟩,⟨Z558,Z1765,Z2806,(R Z4036 u90 90)⟩,⟨Z956,(R u101 Z1986 101),Z3105,Z4145⟩,⟨(R u21 Z1131 21),Z2358,Z3427,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1515 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3917⟩,⟨(R u78 (R u74 Z709 74) 78),(R (R u100 Z1866 100) u108 108),(R Z2855 u120 120),Z4057⟩,⟨Z992,(R Z2033 u36 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4161⟩,⟨Z1189,Z2383,Z3545,Z1189⟩⟩,⟨⟨(R u78 Z287 78),(R u79 Z1595 79),(R u100 Z2683 100),(R Z3939 u76 76)⟩,⟨(R u32 Z797 32),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4092⟩,⟨Z1038,(R u121 Z2102 121),Z3239,Z1038⟩,⟨(R (R Z1230 u96 96) u120 120),Z2416,Z3661,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1666 1) 37),Z2764,Z4016⟩,⟨Z898,(R u101 Z1938 101),(R u121 Z3036 121),(R Z4129 u120 120)⟩,⟨Z1076,(R Z2221 u108 108),(R (R Z3315 u96 96) u120 120),Z1076⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3749,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1456 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3902⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1788 u36 36),Z2814,(R Z4042 u90 90)⟩,⟨Z967,(R u101 Z1996 101),(R u57 Z3117 57),Z4149⟩,⟨(R u21 Z1142 21),(R u78 Z2365 78),Z3491,(R u21 Z1142 21)⟩⟩,⟨⟨Z139,(R u78 Z1546 78),Z2640,(R Z3924 u76 76)⟩,⟨(R u79 Z765 79),(R (R u100 Z1870 100) u108 108),Z2869,(R Z4061 u120 120)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2046,(R Z3205 u122 122),Z4165⟩,⟨(R u32 Z1193 32),Z2390,Z3610,(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1599 79),(R u100 Z2693 100),Z3986⟩,⟨(R u78 Z818 78),(R u37 Z1906 37),(R u121 Z2938 121),(R Z4096 u120 120)⟩,⟨(R u21 Z1050 21),Z2181,Z3258,(R u21 Z1050 21)⟩,⟨(R u57 Z1242 57),(R u79 Z2421 79),Z3668,(R u57 Z1242 57)⟩⟩,⟨⟨Z515,(R u101 (R u65 Z1692 65) 101),Z2768,Z4021⟩,⟨Z904,Z1957,(R u121 Z3040 121),Z4133⟩,⟨(R u21 Z1081 21),(R u37 Z2281 37),Z3319,(R u21 Z1081 21)⟩,⟨Z1368,Z2470,Z3810,Z1368⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u85 Z1488 85),(R Z2591 u122 122),Z3909⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1799 100),Z2829,(R (R Z4046 u90 90) u120 120)⟩,⟨Z971,Z2009,(R u121 Z3137 121),Z4153⟩,⟨(R u85 Z1158 85),Z2369,Z3505,(R u85 Z1158 85)⟩⟩,⟨⟨Z155,(R u32 Z1558 32),Z2644,(R Z3931 u76 76)⟩,⟨(R u79 Z773 79),(R u37 Z1880 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4083⟩,⟨Z1021,(R u100 Z2055 100),(R Z3210 u122 122),Z1021⟩,⟨Z1198,(R Z2406 u15 15),Z3633,Z1198⟩⟩,⟨⟨Z353,(R u32 Z1614 32),(R u37 (R u21 Z2716 21) 37),Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),(R u121 Z2942 121),Z4100⟩,⟨(R u85 Z1061 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3262,(R u85 Z1061 85)⟩,⟨(R u121 Z1274 121),(R u79 Z2427 79),Z3691,(R u121 Z1274 121)⟩⟩,⟨⟨Z522,Z1712,Z2776,Z4027⟩,⟨(R (R Z933 u66 66) u90 90),(R u37 Z1961 37),Z3085,(R Z4137 u120 120)⟩,⟨(R u85 Z1105 85),(R u101 Z2317 101),Z3325,(R u85 Z1105 85)⟩,⟨Z1389,Z2485,Z3823,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1429,(R u121 Z2516 121),Z3868⟩,⟨(R u79 Z555 79),(R u100 Z1750 100),Z2799,Z4032⟩,⟨Z945,(R u37 Z1974 37),(R (R Z3101 u108 108) u122 122),Z4142⟩,⟨(R u85 Z1112 85),(R (R Z2351 u14 14) u42 42),Z3353,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1507,Z2610,(R Z3914 u120 120)⟩,⟨(R u78 (R u74 Z703 74) 78),Z1817,Z2852,Z4052⟩,⟨Z985,Z2025,Z3168,Z4158⟩,⟨Z1180,(R u106 (R u78 Z2374 78) 106),Z3522,Z1180⟩⟩,⟨⟨(R u100 Z174 100),(R Z1579 u15 15),Z2677,(R (R Z3936 u76 76) u120 120)⟩,⟨(R u32 Z794 32),(R u101 Z1894 101),(R u57 Z2926 57),Z4088⟩,⟨Z1029,(R Z2086 u42 42),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1029⟩,⟨Z1205,Z2413,Z3645,Z1205⟩⟩,⟨⟨Z402,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),(R Z4010 u120 120)⟩,⟨Z894,(R u101 Z1935 101),(R u121 Z3027 121),Z4126⟩,⟨(R u85 Z1069 85),(R Z2218 u108 108),Z3302,(R u85 Z1069 85)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2439,Z3742,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u21 Z1449 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3899⟩,⟨Z570,Z1782,Z2811,(R Z4037 u90 90)⟩,⟨Z957,(R u101 Z1987 101),(R u57 Z3106 57),Z4146⟩,⟨(R u21 Z1133 21),(R u78 Z2359 78),Z3428,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1518,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3921 u76 76)⟩,⟨(R u78 (R u74 Z714 74) 78),(R u100 Z1867 100),(R Z2856 u120 120),Z4058⟩,⟨Z1001,(R Z2034 u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4162 u120 120)⟩,⟨(R u32 Z1190 32),Z2385,Z3598,(R u32 Z1190 32)⟩⟩,⟨⟨(R u78 Z288 78),(R u79 Z1596 79),(R u100 Z2687 100),Z3982⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1901 101),(R u121 Z2935 121),Z4093⟩,⟨Z1039,(R u106 (R u74 Z2152 74) 106),Z3245,Z1039⟩,⟨(R (R Z1232 u96 96) u120 120),(R u79 Z2417 79),Z3663,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 (R u1 Z1672 1) 37),Z2765,(R Z4017 u90 90)⟩,⟨Z899,(R u101 Z1939 101),(R u121 Z3037 121),Z4130⟩,⟨(R u21 Z1077 21),Z2222,(R (R Z3316 u96 96) u120 120),(R u21 Z1077 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R u21 Z1458 21),Z2579,Z3904⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u100 Z1796 100),Z2815,(R Z4043 u90 90)⟩,⟨Z968,(R u101 Z1997 101),(R u57 Z3118 57),(R Z4150 u120 120)⟩,⟨(R u21 Z1143 21),(R u106 Z2366 106),Z3495,(R u21 Z1143 21)⟩⟩,⟨⟨Z141,Z1553,Z2641,(R Z3926 u76 76)⟩,⟨(R u79 Z766 79),(R u37 Z1874 37),Z2875,Z4062⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z2048 100),(R Z3206 u122 122),Z4166⟩,⟨Z1195,Z2394,Z3612,Z1195⟩⟩,⟨⟨(R u79 Z335 79),(R Z1601 u96 96),(R Z2695 u120 120),Z3991⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),(R u121 Z2939 121),Z4097⟩,⟨(R u21 Z1052 21),Z2185,Z3259,(R u21 Z1052 21)⟩,⟨(R u57 Z1245 57),(R u79 Z2424 79),Z3670,(R u57 Z1245 57)⟩⟩,⟨⟨Z516,(R u101 (R u65 Z1698 65) 101),Z2769,Z4024⟩,⟨Z906,Z1958,(R u121 Z3041 121),Z4134⟩,⟨(R u21 Z1083 21),(R u37 Z2284 37),Z3321,(R u21 Z1083 21)⟩,⟨Z1369,(R Z2482 u108 108),Z3816,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1496,(R Z2592 u122 122),Z3910⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1800 100),Z2832,(R Z4047 u90 90)⟩,⟨Z972,Z2011,(R u121 Z3138 121),(R Z4154 u120 120)⟩,⟨(R u85 Z1159 85),(R u78 Z2370 78),Z3506,(R u85 Z1159 85)⟩⟩,⟨⟨Z158,(R u32 Z1560 32),Z2645,(R Z3932 u76 76)⟩,⟨(R u79 Z774 79),(R u37 Z1882 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4084⟩,⟨Z1022,(R Z2061 u120 120),Z3211,Z1022⟩,⟨(R u32 Z1199 32),(R Z2408 u15 15),Z3635,(R u32 Z1199 32)⟩⟩,⟨⟨Z371,(R u32 Z1620 32),(R u37 (R u21 Z2719 21) 37),Z4002⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),(R u121 Z2943 121),Z4101⟩,⟨(R u85 Z1062 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263,(R u85 Z1062 85)⟩,⟨(R (R Z1282 u73 73) u90 90),(R u79 Z2428 79),Z3692,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨Z528,Z1731,Z2777,Z4028⟩,⟨(R (R Z934 u66 66) u90 90),(R u37 Z1969 37),Z3087,Z4138⟩,⟨(R u85 Z1106 85),Z2325,Z3326,(R u85 Z1106 85)⟩,⟨Z1390,(R Z2486 u108 108),Z3824,Z1390⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
