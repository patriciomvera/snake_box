import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350717116456) (lf 57349) (lf 57349)) (lf 125905692598437) (lf 647245) (lf 7449927759)) (node (node (lf 92919001325703) (lf 125359358771296) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 6510223377) (lf 68726725247036)) (node (lf 12147957909) (lf 3691405331) (lf 123709890978005) (lf 3293509)) (node (lf 14832328845) (lf 1135011022429913260) (lf 59380406698052) (lf 98966247473176))) (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 88859811120682653817520134) (lf 1925339) (lf 62129789829168)) (node (node (lf 918828891648401540) (lf 136354877866086) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 121510599237829) (lf 3162371)) (node (lf 10256632912558071889926) (lf 34088551858214) (lf 53332690034775) (lf 3342675)) (node (lf 122608365592731) (lf 4094042145) (lf 130857454854342) (lf 12080889908))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 8707854109071898083468) (lf 1007667)) (node (lf 97316510998665) (lf 16040452239) (lf 999917878962077846) (lf 3227927)) (node (lf 118208171532423) (lf 136901614297241) (lf 1008928926708908190) (lf 3244397)) (node (lf 1297089471455625232) (lf 11953940561512599404548) (lf 893035) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 15034122336) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 13893165199) (lf 17249018073)) (node (lf 3025491222364862709779) (lf 7583703057) (lf 1117015867454554264) (lf 3326247)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 123709890896033) (lf 100065222246416)) (node (lf 1368227) (lf 98531217821735768159698950) (lf 110016824881924623630434348) (lf 16107462768)))) (node (node (node (node (lf 548883) (lf 13087703092) (lf 548883) (lf 548883)) (lf 8412526040113556504708) (lf 745551) (lf 132507192058031)) (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 123709085573265) (lf 8255168575)) (node (lf 12147925125) (lf 29140480991253) (lf 16980353243) (lf 3162443)) (node (lf 990895282853200020) (lf 4228309039) (lf 59380406452260) (lf 14228324376))) (node (node (node (lf 1409392645) (lf 125356540198966) (lf 1409392645) (lf 1409392645)) (lf 100616656707719) (lf 6241787981) (lf 132507057660081)) (node (node (lf 96217938927759) (lf 16643981419) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 52232641470535) (lf 3252619)) (node (lf 100615582834835) (lf 105015777091735) (lf 6510338127) (lf 3342685)) (node (lf 122608365592719) (lf 4026925088) (lf 130857387475110) (lf 1736862))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 26391030841352) (lf 7449747535) (lf 67076786634802)) (node (lf 7674638247921714299016) (lf 62125695688745) (lf 123709622509781) (lf 3195163)) (node (lf 1253401) (lf 1116994424628740264) (lf 53332690051105) (lf 3244399)) (node (lf 88521357598865) (lf 954875284410613892) (lf 1941739) (lf 1597603))) (node (node (node (lf 22541666164743) (lf 1925332) (lf 22541666164743) (lf 22541666164743)) (lf 483375) (lf 8781650092566125265038) (lf 8389615707)) (node (lf 84672462880915) (lf 132503030849681) (lf 6376087635) (lf 3260715)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 8302034753247350751392) (lf 117657408552976)) (node (lf 55528357437477) (lf 127008023044231) (lf 139104396091565) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 30239321546759) (lf 1695949) (lf 1080995317913600174)) (node (node (lf 9731940485) (lf 15301697636) (lf 9731940485) (lf 9731940485)) (lf 15906250925) (lf 132505178579089) (lf 8188051518)) (node (lf 1237015) (lf 29140413874196) (lf 139103322218701) (lf 3293515)) (node (lf 122606352326807) (lf 4228309039) (lf 56631493189671) (lf 126454038577176))) (node (node (node (lf 9463472261) (lf 131953610063926) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 7315628109) (lf 9445818464107210014928)) (node (node (lf 113811198828687) (lf 136355548954736) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 51682885648454) (lf 3326211)) (node (lf 118208171548823) (lf 104465954168982) (lf 123710025195735) (lf 3293535)) (node (lf 8191210140627843104910) (lf 680003) (lf 136905372803303) (lf 15436333158))) (node (node (node (lf 9597689991) (lf 1925315) (lf 9597689991) (lf 9597689991)) (lf 101716705222823) (lf 7449862223) (lf 2039989)) (node (lf 1204243) (lf 3288703017) (lf 123709622509721) (lf 3326241)) (node (lf 18143619751945) (lf 4228358203) (lf 53332622934048) (lf 3252619)) (node (lf 15100813465) (lf 5839118407) (lf 62129722662989) (lf 14362632278))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 5436465169) (lf 2072701)) (node (lf 1243006692703223812) (lf 132503030800529) (lf 14967070875) (lf 3211569)) (node (lf 12550660251) (lf 8389107757) (lf 9445746396616225063072) (lf 9664552976)) (node (lf 29140078338053) (lf 5436399685) (lf 8855504637150434525356) (lf 14228455464)))) (node (node (node (node (lf 1597575) (lf 131953475846196) (lf 1597575) (lf 1597575)) (lf 56628003266567) (lf 1695939) (lf 62129856946225)) (node (node (lf 13758505101) (lf 138553766936676) (lf 13758505101) (lf 13758505101)) (lf 8707709976289488437388) (lf 1080978823360118928) (lf 141303956250849)) (node (lf 47830433718279) (lf 1499191) (lf 16980353237) (lf 3293521)) (node (lf 105014032031895) (lf 105015844126878) (lf 56631426072614) (lf 136349643374616))) (node (node (node (lf 10000375941) (lf 1736899) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 14027432077) (lf 9445818464106941382832)) (node (lf 2951623176328392572936) (lf 11745419407) (lf 122610110881991) (lf 3227925)) (node (lf 100615985488019) (lf 101717107974297) (lf 123710025097375) (lf 3309923)) (node (lf 2214797329) (lf 1613893) (lf 136905372803241) (lf 16644292728))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (lf 128105521225897) (lf 14966989007) (lf 1876181)) (node (lf 5570207763) (lf 62125695672337) (lf 136904298930329) (lf 3211559)) (node (lf 17593863929864) (lf 8254906427) (lf 141302345490649) (lf 10604380176)) (node (lf 319523) (lf 6912794631) (lf 62129722466349) (lf 15436374118))) (node (node (node (lf 2751602697) (lf 15772336214) (lf 2751602697) (lf 2751602697)) (lf 1925295) (lf 5436448785) (lf 68727664902236)) (node (lf 117108257235091) (lf 3691421747) (lf 68725987057741) (lf 3178813)) (node (lf 120409073901723) (lf 16980091067) (lf 59930162520133) (lf 138548129792016)) (node (lf 88255274378863047984037892) (lf 5369282628) (lf 62129856897103) (lf 126455112319016))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 630851) (lf 7449927727)) (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 7583965201) (lf 1153060608667254972)) (node (lf 14295441557) (lf 92484965266054652776169490) (lf 139103322218715) (lf 3342661)) (node (lf 12684796045) (lf 1564735) (lf 59380406698020) (lf 100065759117336))) (node (node (node (lf 1409359877) (lf 14228570166) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 62129789599792)) (node (node (lf 1216014781417381894) (lf 138553901154406) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 4228243495) (lf 119311307415701) (lf 3187075)) (node (lf 10256777027746147745798) (lf 34088551858198) (lf 6510338139) (lf 3178845)) (node (lf 105014031999119) (lf 4161241136) (lf 130857454854310) (lf 12215107638))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 1695823) (lf 811091)) (node (lf 114908697043081) (lf 8781505959783715618958) (lf 122060287959190) (lf 3277079)) (node (lf 118209782210711) (lf 101716973658265) (lf 1004422578034032798) (lf 3309933)) (node (lf 10805829785) (lf 125908377247941) (lf 909419) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 15302557796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 16040845519) (lf 17249018041)) (node (lf 10134659219) (lf 91882494582086001678942224) (lf 1794139) (lf 3162411)) (node (lf 7969822190145161576596) (lf 104466222637210) (lf 141302345441489) (lf 9664225296)) (node (lf 1351717) (lf 127008023109831) (lf 110016824868412175078228012) (lf 16644333688)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228553780) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 745539) (lf 132507191861423)) (node (node (lf 756683911430455428) (lf 136354475212896) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315365933) (lf 132505178595473) (lf 7449862207)) (node (lf 14295408773) (lf 33538661720085) (lf 123709890928845) (lf 3195211)) (node (lf 990895282853200012) (lf 516151) (lf 1062977070777794724) (lf 117657945423896))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 7315529805) (lf 141303419314385)) (node (node (lf 113810124972175) (lf 16644923512) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 52232641470487) (lf 3260675)) (node (lf 118207768879251) (lf 101717107859607) (lf 6376087639) (lf 3211615)) (node (lf 7010483411371519295630) (lf 1597507) (lf 132506789404901) (lf 14362591318))) (node (node (node (lf 2617434119) (lf 876611) (lf 2617434119) (lf 2617434119)) (lf 26391030824968) (lf 6375989319) (lf 2072825)) (node (lf 7674638256168252850316) (lf 3288719377) (lf 136903762043093) (lf 3293467)) (node (lf 18143619768341) (lf 1116994424628740248) (lf 53332689952801) (lf 3285391)) (node (lf 123705863954585) (lf 1026932878448541828) (lf 1958123) (lf 1736739))) (node (node (node (lf 1677795335) (lf 16107864176) (lf 1677795335) (lf 1677795335)) (lf 876591) (lf 1712209) (lf 8389615675)) (node (lf 1220629) (lf 97318390276241) (lf 8255168603) (lf 3309867)) (node (lf 155037179535378) (lf 68723570860085) (lf 9445746397716005191840) (lf 123154966773776)) (node (lf 29139809902597) (lf 1035945575865442498) (lf 132507057627309) (lf 100066832859176)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 1679555) (lf 1076488969238724782)) (node (node (lf 95117487743109) (lf 15772450916) (lf 95117487743109) (lf 95117487743109)) (lf 12684992653) (lf 132506252353681) (lf 7382745150)) (node (lf 30238247673875) (lf 32988905898004) (lf 15101305037) (lf 3342667)) (node (lf 122606352326799) (lf 105015911309471) (lf 61029808136231) (lf 10201423896))) (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 927837190414786694) (lf 138554572243056) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 51682885648406) (lf 3350935)) (node (lf 100615582834823) (lf 101167352037526) (lf 123710025195679) (lf 3318163)) (node (lf 8191210140627843072142) (lf 811075) (lf 132506789404841) (lf 1294443))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 7449731087) (lf 2072805)) (node (lf 1543675923) (lf 62125695672361) (lf 136903762043033) (lf 3178789)) (node (lf 17593863946260) (lf 4094124083) (lf 53332622835744) (lf 3187075)) (node (lf 15100813457) (lf 6912860231) (lf 62129722662957) (lf 15033720928))) (node (node (node (lf 1677795333) (lf 125358687682646) (lf 1677795333) (lf 1677795333)) (lf 1532077) (lf 62128917192783) (lf 68727732019293)) (node (lf 1243022085866012676) (lf 797232803100295312) (lf 122060556427418) (lf 3162419)) (node (lf 14698143899) (lf 68723570810925) (lf 6913040483) (lf 15771762704)) (node (lf 55528894341157) (lf 4765294601) (lf 9298226494919463764140) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 136351522422836) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 1794255) (lf 62129856716849)) (node (node (lf 11610988677) (lf 15435915366) (lf 11610988677) (lf 11610988677)) (lf 1433647) (lf 6107619411) (lf 141304157634800)) (node (lf 47832447000599) (lf 34638307680295) (lf 16980353229) (lf 3162451)) (node (lf 122606218076311) (lf 4228358193) (lf 60480052314150) (lf 138548666662936))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 13758931085) (lf 9445818463007429755056)) (node (lf 2951695242168969035784) (lf 16040452263) (lf 119311441649815) (lf 3277077)) (node (lf 118208171532435) (lf 136901614297269) (lf 122610245099679) (lf 3342691)) (node (lf 53328528744465) (lf 6778626117) (lf 1117020816129425576) (lf 16912728188))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 128105521160329) (lf 16040730831) (lf 1876149)) (node (lf 1812127763) (lf 3288670225) (lf 1117015867454570708) (lf 3227943)) (node (lf 119307280490633) (lf 4501284810151336230938) (lf 141302345490641) (lf 10939924496)) (node (lf 417827) (lf 56630687948871) (lf 68726792429645) (lf 1335403))) (node (node (node (lf 2751668233) (lf 131955757547606) (lf 2751668233) (lf 2751668233)) (lf 1925307) (lf 62128917192781) (lf 68727664902204)) (node (lf 12147925139) (lf 3959857203) (lf 12839492374438441861196) (lf 3350935)) (node (lf 981886983952621714) (lf 12685058221) (lf 59930162520101) (lf 10604445720)) (node (lf 88255274414894044026257412) (lf 4698177544) (lf 62129856897071) (lf 11275165736))))) (node (node (node (node (node (lf 155655) (lf 100067638165556) (lf 155655) (lf 155655)) (lf 125905424130181) (lf 745549) (lf 110620845065368920025317422)) (node (node (lf 92918464454789) (lf 15033262176) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 101553901350691461298487312) (lf 8255299679)) (node (lf 99516071190661) (lf 1482805) (lf 15101305051) (lf 3227975)) (node (lf 846764701211852940) (lf 4228341815) (lf 486444291670442020) (lf 10201096216))) (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 1679437) (lf 62129655382064)) (node (node (lf 1216014783430647814) (lf 16107044971) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3154436111) (lf 990910679573102740) (lf 3195139)) (node (lf 10256777044238822162438) (lf 30239925518358) (lf 53332690001999) (lf 3277149)) (node (lf 122606218043535) (lf 4161241120) (lf 1071984270166769830) (lf 1294403))) (node (node (node (lf 1543577607) (lf 15302418532) (lf 1543577607) (lf 1543577607)) (lf 26391030841380) (lf 5436465223) (lf 811059)) (node (lf 6493974569610265067656) (lf 1450033) (lf 118761685827734) (lf 3293463)) (node (lf 118209782145159) (lf 136901614280857) (lf 1843297) (lf 3342701)) (node (lf 10805829777) (lf 117111747289221) (lf 876643) (lf 548899))) (node (node (node (lf 1122313) (lf 15436775526) (lf 1122313) (lf 1122313)) (lf 385069) (lf 14966972559) (lf 1153058409375531192)) (node (lf 10403094675) (lf 97318524493969) (lf 6376104027) (lf 3195179)) (node (lf 7969822186296669536392) (lf 1548349) (lf 141302345375905) (lf 13087408144)) (node (lf 29140078370853) (lf 118211393151111) (lf 139104396091621) (lf 16912449571)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 876635) (lf 131407143362735)) (node (node (lf 756688309476966532) (lf 138553498501216) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879686309) (lf 132506252353741) (lf 8188182622)) (node (lf 14295670933) (lf 32988906012708) (lf 139103322218709) (lf 3244363)) (node (lf 990895282450497676) (lf 516143) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 4630683653) (lf 12214689846) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 6241755205) (lf 141303419314353)) (node (node (lf 96217938911367) (lf 16912449643) (lf 96217938911367) (lf 96217938911367)) (lf 4058562945784431820814) (lf 47834326425623) (lf 3293443)) (node (lf 87421443301511) (lf 855785096552431766) (lf 6376054863) (lf 3244383)) (node (lf 8191075032088930599054) (lf 565315) (lf 136904835916005) (lf 15033679968))) (node (node (node (lf 4764917767) (lf 1925187) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 7449731143) (lf 2040037)) (node (lf 7674638256168252850312) (lf 7583703087) (lf 119311441764505) (lf 3211553)) (node (lf 13745439023113) (lf 1116994424494424216) (lf 53332555735073) (lf 3309935)) (node (lf 123705863954577) (lf 1026937276495052932) (lf 1941613) (lf 1736867))) (node (node (node (lf 2751537159) (lf 16644735096) (lf 2751537159) (lf 2751537159)) (lf 876603) (lf 6510223439) (lf 1007707)) (node (lf 29138736029715) (lf 132503030833321) (lf 6376087579) (lf 3326251)) (node (lf 155037179789339) (lf 4094074925) (lf 9445746397716005126304) (lf 125353990062096)) (node (lf 55528894308389) (lf 963883583311200390) (lf 139104127590573) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 1794253) (lf 1974385)) (node (node (lf 112709673787525) (lf 131956697071716) (lf 112709673787525) (lf 112709673787525)) (lf 15906349229) (lf 1080987069898670284) (lf 141304224751841)) (node (lf 47830433718291) (lf 12685090997) (lf 16980386013) (lf 3178833)) (node (lf 122608365609119) (lf 105015642808479) (lf 60480052543558) (lf 15771828248))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 8486322024707362447522) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 927837191354310790) (lf 138555109113976) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 47834259308566) (lf 3244303)) (node (lf 118207768879239) (lf 104465886920854) (lf 123710025162959) (lf 3342687)) (node (lf 8191210140077751713934) (lf 1614019) (lf 136904835915945) (lf 1925278))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 128105521160359) (lf 4058707078566841466894) (lf 2072789)) (node (lf 1812111379) (lf 3288702993) (lf 123709622493337) (lf 3227941)) (node (lf 13745371906056) (lf 8254890043) (lf 53332488618016) (lf 3219847)) (node (lf 123705863905425) (lf 6912925767) (lf 68727060930637) (lf 15301640227))) (node (node (node (lf 2751537157) (lf 126458199326806) (lf 2751537157) (lf 2751537157)) (lf 1925293) (lf 6510223437) (lf 68727732019261)) (node (lf 10268876947) (lf 1080961229026328744) (lf 1810525) (lf 3227955)) (node (lf 12550627475) (lf 11658900734477227950124) (lf 106993846205060452603936802) (lf 131951059927056)) (node (lf 55528894275589) (lf 5436399625) (lf 1957999) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 1925327) (lf 62129722499121)) (node (node (lf 13758472325) (lf 15772467302) (lf 13758472325) (lf 13758472325)) (lf 3288719399) (lf 5839151123) (lf 141304157634784)) (node (lf 47832446984211) (lf 30239992635415) (lf 9298167940976811344076) (lf 3227987)) (node (lf 105014032031887) (lf 4228358177) (lf 128108608413863) (lf 1335454))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 14832738445) (lf 1007715)) (node (lf 114908697059469) (lf 12819226767) (lf 122609976533143) (lf 3326229)) (node (lf 118209782145171) (lf 101717107875993) (lf 122609976598687) (lf 3178861)) (node (lf 6509830169) (lf 5167947781) (lf 1117024664621449384) (lf 11275624488))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 14966972615) (lf 1745077)) (node (lf 3422740499) (lf 7583703081) (lf 1117012018962530456) (lf 3260711)) (node (lf 119307817394313) (lf 12819341499) (lf 123709890961617) (lf 92368640737296)) (node (lf 811043) (lf 56630151012359) (lf 68726792429613) (lf 1925283))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064430754) (lf 53331750395921) (lf 68727664771132)) (node (lf 14295408787) (lf 3557187603) (lf 1567305453124927564) (lf 3178821)) (node (lf 10403094669) (lf 16980091061) (lf 55531981545509) (lf 10939990040)) (node (lf 99517413531813) (lf 5369282568) (lf 7584211023) (lf 15771959336))))) (node (node (node (node (node (lf 548871) (lf 12080144436) (lf 548871) (lf 548871)) (lf 99517413499013) (lf 876621) (lf 132507192058063)) (node (node (lf 92919001325701) (lf 15772418144) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 132506252353743) (lf 8255299647)) (node (lf 117108257235077) (lf 33538661834789) (lf 14832853205) (lf 3293511)) (node (lf 990879889287708812) (lf 516155) (lf 55531914428452) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 5436448837) (lf 132507192107217)) (node (node (lf 87420906365063) (lf 16108052592) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 1761367) (lf 3227907)) (node (lf 87421443301523) (lf 34088551759894) (lf 6510338135) (lf 3293533)) (node (lf 122608365592727) (lf 4161142816) (lf 127558852591782) (lf 1597598))) (node (node (node (lf 2617319431) (lf 15435874371) (lf 2617319431) (lf 2617319431)) (lf 22542538801160) (lf 6376005711) (lf 679987)) (node (lf 7674566190327676371080) (lf 3288719401) (lf 122060220711062) (lf 3326231)) (node (lf 7895918115861830975622) (lf 136901614182553) (lf 53332690051153) (lf 3211631)) (node (lf 15100813471) (lf 125908377182341) (lf 1007723) (lf 1335363))) (node (node (node (lf 22541129293831) (lf 1736811) (lf 22541129293831) (lf 22541129293831)) (lf 483373) (lf 16040714383) (lf 1024123)) (node (lf 10403111059) (lf 132503030849705) (lf 6241869907) (lf 3244331)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 9445746397716005191888) (lf 14228258832)) (node (lf 24741763391493) (lf 127007486173319) (lf 139104396091597) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 12175328519692063703106) (lf 1080995317913796814)) (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 123709085556881) (lf 8188182590)) (node (lf 7822230218758660702340) (lf 32988906012692) (lf 15101305045) (lf 3260747)) (node (lf 990895282853150860) (lf 4228341815) (lf 61029808365607) (lf 125354526933016))) (node (node (node (lf 4630814725) (lf 15772074038) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 7315497029) (lf 132506789224625)) (node (node (lf 113810124955783) (lf 16913358972) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 52232641372183) (lf 3318163)) (node (lf 100615985504407) (lf 104465954168998) (lf 12913153249393756520526) (lf 3277151)) (node (lf 8191210140627843104918) (lf 581699) (lf 128108608659625) (lf 15302115428))) (node (node (node (lf 4765048839) (lf 1597547) (lf 4765048839) (lf 4765048839)) (lf 101716168335525) (lf 5302181903) (lf 2040021)) (node (lf 7674638256168252833928) (lf 62125695688721) (lf 136904298930391) (lf 3293473)) (node (lf 18143619768329) (lf 1531963) (lf 53332622934096) (lf 3342703)) (node (lf 10805780625) (lf 1630279) (lf 68727060930661) (lf 14362001443))) (node (node (node (lf 13745036271621) (lf 16913170556) (lf 13745036271621) (lf 13745036271621)) (lf 10994736881380318609442) (lf 7583965263) (lf 1007675)) (node (lf 29138736029701) (lf 132503030833297) (lf 14967087323) (lf 3178801)) (node (lf 10671579283) (lf 8389107765) (lf 9445746397715736690848) (lf 126453501706256)) (node (lf 55528088969221) (lf 1035941177349128326) (lf 139104127393965) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 15772057652) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 1925325) (lf 62129856946257)) (node (node (lf 11611021453) (lf 136354743648356) (lf 11611021453) (lf 11611021453)) (lf 15906218125) (lf 1008921229322190992) (lf 141304224686305)) (node (lf 30238247673863) (lf 846777897163456660) (lf 14832804045) (lf 3244369)) (node (lf 87421577519247) (lf 105015844192430) (lf 60480052543526) (lf 131951596797976))) (node (node (node (lf 13221568645) (lf 1736771) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 15906513101) (lf 9445818464107209818288)) (node (lf 1187857) (lf 12819226791) (lf 51682885550102) (lf 3178773)) (node (lf 118209782161559) (lf 101717107974313) (lf 123710025162911) (lf 3228003)) (node (lf 1318945) (lf 1630403) (lf 132506789388457) (lf 16107421808))) (node (node (node (lf 13355786375) (lf 16643981379) (lf 13355786375) (lf 13355786375)) (lf 128104984289445) (lf 14027448519) (lf 2072757)) (node (lf 3422724115) (lf 7583703085) (lf 136903762026649) (lf 3309861)) (node (lf 17593863946248) (lf 4228341811) (lf 123710025179345) (lf 83572547584016)) (node (lf 303139) (lf 5839052807) (lf 68727060930605) (lf 15302156388))) (node (node (node (lf 1677860873) (lf 14362173526) (lf 1677860873) (lf 1677860873)) (lf 1532079) (lf 7583965261) (lf 68726792364093)) (node (lf 99516071190675) (lf 1080961229026328720) (lf 68725987057755) (lf 3277107)) (node (lf 102815008776339) (lf 12685107381) (lf 1876069) (lf 136349106503696)) (node (lf 88253503491431971867082756) (lf 5436383241) (lf 7584211047) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 1794243) (lf 62129789829200)) (node (node (lf 13758734477) (lf 131956831289446) (lf 13758734477) (lf 13758734477)) (lf 4228259887) (lf 12470404365078690807826) (lf 141303889133792)) (node (lf 47832446984199) (lf 34638307581975) (lf 1826911) (lf 3277139)) (node (lf 122606218076303) (lf 4228259873) (lf 131407143297191) (lf 11275583528))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 15906480269) (lf 1007699)) (node (lf 97316511015049) (lf 16040583343) (lf 122060287959238) (lf 3211543)) (node (lf 100615985488007) (lf 136901614297257) (lf 1008928926708973774) (lf 3195245)) (node (lf 6509830161) (lf 6778560517) (lf 1925227) (lf 12080021539))) (node (node (node (lf 13355901063) (lf 14363033686) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 16040714439) (lf 2039929)) (node (lf 5570224147) (lf 62125695639569) (lf 1117015867454570648) (lf 3309863)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 141302345474257) (lf 98965710602256)) (node (lf 1351843) (lf 56630687883271) (lf 110016382146554406048989228) (lf 16107044899))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 7584096337) (lf 563017030879117372)) (node (lf 10268876933) (lf 3959873587) (lf 1567320846287716428) (lf 3227973)) (node (lf 12684845197) (lf 16980091053) (lf 59930162274341) (lf 92369177608216)) (node (lf 95119098552453) (lf 5369266184) (lf 7584210991) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc5a45bc3d50961 0x81e084820706f6 0x22e60848203062d 0x1a4245dc6670d21) (w 0x17c23448bd8c7e 0xad40bd85390366 0x28245fc2770562 0x13e42a848c18876)) (q (w 0xe4410683209187 0x1b4c37381f904de 0x1a8435386a30d52 0x17dc34748c58016) (w 0x63c1af817a918f 0x1904191417b830e 0x108a465c6911193 0x12ca466c5390a66))) (q (q (w 0xbe419148cf8c8e 0x5bc07d818491a3 0x49c096801e91a7 0x1b763a586dc91ab) (w 0x235e32886571169 0x1c2a46cc5730b29 0x13543fa48db8eaa 0x199c34648dd8fe2)) (q (w 0x2386011831091bf 0x1a32471c5370985 0x239e25888e58c7e 0x1a42474c6670d1d) (w 0x23b633388eb8716 0x1b22477c22d00c5 0x23c639586c98eaa 0x6aa479c6bf0241)))) (q (q (q (w 0x1afc09148f58386 0x23e617c831091ef 0xc8247dc0250046 0xe9a152c2a9054a) (w 0x70c0d642a98716 0x23fe2f2868291fb 0x21b2357c6af0d89 0x240632586c58caa)) (q (w 0x195c481c6551015 0x1bac3998710920b 0xcca483c26f081e 0x114c47349098452) (w 0xe0c198444f889e 0x9bc35986ec88a7 0x242e32285868ddb 0x40c0b081c30f41))) (q (q (w 0x582487c80b121b 0x1d4436049118386 0x404081880a8d83 0x24562fb86929227) (w 0x245e3f4833d1009 0x245c1a183390fd5 0x48435986c6922f 0x1f8c42c801e8d8f)) (q (w 0x24662f3868290b3 0x70c3d6491b8a36 0x1734341491d83a2 0x24860e88160923f) (w 0x1a42491c5370981 0x190434849258cda 0x24a629b879e924f 0x9ba495c0f5003d))))) (q (q (q (q (w 0x117c30946eb8dd6 0x24be2fa8692925b 0x7a498c8bd0965 0x4ac3d3c79d0f4e) (w 0x1eaa499c131026a 0x24cc3e8883d11aa 0x78419987c291ab 0x24d61c583a49267)) (q (w 0x24aa49bc2f9061d 0xdbc186492b81fe 0x19f249dc2f91273 0x199c33d493d8cce) (w 0x25061b7893c927f 0x250e3c483451015 0xbe44a2c38b0641 0x25260f6830c928f))) (q (q (w 0x14fa4a5c0ff02d1 0x6ac22e894d89e2 0x149c258494f8366 0x103c46d874692a3) (w 0x23aa4aac60512a7 0x149c4abc9450c82 0x256e03c875692b3 0x2c37387510d4d)) (q (w 0x257e27c854e92bb 0x160a4b0c2f90619 0x142427949638c7a 0x259e0b984f292cb) (w 0xc824b2c17312c9 0xbe419049698c8a 0xde41bf827c92d7 0x17bc01e844086f3)))) (q (q (q (w 0x25b60f685868bdf 0x6cc0d68361072d 0x1ac635986b086c3 0x1dea359c1430ef5) (w 0x7b4122496f8272 0x25ce333867892e3 0x19f24bac47f0aa5 0x193c3c4497786de)) (q (w 0x20a42e7883092f3 0x25f623f855492f7 0x17ac211497f837a 0xedc31c863308ae) (w 0x18e414886308bd7 0x26060e280cc8523 0xa4631882910be5 0x19ea4c1c36f0751))) (q (q (w 0x261e1b789858bae 0x130a4c4c6190cf5 0xb744c1498b8a76 0x263e03d83fc931b) (w 0x208a4c8c5cd0cf5 0x264e3f8822b128e 0x2a4cac1bd0551 0x91a353c6a90d4e)) (q (w 0x10dc2f946a98416 0x5622f9c6330c72 0x5c40d74997837a 0x266e29387aa9333) (w 0x1d3a4cec07b07f5 0x10bc33c499f8dda 0x268e1c1868e9343 0xfea4aec95d04dd)))))) (q (q (q (q (q (w 0x190418749a5829e 0x26a623f83f8934f 0x1602373c6e704dd 0x1c3420749ab8c7a) (w 0xdec1bb827c8e1b 0x26b631f867c86ef 0x33a4d7c2dd12e1 0x1dc3ae49b1892a)) (q (w 0x249c4a249b380f6 0x1a8c350800a936b 0x1a8e03d81588d43 0x12da4dbc11b0969) (w 0x45c0ab49b98222 0x26f60b984229377 0xfb24dfc5270aa1 0xe1c4cf49c1876e))) (q (q (w 0x1a3434882ab0c0a 0x270e17c8324933f 0x154a4e2c1ed048d 0x1d4c36949c78c36) (w 0x272e32384b49393 0x19e24e6c07b02ad 0x3bc0ac49cf8b9e 0x19344e2886293a3)) (q (w 0x26461b7899093a7 0x25e4105807b13a5 0x202c4c986511016 0x6224c9c6510416) (w 0x193c4c949d382de 0x275604b80ca9327 0xc3c4ebc6410cf9 0x276e17780ca93b3)))) (q (q (q (w 0x27124eec3c70949 0x149c3f949df80f6 0x278e27b89be93c3 0x3f44f2c16f01d1) (w 0x19fe333867e93cf 0x31a4f4c64b10dd 0x5d41cc49eb8106 0x193c4f4417582de)) (q (w 0x82c4ac882293db 0x27bc4a3882493df 0x5cc0c449ef8416 0x27ce105894693e3) (w 0x24ac4fac1c302c5 0x217c10589589257 0x3940d649f78c9e 0x1ea4098892a93f3))) (q (q (w 0x193c03083b703c2 0x24aa4fdc6610cc6 0x27da330c6630cc2 0x193c411899313f6) (w 0x4bc1db86608cc7 0x78432786630f52 0x6ca330c99300c2 0x11741f646638386)) (q (w 0x153a1f6c3b7097a 0x236c39544bd88fe 0x2444f5472b881e 0xd7e1af838091b7) (w 0x202a495c2db0751 0x27bc40549eb8c9e 0x1944327866509a6 0x1840f08233068e))))) (q (q (q (q (w 0x27be33089930b3a 0x1ea24fbc5ff0d19 0xe0c19889fb825e 0x217c29386670d22) (w 0xd04327866509a6 0x19844f689930b3a 0x27fe29388ec93fb 0x21aa500c64f1046)) (q (w 0x19342f98863135e 0x217c26986651286 0x19c40a4820b1402 0x89c32787f10c9e) (w 0x27bc1388279055e 0x167c4c9866113fa 0x26f22cfc9ed0b3a 0x23340d981af08c2))) (q (q (w 0xee425245f3876e 0xd0409783308cc3 0xc443228582919b 0x18e421b86329287) (w 0x26f603d82489327 0x12d44f7c6430b29 0x280605480cc93fb 0x51a501c5f70d19)) (q (w 0x12fa502c00f001a 0x27243714a078a6a 0x12fa0fdc26f03f6 0x4f426249c98a62) (w 0x282e31e86789413 0x15cc2cb4a0d8b02 0x17c0308332941f 0x284e22f86109423)))) (q (q (q (w 0x28563008603120d 0x59a50bc6430b31 0x17dc5074a1980aa 0x28762fb85949437) (w 0x165250fc5f70c41 0x14dc2b74a218c7a 0x24ce09b89329447 0x289624385350add)) (q (w 0x15aa513c5130ae1 0x19ea514c5310a0a 0xf3c2d44a2b8b9e 0x22ea517c5f5145b) (w 0x173c2c44a318706 0x13142ce83329467 0x28de0888332946b 0xcc0b14a398416))) (q (q (w 0x16c43324a3b82ce 0x40418b4a3d8d32 0x290624183fe947f 0x2a41614a4380f2) (w 0x291e1e785a6948b 0x12d2524c22f065d 0xf5425b4a4b942e 0xd8e0b88362949b)) (q (w 0xc5a527c4c90985 0x622528c033006a 0x17dc4324a5382e2 0xf5425a4a5590d6) (w 0x296602b85a694af 0x2a52dc4370ae1 0x4bc3da46b18d62 0x297e02a833294bb))))))) (q (q (q (q (q (q (w 0x166a530c2310665 0x2a40d94a6387aa 0xcc415b833294cb 0x120c2fb862294cf) (w 0x82c1c1832c94d3 0xb7416d877494d7 0xcb415c81b294db 0x120c3124a6f872a)) (q (w 0x29ce24980ce94e3 0xf5453ac5730b31 0x24ce18c893294ef 0x230253cc51f0ad5) (w 0x78411a48c18076 0x184e2e58612846b 0xfaa307c5cb0c1d 0xedc1f743eb876e))) (q (q (w 0xf261da83c887df 0xf321e5c3b50795 0x78411943cd876a 0x8e60f082388467) (w 0x184211bc1e1046d 0x17242f846118b96 0x8260ef82088be3 0x284a496c5cb1259)) (q (w 0x17042f14a138b96 0x17862e085e08bc7 0x8822efc5c10bbd 0x76410e422183b2) (w 0x88e0ec8222843b 0xc0a10fc1d9043d 0xec424f430383b6 0xf061d683c0893f)))) (q (q (q (w 0x7da1f0c3af07c1 0x170c30241f783ae 0x15d62e285748c0b 0x236a0fcc1d703f1) (w 0x9d42f548db839e 0x17ce0e385f28bd7 0x2852227c52d089d 0xacc45f4a158b86)) (q (w 0x23160eb88c4917f 0x2a356c6ad0015 0x1aac00546a58d4a 0x1aae371826e8017) (w 0x9ba371c6e504dd 0x1bd4181426f8dd2 0x1ba637b83028dcb 0x103a181c6f30605))) (q (q (w 0x1c2c20746f38e12 0x1bde387840e8deb 0x103a384c711081d 0x1c7424f440f8e26) (w 0x1c3e38f849e8e17 0x127a388c721093d 0x1cdc2ba449f8e36 0x1c6e39d85748e27)) (q (w 0x1aaa2bac7390ae9 0x1d4c18146ab8ea6 0x1bce3a986f28607 0x1cfa24fc753093d) (w 0x1d54352471d8eaa 0x1b8e3aa86e28d4b 0x1ae237ac7550de9 0x1d4436a46b98ea2))))) (q (q (q (q (w 0x1b6e3a886da8dab 0x1c1237fc7510dfd 0x1d4437247058ea2 0x1c2e3a8870a8dcb) (w 0x2a389c7510e25 0x1d2c137400b8e96 0x1bde3a586f684df 0x1b3a365c7330d95)) (q (w 0x1ccc38046cf8e66 0x1c1e39987068e03 0x1c9a38cc7330e31 0x1ccc398471f8e66) (w 0x1ab639986ac8e43 0x1b82384c7330e11 0x1bec35e46e18df6 0x1b4637d86d08d7b))) (q (q (w 0x7a37dc851003d 0xed400f44198832 0x1c9e427801e876b 0x7a1d5c3ab003d) (w 0x104c00f43b7876e 0x107e20f801e8827 0x7a398c7ef003d 0x20e400f4733908a)) (q (w 0x1ce642e801e8e6f 0x7a39dc855003d 0x208400f473f907a 0x1d46424801e8e97) (w 0x7a3a9c787003d 0x202400f47559082 0x7e3b2801e8f0f 0x108a00ec01d0845)))) (q (q (q (w 0x4c21147658f92 0x6600c84228027 0x1bea211c7dd0ec9 0x1f6c39346fb8fba) (w 0xeae3e383aa8e4f 0x15d238dc1dd0e35 0x774389457583ba 0x1c4e3de873083bb)) (q (w 0x1cda398c7d70e65 0x1f9c39c47338f9a 0x1ce63f0873a8e6f 0x1d2a39dc7d10e7d) (w 0x1f643a8473f8f86 0x1d463be87528e97 0x1e1a3a9c7d30ea9 0x1d6c00f47558f82))) (q (q (w 0x1d6e00a88be803f 0xc323b2c1ed1285 0x25723c3c1ed1216 0x7ac3e1c2fd05f6) (w 0x21623e4c313061e 0x22ac0098019003a 0x4cc09483b48fdf 0x208611585a69013)) (q (w 0x20e6130828d0411 0x20f617085cf14e1 0x1704142842f120d 0x204a420c5830b0e) (w 0xf5c353484587aa 0x212625984b7093a 0x213e40c85f71025 0x159a428c2e1074d)))))) (q (q (q (q (q (w 0x4a43aa4855890e 0x8ac2d1485d8266 0x28ac3208948917f 0x282e50585829287) (w 0x2572538c47f07fd 0x1a9a53dc20f042a 0x148c4924a7d8226 0x11cc23d840e924b)) (q (w 0x29fe343864888e7 0x187a540c0fb0e65 0x84c5074a838ba2 0x55c18f8248950b) (w 0x2a263458552950f 0xdd635586f906e9 0x188237cc2dd0751 0x912545c5c10b86))) (q (q (w 0x25920ecc1d903ae 0x4ec07449658a76 0x3ec547c16f151b 0x2a4e00586c29523) (w 0x1d0c2f14a95824a 0xc041914a978e12 0xc8a54dc1131533 0x2c35d4a9d8c8e)) (q (w 0x1bcc39184fe8d77 0x1662550c4e5153f 0x1ec1254aa38426 0x14f429d87ee954b) (w 0x2aa62b98a1c954f 0xc82555c091019d 0x8441924aad8c82 0x29c04b80c4955f)))) (q (q (q (w 0x17042e1861e9563 0x29f608b8a7c9567 0x216c55ac5cf0b01 0x2ade1d683b31086) (w 0x17042e3867b1159 0x2aee3338a2a9573 0x11ca55ec86f10c6 0x155433483550dda)) (q (w 0x154a55fc6810cf2 0x11cc207862308a2 0x1bb455f84f71516 0xda41b8847b0556) (w 0xea41d386250c42 0x21bc43185cf037a 0x2adc16e81d91516 0xec1e54abf8cae))) (q (q (w 0x171c33c4ac18876 0x2b1617f86489587 0x19f2563c53d0981 0x197455f4ac98cd6) (w 0x2b2e2e78972957f 0x1a3a566c20d0491 0x91a567c29f0542 0x2b4603481570096)) (q (w 0x10ac379873d0bc1 0x2b3a569c5c1050a 0x2ab614f829d155a 0x1c5256ac02d0b11) (w 0x8f41904ad78de6 0x2b662c085890c8a 0x2672522c3951489 0x160a56dc3af075a))))) (q (q (q (q (w 0xefc5494add8b8a 0x2b6c5688589024a 0x1ec0ab815901a6 0x2b4637286e69527) (w 0x1814347435786ae 0x1d1c1c3866f15bf 0x1bd4483823d0b32 0x267423a8a930afa)) (q (w 0x20d40a184c7079e 0x2b4c3dd87e5115a 0x15f616882c710b6 0xefc35b80f302b1) (w 0x2b6421386f300f6 0x2b4c2be838b1536 0x111c28f83050a46 0x16622bec85b115a))) (q (q (w 0x195c2be4a938c8a 0x2afc0de85550aa2 0xa7c14e83268afb 0x2b8614f832095b3) (w 0x3ca561c5c11585 0x241a571c1250002 0x17d431b88530fbe 0xe6c1b4869d0d1e)) (q (w 0x199c5678671058a 0x19e42e685db0506 0x1514333893d0a46 0x111c2358ac3157e) (w 0xda456447df8aaa 0x176c2138a0c95cb 0x1aee35d80f2941b 0x15f62be81bd0fbd)))) (q (q (q (w 0x15f4573c1bd0aa1 0x2ba602685988afb 0x2bae150829d141d 0x1652576c5730b05) (w 0x2ba2577c44b08a2 0x19141914ae98096 0x2bce2b9858095e3 0x162256ac1ef15a9)) (q (w 0x127a57ac42d0862 0x2b7a57bc4e701b2 0x241c37a83870e8e 0x160c576863d0b8a) (w 0x170c3464adf95ea 0x19bc3484af98b8e 0x21ba57ec38715f7 0x2c0632b8aff8cba))) (q (q (w 0x1a32581c57315d1 0x2c1629485530892 0x19ea56ec5c115b9 0x1922583c5dd0506) (w 0x1bcc13685c50606 0x3cc08b86b7093e 0x55c0ac80d30d76 0xe92136c24303de)) (q (w 0x241c33b8303870e 0x2c141368add15be 0x13dc27c8305037a 0x9b63338b07159e) (w 0x192256fc65d0f95 0x19ea2bdc6730af6 0x11b41fe49ab9356 0x2c2e06986ba9613)))))))) (q (q (q (q (q (q (q (w 0x5aa01fc03f0769 0x12041ff4b0d8d92 0x17744b18b06961f 0x2b6c56f826c960f) (w 0x9b655f857d1602 0x9b6136865d10c5 0x91a2bec0691375 0x643984b118056)) (q (w 0x92a589c013003a 0xe9a58ac1ef00e2 0x12c5854b17871a 0x764124815702b2) (w 0xc1458a8adb00f6 0x8c419a41d984da 0x2c6e23685529633 0xfa58ec3830d21))) (q (q (w 0x50c19a403f83be 0xf3c28f84c083bf 0x2c863a48604963f 0x1602591c5290d21) (w 0x1a3a592c5c10b8a 0x6f40ec4b278cde 0x2ac24580ca83b3 0x181c1f184689653)) (q (w 0x2cae29e80ab0916 0xcd2596c1410e61 0x20a40888b2f8416 0xe0c54381570492) (w 0x91414381fa950f 0x2a1c19a80710416 0xe3441487af0286 0xe9c1c183510716)))) (q (q (q (w 0x9b418281bd0752 0x7660ec87d51122 0x7ee38487430bbd 0x2b4a136c74f0c09) (w 0x267c2a387df0a46 0x161c168863d0ae6 0x2c2c0f78b1515aa 0xfec1ff804d088a)) (q (w 0x3ac42f84a50772 0x137c03d815702b2 0x2afc18285450292 0x21cc43b883b0f9e) (w 0xda418147d583b2 0xb1c16886ea8607 0xdc41c68906950f 0x2b9450687df074e))) (q (q (w 0x21dc41d87cf127a 0x15442918555088e 0x21fa3e7c1d910e6 0x13d43e7885f0a32) (w 0x1cea0ecc1d90faa 0x21e400e80130032 0x7660de81d88f9f 0xfea3eacafd120d)) (q (w 0x78c35447df877e 0x4441e784c08d53 0x2b4e1c188bc957f 0x31a56ac0910195) (w 0x2cc6055848b038a 0x1c220ecc65103b1 0x1c32599c5290a46 0xcca59ac5290a46))))) (q (q (q (q (w 0x115c24a4b378416 0x2cee23e85549673 0x131a59ec4810aa5 0x2d060888b3f879e) (w 0x32a5a1c3e90989 0x19a433c4b4585d2 0x2d261b883a8968f 0x63a465c38b1195)) (q (w 0x2a40654b4b8132 0x29225a7c2e9169b 0x29c0624a49872a 0x2d4e22d861096a3) (w 0xe9a587c077161d 0x176c2c04b5595d6 0x78c12f4b578776 0xe2410b832096b3))) (q (q (w 0x2d7610d832496b7 0x1bac37386ad14fa 0x1124222859496bf 0xebc1d683f896c3) (w 0x2d9621987ee96c7 0x166216ac2d50751 0x7da1eec3dd0436 0x151434e4b678512)) (q (w 0x2dae1b7867a96d3 0x2cf21f6c05f07d9 0x4441964b6d8376 0x2dc62fb861e96df) (w 0x6bc0d682bd0165 0x237a5b9c41b0a66 0x173c3104b758bee 0x2de62e789aa96ef)))) (q (q (q (w 0x238a5bdc05707dd 0x29625bec4d10262 0xdbc5bc4a5980aa 0x2dfe09b84c296f3) (w 0x13125c0c08302d1 0x11741f74b83826e 0x2e1e26284c3170b 0x1f40e4812d02cd)) (q (w 0x58c02981689713 0x285e50b88b69717 0xe0c088832d0416 0xf5445d8b8d949a) (w 0x16842cf85a2971f 0x3fc041815e9723 0x4e409f87129727 0x2e5e2358636972b))) (q (q (w 0x1ac25ccc5ad1721 0x103c42481150232 0x113c22a4b9b8e1a 0x11562fe83d1089f) (w 0x290255ac5731569 0x14343414a4180ee 0x2e7e0a284c4973b 0x6460c8819b030d)) (q (w 0x2e861d883af136d 0x250a5d1c38b0645 0x199c3244ba586de 0x2ea60de8152974f) (w 0x2eae1d683af07f5 0x19224c4c9890d1d 0x2eb61d983b105f2 0x2e9a5d7c2c10365)))))) (q (q (q (q (q (w 0x26a25d8c3b30762 0x210a4d4c3ad075e 0xeb42e685e50b02 0xeb42c045e58766) (w 0x11ac5b14bb38766 0x2ede0e98568976b 0x6ca5dcc4910881 0xebc4a84bbb8162)) (q (w 0xd545624bbd8762 0xbe45d3885a977f 0xec432e88070caa 0x2740bd4bc18766) (w 0x2f0e03283fa82f7 0x12d25e0cbc1106d 0x2f0a5e2c3b1075e 0x207a5e1c3ad075e))) (q (q (w 0x9342d1481f9782 0xecc1d6896c9783 0x2f2625a883a978f 0x2eea5e5cadb0fd9) (w 0x195442d4bbb8a72 0x20da5e7c675179b 0x195441b4bd18cb2 0x63c018816097a7)) (q (w 0x12242b7403181fe 0x130c22e84c497ab 0x238e26788e297af 0x2f660e4808902bd) (w 0x23b25edc2db074d 0x17c2614bdd8a3e 0x144c2b54bdf897e 0x2f8e1f284c097c3)))) (q (q (q (w 0xbc412f4be58282 0xe2c4634be780ca 0x2fae0a084c697d3 0x15aa5f6c05d0989) (w 0xbe45d14bef838e 0x2fa63338be897e3 0x28761d983af1439 0x6ca5f9c1d102d1)) (q (w 0x1dc0ab4bf5825a 0x2fe6109895897ef 0x1d8c42982f10c71 0x11ac240847f0bea) (w 0xeb41d783f90b2a 0x2ef441d46398766 0x2ff632a869c97f7 0x1a0a5ffc65d100d))) (q (q (w 0x17dc4744a5b94b6 0x300e0e885709803 0x2f8e29a813517c5 0x62a602c38b0745) (w 0xdc44c24c078132 0x30260e38568930b 0x46c5f84c0b8a26 0xb842418622981b)) (q (w 0x304628284f2981f 0x188a609c0f90755 0x41c6094c1585ba 0x305e09884c29827) (w 0x30662488099019d 0x2f2a60dc20b1289 0x8ec2dd4c1d8b6e 0x30861f784be983f))))) (q (q (q (q (w 0xcd2611c2330b45 0x82c1244c258706 0x30a60e88162984f 0xebc08881371791) (w 0x1a5c47f4bc98762 0x30b6612881e9857 0x20fa58ecb1d0659 0x13bc2a04bfb97f6)) (q (w 0x30c603083ee985f 0x2aea619c1370661 0xdbc3c34c3586de 0x30e61158332986f) (w 0x150261dc0571705 0x2f0c0b34c3d882a 0x13542668bfa9787 0x2ffe1b78bfe97f7))) (q (q (w 0x6dc40f84530749 0x2f0e5ff8bfb1786 0x2c625fdc51f0ad1 0x16641d188470706) (w 0x304c189823f0486 0xdbc1d983af01d6 0x1fb45d58339100e 0x58440f8bc3067a)) (q (w 0x1e43b181cf00ca 0x207c19e87ed1756 0x2a1c1d442439786 0x151c2a586af15ca) (w 0x20ec5e284b10242 0x90c26a84cd107e 0x201c3f6836f16c6 0xebc5e18339067a)))) (q (q (q (w 0x1c42587c50762 0x52440f83190012 0x48640f8bc9179a 0x20da121c1d102bd) (w 0x1b6c11141218242 0x97c2d988529633 0x207c11582c50c3a 0xc1c5e786489787)) (q (w 0x53c0f18bc30752 0xfec2c3858100ca 0xeb41d883af16c6 0x4843c288370766) (w 0xec425a8bc70fda 0xd641d24307875e 0xbec18786490296 0x87436c86e306ce))) (q (q (w 0x16542c382a703e6 0x2f1c183884714ea 0xebc25a8bd11086 0x1c42587c50762) (w 0x207c18c83b3075a 0xc1e41d81210f0a 0xd5c1d2835315a1 0xc64004884b0f8a)) (q (w 0x30b41d34357903e 0x1ba436e821d05a2 0x24003835704ce 0xa9c105881f0632) (w 0x16643428649134a 0xeb41d883af0b2a 0x44409087850766 0xec41d784b50962))))))) (q (q (q (q (q (q (w 0x2f2a004c3071076 0x4843c28333066e 0x44440f8307100e 0xc1c1158bca860f) (w 0x211c0908785103e 0xec41d784b50012 0xbc45ac40099076 0x19403b87630b0e)) (q (w 0x8ac32c88431756 0x207c1d983ad0b66 0x4843c28adb0fda 0x1784338869c860f) (w 0x161c2e682890c6e 0x100c1d983ad1766 0x1a721abc8530cbe 0x307431c86350bca))) (q (q (w 0x1b6438e83571086 0x17d4153846b043a 0x16542cc8b6305e2 0x211c5d580770ec6) (w 0x2b6c42987ed060e 0xebc264883f1352 0x207c18c83b3000e 0x2409087850cbe)) (q (w 0xc1e50e88528013 0x1e12004c009106d 0xe921abc12115b6 0x233c192440386de) (w 0x4c00e87328bc3 0x23ba2f2c8690032 0x1cca31cc3e9014e 0x184236ec0f501fe)))) (q (q (q (w 0xb9c31942b5856a 0x1ba634183790c12 0x1c7621884e5081d 0x1d8e1c78391120d) (w 0x16542cc82a70439 0x210e0df87588f8b 0x1d42425c1bd0ef5 0x1e540098019003a)) (q (w 0x7b41b785e291df 0x269607189f88bc7 0x27e608d88cf0645 0xc3a50ec35d04f9) (w 0x4b448847c38f86 0x2b461b9867c9223 0x130256dc4db02c5 0x20825acc13709a2))) (q (q (w 0x2abc0fc4b638b5e 0x1b9c35686d5023e 0xa243404bc38dd6 0xe025e4c373061a) (w 0x12d213bc27104ee 0x2f2e08f8325009e 0x24c61c585271261 0x75e0eb81db1271)) (q (w 0x160a0edc6f511e5 0x149c5c749398b9e 0x2f3e27a893c971f 0x12ca484c1451211) (w 0x1fc31c48e591ca 0x2f4621783f88c73 0x2ffe33385270d19 0x1552609c34317b1))))) (q (q (q (q (w 0x117c4e04c1d8902 0x2040af4c2d8b46 0x75c3df4c3f8266 0x30b441041d795be) (w 0x247e1b2891e8f7f 0x10fe21f82970be1 0x19822f8c5270a9d 0x11642b84adf81d6)) (q (w 0x13fe21484fe9883 0x27d2621c52715cd 0x19543e54c458262 0x179c246863a8f97) (w 0x8ac19e8332988f 0x296e2888a5a9893 0x75e0eb87cb0fc9 0x1f2e25286591581))) (q (q (w 0x173431847e5831e 0x4843c24ac18bea 0x15d61d985748243 0x1c6a0eec3b303b9) (w 0x2e84090471b8766 0x18e60a086388f0b 0x30fa38ec5c10e39 0x545c34ba1867a)) (q (w 0x1d6e20d875a987f 0x178a54bc5c1152d 0xa0458345e3850e 0x11562968454960f) (w 0x2832374c5b30dd1 0x11bc22a4a0d8852 0x312e0f688f888ab 0x256a626c57312d9)))) (q (q (q (w 0x10fc0c7495b80f6 0x2ba44ae443f8d06 0xc3414f835101a6 0x25ac19282450622) (w 0x25760eb821305f2 0x257412282830619 0xbe4470821305f2 0x161a470c319103e)) (q (w 0x170c47043f387e6 0x15cc1098247150a 0x257638d864891c3 0x91a542c1f50621) (w 0xc92627c21500d2 0x45425a4c518426 0x31561ea8c53893a 0xc8262bc4dd0ad5))) (q (q (w 0x165a62cc35106a6 0x25a6150829f12d2 0x15cc62dc3d50b29 0x317e08d815498bb) (w 0x12ca589c8931625 0x17442c04c61822a 0xc92631c6430776 0x2e02632c11d0602)) (q (w 0x3dc0b14b81820a 0x149c43e40f78256 0x182c1f5806298cf 0x258c51543eb8582) (w 0x31a62fa82c28c17 0x15b2620cc410ad5 0x153a635c48d0a26 0x188a636c4e709d2)))))) (q (q (q (q (q (w 0x19f2637c29d054e 0x6e416a4c7186e2 0xaf41498a1c85ab 0x6bc47e81870312) (w 0xc8402581228527 0x18426042bd8646 0x15c26048fd80ba 0x174c4834a1d80a6)) (q (w 0x75c2c38583085e 0x19b4295868c98e7 0x31de0e681ac98eb 0x241a63cc8c90d1d) (w 0x31ee0eb852b0a5a 0x31f624784890025 0x31fe2a984290aa1 0x28524cfc1d7133d))) (q (q (w 0x75c3e44a1583ae 0x29ee0eb8a7a8f93 0x1a82420c1d71081 0x75c00546a183ae) (w 0x1a960eb86a48017 0x1a9a358c1d70d61 0x75c35646a783ae 0x1bae0eb86ea8d5b)) (q (w 0x1b9a376c1d70dd9 0x75c35546e783ae 0x1b8e0eb86e28d57 0x2122137c1d704dd) (w 0x75c54a484983ae 0x1f560eb87d4952b 0x2a1a483c1d7120d 0x75c1ba4a8783ae)))) (q (q (q (w 0x1aee0eb86ba86eb 0x29f2585c1d71615 0x75c5af4a7d83ae 0x2e6e0eb8b9a96bf) (w 0x1f0a3b1c1d70ec5 0x75c5e147c383ae 0x2f0e236890683af 0x21f2640c0fd0e25)) (q (w 0x1e2a641c799099a 0x132e64184cb09ae 0x320e48383bb0b01 0x321642f84d30f11) (w 0x321e35686df043d 0x13fc392c6f70e49 0x322635686ea89ff 0x1d22645c3d90b31))) (q (q (w 0x11341eb86050d4e 0x3212646c8b712a2 0x168a642c65f0996 0x1de2647c22b0b5e) (w 0x1ab436b4c918902 0x1b6c10e46d783f2 0x11fc3114c938dce 0x325e2938692992b)) (q (w 0x7400980190ea5 0x1ac42074c99910e 0x11b41e883f89937 0xc943228596993b) (w 0x328609e84c2993f 0x972651c1ed0621 0x63a652c263006a 0x299a14ac297052a))))) (q (q (q (q (w 0x28740b042978672 0x1c8c27e4a67826a 0xac36b4ca78de6 0x187a36bc30d061e) (w 0x32a62fe868d088e 0x32ae29683d10961 0xc32479c6a511e5 0xfa42d34cad83e6)) (q (w 0x14843864caf845a 0xa8430245218a4a 0x28b61058a2c9963 0x32ce17c811b0645) (w 0x16a265ac22b0b51 0x28b44de4cb78416 0x168a516c5cb131e 0x149c45d4cb98416))) (q (q (w 0x32f602b89c09977 0x8fc0af80eb11f1 0xbe4191896b0222 0x7b4125423f80ca) (w 0x172c12b8bc0997f 0x168c03085a084af 0x16a2660c5cb1783 0x330e2e582311422)) (q (w 0x16a2662c1010f29 0x4dc1994cc79382 0x163e2c783209993 0x58a665c655115d) (w 0x38c0b44ccd81ea 0x17dc64a4ccf82ce 0x334e2fb8b7699a3 0x241a66ac1430f69)))) (q (q (q (w 0x4c43da4cd78bae 0x336e109824899b3 0x21a266ec1ed0625 0xcb25cec5c9173a) (w 0x5a266fc82f19aa 0x82c1974ce1820e 0x33961e785a499c7 0x12da673c5cb0b41)) (q (w 0x26f43fe4ce98236 0x172c2d1820b0456 0x33b629b87b499d7 0x26e619a83cf1371) (w 0x205a677c03d0791 0x191c4db4cf183da 0x12743244cf3864a 0x33de07f815e99eb))) (q (q (w 0x270267cc11d0965 0x16c3314cfb8266 0x17450c466380be 0x33f645d88ae9433) (w 0x221c34c84930c61 0x33fe2e485cb1722 0x1ed42b485371381 0xdbc0ea867d09ea)) (q (w 0x124c20e8817069a 0x9e413a82f505e6 0x19744344d018cce 0x107425389c09a07) (w 0x341e67587949a0b 0x22bc1628d010672 0x172424986310d2e 0x9d417982f519fe))))))))) (q (q (q (q (q (q (q (q (w 0x168c13c8cc10466 0x4dc0b34cff8b96 0x33ac032879503aa 0x8cc67f89c10492) (w 0x10742d18cc10416 0xbcc2e587fd058a 0xd820eac27904ea 0x341a67fc05f00b6)) (q (w 0x8cc682887909a2 0x339c0ea85a31982 0x75613c82c50b96 0x1e54680c4cd10d1) (w 0x341e20e89c09a0b 0xb146838ceb1a09 0x168c13c8cc10466 0x32e44ac42338b96))) (q (q (w 0x20bc0ea88870b96 0x21e41f48c2283ab 0x339c13c85cb03aa 0x162c32c8cee83ab) (w 0xce440b81ed1126 0x1ed40e4816702c2 0x1ec0f18795026e 0x105c124824500ca)) (q (w 0xbcc3fe82c50b92 0x339c119827904ea 0x172c0ea85a30416 0x339c20e8cc11382) (w 0x3fc07a83b683ab 0x3a2119c1cf02c2 0x3d419a817582ea 0x4dc1198083076e)))) (q (q (q (w 0x9e413a82f30fba 0x8ce1f481d50b3a 0xb140ec8cbf102d 0x7343da459d9126) (w 0x16744438ced0ade 0x1ff4119879500f6 0x16ac317862d05e6 0x9e413a82f503aa)) (q (w 0x13244344233894e 0x341403d859c92b3 0x1ff41198959110e 0x9d417a81d50b56) (w 0x205a119c4a704f2 0x308e0f6859d9a06 0x224c1628cc1848a 0x172c11985a90416))) (q (q (w 0x9e413a82f50b56 0x92a119c7fd03aa 0xb1403d8c239846 0x7542d588930ffa) (w 0x339e13c827505ea 0x308e4498c230ff9 0x12d2665c36f1995 0xc3432382fd11e6)) (q (w 0x213432e88171996 0x21a432e8cf10632 0x27040218c2300ea 0x1ff4162841d079e) (w 0x3302611c8791126 0x339c61185a90416 0x1ff416285cb0466 0xbd40ea85ab1126))))) (q (q (q (q (w 0x922119c27904ea 0x332c1864c23996e 0x3012660c2f903da 0x133460b4ccb858a) (w 0x6f4293879510f2 0x143c2b64ce78a3e 0x221c67387b499df 0xe9c28f81b719de)) (q (w 0x195c457838b1176 0x20bc4348cc1102e 0x18bc2d588930466 0x1ff417a81d50c5a) (w 0x756162827904ea 0x8ce457865510d1 0xeda317c5cb117d 0x6bc2d080e50212))) (q (q (w 0x6dc08883170f6a 0x30141d3832706ca 0x94412683970716 0x1f742e5820b045a) (w 0x754162827b04f2 0x2a744db40e58632 0x3942d1422d8236 0x32e44b540e58b96)) (q (w 0xe2c07288170b96 0x9361b7823281cb 0x1e541f4822d10f1 0x22e407d8101076e) (w 0x205c18b83cf0fba 0x172c12b85a9049a 0xe8c1b2825904a6 0xe2c16281d501ca)))) (q (q (q (w 0x95e26789c081cb 0x30e40728cd5105d 0x394417862f04b2 0x330c4e047dd83aa) (w 0x18bc2d482590fba 0x172c072882f0456 0x2c72072c1d5083a 0x20ba3eec0e50a3e)) (q (w 0x12c431f87dd11d6 0xf3c28f81d504b2 0x21e403080e507da 0x172c03085a307d2) (w 0x1b6414386e28fbb 0x18f4336821f18e6 0x23ac02585fd0bfe 0x232c6028afd0d26))) (q (q (w 0x21342df838b136a 0x147c11d858d058a 0x229c2d7889301ca 0x255a45cc1d50b66) (w 0x168c10580e50a3e 0x28d245fc8b90b96 0x22fc417862f04b2 0xfb43ee89c10972)) (q (w 0x39607281d5083a 0x169225cc5cb1969 0x12e441785cb1172 0x94c2d047dd83aa) (w 0x3940ea85cb0fba 0x229c178877281cb 0x2d845ad890683ab 0x18f4336842b0516)))))) (q (q (q (q (q (w 0x287c3118b270c82 0x21342df85f7118e 0xe2c072889d058a 0x231c31e8c5a8fbb) (w 0xbc445388b98bee 0x22fe072889d0ee6 0x255e19e812f0659 0x26de2fb83d513f9)) (q (w 0x22ba51ac0e5113a 0x19644344b1d8ca6 0x32d61c5882e98e7 0x20bc65cc1df0f69) (w 0x9341d18383180a 0x174c6494cc1858a 0x17dc50f8119141e 0x1dcc17888a7146a))) (q (q (w 0x1e5412683a90372 0xe3441787b512ae 0xb142df83870716 0xe0c072889d0476) (w 0xbdc05b88be9987 0x22bc28a86830d2e 0x330c1d1836506de 0xb142e4827904ea)) (q (w 0xe9c0df88be99ab 0x330c66a8887058a 0x31cc4498cc110f2 0x330e32d88929983) (w 0x167266ac4af064d 0xa2c2c14cc19982 0x4c40af4ce7850e 0x1bb2678c3430202)))) (q (q (q (w 0x22da682c36706da 0x193c4344d07917a 0x29ea455c8ab1a13 0x154a685c2fb05fa) (w 0x28c41974d0d8a4e 0x12142b98b609463 0x1a9c2c587171126 0x78c01783b9084e)) (q (w 0x92412583fb042a 0x172403d8c55131e 0x22741ea82c5109a 0x196c40b471781ca) (w 0x344626a88689a1f 0x344e44387170f2a 0x221c689895910f1 0x30865ef8c209a27))) (q (q (w 0x3456072841d19da 0xc3268bc6590791 0x23cc40b836f03d6 0x1274196833915d2) (w 0xe0c41786470c86 0x22ec25b88ed0962 0x1e54072889d109a 0xce405f83609a33)) (q (w 0x205c080816302c2 0x15a427a893d06de 0xbd42498d190a3e 0x1e543fe87b50392) (w 0x2fe13c827505e6 0x20bc32382131289 0x2fc088812f14ae 0xf5438b87b50f2a))))) (q (q (q (q (w 0x39444e8d1510f2 0x18c434b88af1a26 0x221c2e585c90926 0xbcc05b82f50c2a) (w 0x33043fe827904ea 0x84c5498944817f 0x1c5e1b8890685e7 0x854069802b1529)) (q (w 0x924125815702b2 0x2a4e0de807b19b6 0x205a689c6531125 0xe8c1998339049a) (w 0x2a4c3ca8cd9184a 0x2fc42682c5094e 0x39444e8cc10ffa 0xc0435288f6984b))) (q (q (w 0x2514036807511ef 0x84c1c58cdb064e 0x129c5498c25105e 0x39444e87fd109a) (w 0x2a4e16280bf1982 0x1d440b81eb0495 0x21343ca88f30672 0xac5cd4c25905e)) (q (w 0x1ec63f81590496 0x18041968c25037a 0x2ba4417868d0706 0x126c24e88bd0222) (w 0x12dc179863f0c86 0x21e429383d5116e 0x21342df80bf1526 0x1ff4072889d058a)))) (q (q (q (w 0xf5450b40bf9982 0xf7c08f8a4a942f 0x2a4e0de83a69497 0x309607a812717b1) (w 0x194c457836f1a1d 0xe0c1c58cde99b7 0x343e0a184c699bf 0xfbc67f81b7074d)) (q (w 0x394162841d04f2 0x33fe263838b0632 0x34561c582c5074d 0x1dcc1788915114d) (w 0x14dc4438d15037e 0xe2c072889d0a3e 0x147c4da4d1599fe 0x34543fe821319fe))) (q (q (w 0x33fe1c580e5113a 0x75268ac213064d 0x30141d387dd0372 0x4c43ca8d150ffa) (w 0x22741628cff0222 0x26d20eac38b01ca 0x7543da47dd8426 0x39466d85ba83ab)) (q (w 0x342416283a3017e 0x13145bd816099b7 0x336c1c18cb896f7 0xe6265cc1d5105e) (w 0x964199832f0286 0x2fc13d82791972 0x21a20eac1d5105e 0x9641a6439999de))))))) (q (q (q (q (q (q (w 0x6f45ce88869973 0xe8c1b2836f115e 0x32e41978383074e 0x340c40b82c50f2a) (w 0x18b605f862d1a12 0xe0c5cec24d0745 0xcd46818817058a 0x2dba316c62d14ba)) (q (w 0x96445f8a350706 0x229c17b82f5016e 0x2fc13c82750c5a 0x26d205fc1d510f2) (w 0x84c1c582f319aa 0x20bc66087fd05eb 0x21e4072889d017e 0x1845cf40bf83aa))) (q (q (w 0x2fb20eac237046a 0x1964449406180c2 0x2fc1058a77046b 0x12fa17bc0e5113a) (w 0x107411483ef19da 0x39405f84c903aa 0x18411c462d84f2 0x2fc13c84c90c5a)) (q (w 0x18617b887901ca 0xbc424b8bfd0c61 0x224c50785f7114e 0x105c2e582530cb2) (w 0x2fc10585c9083a 0x39444e80610cbe 0x133403d879480c3 0x1843fe81d50492)))) (q (q (q (w 0xb1413c82f710f2 0x18605f820b01ca 0x192205fc6ed0e9d 0x18443440e58952) (w 0x7562fd890680c3 0x331211cc657115d 0xc2c1d44253837a 0x18603088aa85ef)) (q (w 0x1a4a2fdc2dd1549 0x251a316c5270716 0x1ab436f46318426 0x13dc50a48ab8f8a) (w 0x28d629384bc917f 0x29762e7847f16e1 0x2aa25b7c3831801 0x190c62d4bed87aa))) (q (q (w 0x191c45b4bfd916e 0x330608181629973 0x33162e985d1120d 0xfba66ac1bd0751) (w 0x7b449c4cdb80b6 0x130443c49398ae6 0x34561b2830e99ff 0x1922674c52719d1)) (q (w 0x3b417e815501be 0x34661ff83bf0d4e 0x2d9e2c38b670b01 0x1a3268dc0ed1935) (w 0x199c2a384f7142a 0x347e17d830c9a3b 0x348629486010d19 0x2da2691c02d1615))))) (q (q (q (q (w 0x33fa5b4cd090ce2 0x33fe1fe83cf07aa 0x1ed465780b306c1 0x18bc417811b10f2) (w 0x55c0888cff113a 0x124c3b980770372 0x11ac2ad85650ac6 0x107413c85cb0c6a)) (q (w 0x3462059c0610b92 0xb8c03b81571606 0x2b3c37386e30de2 0x21342df83030752) (w 0xdbc33d85dd0ae6 0x13242b442798cce 0x5443e1455b8a6e 0xff4301807300d6))) (q (q (w 0x156c43c83d518ba 0x21342df8279036e 0x19ec2ee893d09ea 0xdbc43487b50cce) (w 0x274458186ac8acb 0x121417e807702ae 0x1bac27387190c92 0xc0c1d48acf120e)) (q (w 0x17742b9884d0b7e 0x18be333836f0cf6 0x21e427284e7116d 0x18bc0db855b194e) (w 0x1ed4434856516c2 0x16fc1b7893d09ea 0x15cc5ab8887109a 0x18be5838c888acb)))) (q (q (q (w 0x326a67fc50f0ab5 0x14ac2584d198a56 0x1672692c3d50936 0x16dc44e88930aca) (w 0x8ec059862b0b66 0x3222059c8a7110e 0x13c1c6802b01a6 0xc0c0ab815906e2)) (q (w 0xea44de83a70496 0x263c3b982db0372 0x21342df846b0926 0x1aac39e456580f6) (w 0xa142ef8acf0c57 0x24f433d83a90862 0x349e18186670b7e 0x24f2694c2fd1529))) (q (q (w 0x31cc2dd4d2b994e 0x159431a8d090b1a 0x1843ca88870ffa 0x31ce2e485cb114e) (w 0x12c696c6ad150d 0xdbc4e289d10752 0x55c069884d0b7e 0x92a697c07b02b2)) (q (w 0x16720f4c1e905a2 0x16ac44983031a5e 0x1842b28635113a 0x34be2e485cb114e) (w 0x156c45d8c7b10f1 0x21a417d839f159e 0xc341258af509ea 0x16fc1b781ed127a)))))) (q (q (q (q (q (w 0x1ec0f48667109a 0x34bc2ce87b5036e 0x18d444e85ab1126 0x15942e485cb00c2) (w 0x12122adc887114e 0x31cc2ad4ad795ae 0x1e545b480b30ffa 0x156e09c89e68167)) (q (w 0x6e444384930ee5 0x159431b4b69837a 0x159603085c90b96 0x13dc27c844b0e19) (w 0x159444385550aa6 0x134069802d0d4e 0x1ec1ff815702b2 0x11ac42685bf131e))) (q (q (w 0x17242e5863716d2 0x9e42ce456580c2 0x16cc44e8b6908d6 0x15943fe85b71126) (w 0x172c03086330c6e 0x205a13cc8a70b92 0x2cc13c45658cba 0x10b42aa40b38f2a)) (q (w 0x8ca13cc47507fe 0x1a9437840b38166 0x2da6171807300d6 0x344a639c387164d) (w 0x92c32b881703da 0x1ff416e879500f6 0x185c5164d138166 0x22ec346839d0cf6)))) (q (q (q (w 0x2cc3ca82dd0cce 0x1e5416e8a2c9a5f 0x185c4744a2d8166 0x24f433c839d1a63) (w 0x28b4235856d09ea 0x6dc3338d2f0a3e 0x11ac1cc4a2d8166 0x17dc50186230a3e)) (q (w 0xb740db8a2d113a 0xe6633380b30ffa 0x287c44e85bd19d5 0x1e5430a85770b9e) (w 0x20bc6618d090166 0xe9c1b7838b102e 0x22bc34d83990752 0x221c30a82dd1a26))) (q (q (w 0xe6668480b30ffa 0x28b622385fd0c45 0x8d605985cf0469 0x922661c07b07fd) (w 0x8443534ceb8546 0x8d44344d138dce 0x27dc1a88716846b 0x32a442685bf1176)) (q (w 0x19e433d84f909ee 0x27de33380b3046a 0x151c697c2dd0c49 0x199c11a867913ee) (w 0x1ff405983990466 0xe6616e83a2846b 0x27de33484e50cf1 0x34ce08a81190d61))))) (q (q (q (q (w 0x34d6335836b0cf5 0x13e44834d37920e 0x22741e784b89a73 0x126c50184b11a77) (w 0x34f611a80b30cda 0x1a0a69fc5ff0dcd 0x165a6a0c4f506ca 0x239431e81191926)) (q (w 0x241a6a1c5f71406 0x224c258845518c6 0x227425c8c8f079e 0x172c1c38d3d1a86) (w 0x8ec059884d0b7e 0x34f618c8795046a 0x241a6a1c3370661 0x261469e4d458506))) (q (q (w 0x23b4333838d105e 0x8cc45d82330166 0x351e02f89c09a7b 0x107411584b9065a) (w 0x352645d82328973 0x337c1b78337102d 0x8ac64788931456 0x8d42e58a03113a)) (q (w 0x34f443c86670166 0x32d411988bb0466 0xc8c17c8564996b 0x3122b2ca4f0222) (w 0xb5c1d14cdf833a 0x35226a5c3711a7b 0xa1430f4cb5996a 0x6f42014d498c46)))) (q (q (q (w 0x353e1eb86a69a9b 0x1b626a8c3bb07f1 0x87c17f8d538dc6 0x19ec2ea8ca69aab) (w 0x199c296852b127a 0x21e465a884d0b7e 0x1674119836f0166 0x19e4214861e9aaf)) (q (w 0x2dbc44e4d598baa 0xcdc0a18c391a86 0x8d611982350166 0x32d428f856510d1) (w 0x1ed411a882f0716 0x15aa2b2cd57110e 0x1a6c49e84f512b2 0x32d428f861506de))) (q (q (w 0x205c6ab88870ce2 0x342405982330aca 0x25666a9821e8acb 0x71c3da4b6f8bfe) (w 0x34e22b2c8870aca 0x6f44c2897f0606 0x2cc3ca884d0b7e 0x14a429182330cce)) (q (w 0x1a3c2ff8565196a 0x1ed411a882f0716 0x32d4333852710f2 0x8d605982330aca) (w 0x354e1c683870dd5 0x1a2c4c38d591666 0x32d442685bf0cce 0x205c2b280b30466)))))))) (q (q (q (q (q (q (q (w 0x8d440b8d4d046a 0x2ce3ca85650466 0xcc211aca21118d 0x2cc2b2c12f0672) (w 0x47c01286a68f2b 0xc9c63282450492 0x1d1c3028cb1054e 0x21342df870d0dea)) (q (w 0x28ec50e86fa9443 0x2ca50ec0b302ce 0x3fc0594cb581ea 0x344668880b29aaf) (w 0x198c5ac4d5b910e 0x2cc1c187b50a6e 0x2dbe5b786928cc7 0x2dc6aec0a1031d))) (q (q (w 0x70426a81030062 0xe8c6a986cf10d2 0x16fc20b82750752 0x1ed40e584f50292) (w 0x31ea6afc8870166 0x1864346868f070e 0x16fc4c28d5f059a 0x19ec49e8431109a)) (q (w 0x2cbc1244d5f8cce 0x16ea6b0c3a30706 0x349c2bb89c5196e 0x15a428f88bb073e) (w 0x1dcc24989c10c6a 0x5840328d6105b6 0x10742e586fb196a 0x24f427a80610b92)))) (q (q (q (w 0x72c09784a706de 0x342468188170f6a 0x358e3fe88a70166 0x16fc18981e50f91) (w 0x1f46ae4d65909a 0xe346b280eb02c2 0x2cc20b82750746 0x5826aec04309ea)) (q (w 0x1f243b980eb00fa 0x35741688acf05b6 0x21342df8d630086 0x4bc1b7893d0cce) (w 0x340c40b87b50396 0x2cc19e87fd1a22 0x35a601b84a49acf 0x13d468880311acd))) (q (q (w 0x72c097836f127a 0x2cc68188170f6a 0x35745678d649a23 0x58c6b180eb0086) (w 0x199c3fe8d5b1476 0x357c68881cb127a 0xdbc05987b5025e 0x9ec3388381102e)) (q (w 0x221c1198d0304ea 0x20465a86fa9abb 0x356c0b38a3b02c6 0x72c6af8d111aba) (w 0xdbc05987b5025e 0x8cc3388381102e 0x221c681827504f6 0x1ff416d83a2996b))))) (q (q (q (q (w 0x124c19e86630ee6 0x15a450e86fb0d36 0xc46768ca10ad6 0x21e4268813703a2) (w 0x19c41c080b3196a 0x24f427a827504f6 0x221c681881706de 0x329a018c2331a12)) (q (w 0x23b4347845109ca 0x10c4018882f0716 0x199c1b7867b127a 0x205c42685bf0466) (w 0x42c4ee40319a06 0x221e03e89108cc7 0x2776196820b0b35 0x8e250ec20b064d))) (q (q (w 0xe0c67e423991da 0x8e441787950cae 0x13d451a42398f6a 0xc429382388f2b) (w 0x15446a083a88473 0x2aaa65ac0310b92 0x5bc24a86fb0106 0x32d40df8773014e)) (q (w 0x2cc030841d082e 0x6bc0d980310a8a 0x261c2fe8d38996b 0xdbc5ff893d09ee) (w 0xe3465a88af0cce 0xb7434f8b9d0706 0x14fc42685bf0c2a 0x129c210841d0a8a)))) (q (q (q (w 0x342457e8239102e 0x2e763fe80310a4e 0x20c0b0865509b5 0x5bc05386fb1aae) (w 0x2cc68481bf0ee6 0x267a65ac0310a8a 0x241c336849b116e 0x11b412683a905a2)) (q (w 0x6bc65a855318fe 0x16fc1c1838d0366 0x10742a2853f109a 0x149c57e84a70842) (w 0x205c3fe8b9d0062 0x7b41f94cb58472 0x16ac1058893138a 0xf3c44e85a10b52))) (q (q (w 0x1a444a888b70c7a 0xc429385cb117a 0x1ff411c8817196a 0x2cc0978b9d114e) (w 0x40c05e818e87e7 0x13d443484970366 0x22ec49e86370706 0x22bc1c0869d06de)) (q (w 0x4bc5ce88a707e6 0x105c13d85cb04ea 0x14fc05980610b92 0x129c210841d0a8a) (w 0x8e440b80310a4e 0x70c05942759a12 0x11d41de83fe84f7 0x25442268a21191a)))))) (q (q (q (q (q (w 0x1a4c492823f173a 0x474088820d117a 0xbd446589470716 0x9ec13a882f0692) (w 0x2cc42687fd0f6a 0x205c68480310a4e 0x18f42cb423f8472 0x82c50b889c84eb)) (q (w 0xcf425389570972 0x22dc69d43f38166 0xfcc1c188bd12a2 0xc321f9c0310a4e) (w 0x1b8c352836d03e2 0xa9c2c9821f0db2 0x47c45e869312a2 0x232c4a3838b023a))) (q (q (w 0x2bf442685bf05f2 0x1ed20f8c0310a4e 0x8ec0f8882f07e6 0x7c611c8817047e) (w 0x26c211cc08719ed 0x304c09686fb0122 0x6fc3b98c250112 0x18420e8417036e)) (q (w 0x2cc1a180310a8a 0xfce27c8b3a847f 0x292a20bc11f0d4d 0xaac2cb441d8436) (w 0x8fc3da44218546 0xe9416e82530ffa 0x8fe45380310746 0x1540418a910df5)))) (q (q (q (w 0x94c0af87b50ee6 0xc405981b7037e 0xcc41998383074a 0x21e405981370672) (w 0x31b4207425383e2 0x1a1c218871b0c92 0x153c31285f70bfa 0xc340f6847f192a)) (q (w 0x12e6018884d0b7e 0x9140f5806d0d4d 0xbf419a8d610416 0x16fc37686e70972) (w 0x21e40598137109a 0x2bf416e838303e2 0x12e61c68253102e 0x12e2343cb2f0489))) (q (q (w 0x4dc16e868703ca 0xe0c0f888790166 0xcc225cc253102e 0x12e43fe88af867a) (w 0x7c443c80b3026e 0x41c0b244b98706 0x12e625c88a692af 0x172c31986530d39)) (q (w 0x151468480610b92 0x4dc59740618062 0x34040b045c98166 0x229e07580b300ca) (w 0x9241cf8d270465 0x2cc09b85c9114e 0x18541c181f110f2 0x9ee3da827b0972))))) (q (q (q (q (w 0x1f2432282151915 0x16ac44e827b061e 0x7b40f2889300c2 0x205c25c884d0b7e) (w 0x1861c687fd04a6 0x31fc4cf8d1d0465 0xb4458285510aa6 0xc343438641073e)) (q (w 0x21342df8afd00c2 0x7c443c80b3026e 0xc425c86150706 0x22bc3fe8253102e) (w 0x7c443c80b3026e 0x22ec58e40618706 0x249c18681ed1126 0x1ff4129881700c2))) (q (q (w 0x3fc48486fa8467 0x1ed43b98bd9184a 0x4dc01883a5037e 0x2cc19e81f110f2) (w 0x32c2030c0610466 0x16a43a783cf1612 0x1a4c10582410dda 0x172c2c689b515fa)) (q (w 0xb44018838b0b7e 0x1f7444e4233858e 0x18541d1838b0466 0x184417838b047e) (w 0x25ac11e830c8467 0x205c11ec2f90746 0x184417838b0466 0xaf400586c28467)))) (q (q (q (w 0xc3402580d30056 0xbe449b88d112d6 0x1dcc0448cf1102e 0xe940db81bf0f6a) (w 0xc40598149109a 0x1ff40f888790716 0x934030882f0466 0x6fc5ed40318b3a)) (q (w 0x8ce26684c280c3 0x7c443c80b310d2 0x21e466c80310a3e 0x552018c0b303e2) (w 0x2142059c0690232 0xf7c25a41f18372 0x237a11fcd330d62 0x14b4258824d889a))) (q (q (w 0x936225824c84a7 0x88a13dc5dd0cf5 0x12e6123824b053a 0x91a2cec38311d1) (w 0x19ac33d45bf809e 0x172e30f88a48b93 0x1a3a343c07b02a9 0x164c19346fb8716)) (q (w 0x1ac23dacc790ee7 0x2daa3eec40f07ae 0xc4a3fec5c10b8e 0x9ea40bc36d03e6) (w 0x24bc2d2427b86e2 0x21361b485c8905f 0x1b9a428c2dd1515 0x8c58848699632))))))) (q (q (q (q (q (q (w 0x8c015824a90f3 0x29c03e80629127 0x171c2e28648913b 0x22be36c84b8914f) (w 0x24260f2836d0625 0x92a497c66d081d 0x17fc34949b1850a 0x292e1c78afa9443)) (q (w 0x7b417c81e51189 0x2a2e0538062918b 0x2bee33783510d21 0x1922588c7090ae9) (w 0xb243734b198aea 0xdac68f4b1d85a6 0x16fe02485be965f 0x12d40258045048d))) (q (q (w 0x1a244ae45bf8b7e 0x257619283230426 0xfea59dc04507f9 0x2c625cec3d700da) (w 0x20c258cc6850bee 0x1d5a5ecc8270d2e 0x194c4404bdb85b6 0x2a6608e8a989827)) (q (w 0xde213ec03104f9 0xc41bb43798062 0x17ce01885f286ef 0x4a148c0310521) (w 0xc400c40138062 0x76018801c8033 0x31f2374c0310dd1 0xc41494c258062)))) (q (q (q (w 0xa4e21483f88063 0x23ca636c31b0c91 0x12d2479c12101a6 0x2b1263ec11f07ae) (w 0x4c3aa4ac58cd6 0x32d61c486ea9917 0x336615382a311d1 0x8bc17486091489)) (q (w 0x33c600e873699db 0x4c00e80190e95 0x2f2e17c8bca99ef 0x74645c0191915) (w 0x4c00e871299fb 0x340e57487c49a03 0xc32684c0910081 0x646784d118c82))) (q (q (w 0xa041d14cf18026 0x1baa68ec30d0dae 0x19f268fc36706da 0x15cc2c34d279a22) (w 0x70c0e787589a73 0x35061b689069a77 0x3126abc3690749 0x2d8c4224d5b8152)) (q (w 0x3fc3a94d5d879e 0x5c413e4d5f81ea 0xde40c78189012e 0xe541c9827c9ac3) (w 0x358e2b987c48727 0x32b26b2c16f0061 0x123c6784cad86da 0x646804d678912))))) (q (q (q (q (w 0xde4529827c9a03 0x35ae151821e94a7 0x1eea6b2c1271ac9 0xa041d44d6d8cae) (w 0x35c62ff868e9adf 0x323a6b2c01b1ac9 0x16926b9cb631426 0xa241864d758c4e)) (q (w 0x1a3c30c83a29aef 0xdbc33d89871aa6 0x32c41d14d798cce 0x121c2b64d7b8d1e) (w 0x266413e4d7d8d2e 0xe0c4ee49998726 0x35fe56783a293bb 0x2eba6c0c5ff0c41))) (q (q (w 0x20842d18a13072a 0x360e02688f2975f 0x82c11585971135 0x1e826c2c5c50b86) (w 0x58a6c3c7b90ca2 0x1f8a6c4c12f0396 0x203a6c5c7c10ca2 0x21626c6c88b0ca2)) (q (w 0xcc26c7c13f0272 0x30b42d34d918726 0x284c2d14c2d8b6a 0x35b66b687a09b27) (w 0x1ee26cac2bf1425 0x843564d979b1e 0x366e03b87769b33 0x3676093812d10b1)))) (q (q (q (w 0x1fba6cfc6090b45 0x13d43404da18a0a 0x30760df8c1c8d03 0x1fba6d1c0fb13c9) (w 0x14e46be4da58a72 0x36a621583f89b4f 0x28fa558c07f1561 0x49c39f4a3f86fa)) (q (w 0x36b634c86649b57 0x49c3d74daf8b72 0xddc18b4db18e62 0x2b3c6c04db38202) (w 0x2ac61758ab09b6b 0x82266bc5d519ad 0xa346168209801a 0x72130c26104c6))) (q (q (w 0x98a146c5050a26 0x31bc64348399072 0x36e614d8c869b6f 0x2fba6ddc1b917ed) (w 0x13646d74dbd8a2a 0x36862898da09b5f 0x322e282828d1915 0x35fa6dfc3090b0d)) (q (w 0x1ac0aa4d7f871a 0x17d42d24dc18232 0x371660688349b87 0x30b2396c6a70e59) (w 0x1c246bc4dc78456 0x372e1b789369b93 0xeda6d5c12d1b55 0x4fc39b4a119422)))))) (q (q (q (q (q (w 0x18ac2ef4dcd8272 0x373e24387ee8c57 0x37460dc82e10751 0x36ba6e9c3950669) (w 0x29641304daf868e 0x16d419f822b1b8e 0x29660b9818684c3 0x3222130c64d04c1)) (q (w 0xf3c6e14dd58436 0xbe408883229b87 0x2cf26ecc38b1baf 0x19b45014b3d837e) (w 0xdb40fc4ddb8a56 0x9f20fcc30f0622 0xea26eec2eb05ca 0xe1465a4ddf85ae))) (q (q (w 0x37861b2818e996b 0xcd26dec4dd1b79 0xcfc61c4de38726 0x379e1708a689bcb) (w 0x23126f4c3a10c49 0x16c4e048c583d6 0x37b60f685829bd7 0x247c3b24def8ae6)) (q (w 0x364c2d3491f8626 0x17a414786329b27 0x28061748a008c67 0x370a6f8c13f1381) (w 0xe1c50a4dc38416 0x6ca6f9c6910d1a 0x4bc0b34df58726 0x1ab468f4df78682)))) (q (q (q (w 0x2a5e2158a969bf3 0x55a6fdc20d128d 0x13646014dfd80d2 0x37fe54b8c149807) (w 0x1eb26e9c22f1ba5 0xb3468f4e01825e 0x7562fc81d49c07 0x922702c1e50619)) (q (w 0x1f442c4e0780da 0x382e0f286ea9c13 0x2c405682c1198d 0x2c608186dc815b) (w 0x36aa36ec4cd16fd 0x1a5c6234dab825e 0x33fe0e38cfe988f 0x331266bc5c119ad))) (q (q (w 0x170c0ea4cc58b82 0x2b615c80ac83ab 0xfaa018c1c30061 0x85c4b443eb8c12) (w 0x18260f688e0842f 0x2ac2470caf9133d 0x3d46b24969838a 0xaee15d83ea933f)) (q (w 0x29e21f5c07b18bd 0x1d464d4a79836e 0x2a5c3114ab188ee 0x317e03b8158952f) (w 0x8ac5d74d658372 0x36962998da4975f 0x2662706c28b0c41 0x32da532c39314ca))))) (q (q (q (q (w 0x2ac41fd4cb78bea 0x5cc0d74ab187f2 0x38460f583109c1f 0x15b2709c08302c1) (w 0x12242b64e15838e 0x386613a88c69c2f 0x1bb270dc16f0309 0x269a70ec2d7059a)) (q (w 0x370c34949a7873a 0x387e2938951136a 0x2542710c17909e5 0xd9c36b4a47948e) (w 0x7b448f4e2384ce 0x389617e8310923f 0x205c18981f50f85 0x389e08c84b2902f))) (q (q (w 0x88a714cd530749 0x12242b44223808e 0x2e6c24d89509c57 0x154c039846d07ea) (w 0x1fec4f0815918fe 0x38b625386a30fda 0xcca717c367150d 0x6f47164e3183c2)) (q (w 0x38ce32a87889c5b 0x38ca71aca4906f1 0x19543f84e2d9c5a 0xe9a71cc6a31c6f) (w 0x354c701c3a51c06 0x218c2e687649c77 0x14541bf86530d06 0x38c443087a91b22)))) (q (q (q (w 0x1d9632f834d0caa 0x21ac16e8b370491 0x12e259bc8610d2e 0x195459b44b983d6) (w 0x38e40a78e2d0eca 0x240432f834d0222 0x38c46c8414f920a 0x244085818e8ecb)) (q (w 0x53e0a78686966f 0x5cc0cb8c25018d 0x53e0a78e36832f 0x53c343c6551045) (w 0x14e405581b2829f 0x140c28885e4984b 0x38b626e85709b23 0x2ac0d984590199))) (q (q (w 0x53e0a78e329c73 0x16d46e3805f1041 0x38f6158827c9b8f 0x187a3dfc22b0f7d) (w 0x374c1bc4e3f88ee 0x390e32788229c83 0xc3c582838d1a81 0x191c31f849b117a)) (q (w 0x149c5238afd18fe 0x354a6a0c861037a 0x219c6a04e4585ae 0x26e42d24d41906e) (w 0x22f434683830bea 0x26e62938a470c7e 0x8ac32a8d411209 0x14cc62b4a47829e)))))))))) (q (q (q (q (q (w 0x1ba42f38d418bca 0x71c6c887cd0d2e 0x284c6f88dd28dd3 0x208422f87a90dd2) (w 0x129c52386550b46 0x53c11589010cbe 0xfe41dd85209043 0x46425780730d4e)) (q (w 0x25d40a98159022a 0x218c43581bd08fe 0x195441b886710c2 0x25c66f818a948f) (w 0xe4c12c825b06f2 0x8ac19a83331ba6 0x2440e3819684b3 0x96e68f8816832f))) (q (q (w 0x96c16685ff0559 0x1b7c35a82210146 0x205a051c6ad0d4e 0x3452110c38d073a) (w 0xea2051c0a305fa 0x62a12dc3a51c8a 0x2440cb82210146 0x1ccc032807300d6)) (q (w 0x4fc09c815302aa 0x71c12c84550222 0x1ea46b285150ece 0x219c3e6886310d6) (w 0x291c32a8905106e 0x16bc2d9823b0b1a 0x38fa051c821029e 0x53e63a840f0ba2)))) (q (q (q (w 0x7d454283bf1215 0x126c631870c8443 0xf2a12cc4b31092 0x99468f42cd8866) (w 0x1ab412dce3b04b6 0x28e051868684cb 0x14ac38484771aa1 0x1fc54545d1895e)) (q (w 0x242e17d830e9043 0x28be25b8a2f11c9 0x8b2051c0a31c65 0x46c63c85f519ca) (w 0x241250ec11b143a 0x2392051c0a3181a 0x33a42f08a479b86 0x318e07e8754950b))) (q (q (w 0x17924e9c0fd13a5 0x35bc1894cdf8912 0x46c5424ce586da 0x2bf45b74a858a4e) (w 0x28e0518e3296df 0x33a629388bd1c3d 0x169268ac60d0b51 0x18a4313825f197a)) (q (w 0x189e2d9856d1afa 0x35f431382091381 0x8262d9856d1aea 0x2d8c3df805f175d) (w 0x17d447346278b5e 0x18a65b18c8f079e 0xed2473c2db0495 0xf0c2118019003a))))) (q (q (q (w 0x8c41964b63878e 0x5440348264975f 0x374a034c0ed01de 0xde471684390322) (w 0x14cc2f28653087e 0x1f342538dbd0a72 0x1ba221cc7a9038e 0x71c25384391b4e)) (q (w 0x147c62b44398f52 0x82c1d4814b145e 0x1a412582490616 0x219c41b84a705ba) (w 0x246a21fc7a9038e 0x21ac6d38d411c6a 0x10e41a687f1087e 0x1f3428a87a9038e))) (w 0x129c32a882310c2 0x21cc0a301d6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14563614787),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,549711874340248883555130851476),(31,108312969494662),(48,53330475032593),(52,279806487847924660851909500937),(81,9335092931777203462164),(86,1040449173412110479),(88,10268876934),(89,391835709247488007),(95,1652879341253935148),(114,4501446958981254275122),(123,65289927187903518518485139),(144,548888),(167,1010193228270035550899649757250),(186,860283196406923411),(189,544759511306622051278283489413),(200,8228238736213790589068),(203,68007944116079295816859781),(234,279808000370424893023302664236),(235,1182075622925584638699248678375628351238979588),(236,8412530502476195242009),(237,17614096554156082120619024945135108102),(238,218259904036963),(239,968378385771577503),(244,55528357437448),(248,62126567923729),(251,10773132750418941878276),(252,88255274419400942389723140),(253,2271899778577775274351287710793772),(259,101167217877125),(260,1569464772939274851860905469524565156287690835412972257440),(267,56628540219439),(270,10846928735012546469894),(271,10847144907794660253702),(272,55528894136325),(273,10847144912193109417993),(278,391851654649405465),(281,999917329071677590),(282,508967237945180222),(283,1035923583082487942),(284,6789163015433339715717),(286,279256165937225769),(287,1012666085185398941849200246788),(289,8301863579623441465480),(294,8389255239),(297,68725315878991),(299,9187491977934352736390),(300,2292174759029812583535615030771716),(301,1819516378978623520),(304,9187518997881305858217),(306,279806487847924655903637291012),(310,15053047628335000698926),(311,1806001728584532012),(314,67627347927078),(315,138551150149807),(316,53331481591816),(317,68727664844845),(318,102266259734690),(326,123709890871443),(328,633901471333153050184327495884),(329,51132458647620),(330,1067474069577007252),(331,824258249356419222),(338,30239925592079),(340,3691380768),(346,131957436039345),(349,72846599139315178533879943),(350,84023517582450822507331602),(358,125358352932996),(362,32988368936977),(377,56629546901545),(378,56630687752233),(379,238717171012993045),(385,8389091360),(387,16106971203),(427,548905),(431,1135011022027194523),(432,67102098387169056237207694),(433,104466222637215),(442,37480611392548597437677612),(443,103915996954786),(444,139100905914530),(457,860288145685758111),(460,62126568210473),(469,80273342496835),(474,887298196832829572),(475,896305396087570564),(480,1459221259950268420),(484,116561924366468),(485,125358017388676),(486,125358554259588),(494,463924642990972935),(496,12027736550504854511622),(501,391843406902665236),(502,14966907031),(503,126457663250566),(505,563003284902903825),(513,68723637919776),(519,15053020595190753755202),(521,923326993851793540),(523,119989097627488584571437060),(524,932334193106534532),(526,56630687752199),(527,986377388634980484),(528,56631426015279),(529,119860593524899),(540,348491185593017248962010416984450901909529),(551,4058707082415199346758),(553,101167351906367),(554,7584014415),(569,123314603042287727034376258),(591,1751949738842415122),(604,727939572700690847966047551493),(606,62128917299292),(613,977398225181523992),(639,307041169708493862060008505410),(656,119687567288493311217205314),(685,117110270582931),(690,855784546662342809),(698,222108194734179),(701,37782953708079925550268453),(702,247720521641435143),(711,4095641109555126394930),(718,12818817134),(719,1121523314164293729),(735,391858250309730311),(740,68726724984891),(741,1080924390957080656),(744,8214655695968065907621125023088663),(751,13429734148748914294828),(752,423386197419933718),(753,110016271317446433922424869),(754,119860996194508),(757,633898146676441616215547707565),(759,626464158473250091408106291333),(760,53332488675408),(761,8301953676907440758934),(765,62125158727705),(770,13503521126143398363182),(772,463926290647785513),(773,4612194984565687156772),(775,131957436235982),(776,131957436039342),(777,131407076245678),(787,4868350302393745238611527910817951),(788,8523427186985136799831),(789,277331515939669825596911108140),(790,60479649800247),(791,20771337619641134942900394858547036164),(792,56628540252201),(793,77380587593335931865112749),(796,8523364128893101547655),(816,990910679572709445),(817,1031445275444158597),(831,68726725247036),(832,121504424362044),(835,16980033590),(848,1751936540138848260),(849,22542136057876),(850,1769950938648330244),(851,1787965337157812228),(852,91820294217736),(853,1751958533056086060),(854,1823994134176776196),(855,3318039),(856,1842008532686258180),(857,968374535400382488),(860,3252501),(861,2435204416456364179460),(862,3350805),(864,3252503),(866,16980574328),(867,15089679859869974413318),(868,3219739),(869,3318043),(871,3318049),(872,3350817),(874,3252517),(875,2028404386586195586886435954900998),(877,3252519),(878,999917329071923353),(880,3350823),(881,1769972931565568044),(882,14646976032994075500562),(883,1783483730447679532),(885,1819512527466643500),(886,1842030525603495980),(889,14352044320389790793794),(890,14499618272979467206722),(891,14794766178158820032578),(892,62126433837088),(893,8188182583),(895,3252549),(896,3318085),(898,3252551),(899,3318087),(900,14942340130748496445506),(901,1787978535861379090),(902,14610298737421724516418),(903,1801489334743490578),(904,1837518131762454546),(905,756685010740740136),(907,2535563670948496279326199804018734),(908,3318097),(909,224307217989731),(910,15053034108739421585474),(911,3318109),(912,3318111),(914,12876304794493026664514),(915,80273342496875),(917,12950091770787864870978),(918,1580799754298769412),(920,1026900988382969956),(921,116558031536260),(923,1134987379439861884),(924,1080944183911415920),(925,963850593599782998),(927,819735405523927094),(933,1035908187637710950),(936,684627416702812184),(937,1008886589873487968),(938,810728206269186100),(941,557135889458790364289495687303),(945,262470492037476332793527459884),(946,828762948294140054),(953,4095641094161963606038),(962,5839020087),(963,454900949786730537),(970,121503618965591),(979,86871217586308),(986,463909798443147286),(991,8560329699375181013126),(993,2150098844208105591415719610859524),(994,88859848212345678522023942),(996,2150098844208105591415721020260358),(997,990910679572709517),(999,981902380337037398),(1002,262471701406026817888745537580),(1006,2150158273491163044394182490865668),(1007,55530034888709),(1010,8117540287062320873620),(1015,1117012568181407864),(1022,8389484597),(1028,7268841412844082880644),(1035,262473816140686350512724017158),(1039,1491011),(1040,59848063818106017361830023),(1047,8560329690577946525758),(1052,574473093789347041394067308676),(1054,68727060865041),(1056,2048766033420227578026672261546020),(1057,86871083065377),(1058,1035926876180766772),(1060,14647138180723541983236),(1061,86871619936289),(1062,8389492795),(1063,1080990366486618164),(1064,7584178217),(1066,77380144799411771899838671),(1068,1116972980930379896),(1070,6752319063033396625460),(1076,262474118076966323544475885574),(1084,22542538678277),(1091,7969709596305851031687),(1097,26391030702085),(1102,59847953106113079178043527),(1107,7181320242),(1109,2089330846582459044890558647549956),(1111,118478493701241618152095750),(1115,56631157776466),(1116,62129319895102),(1117,8389378110),(1118,6308913214),(1119,2535576054278599099717986134999084),(1120,108313439240333),(1121,563003286044123168),(1122,2150098843603716500108249126813702),(1123,67077793439806),(1124,67624126308374),(1125,6308683798),(1126,1121500773102117017),(1127,51682885394454),(1128,34088551882774),(1129,6936791011218947203212),(1130,84122774044758),(1131,12147720312),(1132,60480052568134),(1133,936832844864536709),(1134,977373488384573480),(1135,8389509214),(1136,4501510013224797978668),(1137,1121520016703086742),(1138,60479448473622),(1139,22542404427784),(1140,8389509182),(1141,8188051511),(1142,8389378103),(1143,981897982155882520),(1144,2875675),(1145,1992356458997481521156),(1146,7010478905023045746830),(1147,212945636062480593548761677828),(1148,30240126828564),(1149,30240126607365),(1150,999917878961823879),(1151,9445872508951536042172),(1152,2072696),(1153,16980017204),(1154,2072628),(1155,262470492037476332793191841836),(1156,29140078370836),(1157,32989308690452),(1158,65289853382897431336779828),(1159,7969804171898159956020),(1160,7969709596305850957959),(1161,10268876852),(1162,62129319952446),(1163,833250047327371304),(1164,9445872508950931939516),(1165,1153060609002676412),(1166,10805780576),(1167,77380587498685011130130452),(1168,8302007694811517321352),(1169,8302007728899599098006),(1170,6510305342),(1171,6308741171),(1172,1013432526134640680),(1173,32988100558865),(1174,131407076188334),(1175,15053097165180512075842),(1176,53332152868886),(1177,968375087236669593),(1178,4026982432),(1179,32989040254996),(1180,4612194981816908029993),(1181,68723168157732),(1182,8389361724),(1183,8389492796),(1184,8389361717),(1185,4612194980714644938793),(1186,3691397158),(1187,3691421734),(1188,454896551270432809),(1189,7969822190145161461893),(1190,1008928926440472731),(1191,554661822473859659052858130574),(1192,53332153090118),(1193,13540387581146570522690),(1194,2271904730338006202848682145497134),(1195,65289853400911829846261893),(1196,262474118076930293647676858374),(1197,83572547723273),(1198,1010189298707611369461237751830),(1199,563003286044147789),(1200,32989040255012),(1201,67627213692964),(1202,139102919516319),(1203,122060556427423),(1204,779215654939140231),(1205,34088551882790),(1206,454917442998018089),(1207,824242304827154456),(1208,454892702644117542),(1209,8389492828),(1210,62128917299232),(1211,68727664771125),(1212,16711352344),(1213,8855464076159572877366),(1214,62128917282848),(1215,62128917282841),(1216,7674638255618497036424),(1217,68723033899040),(1218,68727664943149),(1219,563017031214342189),(1220,4612235519708495314993),(1221,986407080079646870),(1222,563012079385387040),(1223,43985163067417),(1224,130300517498933),(1225,9445818464106941358256),(1226,53330005327897),(1227,53327991832584),(1228,549700692219197857197966221462),(1229,117658348167263),(1230,38487470710809),(1231,8191345248616664211603),(1232,563017029805252677),(1233,12818792558),(1234,8191075032088595030158),(1235,553977392339886100),(1236,7584096323),(1237,563009333827764284),(1238,68725651431484),(1239,508962286787174438),(1240,490917101146767368),(1241,92368640614409),(1242,51681207705638),(1243,62129319895062),(1244,8560329682331609342039),(1245,247715573369208839),(1246,26391030841369),(1247,53332488675360),(1248,117661570228358),(1249,30240126844950),(1250,454892702174330888),(1251,4169464113549619372064),(1252,1013430327178879174),(1253,47833453846550),(1254,22542136057878),(1255,563017031214735452),(1256,238708374114467845),(1257,8117526762517664358547),(1258,7674638263316085088398),(1259,68725651243059),(1260,563000534983155732),(1261,72845455256526777146785932),(1262,55617339886204343890264127),(1263,454892702174330905),(1264,963862685744357416),(1265,563003285842878496),(1266,87421241950355),(1267,117108659896467),(1268,16711843964),(1269,16711581748),(1270,2039932),(1271,60480052420678),(1272,8117553784115428581524),(1273,11207630901),(1274,7969822189595405762708),(1275,68726725271643),(1276,423386197889835033),(1277,116560514719895),(1278,495452589698629654),(1279,68725987008567),(1280,72845455265533977341075592),(1281,67077793439838),(1282,963857191877664901),(1283,1013428677844263110),(1284,972895730301067411),(1285,563009333827960868),(1286,68726255394893),(1287,60480052568102),(1288,7342632904284024488068),(1289,131957435981998),(1290,33551491928950896100589612),(1291,56631157776422),(1292,7969822193993922060423),(1293,62129320009766),(1294,8560329629548071542809),(1295,62129655570480),(1296,62128715710511),(1297,77379554463065167451390111),(1298,77380144799408473029337248),(1299,9445746394416664912032),(1300,9445746396066469306528),(1301,563017031214735420),(1302,62128782958640),(1303,1040422779696635926),(1304,828762947891208286),(1305,563012082606833700),(1306,62128917282903),(1307,101167352037399),(1308,101167350997015),(1309,7969822190145161576581),(1310,9187564043226247266488),(1311,1139511872942538905),(1312,62126970576913),(1313,62126970707985),(1314,71937838568131166416920721),(1315,70126220356796744439488534),(1316,1040432681274695839),(1317,6308716599),(1318,56631157776406),(1319,1013431976379195542),(1320,846777897163235461),(1321,626464157218722869561577955476),(1322,131956832108655),(1323,56630687973398),(1324,8117553768722198593676),(1325,77380587521266241387331744),(1326,563012082741321825),(1327,828762946817564807),(1328,1040432681274491015),(1329,60480052453414),(1330,549700692145365843807275499665),(1331,67103352950413652806238343),(1332,62129319575569),(1333,828762946816958503),(1334,131951059410985),(1335,67102172214685994126139542),(1336,62128917086216),(1337,72846082459336082153635976),(1338,56631627399206),(1339,56631627538470),(1340,9445746396616224137249),(1341,2150190453584585897409895756611588),(1342,14647012062339038109700),(1343,499953440211329074),(1344,954862636805177476),(1345,508967237811044429),(1346,8560329635047307403289),(1347,1819512527466668073),(1348,499952890321297440),(1349,59847953106111429574983815),(1350,968361341395042451),(1351,118208171507859),(1352,118209647992979),(1353,53330475089945),(1354,25994340335139282386731012),(1355,20605326119331164229889256190315462700),(1356,47832917008403),(1357,34088551653395),(1358,45633893752854),(1359,37480611536681379444654146),(1360,37480611545690227966836802),(1361,463924642386993193),(1362,26391030824985),(1363,9150589481488032718968),(1364,62129320009798),(1365,7674638256168252801157),(1366,3691388975),(1367,247725470047715335),(1368,18777495598732707489532599266479063046),(1369,7584178256),(1370,563012082741321796),(1371,138553766846531),(1372,16912310332),(1373,68727060865084),(1374,1135032464650936380),(1375,999917878961037335),(1376,9445818460806795092077),(1377,8389484636),(1378,563003834994483255),(1379,7969961827575153287318),(1380,68725651243067),(1381,68727060865116),(1382,247724370938896392),(1383,8187682863),(1384,563017029805056045),(1385,12818563155),(1386,7674638256168252850309),(1387,2271892347914856037619194541916176),(1388,30239858483222),(1389,5030592243528567713122289458528404),(1390,7181475876),(1391,990910679572062229),(1392,247725470584791078),(1393,688378080897308045903734677522),(1394,8389361723),(1395,53332622934041),(1396,56631425687559),(1397,56631627227183),(1398,59380540940324),(1399,56631426277455),(1400,54429986775062),(1401,59380540940356),(1402,55531578957860),(1403,1751951388109856789),(1404,876638),(1405,6308732987),(1406,770107),(1407,16912916604),(1408,1482876),(1409,56631627014151),(1410,67076719501344),(1411,68726255132717),(1412,53331616120840),(1413,2435204417556077133828),(1414,216060074876946),(1415,53330877554705),(1416,262474119626695511910847709250),(1417,1026940575633997924),(1418,454889953395154949),(1419,3221610528),(1420,122105677245192745599516722),(1421,53332622827552),(1422,14610330271413866733609),(1423,972895727079120967),(1424,14610325770565971460142),(1425,67076719501374),(1426,7181475908),(1427,7382483003),(1428,72845418376549429549342860),(1429,8892371093253319286929),(1430,68916704534140921744228452),(1431,68723436593188),(1432,8892262976071775912072),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,8117526762517664243845),(1436,1080987069898653895),(1437,43985162919943),(1438,6510329873),(1439,122060220317767),(1440,122060219670551),(1441,1040450275608019079),(1442,72845455265533976401526924),(1443,68726725247067),(1444,68722698330144),(1445,8117490733720645304465),(1446,62870636662092569238446220),(1447,72845455265533977341075596),(1448,53198639737299335484866695),(1449,131957436063918),(1450,463926291117498400),(1451,68726255534157),(1452,8302034750497363517593),(1453,56628540227631),(1454,463901001544548359),(1455,144296838723706290810476723457673614475268),(1456,56631426162767),(1457,1031444175731146949),(1458,9150566960191495512184),(1459,88255311515560969450618884),(1460,18610530701354691351287750754771795977),(1461,68727664902197),(1462,53332622385169),(1463,2292174759332043925830588197822470),(1464,62129655570512),(1465,557139212270719285252192338054),(1466,68727060881502),(1467,563012083211083824),(1468,563012082606833717),(1469,569517707998561897618575900820),(1470,123709487833241),(1471,999917878961954969),(1472,65288783476248604302254213),(1473,972895730301067417),(1474,126458804101254),(1475,1035946675980648582),(1476,7969822189595405721735),(1477,7969822190145161560199),(1478,55617339674526364237086783),(1479,6789226046583313539159),(1480,1121527164670107745),(1481,6789122479188201316485),(1482,6752265023136403062824),(1483,9445818464107209556049),(1484,1121527164602982497),(1485,2150168177918503742550628370685956),(1486,47833319546887),(1487,972895730301067399),(1488,6752269527285920596103),(1489,3691397142),(1490,563012082606710825),(1491,68726054076466),(1492,53327991848980),(1493,548872),(1494,67074706038837),(1495,8523251547150365147271),(1496,8389156914),(1497,7248584771),(1498,1712195),(1499,8302034753247350751377),(1500,72846488485888829802291340),(1501,68009715161149554038136982),(1502,6510272579),(1503,441397847553171511),(1504,130857454854279),(1505,2150175605558518084890695901233196),(1506,5839020054),(1507,55529833930793),(1508,563000534513369133),(1509,391858251249393671),(1510,14295203907),(1511,14832083004),(1512,59928753053766),(1513,2072643),(1514,77379554490087314904318097),(1515,118761685901462),(1516,9482765964655509372982),(1517,684626311486185496),(1518,14966300727),(1519,122060287959175),(1520,9445746397715736666272),(1521,8302007728900203028615),(1522,8191327264457945768071),(1523,72846340682231216505757705),(1524,68727060881463),(1525,999917328065093767),(1526,62129320009815),(1527,9445746397716005191839),(1528,3691421718),(1529,8302007711854148878472),(1530,67102393472023290648313991),(1531,17593863946257),(1532,463924093772029993),(1533,8302025743848535490655),(1534,60480052510807),(1535,68726859505751),(1536,68727060881470),(1537,9445854485756329459865),(1538,4026982448),(1539,8117490733720645353617),(1540,8302034753247350751391),(1541,8302034751047790600351),(1542,47832447229977),(1543,7584202769),(1544,123709958086810),(1545,139103254118496),(1546,62129789599785),(1547,999917878961758361),(1548,8892253978219376681096),(1549,11207630898),(1550,6510313489),(1551,1117020816129425449),(1552,1035949974583173326),(1553,8781690619454541864968),(1554,68009715161141307633746065),(1555,91812442480648),(1556,8302007711854148894868),(1557,9335137994716412084412),(1558,9187518997880366219398),(1559,1008928926910234782),(1560,126457663250599),(1561,968378385838825625),(1562,68727060865077),(1563,563005483322351657),(1564,1040432681274646678),(1565,7969961814377993674887),(1566,1008928925903593630),(1567,1035946675980648595),(1568,9445746396616225054880),(1569,53332488675353),(1570,7969961814928152273044),(1571,9335137996365679403184),(1572,1040432130579177622),(1573,454893802491289620),(1574,463926291520200745),(1575,463893304023654407),(1576,463901001544704022),(1577,47833453633555),(1578,56630687506451),(1579,5192910944804581875748044407046296),(1580,33539064520742),(1581,60480052543575),(1582,60480052568151),(1583,17593863929873),(1584,423386199231766547),(1585,7859123705255805616180),(1586,47832447107091),(1587,1117010363385913439),(1588,7010555477762455486575),(1589,9445818456959444689056),(1590,4501446951832817950759),(1591,62127776063527),(1592,68727664771117),(1593,901179),(1594,7382720599),(1595,68010268423848631332905102),(1596,60477300727830),(1597,262472003526792244406432153644),(1598,47834259185671),(1599,53332622811168),(1600,7859069662060277170216),(1601,17946728128607861300258957993254961196),(1602,136903760986136),(1603,252559716987521837668862312452),(1604,262463237744553761983627837444),(1605,8302030241950336450612),(1606,18611443528643608144297874386730500100),(1607,1071983720276615337),(1608,1134986279256858705),(1609,262460819745340580137078677510),(1610,62129789739056),(1611,60479649800254),(1612,1008926177124515936),(1613,262470492037476332790507159556),(1614,53332153065540),(1615,495452587550883862),(1616,999917878961954963),(1617,454892702778335252),(1618,8560118009301034123397),(1619,32040076413534073967444034),(1620,67077793480783),(1621,5839142991),(1622,55528894382125),(1623,1044962121572753543),(1624,13503521126143398363185),(1625,391847256133115929),(1626,1819512527802261548),(1627,127006881472551),(1628,56631157776435),(1629,68725987008574),(1630,117661570228361),(1631,454892702644117512),(1632,7969952807728964640918),(1633,43985028849689),(1634,279807395833728110513388732462),(1635,8781690628261239111814),(1636,968375087236694169),(1637,11878760503),(1638,7969822190145161576595),(1639,7969822190145161552008),(1640,62129319977008),(1641,563012082741321776),(1642,53330340872217),(1643,309519165997544756919495245870),(1644,8388993063),(1645,126457663250575),(1646,454896551270359060),(1647,8302016734450324963473),(1648,65289853400915678338285701),(1649,104465954168871),(1650,29140078297108),(1651,55531914371117),(1652,8560329635047307460663),(1653,283753167957860360),(1654,8892371075658985758865),(1655,9445746397715535364256),(1656,1135026966690889852),(1657,3210048751038498021398),(1658,549493036447842323),(1659,1035947774888738918),(1660,423386199232012307),(1661,7896134314484615553175),(1662,981897982156111924),(1663,1013428127954239647),(1664,981897982156013608),(1665,88859848212345678522023959),(1666,1842030525804879918),(1667,56631157776446),(1668,7231862348606625349765),(1669,2150190453584401461496005454520324),(1670,53332153073696),(1671,999917328065290399),(1672,67623992074276),(1673,17613609726801645310645872814238875652),(1674,1040445326665048230),(1675,125907773202564),(1676,2150170652891555898194179481714692),(1677,17614096554156082120614521895129235460),(1678,2028404387190916764624879892971526),(1679,1819512527668027438),(1680,67077122302031),(1681,2545947948336170573830),(1682,6912958551),(1683,563000534983155748),(1684,212945636025596127444004290564),(1685,309517049897745085402662322236),(1686,262463237744567271133242507268),(1687,62129655382057),(1688,563012083143811134),(1689,15089828501747556081668),(1690,68726724976693),(1691,20771378196846996932004104412875571244),(1692,56631627382820),(1693,10805780496),(1694,62126568210477),(1695,14610330274165867102252),(1697,855784546662424726),(1698,2150158270771006118243477641109550),(1699,117661570228375),(1700,62129789599789),(1701,68727060545581),(1702,563003283896442905),(1703,14647106646730057334788),(1705,222108462866476),(1706,2150187974379703077300932383662086),(1707,68723637968928),(1708,563017031214809165),(1709,53199193144132843315757192),(1710,69217755492009345446109236),(1711,1008890439170834528),(1712,626464157218677832465725423761),(1713,88859848225856477404135430),(1714,1677885457),(1715,9298172442926566744188),(1716,8117540287059636330629),(1717,10847144917140509089798),(1718,10604216372),(1720,67077793103919),(1721,8855477612800871088297),(1723,490925348289396781),(1724,1819522976518586421),(1725,110621214004751793209720892),(1726,76473450434700800018735264),(1727,8187772975),(1728,62129655119919),(1729,2619680866042317545476),(1730,100616656707691),(1731,10604183604),(1732,68010047175525681025196180),(1733,10939727924),(1734,123153356161076),(1735,9150409306713055330424),(1737,1080991469421314214),(1738,131957435982015),(1739,1116993323036344440),(1740,1824030971037630470),(1741,1116971880478351369),(1742,9150301217023463555192),(1743,1085495069048692902),(1744,1117016417478754424),(1745,99516473852051),(1746,9150598493085333971064),(1747,76473450434699699634307231),(1748,59928551669828),(1749,716156463525953590),(1750,9187564043776003080376),(1751,1121528813467279513),(1752,8412404431376664789092),(1753,6789217066326187851929),(1754,67077793480751),(1755,2292164849161604518157858751168516),(1756,433309843793433652415088869380),(1757,1677901841),(1759,3726683693039764267029),(1760,47830433693703),(1762,9297978736457355272217),(1763,9187518997881305768087),(1764,309519165886864292477909090357),(1765,68723168157716),(1766,9297983259302731743356),(1767,74962293160180313788874872),(1768,62126433706001),(1770,17614360195764928077432756408097587204),(1771,83017289097269),(1772,10133889077),(1773,62129319927895),(1774,837766848812695697),(1775,62126433869856),(1776,990879888884990013),(1777,6752283041383941660822),(1778,1121523313090568342),(1779,7584145425),(1780,508966136889974817),(1781,117661570228367),(1782,486444291670319145),(1783,486445391383273513),(1785,36876037950913222093062188),(1786,549700692145365843807275499662),(1787,75263602088697212062343304),(1788,262463237855265752722788368388),(1789,30240126918697),(1790,184665178586136583),(1791,20605326119331164229889256190315429929),(1792,1008906932113825888),(1793,14905478176593488027680),(1794,270245118056177705),(1795,26391030841351),(1796,74959046177398833338679416),(1797,122105418752059091603234853),(1798,508967235126427693),(1799,8191340761509778415766),(1800,238718270792957957),(1801,65287897906426778783719557),(1802,9445746397716005126303),(1803,77379554490089513927573649),(1804,508967237945114662),(1805,6936696435076278411404),(1806,1842034377115516977),(1808,999920078253678751),(1809,247607957310054215329660420102),(1810,29139474219027),(1811,423386199231766535),(1812,1819512527600844832),(1813,68010268698602297288294545),(1815,14905446626656480796713),(1816,101167352012950),(1817,16979787800),(1819,16979918888),(1820,512564606734553706001419346056),(1822,860289795288826018),(1824,76473081337668294872916118),(1825,16711598134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d221fc22b1371 0xe92374c1bd0a4e 0x16cc21f4d41837a 0x9f41c98362887f) (w 0x29241bc86830bd2 0x154427a843f069a 0x6f437487a910d6 0x149c32a88230f9a)) (q (w 0x19841ff43638872 0x99221cc46b0ac6 0x3b407781190296 0xff41dd87dc887f) (w 0xfdc30f466187fe 0x17042e18891164a 0x1f7603586ad04b6 0x229c448830915b9))) (q (q (w 0x1f740ab84ab087e 0x2f12184c0ed01de 0xc243eecbab029a 0xebc1d884b08613) (w 0x21242268b208763 0x992524c4b711ca 0x55a132c15100d6 0x5443304b2180d6)) (q (w 0x189c23588630612 0x129c28f852b0ad2 0x219c41b80ed01de 0x21ac22a87a9038e) (w 0x18a412c88628613 0x129c26e84550612 0x219c41b843f01de 0x966051851510d6)))) (q (q (q (w 0x31ec60a842b0c41 0x28bc1c683870d16 0xc2c0f2820b0746 0xb74034824b0492) (w 0x21ac21f82590fe2 0x1954411883710ce 0x1a61b180a30d3e 0x1a5c12cc65510c1)) (q (w 0x3232034c36300d2 0x126c63a8925071a 0xc26293846d1736 0x219c0de855318fe) (w 0x1a7c30a8655106e 0xd8c03485450a4e 0x1a605180ed01de 0xf021b1c6a5115d))) (q (q (w 0x5bc39946278dfa 0x18a60c4818f0122 0x37f2034c0691209 0x46459048af8232) (w 0x12cc15588bc9643 0x259a472ca4911ca 0x46c4984a498a32 0xb40158584964b)) (q (w 0xbfc6438811198a 0x35c429585af0c8a 0xf5c19183271532 0x8b44658a1d08aa) (w 0x232418c881f0b1a 0x161611d811b0716 0x2a6444982110d75 0x16143f482dd064e))))) (q (q (q (q (w 0xc6440f811b1032 0x16cc50e45858716 0x7a437148c98716 0x2044302807b0e8e) (w 0x14b42d582ff041a 0x2874191832718f2 0x185446487e91196 0x303440a838b0b0a)) (q (w 0x1a408d80a30b1a 0x7b40f281d680d3 0x1a632580688147 0x154a0ebc2f70495) (w 0xe1c54342f7837a 0x28a2c2c3a9074a 0x28e18c881f05f2 0x31a465c5e910d5))) (q (q (w 0xf2c543c03b006e 0x35460348e32991b 0x35be295849b0965 0x126c4728d830961) (w 0x3c26bac1210a56 0x4843508d838d6e 0x188c2ec8d3e9b23 0x1c3458e84770c4a)) (q (w 0x3644015830c8bb3 0x33e624e8cf8963b 0x379269fc1c51ac1 0x12742594d619b8e) (w 0x3642479cd9111e6 0x29c0634dbd81a6 0x257415186ec9b87 0x4746328a9919f2)))) (q (q (q (w 0xbe462588c5093a 0x257647c8937050e 0x2574557c11f155d 0x12ac58c495d85f2) (w 0x19bc59383230d22 0x2abc46286ad071e 0x16fc64d4b1985f2 0xb41dd8d751956)) (q (w 0x1e1c189864705fa 0x312e09081ed1292 0xc4a050c2730141 0x9b2139c78715be) (w 0x2c7449b426d8dda 0x27ec6244adf85f2 0x168c6ca85a6963b 0x25c410583350b7a))) (q (q (w 0x1fc416e865310c6 0x2c7643589fb163a 0x202a64dc65310c5 0x2c766a88655163a) (w 0x1ea46d381730bc9 0x218c48f80eb0312 0xd9428a88ff1236 0x312c64d491f8d2e)) (q (w 0x185462487f1123e 0x163418c89fb163a 0x21844338d510292 0x70258ec6551016) (w 0x17fc607814f0da2 0x4842e88d1f04b6 0x219c0a488630a5a 0x219c5b7865310d6)))))) (q (q (q (q (q (w 0x47c56f836d128e 0x5241c58a9917e2 0x36420a7c86b0b1a 0x53c16e895d1126) (w 0xd9c433812110d6 0x2a645f8811f15be 0x8220a7c1490716 0x1fc42f285e90a66)) (q (w 0x23fc6d386831236 0x14540a78697123e 0x47c1058adf06ca 0x2fc44a38a990f52) (w 0x129c58e88230716 0x21844058d510292 0x21846a881d10caa 0x31042f2414f8caa))) (q (q (w 0x8261b28a5b0a2a 0x31420a7c64b029d 0x190c25845d185f2 0x6ac4a681b28bd3) (w 0x103a47fc0a91c72 0x82c53b491f8936 0x25761098a76929b 0x161e0f783bf0b0d)) (q (w 0xf5425b8a3914ed 0xf5408d8cf29473 0x256c1254a5b8426 0x16fc3564a6d94da) (w 0x22dc18f88bc963b 0x241a5b7ca17149a 0x32ac4704c4b854e 0x326e16383a698a3)))) (q (q (q (w 0x326a473c07911cd 0x36ac19a4c9b871a 0x35d6174827c99e7 0x3642111c2230489) (w 0x18fc45b4d9599f2 0x1f40af4dab9406 0x37c60388d329ba7 0x18126fec07113a1)) (q (w 0x1292302c68d0556 0xba447f4e1f8206 0x1294404816485d3 0x105e08e84169013) (w 0x172e2e085c30b95 0xff41fc80270781 0x38d61c286e29c5b 0x148671686ff0a41))) (q (q (w 0x1ac2047c08f031d 0x165271cc0ef01da 0x34fa71dc6430952 0x9c2c444a38946) (w 0x35443c84e3f804a 0x391e1ea899c9c8b 0x1c0a724c51f1b55 0x4fc19a4e4b9a66)) (q (w 0x31e43448c6c9c9b 0x1a14255864898db 0x1a162b98c5d1a0e 0x1a1254eca9d14ad) (w 0xc7653b8a9d063a 0x1b9c356841716b9 0x8b2342c385196a 0x46c1c587b58f6a))))) (q (q (q (q (w 0x1f7e03987de9c9f 0x394608c83df096d 0x22aa630c49d18c1 0x27f2455c3d518aa) (w 0x12da1efc11907be 0x46c11689fd0d16 0x388e17d8e229ca7 0x341a726c2311c99)) (q (w 0x36aa72ac32d0706 0x1aac3774e578a4e 0x161c1844e5985c6 0x396e1c389068613) (w 0x1faa676cced1a7d 0xd9c1864e5d8716 0x321c36c81f50dc6 0xc8c08f8cad043e))) (q (q (w 0x397e17c896b1532 0x9f25b7c52716dd 0x37b444845eb8bd6 0x229423f85ca9123) (w 0x37b626984c48b97 0x2052730cc310659 0x171c2e0833916d6 0x170c2ce83309cc7)) (q (w 0x16764568e63026e 0x170c2e389a31865 0x4c1f184c69347 0x26c07f818f0a36) (w 0xde44cc82370e4e 0x4dc3ed82b900b2 0x5bc19a81c312ca 0x1ecc0e181af0366)))) (q (q (q (w 0x2be4347851f0706 0x171c2ce89a3067a 0x16641681370b86 0xae62e285c30b2d) (w 0x5522cec65510cd 0x50c3d949a38222 0x398e30385a09867 0x82c03d839b0491)) (q (w 0xe0c6a183350ff6 0x19ec3fe88151866 0x170c2e385c111d2 0x20b443b80590f26) (w 0xd341984d43915a 0xcd2732c65f0476 0xe0c73287fb1b0a 0x171c32b8c330d1e))) (q (q (w 0x20b443b80590b86 0x192c45440599a86 0x165202ccd4300b2 0x912619c5c50b86) (w 0x8346894d43804a 0x361629c8e2a9a27 0x17a2715c1370669 0x37da2f4cb61088e)) (q (w 0x149c6834df78386 0x39960978c4910ca 0x21c0408c3f0e65 0x2184732885f1bee) (w 0x21ac6d7812f1892 0x82c32688631436 0x219446683330706 0x233619f812f1892))))))) (q (q (q (q (q (q (w 0x3bc6898a7d0649 0x2fba50dc2f901da 0x19543d44bef8a06 0xff25f7cbef1893) (w 0x315a5a0c1571682 0x197c3d481c712ca 0x34a26fbc6550a06 0xc3c022807305f2)) (q (w 0x53a694c15302b2 0xc7443286578cae 0x15141c5865310c6 0x37dc26a84d110be) (w 0x19c4580431d97de 0xccc19e85ba9ccb 0x9f4435820b0c66 0x218c0bc8bed14ee))) (q (q (w 0x4bc3e6865309e6 0x232c13e45bb90ca 0x13cc431817917da 0x184c2dd86830ca6) (w 0x5e643287cd0836 0x237405480790ecd 0x29bc1ca833d0366 0x21941ea83fd02f2)) (q (w 0x15b42358e65029e 0x208c3d481cb025e 0x1354268885f063a 0x2fbc28185451bee) (w 0x1dc3b341798cbe 0x13ce32a8732863b 0x1ec4e2829d0495 0x9d434745bb83da)))) (q (q (q (w 0x232e29b856c8c67 0x29be22b801907dd 0x2fba5eac53517a9 0x17f43494bef8a62) (w 0x4f41da4df78a52 0x8c0a94e65828a 0xb445a44e6782ae 0x31ea734c1bd1693)) (q (w 0x3812735c37106d2 0x36544794e0586e6 0x365627b840e91e7 0x2c142938c4318fe) (w 0x39b60de86ed0cce 0x55c02380490b31 0x2b641d34e6f9606 0xbfc0238c8895b3))) (q (q (w 0xc8c1938e6702ae 0x12fa56cca9b15b2 0x14b46534e71876e 0x5e273ac52b1ce7) (w 0x11ec54141798a66 0xccc11880b088f7 0x4cc0584a838682 0x386c3994a839506)) (q (w 0x218c5d289e89c37 0x202c2da87f10b5a 0x16b62d8886b0ca2 0x202c3268ba510c5) (w 0x37943f88e778ca2 0x8bc1994e7993f6 0x1f40418e1a9cf7 0x1ea43b38765012e))))) (q (q (q (q (w 0x154c0db81bf02be 0x39e4437847f06f2 0x39ec54187cd0a4e 0xcca70dc34113f6) (w 0x386c42f8ded0b3e 0x1ea22cfc34113f6 0x167c43084d91b12 0x28f22cfca830682)) (q (w 0x4bc4fa4ded89b2 0x27d61a08a830f52 0x16b45c885f517fd 0x21bc4fa8149190a) (w 0x21ac6f688610c96 0x341a2cfc3410b3e 0x27ec1a08a1714d6 0x16b6293859f10ca))) (q (q (w 0xadc11b81d11431 0x13646d783310666 0x16b443049f58682 0x16b62cf89fb13ea) (w 0x28ec0b38c3b0e65 0xd0461f87a90386 0x321442f859f13f6 0xe8a2d6c1490b5a)) (q (w 0x39dc43549f586de 0x1ea446687f10b5a 0x395c43048cd93d2 0x52446684d9190a) (w 0x16b4435859f10ca 0x16b6328880a8b3f 0x15cc18448cd974a 0x4542a984751cae)))) (q (q (q (w 0x6f4293807b02ae 0x20dc51c833f0fe2 0x149c2cf878910ce 0x2d5c483430990c6) (w 0x17d46a9869293d3 0x13dc2368b910e12 0x21ac2a88d0d0b62 0x6f44668e691186)) (q (w 0x194443782610fe2 0x129c43388370c96 0x2194293859f0f12 0x18ea130c8630612) (w 0xb6c3b384931322 0x199c0f6824b058a 0x16c434c8ba510d6 0x35444378ba510d6))) (q (q (w 0x1e2403d86511016 0x218c13088610b3e 0x18dc2fa8c5c8613 0x1d9c2498def0b9a) (w 0x1a6412582c505b6 0x1ec0f68bed10d6 0x218c18488650b5a 0x984430859f0f12)) (q (w 0xc265f6886a84c3 0xbb41c945ad90ca 0x29dc105832f194a 0x219419f87cd0b5a) (w 0x18dc2dc83088c6f 0x21942cf84a7140a 0x1ccc09f87a88613 0x9843f888630612)))))) (q (q (q (q (q (w 0x9843f884a71ac2 0x1ccc31b87a88613 0x16b42dc83330452 0x253419945ad867e) (w 0xc246f285ac8c6f 0xc2613087f110c6 0x1ea419f81390c6d 0xc2413087f110c6)) (q (w 0x379409c87a88b5b 0x18dc2d688648c6f 0x98613087f10612 0x24ca184c5050845) (w 0xe2c39f4423867a 0xc222d6c3831c56 0x143c2b443098a26 0x72c26a85a908ae))) (q (q (w 0x147c293879d0fa6 0x1f9c39981e11176 0x5c008801b09e6 0x18ee32e87c08c6f) (w 0x4439988c386de 0x12c2466c0170036 0xa4a499c49b09ca 0x18747164293885a)) (q (w 0x33cc39f461d8b9e 0x25363ce83830716 0x6c3ec81e10c6e 0x1f4466380170022) (w 0x18de00b87d903c2 0x130a3e8c431194d 0x129c45d851f11aa 0x6c0088733099a)))) (q (q (q (w 0x19543f347d9802e 0x4439987d9140b 0x7842d680170036 0x16b600b80110036) (w 0x18da395c72b0a5d 0x235426345ad8b5a 0x1f9c4a688e88c6f 0x7842d685f509e6)) (q (w 0x16b600b80110036 0x329a340c6810949 0x180c30087d50a4e 0x19643988c5d0bba) (w 0x24f433d89330862 0xf543ed87c70cce 0x13cc3f38733119a 0x1f66008801b002e))) (q (q (w 0x1f5a499c31f1499 0x1f642d6494d8cb2 0x2e1426247d98efa 0x286626681370dba) (w 0x1a061dc857f0d01 0x1c3c00583dd0ded 0x1f1c2bd84e701b2 0xfe2005c5730fb6)) (q (w 0x24f21eecb6107a6 0x1a044d585db0016 0x133417c896103ea 0x4439d88cd0e66) (w 0x342a005c0170036 0x25245838a75005a 0x1c4c1d183cf189a 0x4dc2118383098a))))) (q (q (q (q (w 0x784005873f1c56 0x1ccc26687db0f8e 0x6c008873b119a 0x108c3de400b802e) (w 0x24dc189873f03da 0x108e00b80110036 0x233421180eb0015 0x5c00d80110e76)) (q (w 0x4439985ad140a 0x1ccc4a680170036 0x18ec00b80110036 0x5c008801b0e66) (w 0x241a005c77d0fb2 0xf642cd44238896 0x115c1f744e78436 0x1bde1c78b268b5b))) (q (q (w 0x1292387c4f7168d 0x10d42b547138a1e 0x1f1e280856a8efb 0x13f23ecc65d0f99) (w 0x30123edc5d50e3e 0x2336333838b1312 0x1ab424d852b1c4d 0x1c7c07780ed09fa)) (q (w 0x199c515894c9313 0x1d5427987e706de 0x5c00d80110fb2 0x50c53247d98f9a) (w 0x82c2d4874a929b 0x31e419385f50bee 0x131c08881430e7e 0x1e9c29b87d9076e)))) (q (q (q (w 0x13440988922940b 0x28e626687329247 0x23543ec83b7098a 0x281464c81bd11de) (w 0x1f642098419083e 0x39043414a05894e 0x6f451c88ee8d07 0x131c26285371932)) (q (w 0xe2c39f87a70286 0x104c20c83b7083e 0x25d2502ca050fb2 0x1f641db84c70a3e) (w 0x2a0e4ba8c989473 0x14dc34989c71931 0x4443d384c70a3e 0xe2c1d382d715b2))) (q (q (w 0xedc20f83ab0e4e 0x28143ec84130832 0x14dc51c8c98938f 0x107c3d38143098e) (w 0x1f642098419076e 0x271e4e3873f140a 0x23bc50284d11505 0x107c20c8413138e)) (q (w 0xedc31b4a058fb2 0x147c5024637894e 0x23bc46a84c5098e 0x10641db841f138e) (w 0x235625387d90826 0x23be23b846f0e55 0x13e427b8525120d 0x18942aa85530542)))))))) (q (q (q (q (q (q (q (w 0x7cc68849c78c3e 0x1cca502c98706e6 0x6f40ab4a398c9e 0x2c1e2fb8c5a9507) (w 0x11dc237891f1795 0x17d411d861f043e 0x1d2c2d385a90b7a 0xedc1d587270c2a)) (q (w 0x1cc42e7865d0eaa 0x13cc39b87330cb2 0x106446a87cf1472 0x82c3ec841f0826) (w 0x31543ef8b5e923f 0x1bb436d891f07aa 0x32cc19282a30dce 0xeac393811b05f2))) (q (q (w 0x173c69a8751140a 0x19743aa86590e62 0x1f3c27987370e66 0x107c209841911aa) (w 0x27dc728491f8fb2 0x1f7c1dd88ab03aa 0x24e45798c5d0ae6 0x22ae2e78d3507aa)) (q (w 0x16a42d0822b0b79 0x126c4fb84b0968f 0x185414d861096c3 0x241c3348b6a970b) (w 0x187c23b846f170a 0x22ac3a58b470bea 0x281469a891f0e7e 0x19643aa87310b9e)))) (q (q (q (w 0x1c9c30a87510cba 0x1cdc39983b70756 0x106446a87cf09e6 0x28e43ec841f0826) (w 0x135405884a49157 0x247e27a84f71932 0x247c4e786591625 0x1cdc39983b50cd2)) (q (w 0x107c209841909e6 0x1f3a48fc8ab0fb2 0x104c20c88d5146a 0x1cfa502c7d9083e) (w 0x2d1c25b83bf082e 0x1d2c2a483d1193a 0x7544e386e7120e 0x189469a85f50542))) (q (q (w 0x196439885cf0c3e 0x13e432e8755130e 0x1c9c30a847f140a 0x1cdc39983b70756) (w 0x106446a87cf09e6 0x28e43ec841f0826 0x135470f41d5923e 0x1ccc45581d51932)) (q (w 0xed420f84130832 0x75464c850f0fb2 0x107c20984190e66 0x135438941d58fb2) (w 0x1cdc33381d48833 0x18fc25a41d589e6 0x55c69181588e27 0x28b42fe88de8f9f))))) (q (q (q (q (w 0x4a4099873a9157 0x90e0808242923f 0x2d524e3c0ed0d49 0x2522502c5730842) (w 0x6fc49549d793ae 0x2d1e1e887089257 0x2d5623a84f90aa9 0x32525c2c3e31cc5)) (q (w 0xb744fa4b9185ba 0x2f2e29284b693eb 0x30ee2d08463097d 0x31e6035804b02ad) (w 0x327628b85070025 0x33a503c3e3140d 0xea2064c0c90326 0x26ea0c9c28b050a))) (q (q (w 0x39c0c249bb80d6 0xdac68940e781c6 0x267e0e1899e994b 0xd7e0c3835f031d) (w 0x130a663c4270781 0x1a642b34cf38a62 0x40c20c4567890e 0x23fc1578a8a8833)) (q (w 0xc4a47fc0a7129e 0x1baa686c2830502 0x33f2691cc9b1666 0x35862778459086a) (w 0x379624684871915 0x37be247848919f9 0x70270dc1310f41 0x5ea366c6e30d9a)))) (q (q (q (w 0x1e820bdc4150a26 0x12445a74e1f8a6e 0x50409d8e709c4f 0x213c5c84e2b8986) (w 0x39063f486151032 0x15aa731c1d30ae1 0x39a65128c6b1916 0x15b22c8c59118d9)) (q (w 0x13f433c4bcf979e 0x50c5274c6d99ae 0x336e2308cda9ce3 0x174c50f828115d9) (w 0x2e7e1f48b9e8ba7 0x187a73bc1410f41 0x5cc67e4e7988fe 0xb4e16986249cfb))) (q (q (w 0x61273fc5f511bd 0x1ac3534e8182e2 0x13544054e8380e6 0x3a1e32c83ca9d0b) (w 0x12fa744c131098d 0x25fc4074e8b899a 0x322a746c81909ea 0x10d4746855d140e)) (q (w 0x143c4054e8d8f02 0x3a3c51a880e9d1f 0x206427a8e8d101a 0x322e21a8c8a9d1b) (w 0x1fa416f80791845 0xb644f442df9032 0x18f4334866b059e 0xb3e2e789cf0c4a)))))) (q (q (q (q (q (w 0xb3c40885af0b41 0x110c2358815100e 0x12243af845708b6 0x115c244875f05be) (w 0x206427a8c8b08b6 0x203a167c903103a 0xb6640c82cf0f2a 0x147416c8e8b1019)) (q (w 0xb3c24a8b390836 0x3a3448184351ac2 0x155216ccde5059f 0x6ec3c042df837a) (w 0x115c5958e8b0ebe 0x15543d0850719fa 0x10d46b084f508d6 0x202c16c880f059e))) (q (q (w 0xb3c2f8880c859f 0xb6440784f508d6 0x13d423582de859f 0x33f4283880a85b3) (w 0x1302221c4350916 0x1e8428e8131099a 0x110c24b841b08ae 0x35842a282d90f02)) (q (w 0x39a216cc903086a 0x157c2b08d610aba 0x303a16cc2d9101e 0x14146f7875f109e) (w 0xb3e16782d91032 0x35841678b39097d 0x1e02167c2d9086a 0x106c28e84cd037a)))) (q (q (q (w 0x157440784950aaa 0x13d423582d9059e 0x203a167c903086a 0x203440585f10a1e) (w 0xb3e27a846b059e 0x1bc05c802902b1 0x1be2698c168053 0x38b205cc5cf1a5d)) (q (w 0x17dc11a42d98dfe 0x110e1b28b36846b 0x207222dce870949 0x2ba45ae44959206) (w 0x14ec29e8cfc892f 0x157609d87548a3b 0x11022afc4111879 0x14743d04561813a))) (q (q (w 0x19ae2d58b848be3 0xfe2302c6050d21 0x14a4236868d089a 0x213e03e8dc28f2b) (w 0xfe41ff804907c1 0x25360e2894c93d3 0x2ce6294846d0a9d 0x15aa555c0851555)) (q (w 0x6ca167c56f059e 0x6f449a4b5d8282 0x305e09e8332970b 0x35a261ec0370831) (w 0x14742614c8b820e 0x386c3d08517099a 0x13141e783fa9ac3 0x244c6b4c4a50772))))) (q (q (q (q (w 0x358603284cd1ac2 0x358240dc64f1035 0x40c4904d619c36 0x386c6b0890c9243) (w 0x42c631490d899a 0x358628b85f098c7 0x2a322aec1410ab9 0xbc440c417782ee)) (q (w 0xfe406487e908fe 0x35a41e7806500f6 0x2c3c3af855d098a 0x157c219843b078a) (w 0x1e0440784a50772 0x358470f85f1121a 0x17c60e287a08193 0xd3c0de8d230aa1))) (q (q (w 0xbbc178827d0fd2 0x17c464680cf0566 0xf2c3af80370076 0x1f0440a8807161e) (w 0x206414585db0772 0x199c49e89cf12e6 0x151c47642b39022 0x20141fc846b0566)) (q (w 0x130c40e83cf0286 0x195432c84bf0f42 0x24343c0880f0772 0xbfc62542b38192) (w 0x1d8c4748323064e 0x23b429488ed0a46 0x176c3d08143100a 0x24f44b981110516)))) (q (q (q (w 0x13d4261881d1022 0xacc25286550cb2 0x32440a8807101e 0xace210868e8517) (w 0x1d7a625c50f0515 0xfe403b846b176e 0x12fc1dc83cf07f6 0x1e041458c4b094a)) (q (w 0x1e82145c0c9121a 0x130c25283c50aba 0xa2c28b828b0192 0xaac57d87168193) (w 0xa2e333869111be 0x19ec0de81931aa5 0x2b9c27b87090516 0x201c261851f0d22))) (q (q (w 0x1e043338425102a 0x318a25fc80f121a 0x12fc69088131686 0x12fe40780c90cce) (w 0x12fc38bc6551039 0x37bc67f87a0897f 0x12fc0758d650ebe 0x24343c080c9082a)) (q (w 0x12fc73b8c62897f 0x141c4b344bf8192 0xf94691ccfd1897 0x1e8428e81410982) (w 0x32625f80c918c6 0x1e0426381111751 0x324264880f121a 0x1060ff8040897f))))))) (q (q (q (q (q (q (w 0x25a404b8c630eaa 0x1f044a6814313ce 0x25a62838a5883ff 0x2ac0638457097d) (w 0x714032896919fa 0x1e043d080770ebe 0xf9425f49e7921a 0x2ac0d6816f0eaa)) (q (w 0x1d7c048855d038a 0x348c486878100ee 0x6b22aec7a113ce 0x50405383e51cfa) (w 0x7142ae8c63097e 0x1e043d080770ebe 0x24343c08997121a 0x157606484c9101e))) (q (q (w 0xe9a4cbc111098d 0x2b645c289e78506 0x2fda52cc1bd0716 0x29644024bf78376) (w 0x44425d87a11a1e 0x24343c08815100e 0x33f606484c9101e 0x6cc0d780ab1cf9)) (q (w 0x25c6f08d409a47 0x20140ff894d0942 0x1f0469183831536 0x1aec03289cd0fd2) (w 0x399c0ab806b100e 0x33f45fb875f037a 0x324264880f01d6 0x1e842ae890d0f02)))) (q (q (q (w 0x203c5fb875f0be2 0x24343c080c90992 0xff402687ce83ff 0x1c32250c481161e) (w 0x348c2368383124a 0x1e841fe86b9038a 0x201c000804d01e6 0x3ce069814d102a)) (q (w 0x17c63e78b3f07f5 0x9e4250875f01e6 0x33f40ff814d0296 0x24343c088070aba) (w 0x3ce06484c9101e 0x53408888070be1 0x7fe48687810296 0x11ac1dc82950881))) (q (q (w 0xff41fd81c5129a 0x45c02687a1100a 0x1e043e0814d03fe 0x26428b80eb121a) (w 0x1ac54141ff81e6 0x1324407890d0f02 0x9f2250c1ff0192 0x29c05487550082)) (q (w 0x377406780c50866 0x1f040e2818702e2 0x1fa406887a10132 0x194011807b0d76) (w 0x145c0ff84a11506 0x3cc4868781100e 0x324264880f01d6 0x17345dc88188047))))) (q (q (q (q (w 0x2074333867b1456 0xd943aa83c50caa 0x7140c3818f02de 0x1e8463180990a2e) (w 0x3cc32c83e91022 0x20646ee8e408083 0x3140d6849102e2 0x15c3d081c51b86)) (q (w 0x12ec02083ef00b6 0x324264880f0f82 0x10607980990822 0x8e0208023097d) (w 0x6ec03b84811681 0x24343c080230ebe 0x8e06484c9101e 0x10649288bb09fd))) (q (q (w 0x13fa02dc0a70195 0x24fc38b40f386e2 0x1f5407983a9050a 0x11b4020838d0a9a) (w 0x147c3d0851d084a 0x324264880f0046 0x1102020c807102a 0x2642f38b4f0946)) (q (w 0x1f0427b881d038a 0x2db43af804109ea 0x1474486851f0f02 0x206423580230f42) (w 0x324264880f08fe 0x203c486878115ce 0x8c28f80c90992 0x203c011851f05ee)))) (q (q (q (w 0x24343c080c90992 0x1061c580608047 0x74400780ff02f5 0x2bac7378c888193) (w 0x10ec1e440f38ae6 0x3bc4e3417b8076 0xbde22285e883ff 0xf261ae828f1c79)) (q (w 0xfbe24d849d1561 0x10ce4c286411c09 0x2744077802511f1 0x1a940f38aa4888b) (w 0x1814470874705a2 0x1ec1fd8b9d07a2 0x186c1e78c2283cf 0x128603d8cc307f6))) (q (q (w 0xb7460a8cb70491 0x12ee4d981548947 0x12fe4b98b61194d 0x181457d82ab017d) (w 0x199c2958c751176 0x34040883889ff 0x16d42698651185a 0x15360a18c388a3b)) (q (w 0x340a2aec1430985 0x179e25b84b10c86 0x2561e280950881 0x1ce22f4cbd310b5) (w 0x1f643f045f183aa 0x34cc24d84b48c37 0x11bc37e87030de6 0x263c0178cc708ee)))))) (q (q (q (q (q (w 0x1c5e16e899d154a 0x1ce60b9853318ed 0x1e7a3a3c1090be1 0x3ec3a347c18286) (w 0x114427289548e8f 0x1a4434782a10c32 0x10c43388ab90746 0xdbc49e866716d6)) (q (w 0x14042858d008d23 0x17fc5068e6a8f9f 0x2e633380b91456 0x17923ecc36f121d) (w 0xdf40e38da71236 0x19543d481790a2a 0x1f860a48d510d2e 0x355241cc6411289))) (q (q (w 0x12419383230482 0x10b41ff8293095e 0x10c44a942418852 0x199c49e867b1af6) (w 0x1144333867d09ca 0x374a214c8e91176 0x191c63e490f825a 0x18ee6a6863a92a7)) (q (w 0x2f0a4d9c14b0749 0x31fc2a8855309ee 0xc8c6b58324938f 0x28b423b872a9507) (w 0x25cc1208624945b 0xda47358cd708ee 0xe2c2ff8985119a 0x199c47584510a56)))) (q (q (q (w 0x32c455680be8483 0x15a40328438817f 0x3a144908103059e 0xc9c088811b0f02) (w 0x143c0e3826d054e 0x904214836906e2 0x1e844058807102a 0x23ac228851f0716)) (q (w 0x20144ff880f0cce 0x906481881d101a 0x1ab44b983bd1b51 0x180c50a86eb0526) (w 0xe8c142867a859f 0x163c562443986e2 0x14ac16784ab05fe 0x170c45d8a99153a))) (q (q (w 0x10741ea8319103e 0x22dc24d82ce8957 0x12ac1c7868b19f2 0x207c2e183d5083a) (w 0xefc1fc42cf8632 0x1c2422a84490bbe 0x10ac5e844ab8b86 0x1a9a2c7c29312e6)) (q (w 0x241c25584491676 0x12dc258849b093a 0x1b9c63d874511be 0x237a255c6eb0dda) (w 0x6c254ec8bb0556 0x4dc48f4ae782e2 0x2bae29b8e70923f 0x3092037c53b00dd))))) (q (q (q (q (w 0x13544904b3b839a 0x2cfe1f18c3a9243 0x2992136c5c304d9 0xf445e54a65838a) (w 0x21261d888489773 0x18a25e1c0ed1c49 0x147c31b4629838a 0x2dee5eb8b7a8c6f)) (q (w 0xd7a145caf90515 0x1a6c2b848c19182 0x14142998e1495f3 0x2f461b882d49797) (w 0x17c25e9c48708d1 0x5cc0b78bf78026 0x229c58886489847 0x103c2958604914f))) (q (q (w 0x31b2497c92f0e9e 0x2c4637987230cce 0x2e0e1db8b830e7d 0x309633484e50cf9) (w 0x30b628a837d031d 0xc8a570cae10489 0x1a6a61dc35306a2 0x318e6208569090e)) (q (w 0x190418d84391a25 0x288a18dc30105fe 0x2d123bec5370efa 0x19544324b458926) (w 0x1d1c0488c2c98db 0x31f60e98a910be2 0x1d3424d83bd0e11 0xeb430284b311ca)))) (q (q (q (w 0xc8c18d8326875b 0xc6e18c881f0716 0xef6224844711bd 0x5bc0c283c90361) (w 0x38dc4014447934a 0xa8c155859a8893 0xff466383fa8e9b 0x32260e18e0e934b)) (q (w 0xaa23e3c5330f8d 0x21ba65bc1b905c2 0x142c6784cfd8c9e 0xd643244d038a02) (w 0x1a8417f80d91536 0xa245b386d30d56 0x15cc69c8af30056 0x2d9e0b98c1086b3))) (q (q (w 0x2c6a608c1bb0ef1 0x17c4a74b1b8a4e 0x117c05682bf1382 0x2d6c34240ad9426) (w 0x284e0f586b08d0b 0x1cda691c1bd0d45 0x341a6aac08300fa 0x2e361ea8527171a)) (q (w 0x37e2487c1c9121d 0x358618c881f088a 0x321c3a482dd1961 0x45c18c881f14fa) (w 0x1cdc1f484c69ad3 0x2c8c28f8d690042 0xd5462c8a4b18e6 0xe2c54d83751522))))))))) (q (q (q (q (q (q (q (q (w 0x44445188ad0506 0x45c6b0881d0f76 0x207c456887f14b2 0xe2c54d8b850632) (w 0x2c940de82a9155a 0x11cc14985549ad3 0x1c1c3a783e11962 0x1b6436f86e10dea)) (q (w 0x31646398b23043e 0x2494592837506aa 0x296408b8d610506 0xaa45568319103e) (w 0x6f45c2838b1536 0x13e433c43e18b1a 0x2c8c05f890719ae 0x2fe33388e906d2))) (q (q (w 0xc6440f858d07c2 0xa0c1c58925155a 0xf865c281bd0552 0x2ab418c881f017d) (w 0x2fe141838b124a 0xb841f288210edd 0x1d3c2128cb119ee 0x1b64370874b0dea)) (q (w 0x82c643821f0042 0xd5462c8c731646 0x2fc6b4837512ca 0x1ec440987f91522) (w 0xa0c4928b2510ea 0x296408b8d610222 0xaa45568319103e 0x6f45c2838b1536)))) (q (q (q (w 0x37c40ac40bf87c2 0x8c405435582a6 0x1dbe2938a9c87c3 0x163c300828b1a55) (w 0x240c40e8807102a 0x190c1ea85950936 0x180447581da94b3 0x126c31f83d50b1e)) (q (w 0x199c4c241db893a 0xfd461385a4964b 0x20345b085bd079e 0x2834483880b0046) (w 0x2ddc6978d810bea 0x199c592884d1952 0x15dc40388150cbe 0x204c2e786150476))) (q (q (w 0x202c40d82dd092a 0xfc61f884b09037 0xb7424a8cd31035 0x10145068660964b) (w 0xffa5b0c6b1125e 0x25ca506c3bb141a 0x35c65386490af2 0x318424e81550a56)) (q (w 0xf5c1df8b611a66 0x24bc333898f1986 0x2c2206bc07b141a 0x272c191457987a2) (w 0xf161e284a4925f 0x289a4e5c2ef1ae9 0xf844064a27838e 0x2a8e3228aa287c3))))) (q (q (q (q (w 0xa2c584c193127d 0x154463f8e6d09ee 0x6f4181876f160a 0x20545b0c5270cce) (w 0x5246a8881d100e 0x32c64c787e898b3 0x444658822b0669 0x9341de8383096e)) (q (w 0x5246a8881d1176 0x39343df4cb18a5a 0x168c2fa868f0706 0x1e8411585b3094e) (w 0x5246a8881d0cce 0x196440847bf9032 0x205423580d719a7 0x2074405858d100e))) (q (q (w 0x35e3f481491aa2 0x9fc1d681110ec9 0x163463088e103ce 0x2c2c016899c83cf) (w 0x1a8c4578157095e 0x276a1d6c07b100e 0x29c3b289db812e 0x1f4449f4b0b827e)) (q (w 0x1d542218cf7927a 0xeb40dc875f1616 0x79c29581c70ab6 0x199c403881501ae) (w 0x354440e87e91016 0x1efc3d08149069a 0x27ac40788191962 0x35e407880b0a1e)))) (q (q (q (w 0x20841e7858f097d 0x156c59b8755027e 0x13d41b2875f038e 0x2b2c51585cf107a) (w 0x203c4058807102a 0x241a0f3c66708aa 0xa6c2c78c7518e6 0x323c6b98d5d0bea)) (q (w 0x26143d081e71022 0x199c40388150456 0x354440e84550c2a 0x79e62c80d70292) (w 0x11ac46f851f19dd 0x82c2d484a30bea 0x1e840e389bd079e 0x205416e87170d36))) (q (q (w 0x207430a880b100e 0x206c03d89eb1aa2 0x79c3f4858d0292 0xf8462c80d7101e) (w 0xf8c29a8b5881af 0xeb6249856883cf 0x5821f0c6591015 0x2382221c107187a)) (q (w 0x12341e885690a3e 0xee41e583fb0a16 0x199c0b080650832 0x72c13d84431226) (w 0x243440687a1025e 0x1e0474286670b1a 0x2044592881901ae 0x203c481881d07c2)))))) (q (q (q (q (q (w 0x110e1de8ad687c3 0x24fa1f0c3e11015 0x1004126839d0956 0x2c9413d826d138e) (w 0x2ffc3338807102a 0x149c57e88bb0ede 0x2034481881d19a6 0x16341f0880b121a)) (q (w 0x28c21f0c0d70f02 0x332440644018a4e 0x1e0418c89170802 0xf843f4822b01ae) (w 0x245c61c4401892a 0x1fa406b87810632 0x41c5f9449587c2 0x202c24a885d010e))) (q (q (w 0x1fa4200880f1d0a 0x1e0418c83e1122e 0x3fc70940d781ae 0x10066538c7087c3) (w 0xe34422858f18f6 0x237c63a868f0a5a 0x2034403881518e6 0x8c481881d0cce)) (q (w 0x125606b85451016 0x34aa251ca59116d 0x128c25fc52b1cd6 0x201c40a88450b1e) (w 0x2034481881d0a8a 0x1804301880b0046 0x125624a80d71026 0x285c4a8804b03b5)))) (q (q (q (w 0x35c4098845149a 0x149c40a880716c2 0x8c481881d101a 0x203429388df1016) (w 0x202c0118903103a 0x35c24a880e81af 0xa74150859a81af 0x19e20edc74d074e)) (q (w 0x125627c854f0856 0x9e013802f0495 0x1d8c169c5d705a5 0x285a251c47f0bfa) (w 0xb3c12045a99266 0x207433384390df6 0x202c011880d1206 0x8e06b88050716))) (q (q (w 0x84c1798abf064d 0x1dcc11640d78716 0x9062878bb6845b 0x11dc2ea8de90cf5) (w 0x1d561068ae08e2f 0x1a3a3afc42d1341 0x1d8e1c582131072 0x1aea3b9c11316bd)) (q (w 0xe3c1ad478190f2 0x2aba3d0c66f05fe 0x195443147bf92a6 0x58c04483488fd3) (w 0xd94047480582c2 0x5640758dd10176 0x23e17081b900ee 0x1cc205dc12d1b61))))) (q (q (q (q (w 0x5c40b7827d11fe 0x2ec0e287d711ea 0x27fc414412d812e 0x29c0748730900f) (w 0x312c58940e98356 0x69604c80ab034a 0x202e2ad813f0e61 0x202c41481111261)) (q (w 0x714048818301d2 0x14e4589480d82fe 0x4ec398480f8a66 0x2034439813b8282) (w 0x6940d8880f1102 0x24404c81c501d2 0x2c4a074c17f0306 0x22620c1c53d0a76))) (q (q (w 0xe020d2c7e913fe 0xd7404b86550cba 0x30c23440e981d2 0xadc15f80630187) (w 0x50400c81b307ca 0x274c0c4873102e6 0x2a40748091038a 0x6b21aec0990306)) (q (w 0x60c1ae81810276 0x2a40488099038a 0xd7640588068277 0x60444c8881035a) (w 0x31a20c0c5190a1e 0xe064ca862d058a 0x18b6244875b0199 0x20a431683811101)))) (q (q (q (w 0x202c029805d0f1e 0x1cc400c81990176 0x714054818113a6 0x5cc04c809101d2) (w 0x30e02b80c280bb 0x30c03184570199 0x6cc15b82bf0562 0x1cc40b9801900ba)) (q (w 0x7140c089d30312 0x2a407480910132 0x20a202ec13b10e6 0x4b4405878f0702) (w 0x71415882af11fe 0x220443980a90122 0x30e28389f080c7 0x23fc06080550585))) (q (q (w 0x4b605481a10336 0x30402a8a45100d 0x30403180cc8183 0x4b40c485191132) (w 0x220409d88730152 0x2c4c22c8463101e 0x2640e280e90186 0x694414406380ba)) (q (w 0x18c398855b0183 0x21cc02e880f1102 0x17604880990276 0x27fc43981771659) (w 0x2b9c0d683931052 0x302031c1710fae 0x6aa060c7d70726 0x60c43980c106ba))))))) (q (q (q (q (q (q (w 0x143c44c888100c6 0x9f40b881890a32 0x24404b87d700ba 0x3a40618b130156) (w 0x20a202ec099038a 0x6ac088880b17e2 0x434011817d038a 0x17407e8731014e)) (q (w 0x375c0d640638122 0x434011817d038a 0x17407e8731014e 0xe4c41483830122) (w 0x30604b87d700c6 0x3040c18c0d10e5 0x8c03183931052 0x174081810d0f1e))) (q (q (w 0x218c04c80970fae 0x18e07e886280bb 0xde427a893d1131 0x18c0c2818706ca) (w 0x1740e287d70152 0x116458940c182de 0xf2427780cb086a 0x18c3eb8185030e)) (q (w 0x1740e280c1035a 0x122414640c182de 0x3a46a0888081d3 0x111c0c383650196) (w 0x69c07180e70f1e 0xe0c06080bb0346 0x5bc02e81c50fae 0xe2c1b28d408183)))) (q (q (q (w 0x2ac29c81b081cf 0x61c0738881051a 0x4e4071878f1052 0x5bc02e81c50176) (w 0x145c43140bb8182 0x2ac0d784ef1626 0x38e0e2816f0356 0x2ec0718063030d)) (q (w 0x3040b7805d038a 0x2ec03181848177 0x18e02e81c502de 0x17c2004c00910ad) (w 0x142c1e240bb9686 0x38e09a8b428183 0x39e08580fd0be1 0x231447c814d048d))) (q (q (w 0x17441c78113022e 0x2d9a074c21312d6 0x111453e40fd8a66 0x4ee55682ac825b) (w 0x37520bbc65510d5 0xbe446883250546 0x6bc23281aa8303 0x66617e8cf48307)) (q (w 0x66e0a2813d0be1 0x68e02a80530659 0xdcc49f82890625 0x69e63f8a9e834b) (w 0x2752151c4f9117d 0x9c45a9861108ce 0xab60778d1a84e3 0xade64d8d1f0b09))))) (q (q (q (q (w 0x1b5a161c59f0f11 0x2daa1aec30f01da 0x117c12b43818c82 0x10d60e3835e871f) (w 0x111e59b89d303a9 0x205a22bcb3304b5 0x195441a44599b82 0x119e247857088c7)) (q (w 0x8a277cb7d0f45 0xdc437645858ca2 0xe061c0830e8ba3 0x218a3adc64f0fe1) (w 0x193461a87d78c9e 0x1eda403c9ed0b0a 0x2bd4653480b96fa 0x9ce0f68272901b))) (q (q (w 0x203e13984f513ad 0x201c408c64f10d5 0x2ee0cd80ba900f 0xb0a0cdc1bd1319) (w 0x76401148138c9e 0x206609787aa902b 0x2182305c5cf0c15 0x121c148481b8c9e)) (q (w 0x168412bc2570822 0x28f434c85b10c9a 0x2740c84291900e 0x71c0098c6b0a26) (w 0x98442f409d81fa 0x144c4c884408323 0x4c01c803d091a 0xa4430380fd013a)))) (q (q (q (w 0x37b451e84cf028e 0x199c338800d001e 0x201c34c86510046 0x1a641c782568073) (w 0x19343278190807b 0x28a46358012813b 0xea40ab8bda828f 0x51c0db81d312b6)) (q (w 0x133c2d38b3f07da 0x8c088836f013a 0x201c2d886990ca2 0xe601c832b0682) (w 0x51e28985050025 0x27b432780391045 0x1f0400689c08073 0xcac2d185a70c0e))) (q (q (w 0x201c01c85b1067e 0x28f426781908073 0x201c327864d0072 0xf201cc64f1046) (w 0x4f4399403d80be 0x168c02f86071a8e 0x16c401c864f0b4e 0x1d4202fc32b100e)) (q (w 0x277c3cf419192de 0x277c39842578f5e 0x64412b8139172a 0x371c2d3820b0462) (w 0x37b451e803d099e 0x1944011805f0c96 0x16c432680391c86 0x1ea201cc81b100e)))))) (q (q (q (q (q (w 0x193c01c809d11c6 0xe632788231036 0x179201ec36f0b09 0xd8a02fc5090a36) (w 0x1ec4e2819198f2 0x23841e884aa84af 0x1692195c27b0523 0x95a1a0c60707c6)) (q (w 0x56407680ef178e 0x95e03d81bd03da 0x16340ec80230fae 0x204c3ad80390c9a) (w 0x27472140399c86 0x193c2a687a883b3 0xe4721833f03b2 0x193432782608073))) (q (q (w 0x2a0201cc0391c86 0x145473141d98212 0x4c64e83c484c3 0xf1627b854e871f) (w 0x25e21f6c29d1cbd 0x2aec4084441868e 0xdbc327864d10c6 0x1ea40588c448a13)) (q (w 0x193c42f8c85195e 0x15362da844112f2 0x142434c89ff10c1 0x142632780390a9a) (w 0x193433289f30a39 0x11044bc80390a12 0xac35644418b6a 0xc3c6568cb5023e)))) (q (q (q (w 0x25ac1928c65061a 0x142617c8319103e 0x11064f684410b09 0x2fc228ec9871a6d) (w 0x4d42f8454d932e 0x153e1c58038826b 0x8a2dac64d1101 0x1fd42a78651047a)) (q (w 0xf601e80390882 0x27b2303cce71905 0xdbc11e403d807a 0x192c67e80390ccb) (w 0x14cc3cf475b8a9e 0x31042b5848d1a02 0x24f427a81d11806 0xdbc3ad87ff0d32))) (q (q (w 0xf43258cfd09b2 0x130a01ec44112f2 0xf42c24135826a 0x30d44fa87f6807b) (w 0xf432686510046 0x11042a7864b19fa 0x1d6e32e8022807b 0xc6440f83731949)) (q (w 0x4d409584c28f83 0x1f5e0988ac6826b 0x173c4d586810c15 0xe2c33285848c17) (w 0x20460e4884e900f 0x1992031c0630be1 0x19343d748138716 0x110433287f2903b))))) (q (q (q (q (w 0x20862a785850072 0xe8a41cc96316d5 0x27fc01c4845853a 0x2352410c821007a) (w 0x3dc0808b811716 0x207207bc4d3068a 0x210c07b8023174a 0x11043bd87b70f3e)) (q (w 0x3de01e81b71042 0x134c01c8bdd0269 0x6dc1f041359042 0x1db21a2c82109a6) (w 0xd143ae8ba50c9a 0x20842208131026a 0x2e4209ac03d037e 0x2e943c78b990bea))) (q (q (w 0x110401181350efe 0x1ffa09ac651007a 0xe407b8135100e 0xdbc49a40f78882) (w 0xe43288023026b 0x3d454640f781ee 0x20440658413033e 0xf8424880990986)) (q (w 0x134c03781311a02 0x1dfc3cf875d0682 0x2c4a386650416 0x6fc0db85b11042) (w 0xf41d182c5074a 0x153c328802306de 0xf601c844101ee 0x33f2020c0410ecd)))) (q (q (q (w 0x154a01ec64b007a 0xeda037c5551542 0x32a07bc147051a 0x51e15a86110582) (w 0x14140cfc01917ed 0x67a15ac513051a 0x74c233419f803a 0x28a45ea819e8583)) (q (w 0x12621a2c1d30582 0x3461181870122 0x119e336872a8883 0x8a2d8c4510e55) (w 0x2b42d1437786ee 0x17f466b40ad8b4e 0x19464ac89448c23 0x364a332c07313a1))) (q (q (w 0x163410589590536 0x16146a6803c900f 0x15aa2a7c9ed0a9e 0x24f420184f5036e) (w 0x23aa201c36f0716 0x1a6433384030a3e 0x100e26785850072 0x100c1b78abd10d5)) (q (w 0x193c2c2864b19fa 0x217c2a7864d1036 0x6f409a44038c9e 0x1b9c50d83ea8a9f) (w 0xc941068319103e 0x189a192c2f90236 0x30342c246278de6 0xe6201803d0072)))))))) (q (q (q (q (q (q (w 0x19ea01ec4fd1585 0xc92201c3731aee 0x1ffa192c2f91c0a 0x272c56a464d9c92) (w 0x1fdc1dc8ab4903b 0x40c26681629043 0x1cc0778154909f 0x22fe6538aca90bb)) (q (w 0x394c71d8591193d 0x164608d85f71406 0x356429683911621 0x31d446f88e90dee) (w 0x2b5404648c58cce 0x15c2d648d5819a 0x336c04b89d5018a 0x238e5848d528b5b))) (q (q (w 0x39ca47fc10b1901 0x4bc64449038862 0x240c45d83831cba 0x8c1b78b6b127a) (w 0x3404271865d0cce 0x1fec3f68569091a 0x195440187cf11ba 0x8a481c7f50396)) (q (w 0x191c255865d0806 0x24363338cab049a 0x1b642f3c3d50bcd 0x10d248bc6f512aa) (w 0x40c2b2827f0876 0x126c45b826d0832 0x18543fd87ed122e 0x1f6221dc4250caa)))) (q (q (q (w 0xff449f865d00ca 0x10ec12683bd121a 0xe0c21287fb0fda 0x22ec1c3838d0716) (w 0x195440188df025e 0x14cc68088bb1cba 0x1f3c46e89030a3e 0x10ee3fa86551006)) (q (w 0xdbc086c10d0045 0x159e29a85668acb 0x100a32ec4f70aa1 0x343c1cb47d98c8e) (w 0x41c06048dd89ba 0x314c68c490389aa 0x188a486c58f096e 0xd72498c5ff159e))) (q (q (w 0x261c1b582fb1576 0x5b4070435d8cce 0x14ac25482fd01da 0x1bac42486a70d96) (w 0xfd4498835d0dce 0x1ac3338987121a 0x22b2070c455178a 0x161c431416d8b3a)) (q (w 0x163430a85ab11ca 0x16761448a1e8953 0xea45b582811a21 0xde22d5c36d0326) (w 0x179448d8099169e 0x124c34b8da71796 0x1b2e28a81cd0f9a 0x2dac6bc87db1279))))) (q (q (q (q (w 0x2af23edc66706de 0x50439c48498cb6 0x6240c581d9017a 0x1f6c011884906ca) (w 0x12242f284e302e6 0x219c34d856d091e 0x197c43781cd0a8a 0x32a05ec86b0a6e)) (q (w 0x67c04c818b0792 0x15a429981a90342 0x21920a0c1cd1b0a 0xc140d0c14f1172) (w 0x6a642f886b0a8a 0xdf40c4891309b9 0x2f2c34a81a90046 0x14541c1817312ca))) (q (q (w 0xac446e47db839a 0x5c46e180cb00ae 0x62c3a38913033a 0x1454011837d185a) (w 0x156434a8099039a 0x34fc019810e9093 0x67406580c70562 0xafc23440c782de)) (q (w 0x17c469f85e507ca 0x31c048817d0132 0x31e3e6819d02de 0x2ac4118dd718ed) (w 0x26404b85e5129a 0xf245a6410f8f9a 0x31c087818b06f2 0xe0c0e687cd09ba)))) (q (q (q (w 0xc142ac85630a2a 0x68442f40c78d2a 0xe0c2a280c709a2 0x18b2063c30510d6) (w 0x34fc0c4862900fa 0x14540e687cd0202 0x2faa080c0ab06fa 0x40426e8c7d07ca)) (q (w 0x31c01188490bca 0x31e34a85630ab2 0x1a542ac8bf509b9 0x43e2478cde8203) (w 0x26401c881109b9 0x14e46d5819f10ca 0x43c42f886b0a3e 0xac63a386288343))) (q (q (w 0x4045e581a10ad9 0x29c3658515039a 0x40429b8b5c8203 0x682080c0a7039a) (w 0x1f6c063856d0a6e 0x1b2c28a81cd0202 0x6864b3810e8203 0x40628a81010aae)) (q (w 0x43c0bc864b10d9 0x4bc41142bf8ac6 0x6a426e81af0716 0x1b2c0b989650fb6) (w 0x14542b68695120a 0x67a0d4c2bf039a 0x2a40558379180e 0x17bc0cf43c98362)))))) (q (q (q (q (q (w 0x2a40558d3f04fa 0x50c41144698122 0x236c08884dd17e2 0x5bc2f884690366) (w 0x6a406383c902e2 0x1a5408086cb0f9a 0xafc0e685150ada 0x36ac43240c7920a)) (q (w 0x147c29b885f029e 0x15144828305018e 0x16f2063c6cb10d6 0x32f402a85a50cb6) (w 0xdf41588dc300fe 0x51c6d58865029e 0x217c13080990d2a 0x14cc29b810f033e))) (q (q (w 0x1b2c43585450a3e 0x73428a80c71b0a 0x1540d0856880ab 0x1560e68515018e) (w 0xd4c30b80e51c59 0x15d433e86790dfe 0x22fc3848ca70e1a 0x17dc22a852b18f6)) (q (w 0x2c42063c6670bfe 0x8a072c5ff0946 0x51e1b781018cb6 0x126c66b860710c6) (w 0x115443388370c86 0xb4a0d0cafb0bfe 0x6a64838b1108fe 0x9863af847707fd)))) (q (q (q (w 0x17fc0d48267018d 0x31e295852708aa 0xfbc45380dd0969 0xfd41fb86a70e9a) (w 0x24c42ec8d5916ee 0x9ac2ff8acf1ae2 0x1d403684550cce 0x34ba135c07b0242)) (q (w 0x335c42881a908ee 0x1ec090845504d6 0x34bc2e781dc8353 0x1b9c35680dd0c92) (w 0x12cc1fa82d30dd6 0x14ac2588dab153a 0x199c0d4840d0936 0x1ec090807500da))) (q (q (w 0x9ae1bd80228353 0x8a0fec1fd0045 0xcec0114207840e 0xafe18b80228563) (w 0x8a169c8d30045 0x3ec01141098212 0x416082802281f7 0x8a18ac3150045)) (q (w 0x80c01143178686 0xcde19b80228407 0xd3219cc3390045 0xc141a5433b860a) (w 0xd2618283488687 0x8a1a5c37d0045 0x2944011434d91ae 0xdee548802286a7))))) (q (q (q (q (w 0x9da1becb010045 0xa5c0114277860a 0xf266d18022852f 0x8a1f7cdb30045) (w 0xc1403443f7947e 0x53e182814e80d3 0x3542234c3051c89 0x90c01144a3860a)) (q (w 0xd7e182835e8487 0x8a2abc3051181 0xc14402455995fe 0x8e0ec80228ac7) (w 0x360a0ecc3050869 0x2192182caf701b2 0x15d643684358072 0x199c34785b11175))) (q (q (w 0xef412683fc8b4b 0x1766455852e8b63 0x17be09f81390e75 0x2aec314c65910e5) (w 0x196e0778e108c5b 0x21fc33cc65510bd 0x3512365cbe90d2b 0x18844fb8351159e)) (q (w 0x237c474893f1952 0x21123a3c6671ab2 0x17423edc509196a 0xce419845d186d2) (w 0x2c5c18750900b 0x1ab43ef85de908b 0x1bac4fb873d0fbf 0xbfc2c78a150d56)))) (q (q (q (w 0xc9c19185930436 0x22ec54d88e90c06 0x1bac3a287de9093 0x30944fb83690ba2) (w 0x1212395c58f0e56 0xefc1ff83591aca 0x14bc20289f70bbe 0x1cf439786ad1d06)) (q (w 0x9bc37586e70e2a 0x164c4a282ff0d56 0x393c42481170e56 0x10e447486030c02) (w 0xd6645d8a9b0cce 0x8ec2a2883710ce 0x30943e843bf8716 0x366238ac93d127e))) (q (q (w 0xf9453a87330436 0x1aea395c837079e 0x6e46b28e6f0042 0x2bc3b387890e66) (w 0x1cac5e980ab1246 0x163452a85f50a6e 0xda4375836f06f6 0x177c2b986490602)) (q (w 0x1d1421c840513ee 0x1cd429784e90bee 0x180c41b87150ba2 0x1804253854510ce) (w 0x199c1c588bb11d2 0x9d3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,16644776003),(5,1335320),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,116558232862772),(19,37936372719621),(20,2951623180726640427013),(24,549711874340248883555130851476),(28,2040039),(30,12839496884085584511052),(31,108312969494662),(32,954842292349755433),(42,1139534415011242129),(44,7181353014),(45,62870636594538024132509831),(46,1026908135946821732),(47,139103053709518),(48,53330475032593),(49,72543961608327426376499300),(52,9335092916379678318617),(55,307041169856022777004009472032),(71,8117288030500357873681),(74,71334740884036637108084869),(78,16711860407),(80,918837137985609860),(81,17614035657403322253988199937570127876),(86,594281345077924866472941977759),(88,10268876934),(89,391835709247488007),(92,2535581008456939957900914641616937),(93,72544072545535533589348484),(94,5111761499349272818472460972335225),(95,3911169164118421995545),(96,8302007727800557142149),(97,8080633274370245255316),(99,2535581008456939930874918092685353),(100,1013422626704662661),(107,8191327264450965594153),(112,20771479608894107573492157363119005700),(113,1040450275608043655),(114,1393950400983200810317946580021649291897921577),(115,131955690741894),(116,32040334546334672830668825),(121,144296839433610434885571216589253932892164),(123,8302030241950000758918),(125,10000425012),(126,15101288607),(128,1876020),(130,84122639835188),(132,10000310324),(134,14295408692),(135,1013429777154580625),(144,548888),(150,119988322814696793961603095),(154,68723168157728),(157,4058562949632722518030),(160,4868335444392969331969228776136849),(163,15368953917),(167,1139537705760907317),(182,1015915),(186,860283196406923411),(187,16980508784),(188,9445872500154771431545),(189,14228693133),(192,17614360195764928077464281604348329988),(193,7637807818416556556438),(200,138846172930059760117774951260976761077764),(201,7315234848),(203,68007944116079295816859781),(204,549493036447866899),(205,4612194978515151822873),(207,131956026753228),(208,524924359758328305618820685885),(209,855785096552194183),(210,68723033874452),(211,2515281263461055165612601259868192),(212,4612194973017929228297),(234,80273342496881),(235,1955571067137462280200),(236,623989789994527080429453934645),(237,56629546836000),(238,218259904036963),(239,968378385771577503),(243,8523409190181364228249),(244,55528357437448),(248,62126567923729),(251,10773132750418941878276),(252,88255274419400942389723140),(253,2271899778577775274351287710793772),(254,95119098552372),(255,14499438108649850052614),(257,92919806599220),(259,101166680678452),(260,633901772974222062693200953405),(267,56628540219439),(270,10846928735012546469894),(271,10847144907794660253702),(272,55528894136325),(273,727939572700668332718904606729),(278,33551491915432399898615830),(281,999917329071677590),(282,62129319755838),(283,1035923583082487942),(284,6789163015433339715717),(286,279256165937225769),(287,1012666085185398941849200246788),(288,8302034751048126169233),(289,8301863579623441367092),(294,8389255239),(297,68725315878991),(299,30831335079354787510427673),(300,16980377696),(301,1819516378978623520),(304,563017031214538760),(306,2292174748450198749639049369165828),(309,12684992564),(310,33854018585804027250196524),(311,1806001728584532012),(312,8855513612460160712849),(313,66498890031566697129222185),(314,67627347927078),(315,138551150108725),(316,53331481591816),(317,68727664844845),(318,102266259734690),(325,37782400256209871622914109),(326,123709890871443),(328,11419342039569402678688908712828850378700898025516),(329,6241755206),(330,1067474069577007252),(331,824254949345116212),(337,309518561313305554164122075180),(338,30239925592079),(340,3691380768),(342,2150158270771006118239077379776518),(344,136901614297140),(345,549499634591744047),(346,131956496638158),(347,1819512527131058208),(348,7181492262),(349,72846599139315178533879943),(350,84023517582450822507331602),(351,846777896022474804),(352,9445746396616225038481),(353,136903426236440),(358,125358352932996),(359,4612185974616713781292),(361,6936696435076211245108),(362,32988368936977),(364,1787984033016807494),(367,53332488618009),(372,40047537162667575893057693577821429896),(377,56629546901545),(378,56630687752233),(379,56630687965263),(385,8389091360),(386,3431481752909273800708),(387,16106971203),(388,123709890871459),(394,12685090868),(395,101716168220724),(397,4612163430227210584068),(398,116557896425481),(402,309517049565559564241887109145),(405,11419342039569402678688910828707338666427883667502),(411,101717107875892),(412,101717107744820),(413,1116994423688986677),(416,8892375605649576943782),(417,1116994424628510773),(418,77380107905922524700663953),(420,1116994424628641845),(421,16980090932),(422,8322482228),(425,846777894210412596),(426,123615875086324776118198292),(427,548905),(428,170159794802600683205732730512012696944665),(430,309519164410985141246384873478),(431,76170443977821176980406325),(432,67102098387169056237207694),(433,2068969203979667413389927084244996),(442,37480611392548597437677612),(443,103915527094324),(444,139100905914530),(445,118208171499572),(446,1015860),(448,563009331076177940),(455,8043753310768690528389),(457,860288145685758111),(460,62126568210473),(469,80273342496835),(470,72846082666534655126405265),(472,6308945987),(474,887298196832829572),(475,896305396087570564),(478,8389271631),(479,4564067098480010915820985593004057),(480,1459221259950268420),(482,563003286044237904),(484,87421241942068),(485,125358017388676),(486,125358554259588),(494,56631426146372),(495,495452589698260999),(496,7969714099905612619909),(501,391843406902665236),(502,144296673280162957671068393711234342780967),(503,6789185535631103828020),(504,423386199232225349),(505,563003284902903825),(507,1139511871801598004),(512,2535603289866120835797159678328877),(513,563017027187785773),(519,15053020595190753755202),(521,923326993851793540),(523,14647106643980540108804),(524,123709353918617),(526,56630687752199),(527,986377388634980484),(528,56631426015279),(529,2150170653798176453410861072367660),(532,37783064411067312673112124),(537,563012079385419817),(538,16711843942),(540,68727664525357),(541,4888588139202666676487023328157736),(543,279806488622746465339936268309),(544,4868323061667661521313334222291077),(545,2535578531065335128193310963286032),(546,247727118711201797),(547,544757999522158235035244740721),(548,11275305000),(551,4058707082415199346758),(553,101167351906367),(554,7584014415),(555,279806488991811963850456473632),(556,2150185508171584528834970257661972),(557,8117540287063394517124),(561,117110203187254),(563,304565289740626086699383488578),(564,9334737104521325355032),(569,123314603042287727034376258),(573,508967237811183693),(586,563017030140936269),(587,463924641380319239),(591,1751949738842415122),(592,71939609171800275059810329),(593,1139537709519003701),(596,40047719746450616344706454395380113430),(597,20771398479255693815495819495978942508),(604,727939572700690847966047551493),(605,756683903913345044),(606,62128917299292),(607,2535563672762512247592843668373550),(613,977398225181523992),(627,60480052191239),(628,557138005263577229818025795639),(631,1013428125873414198),(633,139098019905668),(639,2535578531065556493629093774336044),(644,32040260853936719080628262),(654,170161456479584663999728471862468642512942),(656,2150183035314890539879303909785666),(678,999917328064241717),(679,563003283426680857),(683,623988277988702335302102024245),(684,16912449588),(685,117110270582931),(686,999917878961954975),(687,123160269267102),(688,8707854109071898083461),(689,5030572426814613989120105539313717),(690,117107988602941),(691,75264524615085071064031439),(698,14228062310),(700,53332153065480),(701,37782953708079925550268453),(702,247720521641435143),(706,2039860),(707,55531914207237),(711,8389238854),(712,4501514517373711212569),(718,508963385963290661),(719,136903426236569),(722,309517049897745089800708833342),(724,463922444504653879),(725,68723033874464),(726,8486398587000874860689),(728,8389255176),(730,136904230862944),(733,454892702577008665),(735,391858250309730311),(740,68726724984891),(741,16107004001),(744,1842040974185308206),(745,62129320009773),(748,866595810601025708046525579312),(751,13429734148748914294828),(752,423386197419933718),(753,110016271317446433922424869),(754,119860996194508),(755,10847149437785720930344),(756,1015875),(757,42540184515161372426549391290252247202),(759,7896030709700805820502),(760,131951194325124),(761,8301953676907440758934),(765,62125158727705),(770,13503566162689428013134),(771,17946728128607861300258957993456386094),(772,463926290647785513),(773,65289853238766847614820412),(775,131957436235982),(776,309519166071417308204323258414),(777,131407076245678),(781,1966243),(782,97927603583770076916531249),(787,262473514794756239832709087236),(788,117662039179350),(789,277331515939669825596911108140),(790,7896165798995378749500),(791,20771337619641134942900394858547036164),(792,56628540252201),(793,60480052248614),(795,64985740238497216365363295),(796,8523364128893101547655),(797,7859047130865517183001),(806,8855441550463378055208),(808,2150187975286545033979992230658054),(811,139103723847767),(813,238718270792998917),(814,563003286044237856),(816,17614319690375608294463698737041571844),(817,1031445275444158597),(818,29139205824517),(821,1085494519158989007),(828,16980295766),(831,68726725247036),(832,534854477731978009061391564837),(833,5192923327529852774867304614977686),(834,17614360247760827874246398087079804932),(835,16980033590),(840,563006032944021557),(842,14362312790),(848,1751936540138848260),(849,22542136057876),(850,1769950938648330244),(851,1787965337157812228),(852,91820294217736),(853,1751958533056086060),(854,1823994134176776196),(855,3318039),(856,1842008532686258180),(857,968374535400382488),(860,3252501),(862,3350805),(864,3252503),(866,16980574328),(867,15089679859869974413318),(868,3219739),(869,963832449577173047),(870,262472304688200871703444914192),(871,3318049),(872,3350817),(874,3252517),(875,2028404386586195586886435954900998),(877,3252519),(878,999917329071923353),(880,3350823),(881,1769972931565568044),(882,14646976032994075500562),(883,1783483730447679532),(884,62128917241881),(885,1819512527466643500),(886,1842030525603495980),(889,14352044320389790793794),(890,14499618272979467206722),(891,7382458423),(892,62126433837088),(893,8188182583),(895,3252549),(896,3318085),(898,3252551),(899,3318087),(900,14942340130748496445506),(901,1787978535861379090),(902,14610298737421724516418),(903,68726725288027),(904,1837518131762454546),(905,67625804152854),(906,37782843005098584399429692),(907,563017031214538785),(908,3318097),(909,224307217989731),(910,15053034108739421585474),(911,3318109),(912,3318111),(914,12876304794493026664514),(915,80273342496875),(918,1580799754298769412),(920,1026900988382969956),(921,116558031536260),(923,1134987379439861884),(924,8302021208908934291598),(925,963850593599782998),(927,819735405523927094),(931,4612194985665668923458),(933,1035908187637710950),(934,56629546967087),(936,684627416702812184),(937,1008886589873487968),(938,247725470450524196),(941,1744948),(943,68727664648261),(945,60480052191273),(946,828762948294140054),(951,68725987008559),(953,144296838723706290810476723457673614516228),(958,77379554463065167250063519),(960,19949194669693524028571654),(962,5839020087),(963,454900949786730537),(970,67076719501380),(976,32989308706842),(979,86871217586308),(986,3800421126440300519446),(991,47832447131655),(992,2535563662182935433296210846433284),(993,2150098844208105591415719610859524),(994,88859848212345678522023942),(995,77379554476576516424859807),(996,2150098844208105591415721020260358),(997,990910679572709517),(999,8302030245798761267240),(1000,32947139726638968994381890),(1002,262471701406026817888745537580),(1003,7969961827575153287321),(1004,563017029201076269),(1005,8194355953692190300877398026346540),(1006,47833252306965),(1008,76473450461724040405639193),(1010,8117540287062320873620),(1012,16980410468),(1015,1117012568181407864),(1022,8389484597),(1026,855784544783220788),(1027,4868352778874006371916325094481926),(1028,36558151411977649341178535052953321604),(1029,1080987620056703088),(1030,262473817247639634066113314852),(1031,65289853135170858488602665),(1032,7674561691126296838279),(1033,68723168157737),(1034,8412152194057900466201),(1035,262473816140686350512724017158),(1036,963870935840120918),(1037,16711942240),(1038,596749969941091719748711989381),(1039,1491011),(1040,68916040491872368980713512),(1047,8560329690577946525758),(1052,563009333827641380),(1054,68727060865041),(1056,2048766033420227578026672261546020),(1057,86871083065377),(1058,65289927016740892275294232),(1060,20771459326489340104814633534967980054),(1061,86871619936289),(1062,8389492795),(1063,7933059319581545537686),(1064,7584178217),(1066,77380144799411771899838671),(1068,1116972980930379896),(1070,29138736037893),(1076,262474118076966323544475885574),(1084,22542538678277),(1091,7969709596305851031687),(1096,8412201745201760739369),(1097,26391030702085),(1102,59847953106113079178043527),(1107,2474706541639984282934696663859250),(1109,68727060684848),(1111,391835709717291015),(1115,56631157776466),(1116,62129319895102),(1117,8389378110),(1118,6308913214),(1121,117108928127037),(1122,309519166034510312557966278711),(1123,67077793439806),(1124,8892371067956497932313),(1125,77379554481079565960872095),(1126,68727060529207),(1127,51682885394454),(1128,34088551882774),(1130,515036255277607906321127030918),(1132,60480052568134),(1135,8389509214),(1136,4501510013224797978668),(1137,14905532219789083639840),(1139,2751758353),(1140,8389509182),(1141,8188051511),(1142,8389378103),(1143,279806488954918483400961171522),(1144,2875675),(1145,3468379712220525805572),(1146,7010478905023045746830),(1147,212945636062480593548761677828),(1148,30240126828564),(1149,30240126607365),(1150,999917878961823879),(1151,959359089606967336),(1152,2072696),(1153,1013427027905290373),(1154,2072628),(1155,262470492037476332793191841836),(1156,29140078370836),(1157,32989308690452),(1159,6789117975588439728263),(1160,7969709596305850957959),(1161,10268876852),(1162,62129319952446),(1163,1248992834102805506112160620568755564026642472),(1164,9445872508950931939516),(1165,1153060609002676412),(1166,10805780576),(1167,824242854582845526),(1168,1013427024415604872),(1169,1013428126947205273),(1170,6510305342),(1171,6308741171),(1172,1013432526134640680),(1173,53330340814865),(1174,131407076188334),(1175,391851654649405462),(1176,67077793251375),(1178,4026982432),(1179,32989040254996),(1180,4612194981816908029993),(1181,68723168157732),(1182,8389361724),(1183,8389492796),(1184,8389361717),(1185,4612194980714644938793),(1186,3691397158),(1187,3691421734),(1188,454896551270432809),(1189,7969822190145161461893),(1190,67103315912816914985115793),(1191,554661822473859659052858130574),(1192,53332153090118),(1194,2271904730338006202848682145497134),(1195,65289853400911829846261893),(1196,262474118076930293647676858374),(1198,463926292795285545),(1199,563003286044147789),(1200,32989040255012),(1202,139102919516319),(1203,122060556427423),(1204,8080633258977015267468),(1205,34088551882790),(1206,454917442998018089),(1208,454892702644117542),(1209,8389492828),(1210,62128917299232),(1211,68727664771125),(1213,8855464076159572877366),(1214,62128917282848),(1215,62128917282841),(1216,7674638255618497036424),(1217,68723033899040),(1218,68727664943149),(1219,563017031214342189),(1220,8214613602077204696530230297436181),(1221,986407080079646870),(1223,43985163067417),(1225,9445818464106941358256),(1228,549700692219197857197966221462),(1229,117658348167263),(1230,38487470710809),(1231,999920074226868371),(1233,83014805782536),(1234,1459221259547115524),(1235,553977392339886100),(1236,7584096323),(1237,563009333827764284),(1238,68725651431484),(1239,508962286787174438),(1240,490917101146767368),(1241,279256163923714069),(1242,51681207705638),(1243,62129319895062),(1244,8560329682331609342039),(1245,30238717452295),(1246,26391030841369),(1247,53332488675360),(1248,117661570228358),(1249,30240126844950),(1250,454892702174330888),(1251,2535563673064706714421764238442528),(1252,1013430327178879174),(1253,1085469776657268881),(1254,22542136057878),(1255,563017031214735452),(1256,238708374114467845),(1257,8117526762517664358547),(1258,7674638263316085088398),(1260,563000534983155732),(1261,8892267487368991350926),(1262,55617339886204343890264127),(1263,454892702174330905),(1264,963862685744357416),(1265,563003285842878496),(1266,87421241950355),(1267,34088954470432),(1268,12027736550504988786756),(1270,2039932),(1271,60480052420678),(1274,563012079989465129),(1275,68726725271643),(1276,423386197889835033),(1277,116560514719895),(1278,495452589698629654),(1279,68725987008567),(1280,72845455265533977341075592),(1281,67077793439838),(1282,56631627210784),(1283,1040455223477985487),(1284,972895730301067411),(1285,563009333827960868),(1286,68726255362056),(1287,60480052568102),(1288,7342632904284024488068),(1289,123615100264526885496700934),(1290,33551491928950896100589612),(1292,8486470664936548933766),(1294,8560329629548071542809),(1295,62129655570480),(1296,62128715710511),(1297,77379554463065167451390111),(1298,77380144799408473029337248),(1299,9445746394416664912031),(1301,563017031214735420),(1302,2292174757518692216020673917108272),(1303,1040422779696635926),(1305,563012082606833700),(1306,62128917282903),(1307,101167352037399),(1308,136898996650116),(1309,7969822190145161576581),(1312,62126970576913),(1313,62126970707985),(1314,71937838568131166416920721),(1315,70126220356796744439488534),(1316,1139532766214004895),(1317,6308716599),(1318,56631157776406),(1319,1013431976379195542),(1321,626464157218722869561577955476),(1322,131956832108655),(1323,56630687973398),(1325,463918594066292761),(1326,563012082741321825),(1327,828762946817564807),(1328,1040432681274491015),(1329,60480052453414),(1330,67102135271651103913197713),(1331,67103352950413652806238343),(1332,62129319575569),(1333,828762946816958503),(1334,1080947483116642340),(1335,1035947775090065607),(1336,62128917086216),(1337,72846082459336082153635976),(1339,56631627538470),(1340,9445746396616224137249),(1341,2150190453584585897409895756611588),(1342,14647012062339038109700),(1343,499953440211329074),(1345,88859811125191751070040070),(1346,8560329635047307403289),(1347,7674732831760427630725),(1348,499952890321297440),(1349,59847953106111429574983815),(1351,118208171507859),(1353,53330475089945),(1354,25994340335139282386731012),(1355,20605326119331164229889256190315462700),(1356,47832917008403),(1357,34088551653395),(1358,8389378095),(1359,37480611536681379444654146),(1361,463909248217538601),(1362,26391030824985),(1363,9150589481488032718968),(1364,62129320009798),(1365,7674638261117061832837),(1366,3691388975),(1367,391843407506776071),(1368,18777495598732707489532599266479063046),(1369,7584178256),(1371,138553766846531),(1372,16912310332),(1373,68727060865084),(1374,1135032464650936380),(1376,9445818460806795092077),(1377,8389484636),(1378,563003834994483255),(1380,68725651243067),(1382,247724370938896392),(1383,8187682863),(1384,563017029805056045),(1385,12818563155),(1386,7674638256168252850309),(1387,2271892347914856037619194541916176),(1388,262463237892168246970890264598),(1389,5030592243528567713122289458528404),(1390,7181475876),(1391,2213857015963320467462),(1393,688378080897308045903734677522),(1394,8389361723),(1396,56631425687559),(1397,1013428127954034847),(1398,59380540940324),(1399,56631426277455),(1400,54429986775062),(1401,59380540940356),(1402,55531578957860),(1404,623996742056098351815509803168),(1406,770107),(1409,56631627014151),(1410,67076719501344),(1411,62129319985239),(1414,216060074876946),(1415,53330877554705),(1418,454889953395154949),(1419,3221610528),(1420,153825244147664717502069400768077677871108),(1421,53332153065504),(1422,1002757728983297929059017834500),(1423,972895727079120967),(1424,47830903496711),(1425,67076719501374),(1427,7382483003),(1428,72845418376549429549342860),(1429,8892371093253319286929),(1431,68723436593188),(1432,8892262976071775912072),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,8117526762517664243845),(1436,6510313551),(1437,8301967182756440096913),(1438,6510329873),(1440,8191322686629538373640),(1442,72846082454832482526281868),(1443,122407650351096630683951170),(1444,68722496970784),(1445,8117490733720645304465),(1447,72845455265533977341075596),(1448,53198639737299335484866695),(1450,68725986926624),(1451,68726255534157),(1453,56628540227631),(1455,144296838723706290810476723457673614475268),(1457,1031444175731146949),(1458,9150566960191495512184),(1460,18610530701354691351287750754771795977),(1461,68727664902197),(1462,53332622385169),(1463,56631359103031),(1464,62129655570512),(1465,557139212270719285252192338054),(1466,68727060881502),(1467,563012083211083824),(1468,563012082606833717),(1469,69521204589642911155667092),(1470,123709487833241),(1471,999917878961954969),(1473,534855082711522775972787028022),(1474,53330340929561),(1475,1035946675980648582),(1476,7969822189595405721735),(1478,828762943663120471),(1479,6789226046583313539159),(1481,6789122479188201316485),(1483,9445818464107209556049),(1485,2150168177918503742550628370685956),(1486,47833319546887),(1487,1040450275608289415),(1488,6752269527285920596103),(1489,3691397142),(1490,563012082606710825),(1491,68726054076466),(1492,53327991848980),(1493,548872),(1494,67074706038837),(1495,8523251547150365147271),(1496,8389156914),(1497,7248584771),(1498,1712195),(1500,53332153065494),(1501,68009715161149554038136982),(1502,6510272579),(1503,441397847553171511),(1504,130857454854279),(1505,29139474259987),(1508,563000534513369133),(1510,14295203907),(1511,77379554490082913703403580),(1512,68722496839697),(1513,72846562295392469364818062),(1515,118761685901462),(1516,9482765964655509372982),(1519,122060287959175),(1520,9445746397715736666272),(1521,8302007728900203028615),(1522,8191327264457945768071),(1523,72846340682231216505757705),(1524,68727060881463),(1526,62129320009815),(1527,9445872500154771898583),(1528,3691421718),(1532,463924093772029993),(1533,8302025743848535490655),(1534,60480052510807),(1535,68726859505751),(1536,68727060881470),(1538,4026982448),(1540,8302034753247350751391),(1541,8302034751047790600351),(1542,47832447229977),(1543,7584202769),(1544,9297807599672186118169),(1545,139103254118496),(1546,62129789599785),(1547,968375087236694163),(1548,8892253978219376681096),(1549,11207630898),(1550,6510313489),(1551,1117020816129425449),(1552,1035949974583173326),(1554,68725852823612),(1555,91812442480648),(1556,8302007711854148894868),(1557,9335137994716412084412),(1559,1008928926910234782),(1560,126457663250599),(1561,7181492294),(1562,68727060865077),(1563,563005483322351657),(1565,33539064520726),(1567,1035946675980648595),(1568,9445746396616225054880),(1569,53332488675353),(1571,9335137996365679403184),(1572,2072734),(1573,122060489269407),(1574,463926291520200745),(1575,463893304023654407),(1576,36876370028337545645539372),(1578,56630687506451),(1579,5192910944804581875748044407046296),(1581,60480052543575),(1582,60480052568151),(1583,17593863929873),(1584,51682885181459),(1585,623996741502682518805341135008),(1587,1117010363385913439),(1589,9445818456959444689056),(1590,16980426854),(1591,62127776063527),(1592,68727664771117),(1593,901179),(1594,7382720599),(1596,21442624430087),(1597,262472003526792244406432153644),(1599,53332622811168),(1602,136903760986136),(1603,252559716987521837668862312452),(1605,8117540287059971874949),(1606,68916446482411162749247630),(1608,1134986279256858705),(1609,262460819745340580137078677510),(1610,62129789739056),(1611,60479649800254),(1612,1008926177124515936),(1613,3154452512),(1616,999917878961954963),(1617,454892702778335252),(1619,32040076413534073967444034),(1620,67077793480783),(1621,5839142991),(1622,55528894382125),(1625,391847256133115929),(1626,1819512527802261548),(1627,62126098161681),(1628,56631157776435),(1629,68725987008574),(1631,454892702644117512),(1632,7969952807728964640918),(1633,43985028849689),(1634,279807395833728110513388732462),(1635,1459221260285812740),(1636,968375087236694169),(1637,11878760503),(1638,7969822190145161576595),(1639,7969822190145161552008),(1640,62129319977008),(1642,53330340872217),(1643,309519165997544756919495245870),(1644,8388993063),(1645,15436669071),(1646,454896551270359060),(1648,65289853400915678338285701),(1649,104465954168871),(1650,29140078297108),(1652,8560329635047307460663),(1653,283753167957860360),(1654,5132046386646391644936225917403281),(1655,9445746397715535364256),(1656,1135026966690889852),(1657,1013430327178879126),(1659,37782843005095835620360252),(1660,51682885427219),(1661,7896134314484615553175),(1662,16913473660),(1663,1013428127954239647),(1664,981897982156013608),(1665,9298172444576103121020),(1666,1842030525804879918),(1667,56631157776446),(1668,7231862348606625349765),(1669,2150190453584401461496005454520324),(1670,29140346839060),(1671,999917328065290399),(1673,2150098843603716459575852614696964),(1674,1040445326665048230),(1675,125907773202564),(1678,2028404387190916764624879892971526),(1679,1819512527668027438),(1680,67077122302031),(1681,53329065615380),(1682,6912958551),(1683,563000534983155748),(1684,25994340362177373765050388),(1686,262463237744567271133242507268),(1687,62129655382057),(1688,563012083143811134),(1689,15089828501747556081668),(1690,68726724976693),(1692,56631627382820),(1693,10805780496),(1694,62126568210477),(1695,76472675441733133778714769),(1696,53330475188249),(1697,216195324652363781),(1700,62129789599789),(1701,68727060545581),(1702,563003283896442905),(1703,14647106646730057334788),(1705,222108462866476),(1706,9297848144166682435708),(1707,68723637968928),(1708,563017031214809165),(1709,53199193144132843315757192),(1711,1008890439170834528),(1713,88859848225856477404135430),(1714,1677885457),(1715,9298172442926566744188),(1718,10604216372),(1719,6107619350),(1720,67077793103919),(1724,1819522976518586421),(1726,76473450434700800018735264),(1727,8187772975),(1731,10604183604),(1732,68010047175525681025196180),(1733,10939727924),(1734,123153356161076),(1735,9150409306713055330424),(1736,108097937136992260),(1737,1080991469421314214),(1738,1010196854899879905402200621122),(1739,1116993323036344440),(1741,1116971880478351369),(1742,9150301217023463555192),(1743,1085495069048692902),(1744,1117016417478754424),(1746,9150598493085333971064),(1747,76473450434699699634307231),(1749,62129319952471),(1750,9187564043776003080376),(1751,1121528813467279513),(1754,67077793480751),(1755,2292164849161604518157858751168516),(1756,433309843793433652415088869380),(1757,1677901841),(1758,108099036849946628),(1759,3726683693039764267029),(1761,62870046294216368882516103),(1762,9297978736457355272217),(1764,309519165886864292477909090357),(1765,68723168157716),(1766,9297983259302731743356),(1767,74962293160180313788874872),(1768,62126433706001),(1772,10133889077),(1773,62129319927895),(1775,62126433869856),(1777,6752283041383941660822),(1779,7584145425),(1781,117661570228367),(1785,36876037950913222093062188),(1786,549700692145365843807275499662),(1787,62128917176382),(1788,262463237855265752722788368388),(1789,30240126918697),(1790,238713322386694149),(1791,20605326119331164229889256190315429929),(1792,1008906932113825888),(1793,14905478176593488027680),(1794,562979093835259945),(1795,26391030841351),(1796,74959046177398833338679416),(1797,122105418752059091603234853),(1798,508967235126427693),(1803,77379554490089513927573649),(1804,508967237945114662),(1806,1842034377115516977),(1808,999920078253678751),(1809,30225580726324976785965062),(1811,72845344585069535083765900),(1812,1819512527600844832),(1813,8191327264454925869188),(1814,1459221260218761286),(1815,14905446626656480796713),(1816,101167352012950),(1817,16979787800),(1818,14499618258134516482092),(1820,15089733919008555704326),(1823,59380405968901),(1827,463918594938707993),(1829,11990775497364351410180),(1830,1040435979809448071),(1831,56630687752217),(1832,463922444504342535),(1834,55617339958283928160944215),(1835,62129319977047),(1836,277330607474187983474303238160),(1837,262470492037476332793527386156),(1839,17614340000019892293831591029203386408),(1840,69520835582720337681768598),(1842,7932987261437885997188),(1845,309517049860838085356178350126),(1847,3800484196624749502471),(1850,32040076422542923093606466),(1852,62129789829217),(1853,1040432681274695830),(1855,16040042590),(1856,6936818032816711434380),(1857,1787965337627672585),(1859,117111680180356),(1860,999917328065093785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd64424858714f9 0x12342b484d10f12 0x15cc27485e50a26 0x101427189f70bbe) (w 0x1b9c39a87450a5e 0x1c541b783690ba2 0x18043018439038e 0x23a445d85f714aa)) (q (w 0x151441b88670cce 0x16341c58537094e 0x13a60e38c6a86b3 0x393c43285b31509) (w 0x2a1235dc7f110be 0x84c32188650952 0x46c41b85e10966 0x1aee35d885f0a4e))) (q (q (w 0x12de2f08a47096d 0x2b5c27a842b12e5 0x11ac28f852b0ad2 0x12dc32184a88bc3) (w 0xc6a254c8370966 0x219c2f08cc3005a 0x55c0db8615106e 0x12a429683eb00f6)) (q (w 0x296c43287e110de 0x55c0dc811b10c2 0x46c0a4807b09ba 0xc6e35d865f10be) (w 0x46c50e868b096d 0x1a2c57886068953 0x12ca25bcc3b0a56 0x2af42e784b70342)))) (q (q (q (w 0x17f425485af10c6 0x19c441b88670bfe 0x2ffc46241a18236 0x292c24d80e48953) (w 0x98406389f90966 0x17f408d866700f6 0x12a40d087f10952 0x16444328867106e)) (q (w 0x2192063c85f0cce 0xc6c3f88e4f1192 0x31e42f80c710d6 0x199c45d843918f5) (w 0x686551832081cb 0x348427c84f703f5 0xc6e333867d0cf6 0xdcc1228285127d))) (q (q (w 0x10e418d432183ca 0x20dc43383bf10c2 0x218218dc38b0cce 0x1bec42683710546) (w 0x199c33d8837077e 0x10ac16f44b392e6 0x21842918a150546 0x1bec1b883690966)) (q (w 0x20dc1df831b11da 0xa8e33386150aee 0x22ec28f84e101ad 0x31c0a4865f06b2) (w 0x2ab456642df8716 0xdc41b4826d00f6 0x22ec474842908a2 0x20dc43387f105be))))) (q (q (q (q (w 0x1cca18dc38b0c2a 0x124c17886391556 0x2ab41d381b90ece 0x10e4432861504da) (w 0xdec43081c70cce 0x1c541b48691018e 0x8ec05f88e908a2 0x219c41b838b1176)) (q (w 0x2145438d08877f 0x8c05584890406 0x2f431c82b50e66 0xefc43581f10ece) (w 0x1a4443081c706f6 0x19c441b8867017e 0x219411d838b018e 0xda40138d12817b))) (q (q (w 0xe6416e89bd0942 0x1ea43f8831b10d6 0x23a42fa883710ce 0xe2c33384391536) (w 0x2f643287a9017a 0x23a452a8d4d0545 0xd6416f88610fe2 0x2f42c6838b018e)) (q (w 0xa8e52a88e883e3 0x176c25942df8b1a 0x148c1b8836f142a 0x23a445d83a51aae) (w 0xc6c4308863037a 0x18543d4835903e2 0x20dc1c580bd05be 0x31fc38640bd818e)))) (q (q (q (w 0x31e077814b0d4e 0x1eec43f8aeb1069 0xb7e437888d03e3 0x23520d0c2130341) (w 0x7944d8431b8926 0x3fc07a841286b3 0x29423e8028877f 0x1ad459a86b105c6)) (q (w 0x127c38587110dde 0x34741b689588053 0x313c35640a59c46 0x56407780ed056e) (w 0x10c42ef441380f6 0xdbc33e8b6b0857 0x127e59989c688fb 0xc0c376874508f9))) (q (q (w 0x6f420981e51936 0x2c0c54a44138cce 0x5644e689d101da 0x12ce16e8cd08943) (w 0x29e225bcb05120d 0x193c42f459189ea 0xb8464a45e190fa 0x18e632a887e8c0f)) (q (w 0x19ee15382ab12d5 0x5a2311c2c90c46 0xc0409146b59226 0x6844a28327009a) (w 0x1b9c13686c10426 0x7b421541a18716 0x10ae1338b2f1a6a 0x1aee1b7850f1119)))))) (q (q (q (q (q (w 0xa2a377cc110f35 0x22bc71c428b892a 0x27bc258435586aa 0x149629285f907b6) (w 0x37cc1428cd5194d 0x24fc21887ed0ff6 0x237c30086670cfa 0x1fdc0a384488bf3)) (q (w 0xe2c11686fa828f 0x51c38a422d8236 0x14b43f687fb18ba 0x51e2248bff11be) (w 0x17e41b88c930b31 0x394425886430936 0xe1c0a3868b07aa 0x199c11687fb071a))) (q (q (w 0x163c73541478892 0x149c29686030e2a 0x51c45d88e907aa 0x51e22487ed0ff6) (w 0x1124116c36f0eb5 0x1fb43fd87150bf3 0x1c2e293852d0892 0x1e7a388c8e30749)) (q (w 0x6dc1d6472b96fa 0x110a1d6c1530976 0xee41fd83f900ee 0x163c1d680eb094a) (w 0x272432a83cf1006 0x1fb43fd84e30a62 0x1854395877f0a8a 0x110e2648a070f9e)))) (q (q (q (w 0x1d6c7328bf10fd5 0xeb407584a50182 0x30608884c90f7a 0x1f3c2218d011252) (w 0x1cac3bf84c9140e 0x33fc3cf43ad8222 0x3046804443890e 0x1dfc49484430f9e)) (q (w 0x14c461040c18e56 0xeb4060841b0887 0x3064948a4f0992 0x14dc2648bdf11fd) (w 0x2de43fb43ad8f3e 0x12ee3ad86590772 0xeb432a84a51006 0x3043ff84c90f9e))) (q (q (w 0x129432c88208a63 0x1ffc32a88030a1e 0x14c450387f90182 0x318a060c3ad0992) (w 0x143c3cf8539038e 0x10ea1d6c6550cbe 0xeb406087f30a8a 0x196419587f68877)) (q (w 0x1dfc2fc8147127e 0x18543f687fb0876 0x147c57e8a9d084a 0xeb4680848d1816) (w 0x1fcc22486670f3e 0xcae3cf80fd0182 0x129221dc6590fed 0x1f3c08184bb8976))))) (q (q (q (q (w 0x1a6c3e345318ffe 0x1e7c24781cd033e 0x12ec0758d650eba 0x195432f85310efe) (w 0xcac3ff83ad0f9e 0x19343fc44bb8892 0x1fac12081411c9a 0x359449b875d0f3e)) (q (w 0x3ac2b2810d11fe 0xcac1d687cf0f7a 0x12ec06087f30892 0x1d740e98af88283) (w 0x50425283b91482 0xeb43e786550cbe 0x50625d832b0ffe 0x5043bf81d115f1))) (q (q (w 0xeb43e786550cbe 0xa420a0c4bb0656 0x177421d432b8cce 0xe1c38584310656) (w 0x35fc0a3893d127e 0x1dfc3f687fb0cce 0x1fcc224814109aa 0x22ea0a0c6150182)) (q (w 0x1fcc22481410e16 0x10ea060c5f90182 0x1ffc224822d1576 0x16a448b40c18182) (w 0x125445d87fb12aa 0xdbc49e84f70c22 0x2bf43ad866716d6 0x3043fa8bff0ede)))) (q (q (q (w 0xcaa0a0c7ed0892 0x348412986470806 0x2dac27b86110282 0x12541b7893d15fa) (w 0x27845ff86670ede 0x112425387ed0ff6 0x5063ad80c10fea 0x13dc1428303096d)) (q (w 0x6f46bf83a909f2 0x199c1b7893d16d6 0xeb6291865c828f 0x1fd43f687fb028d) (w 0x15ec21d44498182 0x19f4187802b060a 0xdac2e482fb165e 0x10ee22481410cce))) (q (q (w 0xc340fa83050af5 0xc143228dbe860b 0x19643fb84a50772 0x1dfc266810309ea) (w 0x2552182c1410fe6 0x22ec50a82ab0f2a 0x1fac5bf851f11be 0x2aec2ee8305126e)) (q (w 0x199c3f687fb127e 0xee427b84f90876 0x13d432c87f7094a 0x133406087f50206) (w 0x5043f984490efe 0x1d6c333897706de 0x50628b8b4a8183 0x200a155c4f70e11))))))) (q (q (q (q (q (q (w 0x2d02060c0c10caa 0x2002182cb6d0a3e 0x1882060c0c10c9e 0xdb416b830d0512) (w 0x11260278c928877 0x23a25bc3671215 0xe34510408f8906 0x244084818e8977)) (q (w 0x159634b856c8a63 0x2582060c0c10fe1 0x133c221457b8502 0x24c463782748b53) (w 0x279c1d245c98bee 0x2b3c14e82748bf3 0xe420d85a88c43 0x16a630188e88837))) (q (q (w 0x131a326cd530dd6 0x12c468413d827a 0x19045e4470b92d6 0x1cbe28889188e57) (w 0x14ba39ac5391c2d 0x1543b3473d89d6 0x15d4365887a8ebb 0x21ac1c588b88d97)) (q (w 0x217a365c5750d96 0x1b2c6d787891c9e 0x1b2e32a886d0aea 0x38d23bfc70b190d) (w 0x2a0c46886d90712 0x1617c800501a6 0x3b463683850301 0x524034811b1966)))) (q (q (q (w 0x19c40b68319103e 0xc7c24e8a5680d3 0x60618c881f0d0a 0x10740c08a991b21) (w 0x397c35687da8303 0x604002838b0e16 0x258428481f500d2 0x32b418c881f126e)) (q (w 0x1a6338816d05f2 0x17920c0c545029d 0x1a5c6d3891b02f2 0x6046368c5d14aa) (w 0x1a41b28515038e 0x1fa433c86550f52 0x1a611d89050d96 0x15144ae865718d9))) (q (q (w 0x217c03487e90182 0x60632980698caa 0xada18fc11b136d 0x10766fe83858d5a) (w 0x304042807f10b1 0xb1416e80c50caf 0x31cc1c68c7a8cf3 0x17dc6008b751ab2)) (q (w 0x1e22342c667130a 0x2b5c16c46cb8eb6 0x14b422742d98e1a 0x3862227c3bd0c02) (w 0x8b433e479f8bee 0x329a3dec7890cce 0xe9449f84310a92 0x18043de84e5045a))))) (q (q (q (q (w 0x1e4c09088bb11d2 0x1d6a116c7890706 0x1e2411681210d22 0xe2c348422d8706) (w 0x76613f81d88f7b 0x20923e7c04d1529 0x2b3c58b47db80d2 0x1c2420787110ba2)) (q (w 0x199c0df83f3075a 0x174609887a887e7 0x1c464358a551929 0x13123efc137052d) (w 0xb0c436405780ae 0x20604080c08587 0x30fa3f0c12b1999 0x4ae26980390256))) (q (q (w 0x11bc66384ad1561 0x1f0431186fd1386 0x7ac0f680a30d42 0x126c24e82f9155e) (w 0x2d1c1fd44ad86d6 0x1bac03a802d04c2 0x12b447c87551b22 0x127424d8adf06d6)) (q (w 0x381455781210c7e 0x19a438444ad85f2 0x1c6c1e884770c92 0x84c1fd83ff1466) (w 0xf4603a8879005a 0x173c4e789f71019 0x112c33386490e36 0x105c67c84b514ae)))) (q (q (q (w 0x1bac37683d10d4e 0x23e43aa8b2f0dce 0xf4617c8e05155e 0xbe437381dd174d) (w 0xfb44b5444b83da 0x12d60f6883887db 0x32621a8c351164d 0x1bb2269c53d0a76)) (q (w 0xe941d4838705a2 0x9b2311cc9b1a0a 0x18fe37d845188a2 0x35c238dc641124e) (w 0x88c1254755871a 0x1f062ea8b708447 0x1c2c015c02b1b79 0x1eb23f6c8d10fd7))) (q (q (w 0x1aa41f747f19096 0x19419c82970666 0x90c0a4800b0182 0x1cca354c339025e) (w 0x6dc35482391742 0x279419c8d8909aa 0x1ea211cc12f1226 0x8e611c86a98eb6)) (q (w 0x1aa23f9c8430f59 0xa5c1f747f5825e 0x6dc082815f006a 0x1fd40a4800b0672) (w 0x297c4f287528fef 0x1eb419c891302be 0x1fdc3fa8239036e 0x5d431b88ba8ff3)))))) (q (q (q (q (q (w 0x2b6c14b83310706 0x57c0a4800b00fa 0x24142ac83390b0a 0x297c4f2801e82eb) (w 0x57c3ad81750fe6 0x6dc3fc81bf1226 0x1fdc3fa82390672 0x8e609f802282eb)) (q (w 0x1ccc09f8a5f1b85 0x81c135809705a6 0xd4c0cb818484d7 0x2d3c43541978122) (w 0x65c1b283771456 0x1ccc080809110c6 0xcc409f81390046 0x21bc333826b0726))) (q (q (w 0x1a6a135c7cd00aa 0x1374299856b120a 0x123c249819f056a 0x6dc3b3826b0912) (w 0x1b2c0dc86a90cbe 0x343a135c75b02ea 0xcc41c982071422 0x50c29b837b1c62)) (q (w 0x1daa135c6a904d6 0x1e3214bc757037a 0x2182169c1b9037e 0x1b2c0de83538eb6) (w 0x1e62135c26b02ea 0x36340de87f38b0a 0x11023fac17504d6 0x2d14244848f056a)))) (q (q (q (w 0x2a4084809115aa 0x110418d85f08883 0x4e409f8225055e 0xabe1ca832f0152) (w 0x363a0cbc109032d 0x362c1bb81970b0a 0x6dc3fa8d87055e 0x1fca0cbc17504d6)) (q (w 0x1dda157c26b02ea 0xabe15781b90b0a 0xaba0cbc26b032e 0x2646e142af84d6) (w 0x29940d18da50637 0x1f8c05389db0726 0xf2442c41a38926 0xcc41bbc393040e))) (q (q (w 0xdda220c7e30346 0xd321bbc3310fc6 0x25c44b867916ee 0x17dc19883930202) (w 0x5453080a71142 0x1f8c22088b106ee 0x65c15785850f72 0x560db826b0fea)) (q (w 0x12fa0cbc4050a5d 0x1a3c45d86030c02 0x5d4365426b8cce 0x253404b8186855f) (w 0x5cc20f8b730212 0x14dc1bd81430a0a 0x5bc07d81888213 0x8e405381aa81f7))))) (q (q (q (q (w 0x8e60c4810d0046 0x434011817d00b5 0x4fc59d801880b7 0xd363ad873282fb) (w 0x16c0c7809902fa 0x8e40b981711396 0x8e607d85310926 0xbbc0c7805b0315)) (q (w 0x124c11c8393012e 0x6c419481ac80b7 0x5f440e83b68317 0x62c1c9816f02e2) (w 0x17940558bd313b6 0x23a445d85f50a3e 0x21bc333867d073a 0x13d428285130a1e))) (q (q (w 0x2414249831500b6 0x1d9a02dc1b7002a 0xabc0dc805b0eb6 0x16c3ad87cc80b7) (w 0x62c053810880b7 0xac40b9853318ae 0x123c46584dc8213 0xad4084819f0582)) (q (w 0xb7a084c61b0562 0x343c1f181bd0546 0x129c0a18b3b0706 0x14e4244856f09ba) (w 0x5d40db83190212 0x241402d869b055e 0x4263ad80150562 0x15fc0bec1010ed9)))) (q (q (q (w 0x24fa0c5ccc31a5e 0x22ec46f839d0c2e 0x62c235856d0a3e 0x5d40db82b514da) (w 0x30448287790d36 0x42402d8775066e 0x5415882af0372 0xe74698897282eb)) (q (w 0x11ac2b68bcf09ea 0x173c0be418b836e 0x5d429c818b1a5e 0x1a6c08487750ef2) (w 0x304158890500b6 0xabc0dc8015066e 0x16e12c888c802b 0xabc0de801506a5))) (q (q (w 0x1a5c39740158d52 0x38603980e08213 0x40c05880a70f51 0x17e28c805e82eb) (w 0x5f668b83c30e65 0xf341da8cff0f39 0xcaa0bec17d059a 0x67e57e84ab07aa)) (q (w 0x35fc0cf852d0e29 0x1514461827b127e 0xeac39381d50cce 0x195439b8731084a) (w 0xed40be873b0786 0x5f639986590796 0xf320d6cc4d1029 0x6c61da87e70caa)))))))) (q (q (q (q (q (q (q (w 0x26740608be707f5 0x169c58783cf003e 0x78401f83b90be2 0x7e0be8753076a) (w 0x16cc0608c371029 0x1cc41dc85f1003e 0x7e0be87530362 0x1bc437a8c250cb9)) (q (w 0x281446183a905c6 0xeac39381d5037a 0x34e414483cd076a 0x15cc1ee8af30bb6) (w 0x1cc43a583b9161e 0x1d2c0d6817d0ea6 0x1d4c1dc81b1003e 0xed4005873102fa))) (q (q (w 0xfe00583b4803f 0x6b658283ad0fa9 0xa7c2ed86670a4e 0x18ec66a89ab050a) (w 0x195439b81bd1186 0xed41dc83ab0e4e 0x1d4c01f83cd0e62 0x1cca00fc01f02fa)) (q (w 0x7e00f803f8cb2 0x1cda0bec4f30e6d 0x43401141b18caa 0x78629e8be48047) (w 0x134a11cc1430bdd 0xb4c14b429f8a6e 0xa8e0e783e0852f 0x2792157c1cf1725)))) (q (q (q (w 0x42c1c742b18272 0x3de18480f68217 0x18aa15ac1cd0e69 0x170c4aa42c18b82) (w 0x7ee2e081fa85a7 0x1882184c1c5088d 0x17fc30843158542 0xcae1b783808653)) (q (w 0x113a1bbc6671afd 0x7ac051438187b6 0xe3e2ea861c8147 0x13fa1d6c5731cdd) (w 0xd1c06043b58812 0xf362dc80c0868f 0x302175c2eb0181 0x7f406042ed85da))) (q (q (w 0xf6e2db80c083fb 0x3021f0c5af0181 0xcfc06044058b66 0xbc617880c0867f) (w 0x302173c2e70181 0x94406042e585ca 0x22604480c084a3 0x302043c0870181)) (q (w 0x1fc0604085810a 0x80e10180c080ff 0x30219ec33d0181 0x9540604337866e) (w 0x89611280c084ab 0x302113c2270181 0x804060422b8456 0x81610280c08403))))) (q (q (q (q (w 0x302127c24f0181 0xc5c06042298452 0x97612e80c0862f 0x302131c2630181) (w 0x8ec11b40c184be 0x97e11d85bc846f 0x232045c23b0115 0x8ec19d408d8476)) (q (w 0x8ee11d83488677 0xe9c1d2828315b1 0xdcc1ac893e8693 0x110611585a6883f) (w 0xaca223c01f0831 0x52400542b38c06 0xc3433a81988017 0x1cec53b8d0b14f6))) (q (q (w 0x2cbc39f85dd1432 0x7b42c3860915da 0x16340be87270756 0xac49b444f8ae6) (w 0x1a041ee44bf92c2 0x1cec33484cd120e 0xeac52b8649158a 0x5f42b98b570e4e)) (q (w 0x36606c8d9087bb 0x3ac0f984bf07b9 0x24dc4b081f501b2 0x5242b982f9092e) (w 0x1964227873081b3 0x113e1b7817c87bb 0x2ffc34686370e75 0x199c1db85a10bea)))) (q (q (q (w 0x286439d43b782fa 0x36439f833d171e 0x15cc33382b3089e 0x1964398817d0e96) (w 0x36420283b681b3 0x10643a940d98be2 0x2e00f800b01b2 0xdbc01f880f0e61)) (q (w 0x2c0be873b099a 0xb42df8d90807f 0x1e1c189864705fa 0x3660a481ed1292) (w 0xb4a159c3dd0015 0xede50585db1672 0x19dc65586430b05 0x2ffc1da83b704da))) (q (q (w 0x2cbc1b982b30ede 0xeac223875301b2 0xfc0be81d50e4e 0x2c32c873103da) (w 0xfe0368d2c8017 0x2e399800b0eb5 0xd1c1e684d91b59 0xed651c88588567)) (q (w 0x32fc597804b0c5d 0x1ec0f689df0b76 0x191433b8582876f 0x51a188c3110626) (w 0xf360be87270756 0x1e9a1eec00b0ea2 0x3ac49b873f15d6 0x7c49e84f5094a)))))) (q (q (q (q (q (w 0x1ccc1ee87530992 0x276200fc17d06de 0x394447043dd86de 0x94c63d82c1102e) (w 0x10c432382fb06ee 0xc3c18982890ce6 0xeac1b783dd0656 0x1d440be81d50e4e)) (q (w 0x75600f873b0016 0xa260dc8bd11c51 0x10c46a9826b0d21 0x9ae1b7893d127e) (w 0x9ac13d86590e61 0x24f449f84311312 0xeac0ea836f0cce 0x1d442a2817d0e4e))) (q (q (w 0x7e00f873b0016 0x1d4400f83cd0ea5 0x396200fc7330016 0xa9c38d417d959e) (w 0x756191832705fe 0x752135c01f0699 0x199c1c586fb04f6 0x129c0c0825883ab)) (q (w 0xeae0e98a72869b 0x321a1e6c09105e2 0x111e02783d510ba 0x30611584050181) (w 0x305c135444f85e2 0x332224bc33d010e 0x21406744bf867a 0x1cda049c09305d6)))) (q (q (q (w 0x21bc04284d38ab6 0x73406780cb014e 0x524007808c89b3 0xcc0b88186801f) (w 0x21bc285800f0362 0x2a413e80a7039a 0x14cc710400f8fce 0x9f40078cf10a02)) (q (w 0x2ac054886f0fce 0x6c62df8362801f 0x191c17e82fb14f6 0x22644a489df03da) (w 0x22b414c865906ca 0x9fc437887f10b6 0xd4019875b052a 0x19443783190042))) (q (q (w 0x3c43784d3019e 0x32c05380cf09b2 0x32c0558d03039a 0x18d2007c86f039a) (w 0x24c4483403587b6 0x199c27c85290a8e 0x134e30088d8839b 0xb9e17682e704f9)) (q (w 0x136603682a710d1 0xfe4e2803f12e1 0x7400c80130769 0x197c5f08a250836) (w 0x159a279c4cf0d32 0x14dc3d444ff899e 0x1c0c4d2450190be 0x33c02880ca8a0b))))) (q (q (q (q (w 0xce019808c8197 0x333c0b3813304d5 0x3bc3e4835c8267 0x3821aec36b0002) (w 0x163c13084af00f6 0x1dec2958dc90cce 0x31243dd87a50f66 0xd7448340e188aa)) (q (w 0xd7633389871736 0x11541ae85d516d5 0xffa1aeca9d0cce 0x3bc1898617005e) (w 0x3a0c353836f16d6 0x46457e89870dce 0x2a74630835d1ade 0x1e9433380e111be))) (q (q (w 0x31243bd87bb0f66 0xd76719879a81c3 0x28ba285c4a318d9 0x9aa298c22b146e) (w 0x1f445b545678102 0x1ecc333836f127a 0x14ac4cd8c490f76 0x484253833d0a62)) (q (w 0x21a22b6c4550292 0x12ac0d4824907ae 0x10cc1c382dd0baa 0xdbc3488b6b06ee) (w 0x31243dd87b30cce 0x52409083190ada 0x1eec3de87a28353 0x3840a481211892)))) (q (q (q (w 0x6a63d880e10352 0x31243dd87b30d09 0x6a407081490242 0x13145eb8e6081c3) (w 0xf5e1b68d3c8353 0xbf4685804b06c5 0x7b4651822102aa 0x2222110c9df00f6)) (q (w 0x5521b1c1ed0bf6 0x203a262c049009a 0x8ac25f456d86de 0x8de47e82368b0f) (w 0x255a0d4c1370351 0x336c0d945a1810e 0x2c7c11a45af8982 0xc5c15f45b3922a))) (q (q (w 0x4ce67081328b6f 0xafa22ec45d1861 0x15a082c1050406 0x8ac24b405380a6) (w 0x16e62138ad680af 0x16ee2fb8a97143d 0x16f62fb89dd0469 0xc0c572842b0029)) (q (w 0x16fc200864c8b7f 0x34942c787090e86 0x1a141c0866707aa 0xbd44138885107e) (w 0x2e5a200c259111a 0x11c1a783fd05ce 0x9ec6b185f5142a 0xf543338a7718ba))))))) (q (q (q (q (q (q (w 0x25cc63885cd03f6 0x163c20786e1194e 0x1f4c18c83d51a4a 0x222434e83810cce) (w 0x2234442883f0d0a 0xd3e200881b04b2 0xe2c37d8439059d 0x2234333834f104e)) (q (w 0x3804199434f84b2 0xd3c441822b067a 0x16fe32c88608803 0x2e9413d8c7b033d) (w 0xdbc33e8b6b0862 0x16fc440419f8cce 0xe1c1bb819f0bdf 0x10041a9836f0d22))) (q (q (w 0x9644468885107e 0x20fc3de419f869e 0x964446819f104e 0x23342144353869e) (w 0x31ec30244018716 0x199c2ed85cf0bf7 0xb4a304c6ed0e9e 0xda442688cd0bb6)) (q (w 0x9a633386fb04d2 0x1bec466837704d9 0x18461c586670872 0x162405c81e30b6d) (w 0x39413686090ebe 0x2e629686670872 0x27c13580af1931 0x5cc0b8827d0136)))) (q (q (q (w 0x1f4c07d818f0312 0x58428b84da8137 0x9ac05780511932 0x1461b0816f02e6) (w 0x6141cb843d0141 0x8405b8051035e 0x103c36886b10382 0x26c27a89730bb6)) (q (w 0xe9c088811f06c2 0xa6c2ff8aad03aa 0xd9448e89130172 0x14ac29682690c22) (w 0x23ac37d8a990a3e 0x16fc44083530716 0xd3c0cf88270f5a 0x524442883f0cce))) (q (q (w 0x206c2538259111a 0x2d6c1f68d1c8043 0x8f438583a31532 0x98a028c38905f2) (w 0x23e204dc22b080a 0xf4204fc02f005a 0xdac48540a1895a 0x2cbc509840e815f)) (q (w 0xf0205cccd70baa 0x1c340008b9d0dfe 0x2e62e785d50172 0x39611583e10b4d) (w 0x240207dc3690d99 0x1fc5a841858cbe 0xed41758097033f 0x98e0e2855b14ca))))) (q (q (q (q (w 0x3a0a134c38d0b51 0x1084211434f98aa 0x285434788d911be 0x160a1a9c6670ae6) (w 0x39420f9c5dd03e6 0x117465043898a4e 0x57424b826b1412 0x367a0aec081010e)) (q (w 0x9aa113c405044e 0x4e0098019003a 0x215200cc5110a06 0x6e45a0401d8a6a) (w 0x11ac249877900ee 0x126c32d8b9a872f 0xa621dac8b70c8e 0x806100809705d6))) (q (q (w 0x2060408087003d 0xcca14cc6ad1c05 0x51619b8229028a 0x103a1e8c02110e1) (w 0x2a6c14c43ed9c3a 0x22b214cc319103e 0x33943b944218ffa 0x10f6043826a8847)) (q (w 0x1d6222ecc6d1145 0x4a24bc1d3038e 0x23ec53844db8156 0x4b40a94503813e) (w 0xcaa096c319103e 0x802288c0af0582 0x74435a42018bda 0x16261e8878c8a6b)))) (q (q (q (w 0x207c281847f1b6d 0x49c04045a78632 0xbac067412782d2 0x2c2067c1c5012e) (w 0x147c5cd4169833e 0xe9c71783a4833f 0x16de10a8e068b53 0x2d2a2dfcae91529)) (q (w 0x350c12445ed839e 0x444987c88c13 0xdc400a86f88c23 0x541d3461b8866) (w 0x4dc402461d93ea 0x18ae17c8e048c43 0x24ea317c36b1591 0x108c5d446358fda))) (q (q (w 0x108e0de82f916b6 0x372a31bc07716d1 0x2142f846358c6a 0xcf40d445f180fe) (w 0x5bc00f41a9899a 0x26403f8085030e 0x7e1788c190a2e 0x111449b83670845)) (q (w 0x5c1354423837a 0x1eea008c01b0022 0x3a0c1fd401799fe 0x99c0fd8d348037) (w 0x1ec0eb86a28c77 0x1ab465a85a883af 0x27342be82d10226 0xbe432d81bd03ae)))))) (q (q (q (q (q (w 0x7142d68d0e8afb 0x1af438145a9929a 0x2e083800a8c9b 0x2232083c1cf1831) (w 0x21ba334c36f0caa 0x25d2339c7a912ca 0xb5c1c3893d039a 0xea41d2886710d6)) (q (w 0x484271867306de 0xf961f284c685af 0x19ce73c843108ad 0x15542e5867594aa) (w 0x19de23f812112ea 0x25d428f8e890f51 0x21ac3c4867707c6 0x259a16bc2d70026))) (q (q (w 0x25f44ba851f09ea 0x26a433a46778f52 0x270a33ac97512fa 0x208c076806b0b4e) (w 0x4440a1815302ae 0x19d42c683e30982 0x147c3d486770026 0x197c0a484e112ea)) (q (w 0x21ac16b85cb0a8a 0x26a422b897485af 0x21ac2e582d7084a 0xcf409b815e85af) (w 0x11e02383fa8983 0x16ac18183f302f9 0x2c233ac6671306 0x7e21f2c4c107ca)))) (q (q (q (w 0x19e6353867781a6 0x2bcc33c80030245 0x1b9c4ac86d30d86 0x2ab41b386ab04de) (w 0xe2c1d385f9074a 0x208c17c8ba3128e 0x10c4009804907ca 0x1094216829304f2)) (q (w 0x13d44cf8081153e 0x147c4338121094e 0x4c40e185230a52 0x1ea443789650f12) (w 0x12626d80cc8007 0x1d9c04482f1020e 0xc2aa8c1d08d6 0x185433a886f12ca))) (q (q (w 0x70c29488670242 0x34fa001c7890f52 0x5d43d4886f1402 0x33443386150cea) (w 0x441788089039e 0x120423684f50ece 0xc2a9855108d6 0xe16b81210f12)) (q (w 0x2ac24582f11301 0x9e40098065063a 0x21bc54f8965084a 0x51a066c83710ce) (w 0x122083c83710ce 0x208a024c1c51832 0x9ac0758a7d0562 0x2140ac815713a2))))) (q (q (q (q (w 0xbc4024806500fe 0x120423a8767166a 0x3344b2855508d6 0x148c3d4810710de) (w 0xc41b88670a52 0x3ac15840cd85ae 0x214411815904d6 0x124475806500fe)) (q (w 0x2a7c3d489650cda 0x20dc433814710de 0x154c235855118fe 0x2db4236876705e2) (w 0xb5c00180cd0aa6 0x12424580128007 0x12fa042c2f11832 0xcf419840cd8452))) (q (q (w 0x170c37d8058820f 0x5bc04041758b8e 0xe4433d869282df 0x5be0b781ae84df) (w 0x25c17581690981 0x1ea43b383930112 0x41c00881b7037e 0xf5c4ac4107826e)) (q (w 0x214435891502d3 0x12c437808912ca 0xe2c47687a90ece 0x6dc0df8ba3128e) (w 0x9bc52582f910ce 0x36c2d341af8a92 0x19bc1b387a1118e 0x2e8c4a3804b0716)))) (q (q (q (w 0x11ec33b40db85f2 0x241c2fb86ad0da6 0x36c4ac86eb0d56 0x11fc28183d718de) (w 0x21bc4b2808510d6 0x12c49286350112 0x251c1c587a90ece 0x219c0db81bf1746)) (q (w 0x6bc59c82f9106e 0x1e2408388230f12 0xe00181bd0006 0x41e34689a70d25) (w 0x4a0d7c0110d05 0x6ac29e817f1c4e 0xdfc1ca80a9129a 0x25940e2814306f2))) (q (q (w 0x14f46fa417f8022 0x50c24580ab13b6 0x103a0d5c011038a 0x148c23a854b0c46) (w 0x17b440883be85af 0x5fc00980990922 0xc7600889650356 0x6ac18e851b0025)) (q (w 0x1c2c6fc431d92ca 0xefe6fd838b047a 0x35e20c1c1710305 0x17f40d7886f0556) (w 0x305443285cd0862 0x1a7c23f84b31a5e 0x219c2a2865f10d6 0x194c43742ab89ea))))))))) (q (q (q (q (q (q (q (q (w 0xdbc236c86307cb 0x11ee001830f1946 0x1204582827900dd 0xc743b381bf00f2) (w 0x1be43387a90ce2 0x21bc1b78cdd08f9 0x1bb419d874500de 0x197c1c1838d0662)) (q (w 0x219c1ab87a90286 0x11f600189090c2a 0x1e241b7806f10dd 0x249c2a486a3074a) (w 0x11ec32082fb08fa 0xd5c3d481430556 0x2cf43b3447b8006 0x1ea4037831d0d12))) (q (q (w 0x13401f89a480df 0x55c20e820b0e06 0x3bc076832d0c46 0x1e2419d807b037a) (w 0x197c1c1838700de 0x219c1ab87a90286 0x2d2c009406f8006 0x1d9c0e281ab02fe)) (q (w 0x1ea44b2806f00c2 0xb02030c0eb0006 0xb02037ce051292 0x82c1908879007e) (w 0xe1c03782fd03be 0x199c5b5836f0706 0x22ec2a483a4807f 0xdbc27c8377007e)))) (q (q (q (w 0x185423d806110de 0xd5c3d481430556 0xfe27a88670006 0x1862ff82c91929) (w 0x7ec38083c10f29 0x2cbc4a4874303d6 0xbec69a836b0856 0x13dc27c866704ce)) (q (w 0xfe01f882282ff 0x77a0d5c1370d65 0x4c40b341fb8456 0xd1c09580810386) (w 0x2160e280848257 0x1ee2133c2a104d9 0x147c16287770b52 0x17dc3498c950c0e))) (q (q (w 0x2a2a150c0111142 0x2dea155c07f0452 0x40c098836b8386 0x11ee25387990996) (w 0x95412886131325 0xe0c19a8331044a 0x11ec553853d1a9a 0xe92128c7b90286)) (q (w 0x6f41b7847d8706 0x95449685ea8903 0xb9c19a8331044a 0x6d40b881730022) (w 0x9442638cdb0902 0x11ec2a788330286 0x2a3c13541b58f72 0x38c5eb898b0216))))) (q (q (q (q (w 0x1e6426581030262 0x12040ef4251894e 0x9442a788330456 0x151434e87b9036a) (w 0x6d648088b510da 0x40c32c860b112d 0xdbc25387990996 0x11f40fd42559162)) (q (w 0xe1c29483ec85cf 0x22841508cd51406 0x199c2a7883305ce 0x22a412a81bd0f72) (w 0x22c4436836f10ae 0x22d427c84f7036a 0x114c6a641b59202 0x153c411833f0286))) (q (q (w 0x321409542558f52 0x193c3d482550f12 0x6d467e81b5094e 0xb4424f412b9202) (w 0xc0c1d482b71936 0x215c454836f037a 0x1ee4128847a836b 0x104a0dac86d036a)) (q (w 0x1ec0cd854f0942 0x193c2ba8867106e 0x4ac27c81b5094e 0x40c3c8419b837a) (w 0x956081878e84a3 0xb0c150c6311045 0x6d40cd864f0aea 0x22d2095c12b09f2)))) (q (q (q (w 0x4ac0cdc86d0caa 0x243c157826a836b 0xb9e4ba88b08587 0x6d219fcc790839) (w 0x1ea2095c12b13da 0x106c009848d144e 0x218426784ff0d32 0x15743d441b58c9e)) (q (w 0x129c5f488230a02 0x15d44358861099e 0x192c67e81b50c9e 0x16ca0dac12b09ea) (w 0x802209c38b1bb2 0x123c009420186fe 0x6d4362437f8912 0x121c22187ee8837))) (q (q (w 0x16343dc8cff091a 0x4ac445886d0992 0x312c085441d836a 0x281c3dc85371c56) (w 0x21b4264841d1142 0x440da812b1116 0x6e41708982883b 0x22c434d83450eee)) (q (w 0x13243cc84f5083a 0x22d4095888b10da 0x4a170c1b50836 0x14dc0e384e91afa) (w 0x4f42f8441b8d2e 0x253417580cf0b5a 0x2df43dc413d8022 0x6d4095888b05c2)))))) (q (q (q (q (q (w 0x6d60dd8c5e8257 0xab20ddc2e51ab5 0xf02156c3d307b2 0xf4c297402f805e) (w 0xa94637813a85c3 0x141c009413b8722 0x2ca43f742a58a2e 0x2fc408b829885d7)) (q (w 0x250445a42998716 0x107666d8d0e8723 0xde213ec01104f9 0x4401843798022) (w 0xe4e00883928063 0x26621f7c01107dd 0x446f144438022 0x11f60088a5288f7))) (q (q (w 0x34fa240c01114c9 0x4440444898022 0x12460088cec891f 0x2e0a250c0111299) (w 0x4413144bf8022 0x98e29b84a08023 0xe4609586c50721 0x2020d9c41d0365)) (q (w 0x3d4040441d81f2 0x2f8a263c16702c6 0x3a0413e44cb89a2 0x6ca267c1bb06f2) (w 0xc5412441b38286 0x192c1c844db841e 0x20ac57587b089ff 0x2bac3bd45079106)))) (q (q (q (w 0x4ac4a08cfc8a2f 0x208a095c39109fe 0x1df453743918b3e 0x13fe0e589231446) (w 0x148c59984730f81 0x14b439284fa8a97 0xf546d5829309ca 0x21f445488571cae)) (q (w 0x21f445a84a31142 0x2aec44b44fb8256 0xdbc43688b10cb2 0x342227dc8b109f6) (w 0x363c07383c7040a 0x8162ad85f1027e 0x80610282010901 0x31cc1f68a690eee))) (q (q (w 0xc7c419851f0bee 0x36ac29687b910da 0x128c45088b10f32 0x22a4095887d116a) (w 0xd6450f420590ae 0x215c03d82dd0b76 0x22843cc8dab0a5a 0x4ac43e88b50946)) (q (w 0x81644b88b1040a 0xc7c419851f0401 0x1ddc6d587b910da 0x22c425188a11bce) (w 0x3054095887d0f32 0x17dc44b820508ee 0x22c445a84a31142 0x17dc62e812b10fa))))) (q (q (q (q (w 0x21f445a84a31142 0x22846ed88b10256 0x21f445888b50946 0x13ec49e42018256) (w 0x54a100c20106de 0x2c845dc840f1c72 0x8ac1f085a2840b 0x8143328d32863f)) (q (w 0x26fc69084f9081e 0x2121acc1bd0cce 0x278c1ac43c78cae 0x6f445488570336) (w 0x21f445087991116 0x8ac4dc43598256 0x10144ff883307db 0x21f425188b50402))) (q (q (w 0x13e410244fb8256 0x215c419811b0aa2 0x6f432e887d1152 0xd62102c7990256) (w 0x1a8a27dc88b09f6 0x349423a840f1c72 0x2c6c2938b210aa6 0x22d425188a1037a)) (q (w 0x4ac43e88a910ae 0x153e27d888b0f32 0x154e0958c671115 0x198c6c78baf04d5) (w 0x26fc6a684f50706 0x156c0de812b10fa 0x154c102879910da 0x21b440788970676)))) (q (q (q (w 0x153c1ac84df06de 0x1ee4095888b09f6 0x66c09a8832840b 0xd661ca8bba826b) (w 0xd64221827f1c51 0x103c2128c4b0fde 0x464699886d0d5a 0x55c4e880ed0222)) (q (w 0x1e64454885702b2 0x4d410281c706de 0x14b4295819b0a3e 0x110a1acc12b10fa) (w 0x124c0678a011b1e 0xd640328d9b079a 0x147c1008799026a 0xf1a09ac205038e))) (q (q (w 0x804436855b1896 0xa3426e8568878f 0x24c32b80ab0022 0x4624080cf13aa) (w 0x21f460683c71065 0x6e43bb851f0256 0x24e3dc8799026a 0xd7c24080911b2d)) (q (w 0x1fbc04a808c826b 0xa5402480ab014e 0x312c09a82ef13aa 0x19c4075886d0a1e) (w 0x1ddc24981c70a3e 0x81403d83590372 0x66c04988131066 0x1fba024c7990402))))))) (q (q (q (q (q (q (w 0x61c01b81730ac2 0x3684019808d052a 0x275404b80ab0756 0x12040d1803385de) (w 0x20cc02481550222 0x6e43bb84931026 0x81410081c706b2 0x1e6403d851f0336)) (q (w 0xde3dc80930676 0x1ddc1e3801f1b49 0x3b443686ad0512 0x2c840ac80eb01de) (w 0xdbc10088a910ae 0x23b44198205038e 0x21f43cc819b006e 0x195c1e640498256))) (q (q (w 0x42046c1391b1e 0x156c4364011838e 0x446d28c190cae 0x1ddc24982f1011a) (w 0x23b441980490372 0x66c3cc812b0402 0x1ee410281c7006e 0x3bc07683848023)) (q (w 0xca024cb2102b2 0x1d94019c493038e 0x21b2049c1c70346 0x55407581870a1e) (w 0x2445a7827d02e2 0x44409f8d8f0066 0x6e43bb84930126 0x1ee441981c70092)))) (q (q (q (w 0x21f4454885711da 0x8143cc812b0402 0x4419d80370336 0x23429984808023) (w 0x1ee44198085019e 0x19401b819b11da 0x446cd849300f6 0x4610082050f32)) (q (w 0x354a019c22b08f5 0x37aa01bc3a505aa 0x57a024c94f08c2 0x27fc0cd40858102) (w 0x14c2046c12b10fa 0x22842938093867a 0x14fa04ac87d1cae 0x120447a84f11a2a))) (q (q (w 0x1ddc024822f0152 0xa540df839308fa 0x149c28c81af05ce 0x4bc72b88a10d3e) (w 0x21f445887b90386 0x1872054c1030a8a 0x257c483413585ba 0xf142ff8135070e)) (q (w 0x11fc333898711be 0x22d4054886c826b 0x22c404a8455026a 0x149c00888a910ae) (w 0x4ac43e808d1066 0xcf41158332812b 0x2e07c800a8153 0x4bc0e1855b0109))))) (q (q (q (q (w 0x2a2a042c103067a 0x2b4c25840f98462 0x3822024c3cf0092 0x146424840838106) (w 0x61e59882a48273 0xd7c1778c1905d5 0x66e008810312d2 0x12220d1c39505d1)) (q (w 0x61c0cd42018a32 0x29c0b888f4830f 0x25c42c839304fa 0x68c10081870122) (w 0x21b4081855b0106 0x1ee43bb8d3b025e 0x20cc2938011167a 0x1514095887d011a))) (q (q (w 0x31045b2408d812a 0x1a6a04ac7c70ae2 0x13540e880950caa 0x23444584190a1e) (w 0x58204ac7b90022 0x254436416f82de 0x25a46e78568812b 0x1354481803b1b4a)) (q (w 0x40c20c850f03a2 0x24844f2808082e3 0x23444581711b3a 0x2543dc80110206) (w 0xc60b9803082e3 0x4ca0b8c17110d9 0xcf40e58d89083a 0x4a4040417389aa)))) (q (q (q (w 0x13540e884c70266 0x2040ad82b08253 0x56e1e780e48267 0x744081823b02c5) (w 0x23444584d502e2 0x4445d141878022 0x61e41982f9030e 0xc66d280310fdd)) (q (w 0x2d20c3c18710d9 0xa3c04b89d50196 0x2d60c7835f04ee 0x369401884870ad1) (w 0x1ee444b812f0786 0x143c20c8103197e 0xb6c03c81d109aa 0x234445809502e2))) (q (q (w 0xc64368011030e 0x104423286591919 0x106426a824103a2 0x156c04189208197) (w 0x2447434083825e 0x20c2a180b5082a 0x90420c81030196 0x744480818709aa)) (q (w 0x222c249812b0022 0x1ddc4368095011a 0x276c24040838062 0x1ee40978da50156) (w 0x124c04185131b42 0x2540e880310eee 0x440c3808d1116 0x376c6ff8a1e8023)))))) (q (q (q (q (q (w 0x1eba018c2dd0bee 0x376c67b408382e6 0x1954451408d88aa 0x33f40c28010812b) (w 0x49c26340cb8022 0x1ec426b83470386 0x49e01c879104a2 0x16d20b8c64f0021)) (q (w 0x217c0088c350dd2 0x61609580cb02e2 0x61e0b884350021 0x38b437e85250de5) (w 0x149c25e83c509f2 0x1ff423f83d50242 0x6142f085890196 0x32a0c7c1870256))) (q (q (w 0x16240c3818f14ba 0x21aa0c2c12b030a 0x6160c2818782e2 0x63e0b8812b10bd) (w 0x219443388370119 0xdbc2a28171031e 0x4401c80cb030a 0x32e1c88788811b)) (q (w 0x63a046c08d030d 0x5c44114185981a 0x44095809d030a 0x6166928cf6813b) (w 0x21920c3c3770f91 0x4404e8039024e 0x5c45b780ca824f 0x4ac04e85e1024e)))) (q (q (q (w 0x2fe406541278022 0x440b8803910ca 0x4ac04e85e1024e 0x63e2a38520824f) (w 0xe443286310195 0x4404e87890566 0x49c2c48171011a 0x2692008c12b013a)) (q (w 0x19ec09d4039809e 0x1c2c4ac408d85f2 0x5d41548aad013b 0x6f4606838b128e) (w 0x6f449a836d06ce 0x49e4d9830e8197 0x9bc63784eb1459 0xd9c4ac8755155a))) (q (q (w 0x251c38583d7024e 0x22141c58ba3181a 0x207c17c80cb1112 0x1c2c0b440cb8632) (w 0xe2c06d8947011a 0x1e5c3c9878d08fe 0x85c64a40cb8196 0x347c5c240db8cf6)) (q (w 0x3bc07689bb0d5a 0x108c5ad812b837a 0xc6440f82f90b96 0x5a61418e0c8277) (w 0x104c446865509c1 0x2224727887117d2 0x44065865f0276 0x5c62a58b748277))))) (q (q (q (q (w 0x24946fb8cc50cf1 0x1b9c36a838b1746 0x352430f84e70dee 0x11fc28185f701b6) (w 0x4ec3cb87930f1a 0xc6417c881f0196 0x17f4294868c8197 0x1c1c21689e881b7)) (q (w 0x25d412d84570a52 0x26a423f897f0dd2 0x1954001413b837a 0x8160bb88b28337) (w 0x4ec4298217828e 0x1ac1fe413b8b96 0x19cc4ba422f87b2 0x8140de85f712fe))) (q (q (w 0x4ec2e58307028e 0x147c13884a08277 0x237c1f0831f015a 0x1dac30c8881038a) (w 0x374449f8abb058a 0x964446836f1306 0x209c444822b0f5a 0x39fa056c13b0196)) (q (w 0x1bb4455831f0e3a 0x261c1c3839f1102 0x1a4449f8abb06ee 0x22341b7893d0cce) (w 0x209c44180ad04b2 0x222441f88850196 0x356427e40ad8276 0x24f43338b75184a)))) (q (q (q (w 0x1c7c12c888d06de 0x22242fb888504b6 0xe7c39085d88197 0x1a145ba8d79184a) (w 0x32c02d836f1802 0x2224442883f015a 0x66c3c540ad8276 0x32e3c680110946)) (q (w 0xddc4c380db1cb5 0x199c34884f909ee 0x32c3cd836f127a 0x1e4c3cb81210f22) (w 0x1e6a065c0ad0f1a 0x1bac37681710caa 0x1e2c6a4800318e6 0x32c72b85f70b92))) (q (q (w 0x1e5c3c9878d08fe 0x2b600880ad0242 0x6f40eb82dd042d 0x32e05685cb06ae) (w 0x304a09dc357028d 0x2b403d82dd197e 0x5c6065888d1112 0x1a8c07683b70bdd)) (q (w 0x1ec0ab8dfd110a 0xd5c3de421786ae 0x26f402587c88463 0x55416e836f06ee) (w 0x199c4c3807b06ae 0x26f2128c889110a 0xcec16e869114d6 0x209c1ab865f0286)))))))) (q (q (q (q (q (q (w 0x8c644480110462 0x1c043568039048d 0x18bc33e86eb0616 0x8c43d6403986ae) (w 0xb246758d708463 0xe46b78ca6848f 0x94407780ed0296 0xd8c118887108aa)) (q (w 0x9844c38357042e 0x22243338247110a 0xef44c7421780f6 0xe427282ad194e) (w 0xd5c6fe86a301da 0x2e201cc66700f6 0x21c422a8c551a4a 0xe40db87ad0366))) (q (q (w 0x209c3a383830a3e 0x17dc49c8c0116ea 0x91c10b858d01d2 0x5c4333898704c2) (w 0x1ec0658889110a 0xd7401cc0ad06ae 0x2cbc2e7802e8197 0x1c14375851d13d2)) (q (w 0x2ccc29185270dfe 0x11fc5aa8975166a 0x1ef43c141718cce 0x24f42a481348367) (w 0x199c06d835706de 0x36c0b881b3026b 0xd5c0658667130e 0x2b43c680610f26)))) (q (q (q (w 0x1e3425980390f2e 0xe601c8797015a 0xb7a056c4450531 0x151405680cb8caa) (w 0x1de43e38d6681b7 0x195434d87bb002e 0xe426480110cbe 0xe406d81b9036e)) (q (w 0x154047876681b7 0x21bc28a87a9038e 0x36e06d803900ab 0x6e40b8c75d0f51) (w 0xdfc18d80128367 0xaac39c83e7042f 0x4441b28309014e 0x8c60e381531a52))) (q (q (w 0x6ec02180910e75 0x3bc07684890d5a 0x156c2f8823101d6 0x23c3b480ad104a) (w 0x20ec12d87ab038e 0x19b4477408f8a1a 0x2363aa808d04de 0x15dc0258a9b014a)) (q (w 0x1a44a2838b17e2 0x21fc41d854505f2 0x39c04884ce8097 0x33c240813f0472) (w 0x156c2f88a4906fe 0x133c6e180e680d3 0x4c1bf8099019e 0x17c403485390a66))))) (q (q (q (q (w 0x1da402588250ab6 0x23c0db81b90f56 0x36c42f887f10ea 0x6cc0eb404b8072) (w 0x44c1df406985ba 0x1954034408f97e2 0x1a601c81750096 0x2a940f5808f05bd)) (q (w 0x12c1ab806905ba 0x12e01c854502ea 0xd142b585370eb1 0x374426484970a1e) (w 0x4432f869b06de 0x1c7446f40698ce2 0xe3c30c86ed049a 0xc0c1bb893d0e02))) (q (q (w 0xdbc6bc8b6b1306 0x18b2052c667130e 0x292034c06906de 0xe40258069106e) (w 0x138c0878bce819f 0x22ac67b85010ece 0x6e4348869b073e 0x19c42a2865f06de)) (q (w 0xe40258069106e 0x108406781b70022 0x19e2025c04b0ce2 0x3a0c10e82fd141e) (w 0x1b9c36a86db025a 0x34a4035807306a2 0x1a62fb815902a6 0x151432a841305bd)))) (q (q (q (w 0x119c48a40cf8992 0xe343aa846f08ee 0x33c02a40db8b92 0x1ac03987c280ab) (w 0x167418940cf82b2 0x196444c40e79a1a 0x44e2e98655021f 0x29140888b3b0c1d)) (q (w 0x55c1728395044a 0x3ac0768e830912 0x36c2c680690dce 0x1a628a8545060e) (w 0x1da403481691bbd 0x31cc60787ab104a 0xe402a887f015a 0xb8202ac04b0bee))) (q (q (w 0xe2c37d82350cda 0x11242cb40698bee 0xe7446340ad8b2a 0x2b4322863d061e) (w 0x41c375872100d2 0x36c056c5f718e6 0x19540b8413f8a8a 0x6e45f882df0367)) (q (w 0x4fe2a2813f0296 0x120c0ddc17110dd 0x17dc09f8d490226 0xf6455489a48227) (w 0x3bc07681510d5a 0x31cc3758701015a 0x44c01c40ad8bee 0x15602a804b060e)))))) (q (q (q (q (w 0x2b2073c16901cd 0x294333898704d2 0xe42a28055060e 0x8542cd40558096) (w 0x17dc07340ad87b2 0x287c23b85e281cf 0x4945e182dd182a 0x1bac37686af0e8a)) (q (w 0x55407387c906a2 0x17dc05680e900f6 0x44e2a2835701b6 0xb746398e0b1549) (w 0x44c07780ed0d5a 0x2b41ab854501b6 0x15402580390bee 0x1ecc67f88668097))) (q (q (w 0x12c43b8ab308d6 0x1164087404b8072 0x5b418786410eaa 0x85a02ac86f0bd2) (w 0xc246e680a70e72 0x17c402a8365166e 0x125c287855b056a 0x20d434d8d650ef2)) (q (w 0x21bc01c865f181a 0x44025850b01c2 0x1b6c25c86a680ab 0x2424110810e815b) (w 0x142c437805507d6 0x15602585e902da 0x1d541a880311925 0xf7c322863d061e)))) (q (q (q (w 0x115458380e714c6 0x15472785f717da 0xc6025816d0bd2 0x31d4741861707fd) (w 0x1b9c01784fd0816 0x35e41bb87010e3e 0x173c2eb87fd06de 0xc3c18982fd0baa)) (q (w 0x15141b7832b07ba 0x103401e402f815e 0xbc018403d880e 0x21ba017c04b0072) (w 0x67c67740318cb2 0x99202ac46b08ee 0x198206dc0ed01de 0xc444c405580aa))) (q (w 0x36c21f8d6f00aa 0x142c43781c70d36 0xbc07680ef0cbe 0x38422a85e902da) (w 0x156008804b0072 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,7933054781343073214504),(2,262474117966281354402810994707),(4,16644776003),(5,117108257235078),(7,343042014734638115482657430219157798879257),(8,983093),(9,14631420108),(10,12281348129),(11,9298172441277568254076),(12,139103322218702),(13,14647030083887124652050),(14,77380144799410672119767247),(15,4888588138900140073675441190641704),(16,123155570753623),(17,10000318516),(19,37936372719621),(20,46079451181944742603137277038589629166872630931936092694920708102),(21,166646381895917574),(23,8855121764649909035028),(24,16913309820),(25,8523220015354293174312),(26,72846562344935913623519272),(27,14905446626105315500049),(28,131956428963893),(30,191323412717664),(31,64987584768762458457686069),(32,954842292349755433),(35,38487470694407),(36,554661822473724550513676763223),(37,8855121764652123856921),(40,32039744250527063038402607),(41,118761685328007),(42,72541157545584641232511001),(43,69823399006939383589814312),(44,7181353014),(45,15033401440),(46,1026908135946821732),(47,16980353230),(48,62128916914217),(49,72543961608327426376499300),(52,105785178644364255698796599),(55,20771459333908819869865572055300554793),(63,79723788034088),(64,689131016530862120),(65,564568667850623946496506503208),(66,7859137221553520287784),(67,84121834528808),(68,84122371432488),(69,648593671881523241),(70,279806488954877937808094699567),(71,32038969437732522105708548),(73,8523220004904570118184),(74,126458132398182),(77,72846303856306410151280680),(78,17614339903451804111510816558892253223),(79,37936842579973),(80,170159960956082822439583722504833359708184),(81,2150150837085366486082543937691666),(82,4612194983463826661408),(84,1040432129505411112),(86,8052369172366995886597801643147270),(87,68723436593172),(88,10268876934),(89,391835709247488007),(90,41875144512382975290061292256420266037),(92,1393950400650893811374437768676801238945570834),(93,72544072545535533589348484),(94,954831848599904281),(95,3911169164118421995545),(96,72846303851798961427906600),(97,8080633274370245255316),(99,1182071540700742911100902374766373612128714758),(100,1013422626704662661),(101,959334896793993270),(102,968374535467360296),(103,2150098844208105591415720416321556),(107,8191327264450965594153),(108,5645158597950269988905),(112,86869002608693),(113,1040450275608043655),(114,1040457421293019176),(116,32040334546334672830668825),(121,144296839433610434885571216589253932892164),(123,1013431426019287174),(124,571988146730141096939095130247),(125,2535563672761257684329552112975888),(126,15101288607),(128,1876020),(130,6936804518167793008680),(131,495447639614300180),(132,1139543211977056444),(133,981903480318443653),(134,14295408692),(135,138552760303716),(144,548888),(147,2287666510258040414231),(148,68009936495061238364413992),(149,262472607214844217885412499477),(150,14646962521644095184916),(153,65590977938581073009483816),(154,453123837479753733323520024609),(156,626470506182389329897161130129),(157,4612163453317760229401),(158,39881505377466680951494629416141725736),(160,7859236316688711581841),(162,968374534258720808),(163,4612163453318632742937),(167,1139537705760907317),(173,1040457420285468712),(174,69521167552040125416415272),(182,1015915),(183,36890458353971382061875056813642522664),(184,139103322144784),(185,68009936490544444597510184),(186,876630),(187,16980508784),(188,9445872500154771431545),(189,14228693133),(190,302091223419552976038078513168),(191,309518863323381499694514872361),(192,139103322161207),(193,7637807833260030681238),(194,309517050156026528980296810556),(195,2535563663694277175256883812007942),(197,77379554490037280816373793),(199,2150183035314890566904749964705858),(200,138846172930059760117774951260976761077764),(201,7315234848),(203,12913153249393488019533),(204,549493036447866899),(205,9335020841743881248808),(208,152464945569170314589356067319175274897432),(209,40047537162665460272873367976765694088),(210,68723033874452),(211,2515281263461055165612601259868192),(212,69521167687164059169529896),(213,118209782145048),(214,20771662150583564265870175633685184544),(215,633901773380108981307043995798),(216,16949421718935310786109457232046391300),(217,16980385808),(218,53327991832593),(221,123709286219792),(230,20771479608897131437806422644989837356),(234,4612190477667524861974),(236,623989789994468527586446581805),(237,56629546836000),(238,218259904036963),(239,968378385771577503),(240,972895730904850567),(243,8523409190181364228249),(244,55528357437448),(248,9298172440172082937910),(249,563005485335617581),(251,10773132750418941878276),(252,88255274419400942389723140),(253,8523364140439584366632),(254,95118829191208),(255,14499438108649850052614),(256,9335011863685846171793),(257,90718635196456),(258,16107143280),(259,101166680678452),(260,633901772974222062693200953405),(270,10846928735012546469894),(271,10847144907794660253702),(272,2150185501824281222470252531752980),(273,88859811120687052333850660),(274,100617059360808),(275,132506654728232),(276,100616522227752),(277,127005875298344),(278,105013562023960),(279,56630217744391),(281,999917329071677590),(283,69521425955105633276846121),(284,824246153117728854),(285,1116994424627699753),(286,279256165937225769),(287,1012666085185398941849200246788),(288,8302034751048126169233),(289,8301863579623441367092),(295,101716034101288),(297,68725315878991),(298,1026937823028871192),(299,30831335079354787510427673),(300,16980377696),(302,8560118009300832780328),(303,1117024664621449257),(305,8302003207706040852625),(307,33854018585804027250221100),(308,8389451823),(309,9798992004),(310,33854018585804027250196524),(311,51680737927215),(313,66498890031566697129222185),(314,67627347927078),(316,53331481591816),(317,68727664844845),(318,12483674284),(324,14905532219788882026513),(325,309521885637935053062493716541),(328,11419342039569402678688908712828850378700898025516),(329,6241755206),(331,123155504037921),(335,1004420928095117408),(336,954863183473319977),(337,972861642219069573),(340,3691380768),(341,59848580295409935699730472),(343,828746454143213701),(344,100615985463443),(346,9445746396615620681873),(347,1819512527131058208),(348,7181492262),(349,72846599139315178533879943),(350,84023517582450822507331602),(351,846777896022474804),(352,33853944789819433645621292),(353,55616454456021597966975121),(358,125358352932996),(359,4612185974616713781292),(361,277332120254960645426268094510),(362,32988368936977),(363,262472608284872481496115879977),(364,18611342124023834695230299157373141008),(367,1134975282261442614),(374,132503030833192),(376,132503030603816),(377,56629546901545),(378,56630687752233),(379,56630687965263),(385,8389091360),(386,64983341832942181847015432),(387,16106971203),(388,66498779238544155729772657),(392,4612140933120600080404),(394,6912614447),(395,101715093651496),(398,76473450389643359174205585),(399,1071983720276615208),(400,562979093499682854),(402,309517049565559564241887109145),(404,37783101327077308130410554),(405,68726724927508),(411,101717106917416),(412,101717107744820),(413,1116994422614433833),(414,101717107744808),(415,262463237560063800500556079122),(416,8892375605649576943782),(417,1116994424628510773),(420,32038969469258818404950038),(421,16980090932),(422,139094664077367),(423,14647178713120188342281),(425,2535563674878353806357027938058284),(426,123615875086331373792002073),(427,548905),(430,10201563160),(431,76170443977821176980406325),(432,67102098387169056237207694),(437,69521204589642361399853204),(442,37480611392548597437677612),(443,8389099567),(444,16980091054),(445,118208171499572),(446,1015860),(447,123709689569425),(448,68726389661775),(452,463924093771784199),(457,105015642783903),(459,623994625882498190455035887641),(460,62126568210473),(470,463926289104052231),(472,6308945987),(474,17614360265098335838291605338993270809),(479,32038969437732522105651204),(480,1459221259950268420),(484,87421241942068),(485,125358017388676),(488,123159664861280),(491,62126568153133),(493,132506789388328),(494,68725651185684),(495,495452589698260999),(496,128108608659496),(498,15369666684),(501,391843406902665236),(502,8560329682326978748456),(503,828757999954894900),(504,423386199232225349),(505,4612163453319438155793),(507,1139511871801598004),(512,4612163456067411869751),(513,563017027187785773),(514,132506789404712),(519,15053020595190753755202),(521,7969961775891730587701),(523,14647106643980540108804),(524,123709353918617),(525,76473450434699700372955295),(526,7859002108066067292200),(527,562979093499682824),(528,16912310325),(529,262474421747321313095049224212),(532,37783064411067312673112124),(533,110016861775403971802210345),(537,563012079385419817),(540,68727664525357),(541,508967234589573165),(542,689131016531525672),(544,1044962120432017448),(545,67102135280663800793260182),(547,14456794668666924536489712367167520786),(549,170158797800422201137370229743438962958373),(551,72846303851792363083071528),(552,33854018585813373099032620),(553,101167351906367),(554,7584014415),(556,2150185508171584528834970257661972),(557,8117540287063394517124),(558,15436054630),(561,117110203187254),(564,9334737104521325355032),(566,14228095076),(569,123314603042287727034376258),(573,824253300950163606),(583,4462664967282427898088134754238596),(584,626470506182420855094552723601),(586,563017030140936269),(591,67294702850284430108386867537387028512),(592,8191322743263783542929),(596,37783101322572059034271799),(597,20771398479255693815495819495978942508),(598,2535581006945081626021041403142168),(601,62129319977001),(602,563009333827641385),(603,3959857172),(605,7584071727),(606,62128917299292),(607,65289927048272686871511094),(608,64986515033277358788378664),(610,39034340671495),(611,65288783381669163634696232),(613,1013428127551135879),(617,56631627472966),(620,2251609940123412383380589655678985),(621,56628003282952),(628,9445818456959444689055),(631,1013428125873414198),(633,9187564039927511048352),(639,633894821650759278575647711385),(641,508960087898234885),(642,1837523628246237188),(643,8486470664931112648758),(644,32040260853936719080628262),(645,1139494275454263349),(648,309518863433985395795408814100),(651,8302003224199453409304),(666,8302007711854148780084),(678,999917328064241717),(683,623988277988702335302102024245),(684,16912449588),(685,117110270582931),(687,123160269267102),(689,5030572426814613989120105539313717),(690,76473450434700800018743456),(691,689131016531509288),(694,7969952775289411379241),(700,53332153065480),(701,270246217769164845),(702,32040113185405788316049433),(706,2039860),(707,1040449723704746024),(711,8389238854),(712,9445746394409080692769),(720,65289853400911829846237224),(722,309517049897745089800708833342),(723,2292164854299133481697757454548998),(725,68723033874464),(727,569519521424225356599547650198),(728,8389255176),(729,7969961796233367183422),(731,56628070391815),(732,2271892347914856037619194072154128),(734,6789226060327880024134),(735,255045269948506142985806823428),(744,118211728318615),(751,13429734148748914294828),(752,14362280022),(754,119860996194508),(755,10847149437785720930344),(756,1015875),(758,8117490733720175542417),(761,8301953676907440758934),(764,4161118240),(765,4081202447737503581844080897249893733160566828),(770,13503566162689428013134),(772,26391030841349),(776,2150098844208105600424019988127749),(781,824227458869207081),(784,968378385771470900),(787,262473514794756239832709087236),(788,117662039179350),(789,562980193548214313),(791,68725651234869),(792,56628540252201),(793,60480052248614),(795,2271793298505211346592743012057097),(796,117662039375958),(797,2535578529251724983796537707946037),(799,302091223272145661583155380268),(806,2662677),(808,2150187975286545033979992230658054),(813,238718270792998917),(820,1008923420962299957),(821,1085494519158989007),(831,68726725247036),(832,534854477731978009061391564837),(834,4612194983466309967938),(835,16980033590),(840,563006032944021557),(842,14362312790),(848,1751936540138848260),(849,22542136057876),(850,1769950938648330244),(851,1787965337157812228),(853,1751958533056086060),(854,1823994134176776196),(855,3318039),(860,3252501),(861,9298154425771694202933),(864,3252503),(867,15089679859869974413318),(868,3219739),(871,3318049),(874,3252517),(875,2028404386586195586886435954900998),(877,3252519),(878,999917329071923353),(880,3350823),(881,1769972931565568044),(882,14646976032994075500562),(883,1783483730447679532),(885,1819512527466643500),(886,1842030525603495980),(887,9297843639466133823521),(891,7382458423),(892,62126433837088),(893,8188182583),(896,3318085),(900,14942340130748496445506),(901,34088551882759),(902,14610298737421724516418),(903,68726725288027),(904,1080990368633987120),(905,67625804152854),(907,563017031214538785),(908,3318097),(912,3318111),(917,563017579560869933),(918,1580799754298769412),(926,12913274847133786882126),(931,4612194985665668923458),(934,56629546967087),(941,1744948),(943,68727664648261),(945,60480052191273),(946,828762948294140054),(951,68725987008559),(959,16948995738812707946740435164724346884),(960,19949194669693524028571654),(962,5839020087),(963,454900949786730537),(975,62129319690278),(976,32989308706842),(986,3800421126440300519446),(990,563006032943964213),(991,47832447131655),(994,88859848212345678522023942),(996,2150098844208105591415721020260358),(997,990910679572709517),(999,25994524856640257776566276),(1002,262471701406026817888745537580),(1003,7969961827575153287321),(1004,563017029201076269),(1005,9335079445721494503510),(1006,47833252306965),(1007,968374536943902772),(1008,7969961814928219381907),(1010,8117540287062320873620),(1012,16980410468),(1013,18740379584585983085174805),(1016,123155906756641),(1022,8389484597),(1027,4868352778874006371916325094481926),(1029,1080987620056703088),(1033,68723168157737),(1034,8412152194057900466201),(1035,262473816140686350512724017158),(1036,963870935840120918),(1039,1491011),(1047,8560329690577946525758),(1054,68727060865041),(1056,2048766033420227578026672261546020),(1058,65289927016740892275294232),(1062,8389492795),(1063,7933059319581545537686),(1064,7584178217),(1076,262474118076966323544475885574),(1091,7969709596305851031687),(1096,8412201745201760739369),(1097,26391030702085),(1102,59847953106113079178043527),(1107,2474706541639984282934696663859250),(1109,68727060684848),(1111,391835709717291015),(1117,8389378110),(1118,6308913214),(1127,51682885394454),(1128,34088551882774),(1136,4501510013224797978668),(1139,2751758353),(1140,8389509182),(1142,8389378103),(1144,2875675),(1145,3468379712220525805572),(1147,212945636062480593548761677828),(1148,30240126828564),(1154,2072628),(1155,262470492037476332793191841836),(1156,29140078370836),(1160,7969709596305850957959),(1161,10268876852),(1162,62129319952446),(1166,10805780576),(1167,824242854582845526),(1169,1013428126947205273),(1170,6510305342),(1173,53330340814865),(1174,131407076188334),(1175,391851654649405462),(1179,32989040254996),(1181,68723168157732),(1182,8389361724),(1183,8389492796),(1185,4612194980714644938793),(1186,3691397158),(1187,3691421734),(1188,454896551270432809),(1189,7969822190145161461893),(1192,53332153090118),(1196,262474118076930293647676858374),(1200,32989040255012),(1202,139102919516319),(1204,8080633258977015267468),(1205,34088551882790),(1206,454917442998018089),(1208,454892702644117542),(1209,8389492828),(1210,62128917299232),(1213,8855464076159572877366),(1218,68727664943149),(1220,8214613602077204696530230297436181),(1221,986407080079646870),(1223,43985163067417),(1229,117658348167263),(1230,38487470710809),(1233,83014805782536),(1234,1459221259547115524),(1238,68725651431484),(1239,508962286787174438),(1242,51681207705638),(1244,8560329682331609342039),(1245,30238717452295),(1246,26391030841369),(1248,117661570228358),(1249,30240126844950),(1254,22542136057878),(1256,238708374114467845),(1257,8117526762517664358547),(1260,563000534983155732),(1261,8892267487368991350926),(1263,454892702174330905),(1274,563012079989465129),(1277,116560514719895),(1278,495452589698629654),(1279,68725987008567),(1286,68726255362056),(1287,60480052568102),(1290,33551491928950896100589612),(1305,563012082606833700),(1306,62128917282903),(1309,7969822190145161576581),(1313,62126970707985),(1317,6308716599),(1318,56631157776406),(1319,1013431976379195542),(1323,56630687973398),(1331,67103352950413652806238343),(1341,2150190453584585897409895756611588),(1343,499953440211329074),(1348,499952890321297440),(1353,53330475089945),(1354,25994340335139282386731012),(1356,47832917008403),(1357,34088551653395),(1362,26391030824985),(1366,3691388975),(1369,7584178256),(1371,138553766846531),(1372,16912310332),(1373,68727060865084),(1376,9445818460806795092077),(1377,8389484636),(1383,8187682863),(1384,563017029805056045),(1387,2271892347914856037619194541916176),(1390,7181475876),(1393,688378080897308045903734677522),(1396,56631425687559),(1397,1013428127954034847),(1398,59380540940324),(1399,56631426277455),(1401,59380540940356),(1402,55531578957860),(1406,770107),(1410,67076719501344),(1414,216060074876946),(1415,53330877554705),(1418,454889953395154949),(1419,3221610528),(1420,153825244147664717502069400768077677871108),(1421,53332153065504),(1422,1002757728983297929059017834500),(1425,67076719501374),(1429,8892371093253319286929),(1431,68723436593188),(1434,14610298741271156064322),(1435,8117526762517664243845),(1436,6510313551),(1438,6510329873),(1444,68722496970784),(1450,68725986926624),(1453,56628540227631),(1455,144296838723706290810476723457673614475268),(1457,1031444175731146949),(1461,68727664902197),(1463,56631359103031),(1466,68727060881502),(1470,123709487833241),(1475,1035946675980648582),(1476,7969822189595405721735),(1478,828762943663120471),(1479,6789226046583313539159),(1487,1040450275608289415),(1489,3691397142),(1490,563012082606710825),(1493,548872),(1494,67074706038837),(1496,8389156914),(1497,7248584771),(1498,1712195),(1502,6510272579),(1503,441397847553171511),(1504,130857454854279),(1505,29139474259987),(1508,563000534513369133),(1510,14295203907),(1511,77379554490082913703403580),(1512,68722496839697),(1515,118761685901462),(1516,9482765964655509372982),(1520,9445746397715736666272),(1524,68727060881463),(1526,62129320009815),(1527,9445872500154771898583),(1528,3691421718),(1533,8302025743848535490655),(1534,60480052510807),(1535,68726859505751),(1536,68727060881470),(1538,4026982448),(1540,8302034753247350751391),(1542,47832447229977),(1543,7584202769),(1547,968375087236694163),(1549,11207630898),(1550,6510313489),(1551,1117020816129425449),(1552,1035949974583173326),(1554,68725852823612),(1555,91812442480648),(1556,8302007711854148894868),(1557,9335137994716412084412),(1559,1008928926910234782),(1561,7181492294),(1562,68727060865077),(1569,53332488675353),(1571,9335137996365679403184),(1574,463926291520200745),(1576,36876370028337545645539372),(1578,56630687506451),(1581,60480052543575),(1582,60480052568151),(1584,51682885181459),(1590,16980426854),(1591,62127776063527),(1593,901179),(1597,262472003526792244406432153644),(1603,252559716987521837668862312452),(1605,8117540287059971874949),(1608,1134986279256858705),(1609,262460819745340580137078677510),(1610,62129789739056),(1611,60479649800254),(1613,3154452512),(1619,32040076413534073967444034),(1620,67077793480783),(1621,5839142991),(1622,55528894382125),(1627,62126098161681),(1628,56631157776435),(1629,68725987008574),(1631,454892702644117512),(1632,7969952807728964640918),(1634,279807395833728110513388732462),(1637,11878760503),(1642,53330340872217),(1643,309519165997544756919495245870),(1644,8388993063),(1649,104465954168871),(1650,29140078297108),(1652,8560329635047307460663),(1657,1013430327178879126),(1659,37782843005095835620360252),(1660,51682885427219),(1661,7896134314484615553175),(1663,1013428127954239647),(1667,56631157776446),(1670,29140346839060),(1679,1819512527668027438),(1680,67077122302031),(1681,53329065615380),(1682,6912958551),(1683,563000534983155748),(1687,62129655382057),(1693,10805780496),(1696,53330475188249),(1701,68727060545581),(1702,563003283896442905),(1703,14647106646730057334788),(1705,222108462866476),(1706,9297848144166682435708),(1707,68723637968928),(1711,1008890439170834528),(1713,88859848225856477404135430),(1714,1677885457),(1718,10604216372),(1719,6107619350),(1724,1819522976518586421),(1736,108097937136992260),(1737,1080991469421314214),(1738,1010196854899879905402200621122),(1747,76473450434699699634307231),(1754,67077793480751),(1756,433309843793433652415088869380),(1757,1677901841),(1761,62870046294216368882516103),(1762,9297978736457355272217),(1765,68723168157716),(1766,9297983259302731743356),(1788,262463237855265752722788368388),(1789,30240126918697),(1790,238713322386694149),(1795,26391030841351),(1817,16979787800),(1820,15089733919008555704326),(1823,59380405968901),(1827,463918594938707993),(1829,11990775497364351410180),(1830,1040435979809448071),(1831,56630687752217),(1834,55617339958283928160944215),(1839,17614340000019892293831591029203386408),(1845,309517049860838085356178350126),(1850,32040076422542923093606466),(1853,1040432681274695830),(1857,1787965337627672585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27f471c814d0a09 0xf542fb8bed07be 0x3bc02585e900aa 0x353c1fd4055805e) (w 0x24f206dc6270e1a 0x35e405287171312 0x29633387dd06de 0x1dc418480430d41)) (q (w 0x120c27a83650e46 0x219c5618ab9007a 0x3bc07080a51566 0x15143ee867101da) (w 0x12c01780550072 0x53472589a4805f 0x1edc575886a807b 0x15601782048097))) (q (q (w 0x1ef4025c04b1061 0xbc429803900aa 0x22541bb845880ab 0x214c452886b0cb2) (w 0x2960bb88b306de 0x2dac44a857f07f5 0x321c389806b0cb2 0x24ec4e18051088e)) (q (w 0x5dc459836f0236 0x3bc4358853114a 0x15443d80a501da 0x39344e040e1805e) (w 0x1dd444a82b501ca 0x26246a982890bba 0x1a6c3db83830862 0x197c348893d127e)))) (q (q (q (w 0x22cc1b7889f0a8a 0x214c452850f02ee 0x20c4008887b10d6 0x21ec01c80a501c2) (w 0x10aa052c02f00aa 0xc9471c862f0e8a 0x1c32070c3eb0f7e 0x2b43a040e78b1e)) (q (w 0x88421885df022a 0xf74484832b02aa 0x2b6070807b0166 0x24fc6a984311311) (w 0xdbc348893d083e 0x22cc052807b015a 0x151402a887b02ee 0xbc45288530072))) (q (q (w 0x296017817680ab 0x14dc09e896506fd 0x132443540ad83a6 0x13d429b81c70ad6) (w 0x1a6c1b7893d0f6e 0x197c43d80a51166 0x296008802f0072 0x2854483874d11d1)) (q (w 0xe04692858f034a 0xd4a059c0af07aa 0x36c323862f1792 0x3bc1a7823f194e) (w 0x163c059870d081e 0x31541ea83811a4a 0x151405281771166 0xbc45288530072))))) (q (q (q (q (w 0x13b4586402f80aa 0x2bf436c893701aa 0x256410f83670f42 0xe2c1eb870b011a) (w 0xd7202ac2f9128a 0x2bac3c4408d805e 0x1ef4052c7830ef6 0x48401c878b011a)) (q (w 0x56c25540d5805e 0x26143c1878f0baa 0x2aec49f8377070e 0x48434886670f7a) (w 0xdbc3cb87910f26 0xbc06a84690f36 0x2454390806881b7 0x2d6c1c5843b0dd6))) (q (q (w 0x31cc3c9854505f2 0xbc3cb85f70072 0x2b43bd406981b6 0x1a43c1879b0b1a) (w 0x17dc01c8c0f0eae 0xbc3cb80db0f16 0x2f3c1bf875680d3 0x1a6c07e8c0f06de)) (q (w 0x2dd428f877b038e 0xe432f80690ce2 0xbc3cb80110bee 0x484342406981b6) (w 0x36c3cb835d0f26 0x112a034c069005e 0x18ac47c80af095a 0x35bc45340ad9bf6)))) (q (q (q (w 0x7ac58c849d023a 0xbe449f89610baa 0xc2c05040db8cce 0x250c06d40a18242) (w 0x48422a80ad0142 0x2b632c878e8143 0x1e6c0348797174a 0xbc06a878908d2)) (q (w 0x1e2c31880a481ab 0xbc034803901aa 0x1d3406980b88073 0x17dc600874713fa) (w 0xf5422a8d250166 0x48406a808d0072 0x1a401787930f2e 0xe605f8882805f))) (q (q (w 0x21fc64886ef0609 0x1a603b80b7111a 0x972046c0bf0ed5 0x359404682f11836) (w 0x101417c88f903c6 0xaa45568c86814b 0x2dc14b89451376 0x36e410040b985f2)) (q (w 0xe2c44687ad0e16 0x2e404680bf128a 0x29407580ef01da 0xbc32f80390686) (w 0xe600882f9103e 0x44430800310bd 0x20d201cc039011b 0xe441388250336)))))) (q (q (q (q (q (w 0x14dc1cb40398022 0xbc32a87bb002e 0x2960c0887e802f 0x106a00bc039002e) (w 0x1ea405cc51512ca 0x29400b80d590de 0x20d200bc039005e 0x5e00b80398d0e)) (q (w 0x113c17680330eb1 0x2a545e181e30182 0x19403580730222 0xc640da815902a6) (w 0x55c3e783fa814b 0x7c4b480128183 0xcc0e280eb012e 0x1de43dd80a50286))) (q (q (w 0x223442d8069037a 0x101411583410caa 0x23400b802f012a 0xee4587876880d3) (w 0x146407584a50272 0x20ec0de87ab014a 0x1174046802f10fe 0x197c03484df10e2)) (q (w 0x32a034c011002e 0x106a052c3190a8a 0x643d4869702f2 0x101411583410022) (w 0x1174052886f005e 0x5d434a801700d2 0x30341f68834802f 0x3734019401988ba)))) (q (q (q (w 0xbc40078091012e 0xb2c68f40698926 0x9fc6a98037074e 0x44408c80330d5a) (w 0x6e46dd89d101da 0x1de2019c0771aca 0x37143dd803300d2 0x5b42858019111a)) (q (w 0x129c22e84050bd2 0x30200bc017005e 0x6638080ed0782 0x7b45e181bd067d) (w 0xd5c2be403393be 0x17042e28890806f 0xdc019882880d3 0x5c12c806906ae))) (q (q (w 0xd5c6fe81908067 0x7b45e189df00f6 0x37f413c8019006f 0xd5c0de82b70d46) (w 0xc64329806900f6 0x5c329803304b2 0x7b447381708033 0x6432a86530fd2)) (q (w 0xce0188019802e 0x22b41ab857d1069 0xc6412b4069802e 0x2234019889900d2) (w 0x23a019c019002e 0x22b441a82f90cb6 0x21bc18c81f080d3 0xd5c00c803300d2))))) (q (q (q (q (w 0x142c0184019802e 0x191c0d840318032 0xe84110894901de 0x32fc01b8bc303d2) (w 0xc64018889903da 0x5c03d83571b8a 0x5e00c850b02da 0x6600b881f0f79)) (q (w 0xc61b985dd127d 0xce3a48b350c09 0x6402c8147104d 0x51a00cc017103e) (w 0x1e92034c31900b2 0x8ac6a6838303be 0x1a603488471076 0x1a441c181df0f59))) (q (q (w 0x20fc44188710456 0x1a600b801900d2 0x199c5678cd90491 0x1a4419d845280ef) (w 0xd5c32f87ad0286 0x21c400b813b0022 0x6418c80590276 0x5a00cc01700d2)) (q (w 0x36ec3b040698f7a 0x33fc52784930222 0xbc3d188230a6e 0x6440f8069104a) (w 0xcd474189a280d3 0x69418786e705fa 0x9ec00d86e6811f 0xee422087af079e)))) (q (q (q (w 0x3ac07684a50cb2 0x1a441c18387011e 0x1324202822b0f4a 0x1514333850715d6) (w 0x24f427a83770632 0x7ec3d4401b86de 0x20dc348838310ca 0x6e18c80590036)) (q (w 0x3a0c40b84c507f5 0x1b9c16082fd0afe 0xddc0d2830f0626 0x24f43338b6b0862) (w 0x3094470408f86de 0x1bb439484fd0812 0xe1c32c887304f6 0x6c42f883b0d22))) (q (q (w 0x2dac49e83770862 0x1a418c805906de 0x5c333802f0c2a 0xda00cc0190a8a) (w 0xe1c1608cbf073e 0x2dac348893d0862 0x1dc034831906de 0x641ab807b083e)) (q (w 0x5c333802f0c2a 0x170c5ff88848033 0x23c66a883e8037 0x35940d280af02fa) (w 0xde333836f0ffa 0x354c13d86591101 0x1a440a3898910c2 0xdbc49e84310ffa))))))) (q (q (q (q (q (q (w 0x20fa034c66716d6 0xdc03480a5977a 0x32ac67b40378c2a 0x100c0a586471ade) (w 0x23c4c48d530b56 0x10c43fe8691070e 0x199c5b5836f127a 0x1e9428f8c0880d3)) (q (w 0x1a40048bb50762 0x185432f80370a8a 0x441b7893d09ea 0xd5c09d8068806f) (w 0x185400c87fd006e 0x9aa00bc017005e 0x65c08340199782 0xfec1e98593090a))) (q (q (w 0x4b4741809f07fe 0x1b9c5af87190e42 0xa1c1b38d1f0846 0x24dc4a3881f1536) (w 0xbe45ad838b11f2 0xde6b281750632 0x15cc5078a7f1525 0x1b5437881f905c6)) (q (w 0x1a637386e31926 0x27e18a838d1525 0xd9c17e80df00d1 0x35940ba80cf152a) (w 0x1ac6728153006e 0x27c0de815900e6 0x324c28f8afc80d3 0x2441d85990986)))) (q (q (q (w 0x27c03483af0766 0x564672811100d6 0x5d432f81bd02a6 0x962004c0370022) (w 0xdc6b282df0366 0x5c01786150012 0xde0b882de8013 0xf02034c09f0255)) (q (w 0x9e406080f30e02 0x350431b83871aa6 0x6f407680ef19aa 0x1ce0ba8069013e) (w 0x3a0c1ec83ad1349 0x30637387010d5a 0x5d403983671a3e 0x27c0de80ed01de))) (q (q (w 0x165c1fa8a8880e7 0x7fc36c821d0f8a 0x16fc0ab406b80d6 0xa04186864500d6) (w 0x1cc1b685f919aa 0x3b4077817500d2 0x2345e6809f037a 0x37e409340698a8a)) (q (w 0x2d6c1c58ba30e16 0x1ae07680ef05f2 0x1c0435683d91349 0x354c31b80f300e7) (w 0xe941d4838d070e 0xd6c276816a813f 0x1b8c17d8afd0cde 0xe8c17186f10d92))))) (q (q (q (q (w 0xeec26984848197 0xf6411783fb134a 0x33e38087190d5a 0x354c1d183150195) (w 0x27c0dc8151019e 0x1baa06dc0ed01de 0xc5458b40c18182 0x1cb429740df8182)) (q (w 0x19b413a8aef0432 0x180c349868f0c7a 0x5441ce80cf1a3e 0x36c1b380df0372) (w 0x1a407680ef02ea 0x37e1b380de81b7 0xda070c6550119 0xb5416f80e10caa))) (q (q (w 0x5d403580db06da 0x185400b800900d2 0x358a004c5e9005e 0xb041d780070db6) (w 0x2bc0d2808f0dce 0x24fc21882691b96 0x30201bc36f127a 0x354a034c2690606)) (q (w 0x6e40a880cb019e 0x3bc1b7826900d2 0x1a60a3803701da 0x234250801f053d) (w 0xbc3b588270fe2 0x13243e5401f836e 0x208c1318766811f 0x7c1af808f0f52)))) (q (q (q (w 0x24b200fc1b701d6 0x8e403f82ab0576 0x124c048826b006a 0x21cc2ad835f05e2) (w 0x1eac412876910be 0x2f440db801f10e2 0x1a413f85ab04f6 0x19c42c6814700d6)) (q (w 0x173449e84f50cce 0xdc075836f127e 0x185400b81750012 0x16ac649401f805e) (w 0x2eb42cc815105f6 0x1c1d98bab1762 0x199c01b801f075e 0x18540ba800904d2))) (q (q (w 0x31a004c017005e 0xe245fe8a4d0c02 0xf546198c550a4e 0x2c6c0d3401f9a4a) (w 0xd629381bd1886 0x373413585f30555 0x25c04880990726 0x156c1788493001e)) (q (w 0x6cc43787bb0ef2 0x359401a805b0072 0x393c69284a70166 0x27a007c3d51866) (w 0xf452b403581be 0xa041868aed0c8e 0xd41b681930752 0xf5461980ef18aa)))))) (q (q (q (q (q (w 0xff429685b8806b 0x52c0a88a4d07f6 0x3c00f80350372 0xf5461986151a4a) (w 0xa9c0d28c92801f 0x1f7462d8599015e 0x1c1d987850bd2 0x241ea8c33001e)) (q (w 0x3a2003c017005e 0x2a92004c2130572 0x1a3a007c1e51a1a 0x26f42c981070e7a) (w 0x347c1ce83a10e42 0x1a8c1ec83d30f92 0xd5c0048059001e 0x7e691807b09b6))) (q (q (w 0x1f24187864515d1 0x1c0401389a4806b 0x7c4ce8d1f0742 0x136c01a82210d46) (w 0x554007800900b2 0x1c00b835700f6 0x1bac4ef8072801f 0x3bc03d835714f6)) (q (w 0x23c40b5401f81da 0xd6c30084ed0a5e 0xe1c3378c731a82 0x9e1b382fb15fa) (w 0x7c0f282d11549 0x2426d8059004e 0x3c076807b06ae 0xd52004c007002e)))) (q (q (q (w 0x149c2078ad70372 0x109c1da86151a4a 0x263c17b83571c8e 0x1c00483d51866) (w 0x38cc003c02f002e 0x8b40d583348013 0x5e004879a801f 0xe0c3c181fb0ef5)) (q (w 0x243cd86910f7a 0x1c3c587910242 0xdb42bd8c04803f 0x199c63d8290804f) (w 0xd401880ac806b 0xddc1c384310f12 0x1854348893d127e 0xdbc01787930242))) (q (q (w 0x7c00384690f36 0x5e0038016803f 0x2fc46e587eb12c1 0xc0a01bc36f0716) (w 0x13dc3ea89070a92 0x1e3201ec6671a42 0x1e0c01e87890a2e 0x24f45b58431006e)) (q (w 0x9a4333836f00b7 0x7c3c98121002e 0x7ca034c0070f16 0x2d8c0bd406b8ae6) (w 0x110c2c5853d0a76 0xcc4112824f06be 0x1dec0d581b703be 0x3ac3c783a907b6))))) (q (q (q (q (w 0x8b427a85cd050a 0x24f449f81a50062 0x9c3c180090f36 0x1e2c034827f06da) (w 0x33da004c007005e 0x349449e8269007a 0xdbc1ea83810b1e 0x26b4149818e807b)) (q (w 0x1a61ea8a4d14ae 0xc3c039c18f1971 0x349a03fc3d513b2 0xf5401586d700e6) (w 0x484034807f01a6 0xfe4217867e8123 0xf204bc47509f2 0x1c1ae87930242))) (q (q (w 0x254201ec01f0012 0xf5404fc6670fb2 0x1c00f835d007a 0xe040c2403d8012) (w 0xd7401e80ad86de 0x1e4c090801f0012 0x1dc3554009800e 0x3644078806d0d6e)) (q (w 0xc4c3c382fd005a 0x7e0f68b2f061a 0xe0c3c181ab0661 0xcec1b784291026) (w 0x48401786150cbe 0x4400b80090f26 0x5fc317403d800e 0xdbc134805a80ef)))) (q (q (q (w 0x199c01e87930242 0xf6003878b002e 0xc843c1820b001d 0x1e2c01e80170c56) (w 0xd2007c009000e 0x24f41bb83870862 0xc8200bc429127e 0x5c1c1878319c6)) (q (w 0xdbc19d84291026 0x48401786150cbe 0x3c003835d0f26 0x1baa01ac0110012) (w 0x241a01ec76f00ee 0xb6431d807909b6 0x2cbc1a9405b8b1e 0x1c2401e805b03da))) (q (q (w 0xf5469283810b1e 0x27c03c82d8807b 0x163c01e806b083e 0xf61ea8d250702) (w 0x24007835d006a 0x185400381210f26 0x1dfc4b54007805e 0x331423986248013)) (q (w 0xe2c04e8946801f 0x218c0728822805f 0x82c28f882e806b 0x16e1c589470a9a) (w 0x180c107838d0c65 0xca40e6897280d7 0x1e647488bb124a 0x2b4204ec4f91b29)))))))) (q (q (q (q (q (q (q (w 0x176c579409f8e56 0xc1c34240af8ebe 0x61a059c6150ffa 0x69428840c186de) (w 0x740848012818f 0x1a5c5f7851506f2 0x32e67d80a8803b 0xc7c072858708be)) (q (w 0x4843de40cf800e 0x2fea06dc0070292 0x17d40098693091a 0x168c67981d101ee) (w 0x251c5f8820b0222 0x20d41c5805b07d2 0x1c268866b0ca6 0x168c2fa86f681bf))) (q (q (w 0x251c385820b100e 0x20c4074c38b004e 0x209206fc0df114a 0x206405440ed8f7a) (w 0x3b443a80ef800e 0x3b600381490242 0x1ef427740f38d2a 0x1c2c381490242)) (q (w 0x3f632a87ba81ef 0x72083c00716fa 0x161c2688835044e 0xd94665401d800e) (w 0x4c4378109188e 0x16c08883e319e6 0x3dc083801d17e2 0x76003840509a2)))) (q (q (q (w 0x4a02dc80b000d 0x305c67980bb0192 0x79c115813716fa 0x2ee00384d1067a) (w 0x76079801d00b5 0x117202dc13708a5 0x48419e805b0d22 0x117202dc0070292)) (q (w 0x52402d882b006e 0x3cc00e805b800e 0x1ef4070888c803b 0x161c41381490242) (w 0x3cc00e80071106 0x247c043894a803b 0x21e003833d098e 0x30d443f80ef0fb5))) (q (q (w 0x21d4439800707a2 0x2df400340c9803a 0x7430a80bb0f46 0x152070c0c900b6) (w 0x1c077c1490242 0x38600e80e102ea 0x209a083c587000d 0x524090810700aa)) (q (w 0x2214064801d000e 0x37a00ec0e11106 0x741f080cf01ee 0x16c079405581e6) (w 0x33ec73d405580aa 0xc7c0728d930c1a 0xf84003833d0456 0x1c43b80ee8193))))) (q (q (q (q (w 0x185443a80c9104a 0x208a064c01d00aa 0x5d407486590176 0x15430a80c907c2) (w 0x156064805b003a 0x52401b86531119 0xf444418587104e 0x7602a801d000e)) (q (w 0x1c19e822b065d 0x20a4018801680ab 0xdbc348838300aa 0x1c21081490242) (w 0x1eea02ac01d0caa 0x15402dc83502e6 0x7432a80070042 0x2a64fd80a880ab))) (q (q (w 0x15600380551046 0x40c0c4819d02dd 0xd9435d851f06c2 0xa6c028826f0222) (w 0x1eec72f81cb17e2 0xe2c06d889902da 0x195418c81490242 0x1c00e802109aa)) (q (w 0x53c43740bb80aa 0x2ec00e80db0193 0x20c4bd405580aa 0x841b7893f0b9e) (w 0x16c30a8007003a 0x1c00e80210caa 0x147c0e5856e80b7 0x31bc25d87bb08d6)))) (q (q (q (w 0x22640b68e5f128e 0x1a6c02d838b01b6 0x18540a481210cbe 0x8426a80110caa) (w 0x16e02a8007003a 0x218c00e8c350191 0x1a02ac05500b6 0x196402a405b8206)) (q (w 0x58c20e81668107 0x32c00340bb800e 0x208c01a831f08be 0x1a4443740358aee) (w 0x524090838b029e 0x1c02a8083006a 0x1ec201ac01d094e 0x84432882b02e6))) (q (q (w 0x15601a801d000e 0x14643804f008d 0x14465681f50d02 0x16c4b089370a12) (w 0x484447805505f2 0x219426a889b0292 0x11741b780070042 0x219432c801d006a)) (q (w 0x2143d54005806a 0x592010c007104a 0xd619e813700ae 0x2cf43b081c90ac5) (w 0x1e8c09884c30a3e 0x1334071800b006a 0x44003865f0042 0x5a01ac58d000a)))))) (q (q (q (q (q (w 0xe41b78031186a 0x196429380931052 0x108400381490242 0xd432a858d000a) (w 0xc34015830e806b 0x802023c0070292 0x266c00387690206 0x6fc28f823310fe)) (q (w 0xa7415383a70d26 0x11c1b3802f0536 0x9c4a2870b02ea 0x1400388d10222) (w 0xd41c582f90b1a 0x1c0a481210d22 0xbe01a838b0b1a 0x26d420285a71165))) (q (q (w 0x149c674811d023e 0xbc32a8bf113fe 0xd42c680050716 0xbe408f8046805f) (w 0x144ff80ec806b 0x33a4046404f8b1a 0x142a284050716 0x22028c02f0b1a)) (q (w 0x149c54c85030976 0x1c0a4812102ee 0x21bc046838b000a 0x142a28051009e) (w 0x14001802f0b1a 0x26008802f0b1a 0x2400380931045 0x16340028527005e)))) (q (q (q (w 0xe2027c58d01da 0x24003804f0152 0x140178003005e 0xc8a004c0110b1a) (w 0xc3c00381490056 0x1ec2015c96105f2 0x24003882b010a 0x269432680f0805f)) (q (w 0x13e0698001008a 0x2440238073013d 0x1a404b807f009e 0x1c0a4812107aa) (w 0x1c04287ba809f 0x349448340518caa 0x2bf402783810bba 0x27fc1b7802f16d6))) (q (q (w 0x149c210876f092a 0x195400381490242 0x10c473a404f8cce 0x24fc49e88bb0b82) (w 0xdbc00381490242 0x20b405640558716 0x484027800500aa 0x202027c0070292)) (q (w 0x5841b286bb13a6 0xf4426a81cb0056 0x24bc293821b0222 0xf54683896b0f76) (w 0x117401c805b0716 0x19540048007009e 0xac18c802e8057 0x1c19e8b8e805f))))) (q (q (q (q (w 0x1c19e8128809f 0xac017804f07a2 0xae0158051000e 0x10c427285490b49) (w 0xe9449f893d1176 0x21dc00381490242 0xac010838b06de 0xd2010c02b0c72)) (q (w 0x844118bf106de 0xe45b7834c8057 0x84015886f08ba 0x1ef4415402b8012) (w 0xbe00381490242 0x840048b8f10c9 0xd6003802b067a 0x1c0a481210159))) (q (q (w 0x8401a800510ce 0xac19e8b8c800b 0x14004845d000e 0x147c28a8564806b) (w 0x11c438486df0bce 0xff43b3846b08f2 0x52409080650112 0x72c692816d0632)) (q (w 0x16f40bb803504b2 0x11741ea87a9025e 0x1c015833d0012 0x13e010800510de) (w 0x14542748da70bc9 0x147c72a40518d2e 0x57c05880510452 0x5dc34b8179009e)))) (q (q (q (w 0x1ea409781cb0b7a 0x1c015833d07aa 0xd412c800908ba 0x44010800510de) (w 0x14010885e800b 0x40c2b18760800b 0x1e8c1f981310386 0x199c01b802f1a42)) (q (w 0x52409084cd0cbe 0x129c0048175000e 0x1eea010c011000a 0x1c266805b06d6) (w 0x240028bf10222 0x8423180210caa 0xdc27788268043 0xae00280070292))) (q (q (w 0x16c35d81d10fc9 0x11c1b286690caa 0xbe41c58bf10e16 0x118c0028007099a) (w 0x12010c0210056 0xae01080110006 0x21ac34b8bef0411 0x13440e88413008e)) (q (w 0x21bc17c800710c2 0x841c58bf10e16 0x14253802b003a 0x2f645f784fe805f) (w 0x14dc2d783830b66 0x13443d181310396 0x1c0178835104e 0x129c015801d0012))))))) (q (q (q (q (q (q (w 0xdc411401d800a 0x84015c0070292 0x40c247401d803a 0x2f5c0ae8195185e) (w 0x2ec0d486dd0b42 0x242a28003099a 0x7409b833d0022 0x357a001c005000e)) (q (w 0x21c26884c1019a 0x14253801d123a 0x4cc0034009800e 0x13443d68009003a) (w 0x1c00e891d010e 0xe00284a70006 0x1e8a002c0411045 0x26088813117e2))) (q (q (w 0xa84432401d800e 0xdc04a40218006 0xc00381490c62 0x1e8c0e1884e805f) (w 0x197c11d8007005e 0x840088003003a 0x147c59e8d3a803b 0x38c005823302c6)) (q (w 0x8ec0038009000e 0x7400880030cbe 0x58c5c480b0803b 0x142e881cf0f52) (w 0x197c11d8007003a 0x218200ec0110006 0x209c1c5823d0cd2 0xfa444e402f8006)))) (q (q (q (w 0x1abc15e80d104d6 0x82c11e87a91a3e 0x37ec1c585d1055e 0x219c00282f9128e) (w 0x7426680211046 0x52432f823b005e 0x442538003000e 0x30bc081845a803b)) (q (w 0x3600680070abe 0x14c00681031221 0x1b7409b8bd7170e 0x24ac3ac400d800e) (w 0x1c151818d06ca 0x116c252803b0006 0x157c2a08c2f09e2 0x156c08588448043))) (q (q (w 0x844c5802f8632 0x5240068b9f0016 0x1c09b8bd70dba 0xac425f400b803a) (w 0x30743b382a3110e 0x1c09b8319007e 0x6bc388400d8022 0x31434f8437058a)) (q (w 0x26428d831d1b86 0x1f4060801310de 0x242402181e1014e 0x307407580b10ece) (w 0x262c0e1803f001a 0x48432f800b0f52 0x16400381370292 0xc253801d0632))))) (q (q (q (q (w 0x363d6800b8022 0x262c0298bd7005d 0x5240e1816110c2 0x2c003801d026e) (w 0x40c430400d801a 0x2e005800d000e 0x4842aa82d70aa1 0xc59c80070292)) (q (w 0x218c376800e801b 0xc74435865300c2 0xe841ce886f124a 0x52409087a906de) (w 0x3460e87671672 0x7418c8059007e 0x133448484b7094e 0x44001800b000e))) (q (q (w 0x24f40f6846c801f 0xc6401f800f0626 0x2c2668003003a 0x21a2007c011000e) (w 0x1b443580610966 0x21bc122824b063a 0xdb41b383a10616 0x164001800706de)) (q (w 0x3252010c4a70632 0x12f416e83990d16 0x24f4437831d10d6 0x1d9c006800f0042) (w 0x1643d4803f183a 0x1c266801d0632 0x44001800b094e 0x1c00584cd10c2)))) (q (q (q (w 0x8ec00481628017 0x134400880030cbe 0x26003800b03a2 0x322c16680b50115) (w 0x19540298bd7011e 0xc32c850f0832 0x1c0e884d102c2 0x2400381370f52)) (q (w 0x1c0058b7d0016 0x1c08187a88013 0xfa4610400d8012 0x132c00689230a6e) (w 0x2407a80ff04d6 0x26003800b09a2 0x9b2005c3e30fad 0x2443f8c970af2))) (q (q (w 0x342818416801b 0x1b9c032865510fe 0x70c081836702be 0xe2c1088111008e) (w 0x18c4013894717e2 0x1c0a481211bf6 0x2417c816d0006 0x197c01c823b01fa)) (q (w 0x3302006c0110006 0x72c0038bf10222 0x3f400683d109aa 0xc32f80070476) (w 0x3600880090072 0x340038149006d 0x134363809c801f 0xbf4467895104a6)))))) (q (q (q (q (q (w 0x13dc194806f0c8e 0x24f449f8495070e 0x199c65d8bff0a4e 0x1c0a481210ede) (w 0x1a00ec36f0006 0x2092010c00301b2 0x243fe800f003a 0x1964414402f801a)) (q (w 0xf4426a800f0ada 0xc0048007005e 0x2442f400d801a 0x11344a8400f801a) (w 0x292c34988bd04da 0x149c01386310716 0x208c0018dfb001e 0x24006800707a2))) (q (q (w 0xbe0048694804f 0x21bc3188c6d029e 0x9c2a288230006 0x340154027801a) (w 0x224c47c4027804e 0x33e405182dd077e 0x219c6fd85271496 0x52409083d1001e)) (q (w 0x344118003000e 0x21ba015c0270012 0x28201ac545069a 0x219c01a84a90bee) (w 0x9c0158545001e 0x524090800d1046 0x3642006c003000e 0x107c17e889300da)))) (q (q (q (w 0x31c160806f05a2 0x24f449f807709f2 0x1c0a4812106ee 0xbc2bb836f0006) (w 0x12d42ee801e801f 0x1c0a4800f10e6 0xdbc00488770006 0x1c00483d1005e)) (q (w 0xdbc09a86f8801f 0xbc43b800d0006 0x3c003800907a2 0x18a42b68002801f) (w 0x1c007802f09aa 0x3e004885f0012 0x276c1c9818304f9 0x4a00fc0ab0916))) (q (q (w 0x239a009c0c30282 0x7a013c00303da 0x156c0098d550346 0x2408180fd025e) (w 0x841b28007039e 0x196444c80270ef2 0x7e0078655001a 0x1de447381ed021d)) (q (w 0x3142013c6550006 0x31341b6863d0c86 0x196444c827312da 0x9c24982410a3e) (w 0x106428784d50772 0x195400188b3003e 0x26e200fc007001e 0x97c22e89af0416))))) (q (q (q (q (w 0xf4432c84b31132 0x34004865f000e 0x1854008800f0caa 0x290c00140278006) (w 0xae00384190772 0xd940a08b370795 0x1de432c889904e6 0x106428784d50056)) (q (w 0x40c00f802703a2 0x7e32a8003000e 0x24003801d07a1 0x108400ec00d0632) (w 0x9e00f800f0caa 0x155c13f803d002d 0xdbc32a84210242 0x10640e8814904aa))) (q (q (w 0x13542b686590a1e 0x7c001800f000e 0x1740ec402b804e 0x2bf43d784310582) (w 0x147c49f893d06ee 0x143c01584930ad2 0x196412a889503a2 0x15b41b786550292)) (q (w 0xc003802709aa 0xee4521402b803e 0xc01580070832 0xa8c031402f804e) (w 0x1db43d7812f110e 0x340818659005e 0x1c01384d50ada 0xc00f802b0c2a)))) (q (q (q (w 0x2852013c3e5003f 0x3e2015cc5d1a4a 0x31b424880b100fa 0x48427a8af50056) (w 0x34097800f0292 0xae00181ed000e 0x25c464b8d0709b1 0x15441d0839d197e)) (q (w 0x1243b3836d0056 0x9c4318b3d0042 0x2bf43d4812f0386 0x2400383d10a4e) (w 0x219c001800d0632 0x3c00f886b10de 0xd9447987c88043 0x147c2db81e503d6))) (q (q (w 0x14416d88e71856 0x52409081b30a2a 0x5e400381cb10ce 0x15140a788650f52) (w 0x1a5c007801f0006 0x53c432806b0022 0x7c435886f0006 0xae0108545001e)) (q (w 0x317457684931581 0x239c4328c1f0ece 0xac43181ed029e 0x21ac01085450d2e) (w 0x7c43780030cbe 0x6ba010c011001e 0x11fc27a8d2f0b9a 0x1a7c16e8711146a))))))))) (q (q (q (q (q (q (q (w 0xf443d4812f0cbe 0x2401086150006 0x44007801f10de 0x2192004c007001a) (w 0x9c431814f17da 0x21bc01080090a8a 0x72004c00f003e 0x24007801f10ce)) (q (w 0xc84105847a8023 0x48401e801704fe 0x4bc1b788670292 0x3400180090f52) (w 0x5e007801f000e 0xb432382fd1639 0x25241888b2f0dd6 0x4840f680310f0e))) (q (q (w 0xddc43380070292 0x7c333836f0cfa 0x760048003001e 0x1ab419a8067184d) (w 0x70437381dd0332 0x18443678383070e 0x2cc21989f50df2 0x7400b82dd1af2)) (q (w 0x1ea409780110a8a 0x24333836f06ee 0x3400381490242 0x3c00f88670006) (w 0x1e28f80d68007 0x1a92004c0030eb5 0x68435f82d10c12 0xf6417f80dd0246)))) (q (q (q (w 0xbcc3018945064e 0x4843b186010426 0xc080400d8716 0x460018584801f) (w 0x23b200bc0031209 0x199c64d83030c7e 0x7e0018780803b 0x13dc37085e705a5)) (q (w 0x2c6c3b7801b013a 0x149c5ff84950aa2 0x34ba010c6670a8a 0xc0c483402799ae) (w 0x76c1c08d250b1e 0x25d4010402b87aa 0x1b04571402d8a4e 0x55c37380d30d72))) (q (q (w 0x1a8c5a48c9b0606 0xc03d8059002a 0xe2c00388ba805f 0x360ba800c800f) (w 0x21ba018c00307ed 0xc1034035802e 0xee00182be806f 0x7da01ec0030219)) (q (w 0xc1a5403f8006 0x10e00189128083 0x1b92023c00306f5 0xc1be40498006) (w 0x13e0018374809b 0xf22028c0031029 0xc1f740538006 0x15e001824280ab))))) (q (q (q (q (w 0x8a02dc0030ab1 0xc19c40238006 0x186001831680bb 0x80a031c0031ad9) (w 0xc00a40678006 0x1a60018336802b 0x1f7a035c00303f9 0xc082406d8006)) (q (w 0x1ce001853480df 0x188203bc0030289 0xdc422840038006 0x10a445d88e906d2) (w 0x1f6143804e80f7 0x91203fc0111161 0x243d4407d80fa 0x17c2f685e48103))) (q (q (w 0xca020c04112ca 0x1d418085db0d4e 0x924703894512e6 0x7416382a70a92) (w 0x23a421c807b1646 0x104437866711da 0x21940028b2b0086 0x219c431881f001a)) (q (w 0x208c1c5878910d6 0x159c0af4005801e 0x11c02181c300ce 0x3603081310062) (w 0x21bc03285b107e5 0xb0c006815f0ece 0x18402180470386 0x219c3c48131000a)))) (q (q (q (w 0x217a002c81f0012 0x16002800d8012 0x765aa849f0dd5 0x3c0de80510051) (w 0x2efc2b980be8053 0x19bc5258b050052 0x249408b8283009e 0xd241d28a9b155a)) (q (w 0x208c1c580bd1526 0x24431886710da 0x140de8051103e 0x2182002c00f0102) (w 0x1600280298012 0x1b402e806b00a9 0x1346ab801c8063 0xe4c13f80311936))) (q (q (w 0x20dc00a80030706 0xd94011803a803b 0x1d941c183a500d6 0x14403480770662) (w 0x50c004801d0f12 0x5418c80590102 0xa40068005001e 0x352c4268078800b)) (q (w 0xe2c40f80350b9e 0x3c43188671046 0x7601480050012 0xe9c43282dd0b0d) (w 0xc1c180150f3e 0x17409b83330416 0x8ac3cf88648047 0xcc419983830416)))))) (q (q (q (q (q (w 0x14403487a90286 0x2443080230f12 0x34007801d000a 0x9ac01b8392800b) (w 0x1a40a180470662 0x44002401d80ee 0x8e02689ff000b 0x2441180150041)) (q (w 0x2443640218242 0x14010804c8063 0xe5419640218046 0xb2019c069044a) (w 0x8c00281bd014a 0x6b2010c04d0042 0x199c24a876f1692 0x14052801b0a4e))) (q (q (w 0x6c00a88228037 0x134004800513fe 0x1c3c145401b8042 0x149c55b8ca91576) (w 0x3c2e786670ce2 0x8400788628043 0x6c002804d0012 0x192424d8840800b)) (q (w 0x1ab402481ef162a 0x8608a89cc8037 0x218a002c0050051 0x159a011c00f0012) (w 0x4c43f081671476 0xa626880610396 0x1cc53387e10879 0x1344030804303a2)))) (q (q (q (w 0x1401487a8805b 0xa6004885f0012 0x2514012804511ed 0xb1c1068249048a) (w 0xe2c003807b03aa 0x8c0ba804d0242 0x147c2c68236800f 0xccc1c188bb00f6)) (q (w 0x17464d800300da 0x142688015026e 0x1426880071046 0x5d402680090242) (w 0x1e24004885f0052 0x10c61440038012 0x960048788800f 0xa6002800901a9))) (q (q (w 0xc01ac0090179 0x1eea014c029006f 0x5e00b8835003a 0x151416f80b900c5) (w 0x208a020c029000a 0x743d440458012 0xa4022801d8012 0xc0178044808f)) (q (w 0x340208029008e 0x194162809a8007 0x44400a8157074e 0x8ac19783830666) (w 0xc102402980d2 0x10401b804a8083 0xe001887b000a 0x71c27940378062))))) (q (q (q (q (w 0x1401b80810a6e 0xdc00185e0806f 0xdc001807e806f 0xde03080248007) (w 0x44403780530031 0x10a40ea840506ca 0x23a416785f510ca 0x1ea402d86670872)) (q (w 0x484253838b0302 0xdc00488670046 0x1d9200cc003000a 0x4bc019805500d6) (w 0x2400c88230f52 0x75200cc025006e 0xc08d838b0f6a 0x12432440338046))) (q (q (w 0x31ec373849b18c2 0x15cc057826906a6 0x54014830310ca 0x2443388371046) (w 0x134333803304f6 0x6600c80230006 0x9140f7841701cd 0xda413384af041a)) (q (w 0x75403d852d0a56 0xe2c47684010df6 0xc333827b05ea 0xac2fd40298046) (w 0x15c0328a0d0b62 0x9ec376874f000a 0xc01183030cce 0x17400a812f1936)))) (q (q (q (w 0x219c3d480291046 0x13409080090f12 0x318400d40298032 0x15cc057838118f6) (w 0x1b9c00186670046 0x7c0ac401b8dd6 0x21a401086a700e2 0x6c00fc8af0dce)) (q (w 0x544578c9b0606 0x2443388371046 0x199c13d80290066 0xc0118019009a) (w 0xc004886a8007 0x24f42c883a48007 0x1200cc0051176 0x2c24c401b805a))) (q (q (w 0x173c05b87af111e 0x15bc5f08d2f01f6 0xb741d381b70316 0x17fc1b8851f0036) (w 0x23a400c88bb0b86 0xc30a854517d2 0x3c00284d10716 0xc30a86710d36)) (q (w 0x217c26a856a8017 0x25cc28f84f503a2 0x2c43985cf1176 0x19c434d80050716) (w 0x3c0018615009a 0x1a005c045004a 0x17400284d1026e 0x44005800d004a))))))) (q (q (q (q (w 0x1400481ba800f 0xe40038003196e 0x1c01a80448017 0x5a005c0310016) (w 0x82c03e40178632 0x18c1c1838703be 0xb7464d86f9074e 0x16400a8003002e)) (q (w 0x2a00bc00b0632 0xc64003802f003a 0x3400880170016 0x1aac369803e800f) (w 0x191400086508017 0x1d7c57a85810016 0xdc42e185ff18f6 0x24fc47488bb06d2))) (q (q (w 0x199c00385cf12e6 0xe2c026800317d2 0x62c01340018046 0x14ac1cc83a706d2) (w 0x22ec45585ff0a3e 0xe2c00082dd11d2 0x185434d8007000a 0x197c02686710006)) (q (w 0x1d8415a80128003 0xf43d181c7107a 0x25cc49f84f506ca 0x4414897b1046) (w 0x185434d8005103e 0x197c02686710006 0x10c3c44001801e 0x1892002c03b0012)))) (q (q (q (w 0x39ac45d839b07e2 0x2b742c18af50c86 0x173c3338db51466 0x360018007009a) (w 0x219c0ac8e3f0015 0xec002800901d6 0xdc46da800d03c6 0x2ecc49f836506d2)) (q (w 0x1a401185cf12e6 0x5402686670006 0x17401240098002 0x1b6c11181e3000a) (w 0x214434286e7003e 0xd941b48c9b156e 0x2416e861b0752 0xc0008319002a))) (w 0x3c0268671000e 0x110062 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h42 h44 h52 h58 h59 h63 h64 h78 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4031,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,(R u37 Z1873 37),(R u63 Z2823 63)⟩,⟨⟨Z175,Z4133,Z175,Z175⟩,(R u21 Z1077 21),(R u36 Z2029 36),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z497 78),(R u57 Z1251 57),Z2356,Z3639⟩,⟨(R u78 Z706 78),(R Z1548 u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨Z35,Z4052,Z35,Z35⟩,Z960,(R u101 Z1901 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z296 u69 69),Z4151,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),Z2154,Z3317⟩,⟨(R Z533 u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3706⟩,⟨Z766,(R u32 Z1620 32),(R (R Z2641 u113 113) u123 123),(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,Z995,Z1957,(R u57 Z2925 57)⟩,⟨Z391,(R u85 Z1171 85),(R Z2218 u105 105),Z3425⟩,⟨Z556,Z1430,(R Z2432 u127 127),Z3813⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1737 u42 42),(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4115 u42 42),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u101 Z1997 101),(R u122 Z3090 122)⟩,⟨(R Z429 u137 137),(R u32 Z1202 32),(R Z2275 u100 100),Z3506⟩,⟨Z613,(R u85 Z1487 85),Z2476,Z3902⟩,⟨(R u85 (R u65 Z868 65) 85),Z1791,Z2777,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4037,(R u1 Z16 1),(R u1 Z16 1)⟩,Z934,(R u37 Z1879 37),Z2839⟩,⟨⟨Z184,Z4137,Z184,Z184⟩,(R u21 Z1083 21),Z2046,(R u63 Z3227 63)⟩,⟨(R u78 Z502 78),Z1296,(R u78 Z2365 78),Z3661⟩,⟨(R u78 Z720 78),(R u32 Z1558 32),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3929 u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4057,(R u1 Z40 1),(R u1 Z40 1)⟩,Z970,(R u37 Z1907 37),Z2901⟩,⟨⟨Z334,Z4156,Z334,Z334⟩,(R u21 Z1143 21),Z2181,Z3322⟩,⟨Z541,Z1373,(R u63 Z2390 63),Z3749⟩,⟨Z770,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2646 u113 113) u123 123),(R (R Z3970 u15 15) u42 42)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z402,Z1189,Z2250,Z3443⟩,⟨Z565,(R Z1442 u96 96),Z2439,Z3821⟩,⟨Z808,(R Z1760 u100 100),(R u101 (R u85 Z2736 85) 101),Z3992⟩⟩,⟨⟨⟨Z149,(R Z4119 u42 42),Z149,Z149⟩,(R u21 Z1050 21),Z2009,(R u57 Z3111 57)⟩,⟨(R (R Z455 u89 89) u105 105),Z1218,(R u37 Z2287 37),Z3522⟩,⟨Z617,(R u32 Z1504 32),Z2483,Z3908⟩,⟨Z896,Z1811,Z2794,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u101 Z1889 101),(R Z2856 u127 127)⟩,⟨⟨(R u78 Z284 78),Z4142,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1106 85),Z2053,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z512,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3668⟩,⟨Z757,(R u63 Z1571 63),Z2610,Z3933⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4061,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,(R u37 Z1913 37),Z2906⟩,⟨⟨Z346,Z4162,Z346,Z346⟩,(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z545,(R (R Z1390 u89 89) u123 123),Z2409,Z3755⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),Z2678,(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1020,(R u37 Z1972 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z406,(R u32 Z1193 32),Z2256,Z3475⟩,⟨Z576,(R u21 Z1449 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u78 Z816 78),(R u36 Z1770 36),Z2765,Z3998⟩⟩,⟨⟨⟨Z155,Z4124,Z155,Z155⟩,(R u85 Z1060 85),(R u36 Z2018 36),Z3158⟩,⟨(R (R Z481 u14 14) u42 42),Z1227,(R u101 Z2317 101),Z3546⟩,⟨(R u78 Z647 78),(R u32 Z1515 32),Z2487,Z3912⟩,⟨Z900,(R u36 Z1819 36),Z2802,(R Z4023 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,Z955,(R u101 Z1894 101),Z2863⟩,⟨⟨(R u78 Z288 78),Z4146,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1128,(R Z2060 u100 100),Z3307⟩,⟨Z521,Z1341,(R u78 Z2374 78),Z3694⟩,⟨Z762,(R (R Z1603 u96 96) u127 127),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4082 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,Z988,(R u101 Z1935 101),Z2910⟩,⟨(R Z375 u136 136),(R u85 Z1167 85),Z2201,Z3415⟩,⟨Z550,Z1423,Z2417,Z3773⟩,⟨(R u32 Z794 32),Z1712,Z2691,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1033,(R u101 Z1986 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u1 Z415 1),Z1198,Z2268,Z3500⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2467,(R Z3897 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),Z2769,Z4004⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4128,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1068 85),(R u36 Z2024 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z489,(R u57 Z1239 57),Z2343,Z3598⟩,⟨Z660,(R u78 Z1536 78),Z2547,Z3916⟩,⟨Z906,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2812,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,Z923,(R u37 Z1874 37),(R u63 Z2824 63)⟩,⟨⟨Z178,Z4134,Z178,Z178⟩,(R u21 Z1078 21),(R u36 Z2030 36),(R Z3208 u125 125)⟩,⟨(R u78 Z498 78),Z1256,Z2358,Z3641⟩,⟨(R u78 Z714 78),Z1553,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4054 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4152,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u21 Z1140 21),Z2158,Z3318⟩,⟨(R Z534 u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2385 63),Z3742⟩,⟨Z767,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),(R Z3965 u15 15)⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,Z1001,Z1958,(R u57 Z2926 57)⟩,⟨Z392,Z1180,(R (R Z2219 u105 105) u123 123),Z3427⟩,⟨Z557,Z1434,(R Z2434 u127 127),Z3816⟩,⟨(R u78 Z804 78),Z1755,(R u37 (R u21 Z2716 21) 37),Z3986⟩⟩,⟨⟨⟨Z139,(R Z4116 u42 42),Z139,Z139⟩,Z1040,(R u101 Z1998 101),(R u122 Z3091 122)⟩,⟨(R u65 Z434 65),Z1205,Z2276,Z3517⟩,⟨Z614,(R (R Z1496 u89 89) u125 125),Z2478,Z3904⟩,⟨Z883,Z1808,Z2778,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4039 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u37 Z1882 37),Z2842⟩,⟨⟨(R Z190 u100 100),Z4138,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1085 21),Z2047,(R u63 Z3231 63)⟩,⟨(R u78 Z503 78),Z1305,Z2366,Z3663⟩,⟨(R u78 Z721 78),(R u63 (R u32 Z1560 32) 63),(R Z2590 u113 113),Z3930⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u37 Z1908 37),Z2902⟩,⟨⟨Z335,Z4157,Z335,Z335⟩,(R u21 Z1144 21),Z2183,Z3323⟩,⟨Z542,Z1375,(R u63 Z2394 63),Z3752⟩,⟨Z771,Z1659,Z2674,(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z403,(R u32 Z1190 32),Z2252,Z3447⟩,⟨Z566,(R Z1443 u96 96),Z2444,Z3823⟩,⟨Z810,(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),(R Z3995 u42 42)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4120 u42 42),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1052 21),Z2011,(R u57 Z3112 57)⟩,⟨Z459,Z1220,(R u37 Z2290 37),Z3524⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1507,Z2484,Z3909⟩,⟨Z897,(R Z1812 u100 100),Z2795,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u101 Z1890 101),(R Z2858 u127 127)⟩,⟨⟨Z285,Z4143,Z285,Z285⟩,(R u85 Z1110 85),Z2057,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z515,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3670⟩,⟨Z759,Z1591,Z2613,Z3934⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,Z983,(R u101 Z1932 101),Z2907⟩,⟨⟨(R Z349 u69 69),Z4163,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z546,(R (R Z1391 u89 89) u123 123),Z2412,Z3756⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),Z2680,(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,(R u37 Z1974 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u1 Z408 1),Z1195,Z2259,Z3488⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1452 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u78 Z818 78),(R u36 Z1771 36),Z2766,Z4000⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4125,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1062 85),Z2019,Z3166⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1229 u96 96),(R (R Z2325 u105 105) u125 125),Z3553⟩,⟨(R u78 Z648 78),Z1518,(R u57 Z2490 57),Z3913⟩,⟨Z901,(R u36 Z1822 36),Z2804,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R u101 Z1895 101),Z2869⟩,⟨⟨(R u78 Z290 78),Z4148,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1129,(R u57 Z2076 57),(R (R Z3312 u96 96) u127 127)⟩,⟨Z522,Z1352,(R u78 Z2375 78),Z3697⟩,⟨Z763,(R u32 Z1608 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,(R u101 Z1938 101),Z2911⟩,⟨(R Z379 u136 136),(R u85 Z1168 85),Z2205,Z3417⟩,⟨Z551,Z1424,Z2421,Z3774⟩,⟨Z795,(R u36 Z1724 36),(R Z2697 u100 100),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1035,(R u101 Z1987 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u1 Z417 1),(R u32 Z1199 32),(R Z2270 u100 100),Z3501⟩,⟨Z606,(R Z1470 u157 157),Z2469,Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2770,Z4007⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4129,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1073 85),Z2025,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z491 78),(R u57 Z1242 57),(R Z2350 u42 42),Z3613⟩,⟨(R Z670 u69 69),(R u78 Z1543 78),Z2548,(R Z3919 u15 15)⟩,⟨Z908,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2813,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R u1 Z9 1),(R u1 Z9 1)⟩,Z925,(R u37 Z1875 37),Z2829⟩,⟨⟨Z179,Z4135,Z179,Z179⟩,(R u21 Z1080 21),Z2035,(R u63 Z3225 63)⟩,⟨Z499,Z1288,(R u78 Z2359 78),Z3645⟩,⟨(R u78 Z718 78),(R u32 Z1554 32),(R (R Z2564 u52 52) u178 178),Z3926⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,Z1905,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4154,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1141 21),(R Z2165 u105 105),Z3319⟩,⟨(R Z538 u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2387,Z3746⟩,⟨Z768,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2643 u113 113),(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4088,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨Z400,Z1182,(R (R Z2220 u105 105) u123 123),Z3428⟩,⟨Z558,Z1436,Z2435,Z3817⟩,⟨(R u78 Z805 78),Z1756,(R u37 (R u21 Z2719 21) 37),Z3989⟩⟩,⟨⟨⟨Z141,(R Z4117 u42 42),Z141,Z141⟩,(R u21 Z1044 21),(R u101 Z1999 101),(R Z3103 u123 123)⟩,⟨(R u65 Z437 65),Z1214,(R u37 Z2278 37),Z3519⟩,⟨Z615,Z1500,Z2481,Z3905⟩,⟨Z894,Z1809,Z2790,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R u37 Z1885 37),Z2851⟩,⟨⟨(R Z191 u100 100),Z4139,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1103 85),Z2051,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z504 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3665⟩,⟨(R u78 Z722 78),(R u63 (R u32 Z1562 32) 63),Z2594,Z3931⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u37 Z1910 37),Z2903⟩,⟨⟨Z343,Z4158,Z343,Z343⟩,(R Z1154 u151 151),Z2185,Z3325⟩,⟨Z543,(R Z1388 u89 89),(R u63 Z2399 63),Z3753⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),Z2675,(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u37 Z1970 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z404,(R u32 Z1191 32),Z2253,Z3470⟩,⟨Z567,(R Z1446 u96 96),Z2450,Z3824⟩,⟨Z812,(R Z1762 u100 100),Z2753,(R Z3996 u42 42)⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4121 u42 42),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1057 21),(R u36 Z2016 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z462,Z1221,(R u37 Z2291 37),Z3525⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1511 32),Z2485,Z3910⟩,⟨Z898,(R Z1813 u100 100),Z2797,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u101 Z1891 101),Z2859⟩,⟨⟨Z286,Z4144,Z286,Z286⟩,(R u85 Z1111 85),(R Z2058 u100 100),Z3302⟩,⟨Z516,(R u122 Z1327 122),(R u78 Z2371 78),Z3689⟩,⟨Z760,Z1596,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,Z984,(R u101 Z1933 101),Z2908⟩,⟨⟨(R Z352 u69 69),Z4165,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨Z547,(R (R Z1393 u89 89) u123 123),Z2413,Z3757⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),Z2682,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1024,(R Z1983 u167 167),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u1 Z411 1),(R u32 Z1196 32),Z2262,Z3491⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1456 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨Z821,(R u36 Z1773 36),Z2767,Z4001⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4126,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1064 85),(R u36 Z2022 36),Z3167⟩,⟨(R u78 Z486 78),(R Z1230 u96 96),Z2329,Z3557⟩,⟨(R u78 Z650 78),(R Z1525 u14 14),Z2511,Z3914⟩,⟨Z903,(R u36 Z1825 36),Z2806,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,(R u101 Z1896 101),Z2875⟩,⟨⟨(R u78 Z291 78),Z4149,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R (R Z3313 u96 96) u127 127)⟩,⟨Z528,Z1355,Z2376,Z3701⟩,⟨Z764,(R u32 Z1609 32),Z2630,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨Z383,(R u85 Z1169 85),Z2214,Z3420⟩,⟨Z554,Z1428,Z2426,Z3810⟩,⟨(R u32 Z796 32),(R u36 Z1725 36),(R Z2699 u100 100),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u101 Z1995 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u1 Z420 1),(R u32 Z1200 32),(R Z2273 u100 100),Z3503⟩,⟨Z609,(R u85 Z1475 85),Z2472,Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),Z1784,Z2771,Z4008⟩⟩,⟨⟨⟨Z172,Z4130,Z172,Z172⟩,(R u85 (R Z1075 u69 69) 85),Z2026,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R u57 Z1245 57),(R (R Z2351 u14 14) u42 42),Z3632⟩,⟨(R u78 Z702 78),(R u78 Z1545 78),Z2551,Z3921⟩,⟨Z920,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u63 Z2814 63),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4036,(R u1 Z11 1),(R u1 Z11 1)⟩,Z926,(R u37 Z1876 37),Z2838⟩,⟨⟨Z181,Z4136,Z181,Z181⟩,(R u21 Z1081 21),Z2045,(R u63 Z3226 63)⟩,⟨Z500,Z1293,(R u78 Z2362 78),Z3649⟩,⟨(R u78 Z719 78),(R u63 (R u32 Z1557 32) 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3927⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1906 37),Z2888⟩,⟨⟨Z331,Z4155,Z331,Z331⟩,(R u21 Z1142 21),Z2170,Z3321⟩,⟨Z539,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2388 63),Z3747⟩,⟨Z769,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨Z401,(R u32 Z1187 32),(R (R Z2222 u105 105) u123 123),Z3430⟩,⟨Z560,Z1440,Z2437,Z3820⟩,⟨(R u78 Z807 78),Z1758,(R u37 (R u21 Z2720 21) 37),Z3991⟩⟩,⟨⟨⟨Z147,(R Z4118 u42 42),Z147,Z147⟩,(R u21 Z1046 21),(R u101 Z2000 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z443 65),Z1215,(R u37 Z2281 37),Z3521⟩,⟨Z616,(R u32 Z1501 32),Z2482,(R Z3907 u42 42)⟩,⟨Z895,Z1810,Z2793,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u37 (R Z1888 u5 5) 37),(R Z2853 u127 127)⟩,⟨⟨Z247,Z4141,Z247,Z247⟩,(R u85 Z1104 85),Z2052,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z509,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3666⟩,⟨(R u78 Z723 78),(R u63 Z1566 63),Z2607,Z3932⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R u37 Z1911 37),Z2904⟩,⟨⟨Z344,Z4159,Z344,Z344⟩,(R u85 Z1156 85),Z2188,Z3326⟩,⟨Z544,(R (R Z1389 u89 89) u123 123),(R Z2404 u15 15),Z3754⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),Z2677,(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1017,(R u37 Z1971 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z405,Z1192,Z2255,Z3473⟩,⟨Z570,Z1447,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u78 Z814 78),Z1765,Z2764,Z3997⟩⟩,⟨⟨⟨Z152,(R Z4122 u42 42),Z152,Z152⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2017 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z473,Z1224,(R u101 Z2304 101),Z3545⟩,⟨(R u78 Z645 78),(R u32 Z1513 32),Z2486,Z3911⟩,⟨Z899,(R Z1814 u100 100),Z2799,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,(R u101 Z1892 101),Z2862⟩,⟨⟨(R u78 Z287 78),Z4145,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1112 85),(R Z2059 u100 100),Z3304⟩,⟨Z520,(R Z1335 u89 89),(R u78 Z2373 78),Z3691⟩,⟨Z761,(R (R Z1601 u96 96) u127 127),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4081 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,Z985,(R u101 Z1934 101),Z2909⟩,⟨Z353,(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨Z548,Z1422,Z2415,Z3769⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),Z2686,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4097,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1028,(R u101 Z1985 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u1 Z414 1),(R u32 Z1197 32),Z2265,Z3495⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2466,Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),Z2768,Z4002⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4127,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1066 85),(R u36 Z2023 36),Z3178⟩,⟨Z488,(R Z1232 u96 96),Z2332,Z3559⟩,⟨Z656,(R u78 Z1532 78),Z2541,Z3915⟩,⟨Z904,(R u36 Z1831 36),(R u63 Z2811 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z959,(R u101 Z1898 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z293 78),Z4150,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1131 21),(R Z2086 u42 42),(R (R Z3315 u96 96) u127 127)⟩,⟨Z532,Z1358,Z2382,Z3703⟩,⟨Z765,(R u32 Z1614 32),Z2639,(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨Z385,(R u85 Z1170 85),(R (R Z2217 u105 105) u123 123),Z3424⟩,⟨Z555,Z1429,(R Z2429 u127 127),Z3811⟩,⟨(R u32 Z797 32),(R u36 Z1728 36),Z2700,Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4114 u42 42),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u101 Z1996 101),Z3052⟩,⟨(R u1 Z421 1),Z1201,(R Z2274 u100 100),Z3505⟩,⟨Z612,(R u85 Z1481 85),Z2475,Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,Z2776,Z4009⟩⟩,⟨⟨⟨Z173,Z4131,Z173,Z173⟩,Z1076,(R u36 Z2028 36),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u78 Z496 78),(R u57 Z1248 57),(R (R Z2354 u14 14) u42 42),Z3635⟩,⟨(R u78 Z705 78),(R u78 Z1546 78),Z2560,Z3922⟩,⟨Z921,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 Z2815 63),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
