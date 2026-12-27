import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2751910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 16040714383) (lf 811059)) (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 97318457409680) (lf 15101272277) (lf 141304224751841)) (node (lf 14429642899) (lf 103915996946589) (lf 1843423) (lf 3506487)) (node (lf 303139) (lf 14564253833) (lf 1908841) (lf 3260781))) (node (node (node (lf 872488965) (lf 16644333688) (lf 872488965) (lf 872488965)) (lf 1053944579064430754) (lf 5839167571) (lf 16712130775)) (node (node (lf 10035389090457605750792) (lf 16913268832) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1387141674136125460) (lf 14967070875) (lf 3211529)) (node (lf 14698373275) (lf 21475344444) (lf 9445746397716005191840) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 876621) (lf 15638257833) (lf 3506547))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 1121531562716496056)) (node (lf 10134659219) (lf 20804255794) (lf 123709890977949) (lf 3490073)) (node (lf 121508719730843) (lf 11953868503918561476612) (lf 13134568224772871192612) (lf 3473749)) (node (lf 56628003282983) (lf 1679437) (lf 7315693645) (lf 10939924496))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 188022327492678) (lf 1153060609606779068)) (node (lf 3557007381) (lf 12685107355) (lf 9298167940976811344028) (lf 3424553)) (node (lf 12819112087) (lf 12027736546106338197510) (lf 13208364209916567371846) (lf 3408225)) (node (lf 26940786647049) (lf 15906480269) (lf 16040911055) (lf 92369446043676)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 6510223437) (lf 2023651)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 1117015867454570708) (lf 3195139)) (node (lf 2293780) (lf 851282596235411612) (lf 14967038159) (lf 3326269)) (node (lf 1351843) (lf 14564237449) (lf 8121032807) (lf 3285391))) (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 5839151123) (lf 2039929)) (node (node (lf 114909770817677) (lf 136354743648356) (lf 114909770817677) (lf 114909770817677)) (lf 101716973740181) (lf 1810525) (lf 3293453)) (node (lf 51129237020685) (lf 1597507) (lf 1859683) (lf 3293511)) (node (lf 125905692598437) (lf 745539) (lf 16712016041) (lf 3424633))) (node (node (node (lf 4764852231) (lf 125356405981236) (lf 4764852231) (lf 4764852231)) (lf 7449485359) (lf 121510330785941) (lf 2072827)) (node (lf 10403111059) (lf 136901614280873) (lf 123709890928845) (lf 3522845)) (node (lf 121506572181645) (lf 13758931077) (lf 130307766132933) (lf 3408215)) (node (lf 6912598055) (lf 6241755205) (lf 139104127590605) (lf 13087408144))) (node (node (node (lf 2751602697) (lf 876611) (lf 2751602697) (lf 2751602697)) (lf 3288719377) (lf 119311441649815) (lf 17249001711)) (node (lf 5704687637) (lf 16845856923) (lf 53332690034775) (lf 3195179)) (node (lf 14966513807) (lf 15503909063) (lf 128108608413863) (lf 3514795)) (node (lf 10920940892388331929608) (lf 6376005711) (lf 1076488969238724782) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 15101206735) (lf 2056403)) (node (node (lf 11745239183) (lf 15772336214) (lf 11745239183) (lf 11745239183)) (lf 12148170899) (lf 8255152219) (lf 3293443)) (node (lf 1269787) (lf 1564735) (lf 1843297) (lf 3440961)) (node (lf 1351717) (lf 15638143113) (lf 7047258153) (lf 3408241))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 14698602707) (lf 25233924200)) (node (node (lf 7674566190327676371080) (lf 136354877866086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973625493) (lf 53332555767885) (lf 3457297)) (node (lf 10478164998020038606868) (lf 811075) (lf 1876069) (lf 3244363)) (node (lf 99517413499013) (lf 1679555) (lf 909419) (lf 3539321))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 990910679573217476) (lf 2056379)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 123709890863261) (lf 3326245)) (node (lf 8117414157133615939732) (lf 117111747289221) (lf 1062977070778040484) (lf 3277149)) (node (lf 127005338443943) (lf 14027432133) (lf 1135037413930598604) (lf 125353990062096))) (node (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (lf 401453) (lf 9076770979996205891734) (lf 1153058960071049406)) (node (lf 117108525670547) (lf 4094124061) (lf 123710025195735) (lf 3326251)) (node (lf 999903581619568782) (lf 127007486173319) (lf 131407143297191) (lf 3457381)) (node (lf 128104984289447) (lf 7449862223) (lf 7315529777) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 1925155) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 14027432081) (lf 1728691)) (node (node (lf 927837190414786694) (lf 126458870415456) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661834773) (lf 14967087323) (lf 3514795)) (node (lf 14698127515) (lf 1564847) (lf 193520556802128) (lf 3547567)) (node (lf 55528894308389) (lf 1044953874094915720) (lf 15638257893) (lf 3506545))) (node (node (node (lf 13221601413) (lf 15771959336) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 1744981) (lf 141303956054201)) (node (node (lf 7674638256168252833928) (lf 2064491) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846776247694688404) (lf 12839366271999406604316) (lf 3375385)) (node (lf 86322065875085) (lf 1859779) (lf 13134568226422340206660) (lf 3178833)) (node (lf 8412490009117514285188) (lf 1794255) (lf 1958123) (lf 3416479))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 990910679573102740) (lf 141304224653501)) (node (lf 5704425491) (lf 4228341787) (lf 139103053717661) (lf 3309863)) (node (lf 10805797015) (lf 1630279) (lf 1892455) (lf 3293535)) (node (lf 1035923583015338118) (lf 14832738501) (lf 7449927759) (lf 136349106503696))) (node (node (node (lf 756683911430455428) (lf 117661971955796) (lf 756683911430455428) (lf 756683911430455428)) (lf 401425) (lf 136903762043093) (lf 1126035162746568894)) (node (lf 117110136348821) (lf 11658617006051033448476) (lf 15101321431) (lf 3522869)) (node (lf 15100813469) (lf 13356277897) (lf 8781695141208057757862) (lf 3424615)) (node (lf 101716168319113) (lf 14966972615) (lf 1657385143260282928) (lf 16912711708))))) (node (node (node (node (node (lf 155653) (lf 548899) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 95118293049477) (lf 15772319828) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 136904298930389) (lf 141304157634784)) (node (lf 14429642887) (lf 139100905971885) (lf 14967070935) (lf 3522871)) (node (lf 319523) (lf 15637995657) (lf 7047274597) (lf 3309933))) (node (node (node (lf 1409359877) (lf 2064419) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 6107603027) (lf 2023655)) (node (node (lf 10035389090457605734408) (lf 126459138850916) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1387137825643986964) (lf 14698569883) (lf 3227913)) (node (lf 981886983818403986) (lf 175926021685296) (lf 9445746397716005126304) (lf 3211591)) (node (lf 88255274378863047984037892) (lf 647235) (lf 16712016101) (lf 3252619))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 1531274456545656852) (lf 1153058409375531192)) (node (lf 10403094675) (lf 20804157478) (lf 139103053766869) (lf 3522841)) (node (lf 103914654638229) (lf 11953940561512599404548) (lf 13134568226422339960868) (lf 3490133)) (node (lf 2751782919) (lf 5436448837) (lf 7315693613) (lf 92368640737296))) (node (node (node (lf 1140924423) (lf 15302418532) (lf 1140924423) (lf 1140924423)) (lf 8781505959783715618958) (lf 188022797295686) (lf 1139548160517701820)) (node (lf 5704491029) (lf 16845873339) (lf 9298167940976811278492) (lf 3457321)) (node (lf 12819062935) (lf 14430101703) (lf 13208364209916567371814) (lf 3440993)) (node (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 16040911023) (lf 98966515908636)))) (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (lf 385069) (lf 5436448785) (lf 2023635)) (node (node (lf 1216014783430647814) (lf 125358687682646) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 483379) (lf 1794139) (lf 3227907)) (node (lf 18790645768) (lf 1135011022429913244) (lf 14967038159) (lf 3350935)) (node (lf 1368227) (lf 15638143185) (lf 7047274537) (lf 3309935))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 14430150867) (lf 25233924200)) (node (node (lf 114910844559501) (lf 16913301604) (lf 114910844559501) (lf 114910844559501)) (lf 99517816152213) (lf 53332555817045) (lf 3326221)) (node (lf 51131384569877) (lf 565315) (lf 6913040483) (lf 3342663)) (node (lf 99517145063557) (lf 876635) (lf 1117020816129425576) (lf 3449251))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 117112149942421) (lf 16980599003)) (node (lf 12013723795) (lf 12416614568) (lf 139103322218709) (lf 3178789)) (node (lf 121508719730829) (lf 15369674949) (lf 130307766132901) (lf 3473751)) (node (lf 6912532487) (lf 7315497029) (lf 139104127590573) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 1925187) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 401455) (lf 9076798002144061571270) (lf 17248936159)) (node (lf 46732801187861) (lf 9224227824150620029082) (lf 53332690001999) (lf 3244331)) (node (lf 855771900466610318) (lf 14430036103) (lf 131407143526599) (lf 3539297)) (node (lf 10920940892388331913224) (lf 7449747535) (lf 7449976913) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 15301640227) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 14027448465) (lf 2056371)) (node (node (lf 13892722831) (lf 136353804124246) (lf 13892722831) (lf 13892722831)) (lf 12550824083) (lf 6376087635) (lf 3326211)) (node (lf 1270064576834273307) (lf 516155) (lf 53332690051153) (lf 3473729)) (node (lf 29140078370853) (lf 1044953874766020804) (lf 66527500738601) (lf 3441009))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 14430134419) (lf 25233924200)) (node (node (lf 7674638247921714299016) (lf 16913317990) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846777897163571364) (lf 53332555767837) (lf 3522833)) (node (lf 10478164998020038606860) (lf 1614019) (lf 59930162520133) (lf 3260747)) (node (lf 125906229502117) (lf 1794253) (lf 876643) (lf 3187075))) (node (node (node (lf 13355786375) (lf 16912908340) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 990910679573217428) (lf 16846119099)) (node (lf 1220629) (lf 4094124083) (lf 139103322218653) (lf 3162407)) (node (lf 8117414157133615939724) (lf 125907840311429) (lf 1044961022799544484) (lf 3162463)) (node (lf 127004935774343) (lf 14832771277) (lf 1067481769849749676) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 16644595832) (lf 9731907717) (lf 9731907717)) (lf 3288670225) (lf 9076798002144061472918) (lf 1153058960070918334)) (node (lf 117110136283283) (lf 4094074925) (lf 15101321435) (lf 3375413)) (node (lf 999903581619536014) (lf 127008023044231) (lf 135805189808295) (lf 3539301)) (node (lf 101716168335497) (lf 14027448519) (lf 7047094321) (lf 10469859356)))) (node (node (node (node (lf 1597587) (lf 1335403) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 15101206673) (lf 1126035161941164210)) (node (node (lf 1187857) (lf 15033262176) (lf 1187857) (lf 1187857)) (lf 29140480991253) (lf 14832853203) (lf 3547567)) (node (lf 120407060603027) (lf 4228358193) (lf 123710025212121) (lf 3178821)) (node (lf 55528088969221) (lf 1044953874766020744) (lf 128108608659625) (lf 3539313))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 12684992653) (lf 51132995510293) (lf 1153058410315186392)) (node (node (lf 1204243) (lf 2064619) (lf 1204243) (lf 1204243)) (lf 846777897163456660) (lf 12839352759550854397980) (lf 3408153)) (node (lf 121506572230805) (lf 1613893) (lf 13134568226422340206628) (lf 3342673)) (node (lf 8412526040113556504708) (lf 1794243) (lf 1925347) (lf 3383707))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 1761367) (lf 139104127525053)) (node (lf 46731190509587) (lf 8254906427) (lf 139103053652125) (lf 3326247)) (node (lf 10805797007) (lf 56630687948871) (lf 57731273252903) (lf 3318163)) (node (lf 1384489) (lf 15906480325) (lf 7449927727) (lf 16912613392))) (node (node (node (lf 9887797121270329483268) (lf 123159530176596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524493969) (lf 15101272279) (lf 17249050873)) (node (lf 117110136283269) (lf 103916399665309) (lf 15101321431) (lf 3359031)) (node (lf 15100813457) (lf 14564335815) (lf 9076843046387410583718) (lf 3457383)) (node (lf 128105521160357) (lf 16040714439) (lf 1657385142991847472) (lf 11274616867))))) (node (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 1712209) (lf 1666398938913718322)) (node (node (lf 112710479093893) (lf 136353669906516) (lf 112710479093893) (lf 112710479093893)) (lf 434227) (lf 16711885013) (lf 3162371)) (node (lf 117657878806662) (lf 139100905971869) (lf 14967070935) (lf 3178813)) (node (lf 417827) (lf 14564335813) (lf 66527500755045) (lf 3342701))) (node (node (node (lf 2483101701) (lf 2064547) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 5704933395) (lf 2023639)) (node (node (lf 114908697059469) (lf 15301697636) (lf 114908697059469) (lf 114908697059469)) (lf 1387141674136010772) (lf 16846119067) (lf 3326217)) (node (lf 1286173) (lf 21475344432) (lf 9445746397715736690848) (lf 3227975)) (node (lf 88255274414894044026257412) (lf 745551) (lf 136904835899561) (lf 3375481))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 119311307530389) (lf 2056315)) (node (lf 12013707411) (lf 20804255782) (lf 121510733455517) (lf 3162395)) (node (lf 121506840682645) (lf 14295867589) (lf 130307766132963) (lf 3539285)) (node (lf 6912548903) (lf 6241787981) (lf 7315497005) (lf 98965710602256))) (node (node (node (lf 2751537159) (lf 15435874371) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 1540282755446358086) (lf 1153060608667254972)) (node (lf 3556941829) (lf 12819325107) (lf 9298167940976408625308) (lf 3522857)) (node (lf 12819062927) (lf 15503843527) (lf 13208337187768711561254) (lf 3473761)) (node (lf 10920940892388331929636) (lf 1695823) (lf 131407143362735) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 14362001443) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 6510223377) (lf 2023603)) (node (node (lf 9731956871) (lf 126458199326806) (lf 9731956871) (lf 9731956871)) (lf 417811) (lf 6376104027) (lf 3252619)) (node (lf 2293768) (lf 1135011022429847708) (lf 1827031) (lf 3375425)) (node (lf 1466531) (lf 14564335753) (lf 66527500754985) (lf 3342703))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 14698586323) (lf 25233924200)) (node (node (lf 114910844690577) (lf 15435915366) (lf 114910844690577) (lf 114910844690577)) (lf 103916265447589) (lf 53332555816989) (lf 3293455)) (node (lf 51131384569869) (lf 581699) (lf 15504023779) (lf 3162443)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 1925227) (lf 3473785))) (node (node (node (lf 9597689991) (lf 12080472116) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 121510599237781) (lf 16980598971)) (node (lf 12013756563) (lf 16644513972) (lf 123709890928797) (lf 3227941)) (node (lf 6936696433977169445004) (lf 14295801989) (lf 130307497435301) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 130307497500845) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 3288703017) (lf 8191327264458147414166) (lf 17248936127)) (node (lf 83418980840616371454885892) (lf 1548349) (lf 1576312652513886286) (lf 3260715)) (node (lf 999887088542466190) (lf 15503777927) (lf 131407143526567) (lf 3375461)) (node (lf 101716168335525) (lf 6375989319) (lf 7449976881) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 123709085573265) (lf 1859795)) (node (node (lf 11745222791) (lf 16913186902) (lf 11745222791) (lf 11745222791)) (lf 837768498751226002) (lf 8255168603) (lf 3350935)) (node (lf 10537361555) (lf 516143) (lf 193520556818524) (lf 3506497)) (node (lf 55528357437477) (lf 972891882010476680) (lf 8121032745) (lf 3457393))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 12684992677) (lf 14698569875) (lf 136905775325369)) (node (node (lf 7674638256168252850316) (lf 16643981419) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163571348) (lf 53332555702301) (lf 3391763)) (node (lf 88521223397525) (lf 1630403) (lf 59930430971941) (lf 3293515)) (node (lf 125906229436549) (lf 1925325) (lf 1007723) (lf 3219847))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 972894631594852500) (lf 139105067180221)) (node (lf 1946329107) (lf 8254890043) (lf 139103053717709) (lf 3211559)) (node (lf 8117414155484147122316) (lf 125908377182341) (lf 1062975421309026468) (lf 3211615)) (node (lf 127005338427527) (lf 15906513101) (lf 1135037413930401964) (lf 9664552976))) (node (node (node (lf 11342520453) (lf 2064451) (lf 11342520453) (lf 11342520453)) (lf 401449) (lf 9076798001593970114710) (lf 1153058959534047422)) (node (lf 99516339626117) (lf 4094074909) (lf 15101321435) (lf 3391797)) (node (lf 999903581216882830) (lf 14027382981) (lf 9076870068535266394310) (lf 3359079)) (node (lf 101716705222821) (lf 14966989007) (lf 1657385143260479568) (lf 15771861020)))) (node (node (node (node (lf 873787397950718084) (lf 1925283) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 1008921229322190992) (lf 2040055)) (node (node (lf 44533509398537) (lf 15772418144) (lf 44533509398537) (lf 44533509398537)) (lf 33538661720085) (lf 16846135515) (lf 3383707)) (node (lf 120409073885339) (lf 175926021685296) (lf 9445746397716005191888) (lf 3227973)) (node (lf 55528894341157) (lf 1044953874766004360) (lf 16712016103) (lf 3359091))) (node (node (node (lf 13221666949) (lf 16912810024) (lf 13221666949) (lf 13221666949)) (lf 15906349229) (lf 1531274456545771588) (lf 1153058410315186360)) (node (node (lf 3422724115) (lf 16913465464) (lf 3422724115) (lf 3422724115)) (lf 4228276263) (lf 123709890978005) (lf 3424537)) (node (lf 103914386186381) (lf 55531042086981) (lf 107598382910851810972958756) (lf 3375445)) (node (lf 1368103) (lf 1925339) (lf 2056427) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 1540282755446358086) (lf 1153060609606910172)) (node (lf 46732801122323) (lf 12819341499) (lf 9298167940976811344076) (lf 3375401)) (node (lf 12819112091) (lf 56630687883271) (lf 56631493189671) (lf 3342687)) (node (lf 22542605918217) (lf 13758931085) (lf 7449731119) (lf 10469269532))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 136904298930391) (lf 17249050849)) (node (lf 810733704834072708) (lf 139100906021045) (lf 15101321423) (lf 3408183)) (node (lf 123156108116112) (lf 15638077639) (lf 9076870068535266164902) (lf 3506535)) (node (lf 101716705222793) (lf 13893165199) (lf 1657384043480219696) (lf 11275624488))))) (node (node (node (node (node (lf 548883) (lf 1597603) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 6510223439) (lf 2056439)) (node (node (lf 112711552966797) (lf 16913170516) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 16711950553) (lf 3187075)) (node (lf 18790645768) (lf 139100905906333) (lf 1827035) (lf 3277117)) (node (lf 811043) (lf 15638143173) (lf 57731273498665) (lf 3260783))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 6107619411) (lf 16577781975)) (node (node (lf 114908697043081) (lf 15772450916) (lf 114908697043081) (lf 114908697043081)) (lf 103916265447603) (lf 9224371956933029675162) (lf 3178765)) (node (lf 33537050976269) (lf 21475328048) (lf 9445746396616225063072) (lf 3260743)) (node (lf 99517413531813) (lf 876623) (lf 15638241449) (lf 3408249))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 121510330785989) (lf 1702428286225432634)) (node (lf 14161191059) (lf 170428463464486) (lf 139103053766813) (lf 3293467)) (node (lf 103914386137229) (lf 15369609413) (lf 130307497681061) (lf 3359063)) (node (lf 56627600613383) (lf 7315529805) (lf 13429720636300764741676) (lf 9664225296))) (node (node (node (lf 2751537157) (lf 15436636262) (lf 2751537157) (lf 2751537157)) (lf 3288719401) (lf 122610110881991) (lf 17249034479)) (node (lf 5704425477) (lf 12550824091) (lf 1826911) (lf 3162411)) (node (lf 12819030159) (lf 13893165191) (lf 13208364209916567142438) (lf 3490145)) (node (lf 10920940888539839889416) (lf 5436465223) (lf 16040714415) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 113809185431687) (lf 14362173526) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 6241869907) (lf 3260675)) (node (lf 18790645768) (lf 1135011022027194524) (lf 1827023) (lf 3408193)) (node (lf 1859747) (lf 15638077577) (lf 8121032805) (lf 3375473))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 14295916691) (lf 3080313)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103916265447573) (lf 51133398294557) (lf 3326223)) (node (lf 10478020865789331144716) (lf 680003) (lf 8634112179769926238370) (lf 3195211)) (node (lf 125905424130181) (lf 1695949) (lf 893035) (lf 3506553))) (node (node (node (lf 10134560903) (lf 15772057652) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 121510330671253) (lf 2056411)) (node (lf 14161240211) (lf 16644513960) (lf 139103322218701) (lf 3309861)) (node (lf 8117288054694580748428) (lf 15369543813) (lf 1062977070778040516) (lf 3539287)) (node (lf 96218610196615) (lf 6241755149) (lf 139104127393965) (lf 123154966773776))) (node (node (node (lf 9731907719) (lf 1925315) (lf 9731907719) (lf 9731907719)) (lf 3288702993) (lf 9076798002144061571222) (lf 1153058960071049438)) (node (lf 99516339626131) (lf 4094124085) (lf 1576312102422495310) (lf 3309867)) (node (lf 999903581619568790) (lf 127008023109831) (lf 127008828350631) (lf 3391845)) (node (lf 101716705222823) (lf 7449731143) (lf 7449747505) (lf 125354795368476)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 15101206733) (lf 1859763)) (node (node (lf 13892968591) (lf 125359358771296) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 6376087579) (lf 3416479)) (node (lf 12550643867) (lf 1564859) (lf 193520556818512) (lf 3522881)) (node (lf 29139809902597) (lf 1044949476048404616) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 11074117765) (lf 11275165736) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 8043744303020015894674) (lf 141303956185273)) (node (node (lf 7674638256168252850312) (lf 16644923512) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 828761849185206420) (lf 51132995575837) (lf 3277077)) (node (lf 88521223397517) (lf 1728707) (lf 59930162274341) (lf 3342667)) (node (lf 6641602578041397330052) (lf 1695939) (lf 1941739) (lf 3309947))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 990909030104334484) (lf 141304224653533)) (node (lf 3556941843) (lf 4228341811) (lf 121510330736797) (lf 3227943)) (node (lf 8117414157133615890572) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3277151)) (node (lf 783718705347707014) (lf 14027432077) (lf 1957999) (lf 15771762704))) (node (node (node (lf 11342585993) (lf 2064579) (lf 11342585993) (lf 11342585993)) (lf 3288670225) (lf 14564384981) (lf 1153056760510791870)) (node (lf 117108525670533) (lf 4094009373) (lf 123710025162959) (lf 3506485)) (node (lf 10805813393) (lf 14564253893) (lf 9076870068535266394278) (lf 3408231)) (node (lf 128104984289445) (lf 16040730831) (lf 1657385143260479536) (lf 136349911810076)))) (node (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 1728595) (lf 16712130791)) (node (node (lf 10035389090457605750796) (lf 136354475212896) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1387141674136125476) (lf 14832853147) (lf 3178761)) (node (lf 14698111123) (lf 175926021685296) (lf 8302034753247350751392) (lf 3293509)) (node (lf 55528894275589) (lf 745549) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 1531274456545771540) (lf 1153058410315055288)) (node (lf 10109185075051814354963) (lf 170428463464486) (lf 139103322218715) (lf 3473689)) (node (lf 121506572230797) (lf 55531042021381) (lf 13134550210374361710628) (lf 3391829)) (node (lf 3154452519) (lf 1053962173398220994) (lf 1941613) (lf 9663963152))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 188022797295698) (lf 1153060609606910140)) (node (lf 1946329093) (lf 12685107379) (lf 8265136760400524181660) (lf 3408169)) (node (lf 14966595739) (lf 12027664488512300269574) (lf 61029808136231) (lf 3375457)) (node (lf 57727112241161) (lf 15906611405) (lf 13503516619794991923246) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 97318457409704) (lf 16711885015) (lf 17249018081)) (node (lf 954848892909928580) (lf 139100906021021) (lf 15101321423) (lf 3473719)) (node (lf 1335331) (lf 15638143175) (lf 9076870067985174806694) (lf 3539303)) (node (lf 128105521225897) (lf 16040845519) (lf 811091) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1172323c5b50c8d 0x1fda45fc35b09d6 0xbb417a866309b2 0x230e3d587629183) (w 0xc0415d48c58d7a 0xaea463c0f50362 0x117a464c0f50356 0x8dc0a648cb8842)) (q (w 0x16841cb48cd846a 0x1dbe3dc876e919f 0x1ae434e874708c5 0xf761ee808891a3) (w 0x234e14280e90541 0x189446ac50908d5 0x23663dd874691af 0x236e2b286010585))) (q (q (w 0x1ae446ec7bb0df5 0xa1408482c111bf 0x22471c0e911c3 0x262472c06500ce) (w 0x1844337409984c2 0x236435c48e78c16 0x13fc27a83be91d3 0x23b6301845e91d7)) (q (w 0x114c01e80f10039 0x184422948ef88a2 0xa1416048f18cba 0x23d6324865c91e7) (w 0xad247bc62508dd 0x11ca47cc2b903f2 0xd8c236c46d0c16 0xd3422a48fb89ee)))) (q (q (q (w 0xa8247fc0fb11fb 0x180c480c2f501c2 0x241633d88f49207 0x1582483c2c90c81) (w 0x121442149098a56 0x16a4321490b90a2 0x1d1c3dd873c921b 0x24463dc870e921f)) (q (w 0x1e02489c7b50e5d 0x192433047818f12 0x245e3dd875e922b 0x1e7634e879d0c09) (w 0x19f432483030cc1 0x246e33d863a9233 0x227c48ec61f0b3a 0x17ea48fc8991142))) (q (q (w 0x1e5c3a549218b12 0x237437949238ef6 0x249e3dc873e924b 0x245c3a349298ec2) (w 0x24b61b4857a9257 0x1c54497c7690ecd 0x1bd2499c5171263 0xda423849119222)) (q (w 0x24de1a28450926b 0x11ca49cc6490cbd 0x11ce312850d06d6 0x69c0d688a70441) (w 0xdac236493b8312 0x24fe33e8914927b 0xad24a0c8dd0e19 0xd1422c49438c1a))))) (q (q (q (q (w 0x251e1f08662928b 0x198a4a4c2850545 0x1eba4a5c4a90b7e 0x1d9e3b3862f0d32) (w 0xeb4377875b0e69 0xa4415a494d841a 0x724a8c0f3129f 0xdac00e495381e6)) (q (w 0x83434a86f092ab 0x1bd43dc87a68de3 0x25244acc62f12af 0x2576300853e92b7) (w 0x114a4afc3050cc1 0x135c1df496189b2 0xf441cd4963898a 0x1ee437a49658732))) (q (q (w 0x2084439801c92cf 0x25a63b486f690e7 0xdac238496b8e86 0x135c078845892db) (w 0x2444193496f868a 0xae430c845692e3 0x25d60d6834b12e7 0x11023a1c7690e85)) (q (w 0x19ec31e497792d6 0xb2431e49798c3a 0x255619a895492f7 0x25f60c4818b0409) (w 0x25fe38887ab0f51 0x260e19289818c5a 0x11044c2c9270f4d 0x10844c4c62f130f)))) (q (q (q (w 0x263628081729317 0x1db44c7c7bb0ee9 0x264e32584a69323 0x11024cac4c7077d) (w 0x1bbc10649978c06 0x266630e863e8ddf 0x81a4cdc4cb127d 0x257a4cec5a103a6)) (q (w 0x46c253499f89a6 0x2504190411b886a 0x1a7437d82c29283 0x23be4b188ee9343) (w 0xa924a9c0fb12a5 0x258e0cc827512e2 0xc341ce80310571 0xd1422c84d507a6))) (q (q (w 0x10b421783bf003a 0x127430d49a38c32 0x741df8291134b 0x1154229834d068a) (w 0x11624a9c9531346 0x7426b834501ee 0x23bc216842f077e 0x251626b89449347)) (q (w 0xa824d3c42d077e 0x9d419349a99222 0x1014030839c9357 0x1b843d58710935b) (w 0x26c61ed85d4935f 0x186a4d9c34b0aa5 0x3e44d349b58ca6 0x83c10c895311de)))))) (q (q (q (q (q (w 0x19040c582c903ae 0x6440f248ef890a 0x269e324866e92a7 0x1bac4dbc7a30d15) (w 0x8e42ea49b98012 0x8224ddc54f0aa6 0x26f62ea82330472 0x1b824dfc3030441)) (q (w 0x270e3c989c18f56 0x26fa4e2c4a908ad 0x26dc39849bf85fa 0x1bea4dbc3ad0012) (w 0xa1414f4917922e 0x27263d18730938f 0x272e08c84c7094d 0x15424e6c5c90a9d))) (q (q (w 0x193430d49cf8b92 0x180415f49d18526 0x275614282be93a7 0xbfe17f83070441) (w 0x14fa183c4db1329 0x1a5434949958332 0x1a5614880d08d27 0x8242a982331361)) (q (w 0x26c616481ad0aa2 0x1c044ebc7690e99 0x253e077894e93b3 0x276e2c8819903c9) (w 0x1d1c34e875f0a29 0x186a4efc45d13bb 0x3ac21f49e18c96 0x173c11049e38966)))) (q (q (q (w 0x1984325864d077e 0xc1e18382ff0cca 0x279628a89310641 0x244615089110641) (w 0x279e34e86fb0589 0x18ea233c4670cdd 0x121431d49e988f2 0x1946328822093d7)) (q (w 0xb0a4f6c48510f1 0xa1423189ef93b2 0x1f1c0bb87e493e3 0x1b0e34d86c293e7) (w 0x1f8a4fac40d0a2d 0x101428c49f781c6 0x1a34345800893f3 0x27f6034810c93f7))) (q (q (w 0x1b824ffc2650649 0x1a6c37246e19186 0x1c0e34d87028dcb 0x2522461c1d10441) (w 0x1a6c37c494981d2 0x26e64dc820c8df3 0x28060c8833b0aa5 0x19e2501c6eb0419)) (q (w 0x1cc41d64a058622 0xc0417d82208e63 0x1e563cb879485f7 0x14642fe8a078eca) (w 0x282e27386789413 0x18ea506c67b1155 0xae2233c64908ce 0x4642534a0f8c26))))) (q (q (q (q (w 0x284e32785071423 0x10cc4e84a158862 0x1bd43dc86ba942f 0x276e13a89da9433) (w 0x2e24cbc9970545 0x1a6c3cd4a1b82ee 0xad234dc7170bfa 0x3a41514235846a)) (q (w 0x27de07489f6943b 0x90250fc0cd0529 0xa0c15c4a2180fe 0x289608b82ea9447) (w 0x289e346868b11c9 0x432514c5cb0aa1 0x1aea515c2c511be 0x1a140044a2d924e))) (q (q (w 0x4640ba46858d0e 0x1a5c39f843e8d0f 0x1a7435c810c8d2f 0xd6439fc4610e8e) (w 0x28be1b488950842 0x1bac106822b064d 0xa34472868b0d1a 0x1c3438082c30516)) (q (w 0x1d1c3a6869d0d32 0xd640eb824308c2 0x22e402e81bd0316 0x78421088751046) (w 0x1c3c1934a31907a 0x28d6259843e9467 0xbec51bc0d30ff2 0xb0c14182b3056e)))) (q (q (q (w 0x1a7434c873d0e02 0xb2423087470e9a 0x6445178a3103a2 0x22ec0de818b06b2) (w 0x28be1b488950842 0x28c619382751079 0x1fe417682fb03a2 0x42406980e3056a)) (q (w 0x22aa51cc8bb0316 0x7944dd8a3b8b22 0x2dc13683750832 0x1fe43758177041a) (w 0x1f6c34580e30d1a 0x239412d82530212 0x20f40eb831500d2 0xa2c1468a390592))) (q (q (w 0x1c0416282c30506 0x1a6435c86dd0e1a 0x11843a3874d0d3a 0x1740de818b06b2) (w 0x22ec45c856f0ad2 0x18421088751046 0x10841ac8a2f0e7e 0x1b8a12dc369112a)) (q (w 0x1a3635f868b8f2e 0x23a423041e383c6 0x1bae21086e38212 0x96c42980e906b2) (w 0x145212dc369112a 0x27bc230473f8966 0x1942517c28511cb 0x28b408446518b7a))))))) (q (q (q (q (q (q (w 0x38c51ec43f1473 0x29062838678947f 0x139c28a4a438c9e 0x291e19d843c948b) (w 0x1af2524c0e90dd5 0x292e38886bd8f56 0x293e1928a4d8212 0x432528c0d30211)) (q (w 0x38c3754a5380c2 0x279e4f3870c94ab 0x19c252bc67b04b5 0xc441624a598c92) (w 0x187c52eca5914b7 0x10842304a5f837a 0x15c437d8a5e94c3 0x278a52fc25b14ae))) (q (q (w 0x12cc3f54a639206 0x96427383070a2a 0x62c4488a59134e 0x1a643808a5c860f) (w 0xc1c21084610e9a 0x15c43af8365066a 0x187c52b8a5f0d3a 0xd640de836904b6)) (q (w 0xc1e1b489ec84b7 0x187c2b8825914b1 0x1a6602e818b03ae 0x242c4f884e7134d) (w 0xd6431486990592 0x18ec12d8571037a 0xc1c2b4861f0c7a 0x15a430f863b04b6)))) (q (q (q (w 0x1a6614282c2860f 0x114a183c67b060d 0x42428c80d30952 0x295e202839c93db) (w 0x187c19a836511dd 0x15be2b7856900ba 0xb24477c4850c81 0xb0a52ec5690c3e)) (q (w 0x29962308a5f8c06 0x2992533c3550aa5 0x15ba37dc6fb0e8e 0x292c086456f8436) (w 0x15bc0eb4747864e 0x221c02e818b14ba 0x221a2b7c30704b6 0x43a12dc30704b6))) (q (q (w 0x4540a84a4b81ca 0xcd424289a294bb 0x1b124d1c05d0316 0x25a415046c58f66) (w 0x268a4b4c1090d82 0x1bcc48187f906ca 0x225451786fb0d3a 0x6f41ac88bb06d2)) (q (w 0x145a12dc25b060e 0x116234ec4631256 0x96c429435586aa 0x146212dc56f060e) (w 0x15be19283079262 0x54237dc7bb0db9 0x17c419347bb8232 0xeb448987549347))))) (q (q (q (q (w 0x2764230491389de 0x84c18742c7858e 0x121c450430b8616 0x75c12c8a590c76) (w 0x221a187c05d0316 0x22542418a2f0842 0x192431d88a110a6 0xc924ecc359037a)) (q (w 0x14043374a2f93ce 0xc3c4bd89d914d3 0x15c430f856904b6 0x22244f8884694d7) (w 0x276433784e714d6 0xc3c4bd8359037a 0x187c2b4857104b6 0x18ec23e88a0861f))) (q (q (w 0x15a430f830f08ce 0x18ea187c25b0ae2 0x1b7c4ed4467890e 0x147a2b4c6f50f72) (w 0xf6c2a846f589f6 0x16fc2fb49d98aa6 0x29ae2df855093e3 0xc9a536c6e503c9)) (q (w 0x19ec4504a4d949a 0xc3e12d830f0cfe 0x14ea537c50d08dd 0x17fc2b04a718c02) (w 0x25c0b84a7388c2 0x29d604880b6812f 0x55a53bc4830c7d 0x178c1104a7980fe)))) (q (q (q (w 0x10c4278846a94f7 0x29fe219847094fb 0x243e465890f087d 0x1182540c5010ce5) (w 0x6e41594a839246 0xaea542c213051e 0x17fc2b24a878322 0x2a2e2ce86409513)) (q (w 0x17dc3c9c7ab0f25 0x15923bcc5630ef2 0x1d3430087690efa 0x149a163c461058e) (w 0x197a293c4cf082e 0x213c475474d8b7e 0x1e5c3bd47ab9082 0x1bee37d87748ef7))) (q (q (w 0x1dc23bac5d70cdd 0x165c32047718f2e 0x2a2423048eb8c3e 0x2a3646c87a49513) (w 0x2a3e210862b08be 0xaea548c33b0a7d 0x2a1a549c02f0062 0x261421f4a8781a6)) (q (w 0x1640eb49858c56 0x14c2bd4a9584b2 0x2a6630b82b2952f 0xada54dc6230af5) (w 0x1a4c0044a9d8c2e 0x2a7e27c846c8d27 0xada550c08d016d 0x175c3384aa3836a)))))) (q (q (q (q (q (w 0x2a9e2958562954b 0xada554c36d0735 0x1e4c3d44235846a 0x1ea627c88f68f27) (w 0xc44555c5d70cf1 0x1c5e38c8716955b 0x1592557c03702ad 0x8c413f4ab18a56)) (q (w 0x2ad604984029567 0x2ade009800b01fd 0x22c255cc4cb08a5 0x10844874abb8b16) (w 0x2af61198550921f 0x2afe317897f0649 0xd0c1d689c90e39 0x88418b86729393))) (q (q (w 0x181c33b4ac18ca2 0x8dc0dc46758cea 0x100404c4677806e 0xe601c83dc8133) (w 0x19da1eec18b1529 0x63414a46778312 0x17a62dc85e8852b 0x10da297c3390a5d)) (q (w 0xccc1ab4437866e 0x23ee23d88fa86af 0x7620ebc18b03ad 0x16dc2e841d98316) (w 0x174e2db85d28ba3 0x6e22eac5b70ba9 0x6240db41b98312 0x6ee0c481ba836f)))) (q (q (q (w 0x287a4f4c62113d1 0x16bc2e34a1f85ce 0x7360c181cc8b8f 0xd7a1a1c32b0685) (w 0xcb41b0435f865a 0x6860c081a086c3 0x177a1a0c32b0681 0x6040d145df8b62)) (q (w 0x6960c081a48347 0x2672239c10308e5 0x16dc4de499d80e2 0x2a1610e8a84937b) (w 0x22348c6910011 0x1a3c00446898d12 0x2fe35a80be8013 0x832347c6e70419))) (q (q (w 0x1bb410646b58dd2 0x1b9e39683ac841b 0xeb2374c72f0759 0x1cd41d646ed8e66) (w 0xeb639b83ac8e5b 0x1812397c79f0c09 0x1edc32346058f42 0x2fe3dc80be8c8f)) (q (w 0x1ac2397c7b90e5d 0x1da436046b18f2e 0x1b2638c86c88d83 0x1b4a359c7190d65) (w 0x1ecc3a946d38f66 0x1a3e3d9868e8e33 0x1a22373c7b30dcd 0x1ed435a46898f6a))))) (q (q (q (q (w 0x1ba63da86e88d6b 0x1b32351c7a30d45 0x1e8c36b46cd8f46 0x1c763d1871c8daf) (w 0x1e1a392c7a30e49 0x1e2439347338f12 0x263c480088e4f 0x1bb2106c7890419)) (q (w 0x1d6c35446ed8f12 0x1ab63ad86ac8d53 0x1c7a363c75b0d8d 0x1d6c394471f8eb6) (w 0x1cd63ad87588e53 0x1cb2348c75b0d21 0x1c2c357472d8eb6 0x1b4638586d08d5f))) (q (q (w 0x1a9236dc70b0db5 0x1c2c38446a58e16 0x1aae38586aa8e13 0x72385c86f0039) (w 0xcdc00e43b7876e 0xcce199801c866f 0x7239bc86d0039 0xcd400e43298652)) (q (w 0xce619c801c866b 0x721d8c3b10039 0x20ac00e43bb8776 0x1d66431801c8ea7) (w 0x723adc8570039 0x216c00e476990ee 0x1e26433801c8f0f 0x723cbc85f0039)))) (q (q (q (w 0x1f2400e479f9082 0x763f3801c8f43 0xefa00dc01b077d 0x441df47a3900e) (w 0x5e00b83be8023 0x1c2a1dfc81d0f45 0x63c297470b903a 0x1e8e0c68a1e8a5f)) (q (w 0xca239bc81b0e6d 0x63c19c4329900a 0x1d4e3fe87528673 0x1d6a3acc8150eb1) (w 0x20943b4475b9016 0x1e1e40787868ed3 0x1e5a3c4c8170f11 0x20043cf47979022))) (q (q (w 0x1e863e087a08f3f 0x26c200ec7df0039 0x260419347b38b4a 0x6644ae829e8f6b) (w 0x10bc1a683368f6f 0x1ee6265845308b2 0x26e23e0c2f50ff1 0x1eda3e4c289050e)) (q (w 0x21ca3dbc9670ede 0x22dc00880170036 0x201e38182c08fcf 0x174c415c23d0cc1) (w 0x215e1ed86111083 0x216e478845308b2 0x8c40dd485f8996 0x74c2d0899d040a)))))))) (q (q (q (q (q (q (q (w 0x8c64ab82a08377 0xada431c2850c5a 0xc82433c1ad0522 0xbd43da486d92fe) (w 0x21de4c3863090df 0x2532436c86d0c59 0x14fc2d782290796 0x9e44c149578a76)) (q (w 0x26062c7884892bb 0x21f24c3c58f1155 0x210432e499d8b1e 0x192422883db1083) (w 0x18ba4d8c4cb11ea 0x270c2fe497f92fe 0x9dc034840d03d6 0x25c64b8829e9387))) (q (q (w 0x2c433b81490575 0x131c3f380930826 0xa0c160414989b6 0x2a5620280b8943f) (w 0xaca561c2ed064d 0x2a141478ac58076 0x2b1e38d8340950b 0x26da564c67702ad)) (q (w 0x110a4dbc4250846 0x10245044a2d945a 0xb444a64acb8b82 0xc9421181950496) (w 0x10fc0f581e9064e 0x1af4493868b0e22 0x2b3608786bb0d7e 0x136c567c2390ba5)))) (q (q (q (w 0x9d40718a4c95a3 0x2b4e17683050fd6 0x225256ac065136d 0xf7c5674ad395a6) (w 0x183432f86610566 0x71c4dc4ad78c0e 0x192433941c18382 0x2b6e2eb85f695b3)) (q (w 0x1944fd4add8b7e 0x64406a80df03d6 0x34c38282bb05f2 0x170c084868f1406) (w 0x143433c85d70bee 0x189432482ed062a 0xc94193831105a2 0x2154404829704ea))) (q (q (w 0x2a1415a4adf9102 0x2b7c43e4a85851e 0x1ec437286c30e2e 0x267431987ad0f2a) (w 0x10241d64adf910a 0x184c3314ae1880e 0x1fc04082b90ba6 0x43a33bc1570cee)) (q (w 0x7145534ae381be 0x14644a585fc95cb 0x2b9e0ed82ce9297 0x289256fc87915be) (w 0xa2c4dc4ae9851e 0x2bae17689aa9373 0x2bb62d785b10bed 0x2bbe0c1818103c9))))) (q (q (q (q (w 0x454148864b05d5 0x24443987e70442 0x20403f808d0126 0x208405c80b700fa) (w 0x10c44e54af1916e 0x1f9a4e5c64b0a0a 0x18457884130832 0x10cc08080d095e7)) (q (w 0x45457bc29115eb 0x1bc4394af981de 0x2bc62028af100e6 0x42257dc6c30219) (w 0x272c5794afd8d86 0x10fc0338ad495e7 0x12cc071810f15ab 0x1cb43c185c695ff))) (q (q (w 0x70c4db843c9603 0x7ac0f4819b0a6e 0x2c1606c81089607 0x2c1e03380650d25) (w 0x198a584cb05021a 0xa2c1604a0f941e 0x7a40ca81bf0de2 0xa341604b0b83d6)) (q (w 0x2c345838b0a961b 0x18cc34587ac960f 0x2c3e40f8aef1617 0x22d457687930c65) (w 0x16542c888a88f27 0x2c4e255843c9623 0x24e258ac62515b1 0xcc443085390b7e)))) (q (q (q (w 0x180c1604b178656 0x17dc299879c9633 0x19e415a85d70506 0x139c24a80d30686) (w 0x12ac28a843f087a 0x2c244db872115c2 0x14fa58dc409080e 0xcc44308441150e)) (q (w 0x2c6a543c32f0656 0xa0c16083110c1a 0x39c08682b500ca 0x12ac211843f01a6) (w 0xb3c5438b0915c2 0x1b0c38187a503b6 0x1e9c3b789270f62 0x1eb43ca87af125e))) (q (q (w 0x19e2543cb110c66 0x2c762eb8b1b8a1a 0x2c3c3248a871295 0x1e543d7892f0f26) (w 0x2c4456f86330f5a 0x88c12b82208f27 0x1bbc0bb8af915e2 0x19c03286910fee)) (q (w 0x1b0c57d8b0515fe 0x22dc45a881f1042 0x1f64204840710e2 0x2aca543c311081a) (w 0xa440bb8af104ae 0x38c15a82bb0fee 0x1cb4211843f01a6 0x170c33186ef0952)))))) (q (q (q (q (q (w 0x2a1c3cd85f70b7e 0xc5428686790bae 0x22d440f83110626 0x19240ed82cf10e2) (w 0x1f6420484070c4a 0x1840f54a87881a 0x19dc15d81490322 0x108c21f80d302ee)) (q (w 0x2bfc57087f70956 0x1c4435e89c11612 0x207c5888a87064a 0x2a144548871116a) (w 0x102420381db059e 0x17da0a4c40d0fb2 0x19e437785d70b86 0x19c032850d0d22))) (q (q (w 0xc44189831515f6 0x1b0c3ca8325160a 0x207c3a287410e2e 0x1d063128871116a) (w 0x5dc110825715e5 0x12cc37787f70446 0x1a428c86910fb2 0x24bc582806700ca)) (q (w 0x1e6c3cc86c315f6 0x143433c85d70bf6 0x20841888313062a 0x21c445b88b5103e) (w 0x252a3ccc6250c92 0x1c4c38a8795125e 0x1d040a48799064a 0x2a144548b110c92)))) (q (q (q (w 0x19820a4c1db059e 0x2b5456647418c9a 0x1c1a3ccc4b301c6 0x2b2a106c2f9041a) (w 0x5244494a858962 0x19da0a4cadf0f26 0x1f343f584d901f2 0x2600486b68cef)) (q (w 0x11aa35bc47708a5 0x35408447938a1a 0x2bec5138a02950f 0xbdc1928313062a) (w 0x1b945778717064e 0x1ec4513c6c3150e 0x17dc117820c950f 0xc5418886790bae))) (q (q (w 0x143419283270626 0x192414b862515da 0x1592559cb1115de 0x2b362958acb838a) (w 0x1c5c5598a870c65 0x1e5457687b10dca 0x2a1e58886330f5a 0x2ace07980fb0651)) (q (w 0x11dc16782bb08e6 0xcc4430853f0322 0x5240ed8a870656 0x2c4431987a70ede) (w 0x19dc0bb87cc950f 0x289c57d87eb00d2 0x1e5457687b103b6 0x19de42c86330f5a))))) (q (q (q (q (w 0x19da56ac3670729 0x19de0a48b11150e 0x2a1e26c80f908a5 0x235a56fc3df0cc1) (w 0x135449b4af186c6 0x30c07d895495e7 0x140c253845308d6 0x2bc457987e70986)) (q (w 0x1924215882108ee 0x3ec2294b0f8c4a 0x142c28287e6963f 0x52458788929643) (w 0x35434841498cee 0x2c8e20385188cef 0x2bfe54284b315fe 0x1ed2592c717064d))) (q (q (w 0x2c9e0a482ed1622 0x2c4457f8b0f1109 0x22a443888b5103e 0x1c5449386bd125e) (w 0x1fdc193870f0e22 0xbb41828b271126 0x1cc05c41498292 0x1bc5504aff80fa)) (q (w 0x2c3e2df85f49543 0x1cc00884130171 0x1fc0574b2780fa 0x1462595c08d1653) (w 0x16c42fa4b2d8812 0x17d2598c5af165f 0x34c4e24b3387e2 0x60c0c282c2938b)))) (q (q (q (w 0x12a45288452966b 0x27b621589ec966f 0x52249ec1031279 0xa2c377414984ea) (w 0x14cc0f2872f037e 0x19421e86910a6e 0x2c0c211849500ce 0x145428c840715c2)) (q (w 0x170c5428aef124e 0x17ec1f885168a67 0x2c0e5768ae1075a 0x12ac33a853315b5) (w 0x2c145848b030a1a 0x22ac1928a850622 0x1ebc49786c30e2e 0x1b9457787a710ea))) (q (q (w 0x1eb43ca8aed0f62 0x9d434188870c66 0x14ce58881490a22 0xd641b489091165) (w 0x25b6081896c95b7 0x14ac2b281dd0a75 0x2b6c45985eb021a 0x1894235835906d2)) (q (w 0x139c59b851495b7 0x22ac23b89ed15b6 0x1e9c3b787b10d86 0x1ebc49787a5131e) (w 0x19e24f6c42b0c66 0x27b42994adb8c4a 0x52444a8b110292 0x2bfc55088728a67))))))) (q (q (q (q (q (q (w 0x2a8616782ba93db 0x2c16080810310e5 0x5260a485331179 0x14ce197832b0879) (w 0x1b0c59bc0650219 0x189c1b4846a9673 0xd0434987209677 0x11ba59ec32b0056)) (q (w 0x14ea59fc42b08ee 0x9744df4b418b66 0x3b25a1c18b0b72 0x91455340098012) (w 0x39c08740ed8492 0x1dc43d6424580ce 0x14ac318853b0493 0xfb41f885608ee3))) (q (q (w 0x2d1e3908340968b 0x4345a4c6c30f61 0xf0c1a04b4b8c62 0x2d3e18882be969b) (w 0x12ea5a8c52b0a71 0x27ec3a880d901aa 0x19825a9c7310dda 0x14e25aac2b90c26)) (q (w 0xf3429c4b578c02 0x2d6e5a4863296b3 0x19725aec3690ae9 0x16bc5a04b5f8b7e) (w 0x6c00b87589683 0x1a0c3394b618022 0x66c03381ea96c7 0x2d9e360810896cb)))) (q (q (q (w 0x7a25b4c0fb0ed1 0x7aa5b5c6bf0d16 0x7aa5b6c10f0d1a 0x2b245504b0b9616) (w 0x2dbe17687b49593 0x8325b8c1910a85 0x16cc29c4b73832a 0xf642714b758b5e)) (q (w 0x1dec3d64b7788aa 0x6c19a4b798c62 0x2df6202839a96f7 0x1bba5bfc8c50219) (w 0x2a825c0c26704da 0x1e1a5c1c0f9060a 0x224400d8011002e 0x27b60bb89ec970b))) (q (q (w 0x26be19289af03d1 0x19e25c3c75d09dd 0x108c21e4b898c1e 0x1af438883209717) (w 0x136c26387e6971b 0x2c14590846c971f 0x1bee37d81e89723 0x2cee23b842b1675)) (q (w 0x150a5c9c72b06bd 0xc143fa4b95832a 0x2e663078576972f 0xafc5cdc7030efd) (w 0x237e46f82c4973b 0x2c4a5cfc48d09dd 0x11e42294b138846 0x24c428a4ba18856))))) (q (q (q (q (w 0x15925d2c3251747 0x161c29581c50df6 0x2e9e33d89388df7 0x7a4346c68d0219) (w 0x2dfe5bf85169753 0x2dee1b1836b16f5 0xb025d5c0170665 0x3cc19a4bad91ba)) (q (w 0x2ec621588fe975f 0x2ece20c83490739 0x2cfc5d881010ed1 0xc4c18a8b72976b) (w 0x1b94192832703ca 0x7142b2877f0e2e 0x22e441188b30a56 0xa5c235835906d2))) (q (q (w 0x2dce2c882750a1a 0xda42bd85e303ad 0x1c5c1068326976f 0x2b943bc877f0b86) (w 0x2edc459852b038a 0xc4c18a86790bae 0x164413a81db0622 0x295a5dbc8231172)) (q (w 0x12ac21e85190676 0x1e544978b091606 0x1c4c38a89270d7a 0x2edc192870f0e22) (w 0x21d43b48a8500e6 0x10cc44388230fb6 0x2dcc308841f0c2a 0x11cc28682970b22)))) (q (q (q (w 0x18dc3108a0d04ea 0x19ec5da867b08fe 0x188423f850d08e6 0x2c8c3cc4a578292) (w 0x2a1451387450ed6 0x22e441188750966 0x1e6613a8591110e 0x2ed452b8a85941a)) (q (w 0x188428684730cf6 0x235252bc14908fe 0x1bc1cd48d586c6 0x25941ab83989607) (w 0x15d412e81d69613 0x1cc5d94b238af6 0xe6c4b2841c9767 0x14be2dd852e9773))) (q (q (w 0xe4a03cc0791611 0xe4a584c39b0066 0x19ec5da4bbb86ae 0x1884215896d0a1a) (w 0x1c341924bbd88fe 0x14642598bb6977f 0x1af43888763064a 0x19ec3108887021a)) (q (w 0x11ac13986150c22 0x2c242028a0d0c42 0x11fc0ed809b00f2 0x1bec459407980d2) (w 0xd641b48a0d00d2 0x1434239867b00f2 0x295c5de827308fe 0x1e60a482970c6e)))))) (q (q (q (q (q (w 0x28ba04dcbbd0291 0x3cc22a4637838a 0x1454494843e8df7 0x24a656282b48ec7) (w 0x22cc0c881c503c9 0x270452680d3056e 0xbb413a83270e22 0x186421987691252)) (q (w 0x19042ce858108d6 0x11cc286867b0c42 0x2dca52bc14908fe 0x19ec23f8621150a) (w 0x26e0a4809b141a 0x263c5068acd1165 0xbb413a83270e1a 0x186421987691252))) (q (q (w 0x160452b83590136 0x188403c86410b3a 0x52423f84730cf6 0x11542db8baa80f3) (w 0xa4415382a9174e 0x210430d84c3031a 0x14bc31f864915e6 0x2ed204dc63b0b3a)) (q (w 0x188423f850d08e6 0x10ac5d88af10136 0x17a204dc47f0c42 0x2c544d382a784be) (w 0x2a1656f8ba694af 0x2b16259892f0a29 0x2dca566c04f0729 0x11fc31088ab0f32)))) (q (q (q (w 0x1e660a480790136 0x237416281c51165 0x19cc18883250e1a 0x1e6430882750a1a) (w 0x11fc310863b0b3a 0x295a3ccc14900f2 0x18ec2ce8af10a1a 0x2e9a56fc47f0c42)) (q (w 0x1c4c182879513e2 0xebc192884109be 0x269c52b83110bae 0x144413a850d162a) (w 0x10c4324809b0b02 0x18ec2ce879915be 0x52403c847f0c42 0x26e176874c80f3))) (q (q (w 0x4c23a6c08102ad 0x1e444a41318d92 0xc442738ba48f33 0x83256fca59134e) (w 0xc941938313062a 0x17dc3cd8717144e 0x12a41118adf0bae 0x2a1433085bf0ba6)) (q (w 0x121443c8ad3174e 0x187433d86490c76 0x21644068149052e 0x222c2c88799111e) (w 0x2e9a513c07904ea 0x1dfc2df87171586 0x14ac13a8ae50ef2 0x2c1c5c94779838a))))) (q (q (q (q (w 0x23744c789c10aca 0x26bc386871100ca 0x176452c8311064a 0x187433d87790bae) (w 0x22340e2852b04ea 0x1e6451385810b3a 0x223c42c880d0292 0xc9203cc0791116)) (q (w 0x14cc42a414981da 0xa436681a08eff 0x26be5a285168f33 0x1e0a1afc04b06bd) (w 0xafa3c1c3430e3e 0xb0a513c3150392 0x1bbc3488ad38396 0xfac1f3856095bf))) (q (q (w 0xc9a4d7c9af07d7 0x140c235426f84de 0xcfc0738442960f 0x15d41878576968b) (w 0xecc2704b738c3a 0x24bc3d744e189ca 0x2e4e1a581b889cb 0x13fc5d2c4110a49)) (q (w 0x2ed6340863e9757 0x26124ccc67f1331 0x132c22c49858842 0x2ef62a48840976f) (w 0x2f063a587950be9 0x117a54bc051152d 0x145a5e1c5151256 0x163c4194bc589ca)))) (q (q (q (w 0x2f2620685fc978f 0x2f2e13c840d1411 0x2f362fd8a070a31 0x2e4a5e7c4e71279) (w 0x2a742a94b93869a 0x2f4e202839697a3 0x2f56342871b0685 0x18f25ebc4e70ce5)) (q (w 0x96c2bb4bd98c3e 0x1e94315425b8aea 0x165c296854e97b7 0x2f7e215847097bb) (w 0x11625f0c0ef0ea5 0x14b412d4be39726 0x1cc212dc61f0b2e 0x248c2b24be58d9a))) (q (q (w 0x2f9e1d784de9247 0x19025f4c42b08a1 0x2b625f5c5a308fe 0x27e41cb4bed8c3a) (w 0x2a2e23f8a8a97df 0x2fc6240834b08a1 0x29ca5f1c48117c5 0x1992539c8d9131e)) (q (w 0x3d45514bf38996 0x14ac2c1853a97eb 0x2f8607a8be097ef 0x13a45fcc4271785) (w 0x2c340e489b897f7 0x23ea4dcc2c50582 0x132400b8411159a 0x2b361b584bd089e))))))))) (q (q (q (q (q (q (q (q (w 0x124e2468493087d 0x2ff62308a8d0c5d 0x18aa5ffc32f065a 0x3a44c44c018492) (w 0x1e92601c32b065e 0x301e3178c0591ba 0x186a604c2850582 0xa141504c0b8a5a)) (q (w 0x303e5b386f6981b 0x304617a80e112d1 0x304e228803d08a5 0x42260ac1190fc9) (w 0x38c2598a2d945a 0x217433f8520982f 0x56408c87e5182e 0xca460988550656))) (q (q (w 0x1884250846f0192 0x306623f84a3093e 0x304a60dc0e10211 0x12cc2214c1d890a) (w 0x30c194444381c6 0x128c2428c1d08a6 0x168c4204c1d893e 0x30562598c14983f)) (q (w 0x3086197832d08c1 0x1b0c611c0e30211 0x1f94610874f184b 0x307442a4c278232) (w 0x306660c8859184e 0x8e419481b50ba5 0x307615a82bb0522 0x3f25edc8d917b5)))) (q (q (q (w 0x114c22880c3007a 0x2162613c49f0946 0x2ffc42c4c2988c2 0x3dc1a684589857) (w 0x249c60a877e985b 0x305642a862f0f4e 0x2364614c4771851 0x30be197832d0f4a)) (q (w 0x30ce2298c318c5e 0xca407b8c31184d 0x305461980c31566 0x1f9260ac49f0946) (w 0x3dc14282a105ea 0x30c5598329107e 0xcb46144c2781a6 0x23646138453065e))) (q (q (w 0x18bc3d887a50df2 0x18b41248538984f 0x926198832b0b1e 0x1172614c67d0cb9) (w 0x2c543ae885909da 0xc5418982710de2 0x196419083270622 0xcbc1d1832d05da)) (q (w 0x24fc1d488691006 0x1e9438b88d91852 0x1284252862f0f62 0x21d460a885d093e) (w 0x15d2250cc1910e2 0x129631185e106ca 0x262260ac7b10c5d 0x189c5ae498981a6))))) (q (q (q (q (w 0x30a612488609833 0x30c600d80110651 0xa8261ac34b08a9 0x6b44304c3781d6) (w 0x30ee11c81b69873 0x2b2a49ac6271269 0x115a61ec331065a 0x2f6c2304c3f8a9a)) (q (w 0x31062cc8b2297b7 0xe62621c5010ce9 0x143c33a4c4586d2 0x312626c8662988f) (w 0xca25ddcb091775 0x2162625c0c301ee 0x267a626cbff08f6 0x11ec3d44c4f8c92))) (q (q (w 0x1d3a3d4cbff10b2 0x33c3d44c51900e 0x30bc47b47a98192 0x249c22188550a1a) (w 0x2ffc31788590f4e 0x14b44d94c538656 0x315e1a5855698ab 0x1f943d48c5310b9)) (q (w 0x1ea606480cf022a 0x30aa629c4811825 0x132c6298c2b8856 0x6ac1674c538652) (w 0x24fa62cc2b50572 0x12a43f28c5b860a 0x249c220877f01c6 0x300c317883f0f4e)))) (q (q (q (w 0x314c42a832b065e 0x154a629c7a910ea 0xae455086170b4e 0x92443081b5069e) (w 0x18a432486630b7e 0x12a4197844101a6 0x1f9418284390efe 0x18bc3d389270886)) (q (w 0x3176601883f0656 0x8c262ccab318b1 0xa1431782f501c2 0xb8462c883f0463) (w 0x1284092812305ce 0x217462e88550c52 0x21d43d4832918a6 0x13646158c2698b3))) (q (q (w 0x317442a8c590fca 0x1ea41948c5310ba 0x17cc2b047a990ea 0xc9c613c8650a2e) (w 0x1d7c2eb85e309ce 0x296433987170ef6 0xc643a7874b11b2 0x216417682ff08c2)) (q (w 0x312c26c8ba10cc2 0xcbc4358805065a 0x192433d861d0662 0x2a1428780109897) (w 0x84c10c82e11582 0x187443588050246 0x2172109c6490cf6 0xbfc18c8a811896)))))) (q (q (q (q (q (w 0x192410984d90cc2 0x21ac402861d0cf6 0xa145d64c4b8652 0x314e2ce8864975b) (w 0xcac4ca4c59987a 0x29b43b94c5f8662 0x6d40d885d294db 0x3d415c8ba7150a)) (q (w 0x6c6324867b060a 0x1d54192826b0d69 0xbcc17784ef0622 0x1434469851515b2) (w 0x216438b86f90ec2 0x10f43758745124e 0x19ec0d8883f01d2 0xcbc1d1832d0c3a))) (q (q (w 0xea419588691006 0x1dbc2a041b18426 0x308433287490b7e 0x20a443080790cf6) (w 0xae41648191036a 0xcac182892901ea 0x19143ce43a38662 0x19821d4c331065e)) (q (w 0xbb41d484ef8cf6 0x1d1439e86f911a6 0xcac19780e90882 0x150641f83a9850a) (w 0x84c0d884a90746 0x21c462588550652 0x2a020d8c4a10f52 0x1a0430e86490632)))) (q (q (q (w 0x3a44bb88d28427 0xc1441f832b065e 0xb8617682e10246 0xb841d1c4d3127d) (w 0xcac0718a2c9007 0xba433084a910d3 0xb8440187e50246 0x21540d8885d0d02)) (q (w 0x1ea443884a11896 0xb86340899e8363 0x20a4430858b0ef1 0x88443282c90b96) (w 0xc642eb85e1183a 0x20142878ad90cde 0x136c008865f10d6 0x3d4182886b12be))) (q (q (w 0x183430982e70cf6 0x6c43d182e70246 0xca43d488710942 0xb9e15a883e8363) (w 0xba6310847908dd 0x1884285847f08dd 0x21ac00d80c9019e 0x172449a852e8ef3)) (q (w 0x1884066861b0cc6 0xb9a401c0c9019e 0x200c42a86390752 0x33406186611742) (w 0xea61ef8ba685cf 0x13ba173c77905ce 0x143c33943a98752 0xc4430e867b0ef3))))) (q (q (q (q (w 0x15142f0852e9007 0x2e9c30d863b0cde 0x277c273861d0cf6 0x334067832f065a) (w 0x295442a45458952 0x134c26587e51253 0x13bc196854510ba 0x198424284de89df)) (q (w 0xa1441f82b50c72 0x11843a787030582 0x200c197832d022a 0x3341d4801b09de) (w 0x1f92066c86b0186 0x215425484d310d2 0x33434084830cc2 0x21641d4801b09de))) (q (q (w 0x24a2066c86b05ce 0x332173c32d0906 0x19ec5f640cd8c92 0x13be30f863a8753) (w 0x33c53745458b3a 0x1502064c6210192 0x1d122a0c3050282 0x38c22184b30262)) (q (w 0x217442a85410fca 0xcac064847d08f2 0x1f92064c2ed0222 0x234c41f830514aa) (w 0xcb4610874f0df2 0x178c613411185da 0xea452c84e70bae 0xc8419383110c3a)))) (q (q (q (w 0x1dec198832d0cf6 0x4c646c875f0e96 0x20fa173c2e71571 0x4240708131137e) (w 0x21ac40287170d86 0xcb4197846105da 0xb9c42e84610e9e 0x2154197832d0fca)) (q (w 0x32442c81150222 0x2ae2064c0cf0186 0x32406641118906 0x1ea443884a10362) (w 0x114c1ec84548193 0x4c65bb8452819b 0x6c64328c3d1051 0xb9e1b4859d12c9))) (q (q (w 0x18ea064c0c910e9 0x18ea250c61d0cfe 0x275c30245418b46 0x13be2cb84ee8c0b) (w 0x11923d4cc2110b1 0x18ea232c32f065a 0x19143ba48698c3a 0xcb44c7879d0ac2)) (q (w 0x14923bac331065e 0x16c237492982f6 0xf6c2e9497788d6 0x29be23f893c93bf) (w 0x25da5bbc47f0c75 0x2fb6310842b08f2 0x246a537c50d14dd 0x32260ec62108fe))))))) (q (q (q (q (q (q (w 0x10c400b4a6f94de 0x2594238846d07ea 0x164310847f0736 0x40c23a447180a2) (w 0x11c6238857a984f 0x1514625c67b10e9 0x318e0bc852098c3 0xcac19780e90881)) (q (w 0x1984254877e98cb 0x1f9443a83050c92 0x1d24493832b0886 0x2164196832f08c2) (w 0x121c42e848510aa 0x31a63078b7298cf 0x249c632848510a9 0x319c41f84610e92))) (q (q (w 0x312c42c832f065a 0x2172630ca6f18c2 0x152431d4c67890e 0x31ae4788bb70c16) (w 0x31b633782a70ce5 0x5745d58c6f8c3a 0x21d428086490752 0x318442e8c670cfe)) (q (w 0x31c61a5854e98cf 0x1df44eb8a6f0f51 0x16042d48829187a 0x1ea6630886510d2) (w 0x18344af813b0569 0x16a4164897b0c0e 0x162c61e413b860a 0x20fc3f2813b1052)))) (q (q (q (w 0x1dec632844310ea 0x11843a4874b124e 0xcb43d4848510aa 0x29bc42c832b065e) (w 0x312c6338c6110ca 0x4ec5ff88708277 0x12a45e785148f53 0x29be23b842b08a6)) (q (w 0xae41248c39059d 0x198c30c85bf056a 0x40c312864908ea 0x1f9441f83050a1a) (w 0x305c63284a910ea 0x24bc53788550efe 0x18bc3d387af124e 0x2164064832b06d6))) (q (q (w 0x1b0c08480d30f52 0x21c460a813b10e2 0x11dc57947a98276 0x127c2294a6f8856) (w 0x142c49e4bcf8946 0x14b40e98a9a982b 0x17246144a9b86da 0x30e633e885c9853)) (q (w 0x24f2614c5bf1851 0x11ec49e4c6189f6 0x2ffc42c8c6789f6 0x4ec3d4885d10e2) (w 0x105c28f40c98192 0x1ea63d7862e8277 0x1f92639c34b08b1 0x249c22080e302f2))))) (q (q (q (q (w 0x31d6195832f0f4e 0x21944148b791879 0x31de217845296f3 0xc9a618c0171861) (w 0x21ac618497f92fe 0x16642d38b789863 0x8fc2ea4b798b02 0x31e45bc855698f3)) (q (w 0x31f62178c3498f7 0x2ffc42c80c915ed 0x31fe296855295ef 0xf5c0da834f18f5) (w 0x13ec630851f0652 0x1f940a88305029e 0x1dfc22084a901c6 0x18bc3d38c75124e))) (q (q (w 0xcbc5ff885915ee 0x10e462680c90656 0x53e195832f1312 0xf5e2158acd08a1) (w 0x21624c4cafd0e9d 0x34c55983d70dc6 0xf5e197886b065a 0x132430a8b791375)) (q (w 0xf5c22c8c35176e 0x21ac0a788550696 0x13fc28f414f989a 0x30ac55c887489ff) (w 0x2bde2788992959b 0x21d457b8af1002d 0x113c2258bff10b2 0x2b3455983d7068a)))) (q (q (q (w 0xf5e62680c910d6 0x21de195832f10ed 0x21540a788610b1e 0x542559c0d307ae) (w 0x31d43f284d3060a 0x21dc31880e310ea 0x163c1eb88551566 0x53e064814f10c2)) (q (w 0x53c42a8c03107d 0x13ec61c852087af 0xcbc196846110b2 0x1e9446c84cd0a22) (w 0x21d462683d70c5e 0xfdc33a43d782f2 0x13d4618487787ea 0x240614289009567))) (q (q (w 0x1ec437c83d70fca 0x53e0a7883f0c5e 0x19721ebc4cf10e9 0xf441ea84510c22) (w 0xf5c280851c959b 0xf5e0a788710cfe 0x21c2615c1790a3d 0x16044c7814f18b2)) (q (w 0xa1428087749873 0xb242cf883f10ca 0x21c431f8c391052 0x21c430e8581029e) (w 0x53c4388869029e 0x53c43488708eeb 0x24a628089289873 0x9d40f480690f8e)))))) (q (q (q (q (q (w 0x1f1e1648829038a 0x26643e381db0595 0x1dd436e8c390b02 0x2152626c14f10e2) (w 0x2c5c26582ed11a6 0x169443a86491082 0x1f1c41f8c4d1052 0x1bcc36e83d71332)) (q (w 0x1dd43b68c390b02 0x30e4629814f10e2 0x17521ebc14f10e2 0x19fc1eb4775847a) (w 0x30c21ebc14f10e2 0x2c5e25f87c78822 0x2c5c3e3864b183d 0x21d434083d70c76))) (q (q (w 0x1f1a60fc14f10e2 0x182c58b80c9094e 0xf5c43a8c1f0c0e 0x1f1c1fa8ab28f8f) (w 0x167c32047c787ae 0xf5c20b87c69567 0x53e0a78871090e 0x1dec2d4859d0361)) (q (w 0x308403c41b18b02 0x18fa1ebc14f10ba 0x20fa3e3c62108fe 0x1ddc3b78c5f07ae) (w 0x20a44328861187a 0x16042d4859d0b46 0x21520d8c1b10e96 0x18ec41f84851492)))) (q (q (q (w 0x6c430e832d12f6 0x200c2838c3087af 0xc4432483a9150a 0x21d41828275064a) (w 0x319460b883f0fca 0x187431d848510aa 0x6c40a7885d0656 0x1d3c3a48717124e)) (q (w 0xf5e1eb88291842 0x2dda3bbc2750bf5 0xf5c42c88038c42 0xa5c16541b18362) (w 0x18842388b2287af 0x6c2238c59d06d2 0x14b423841b19896 0x43c4d685189493))) (q (q (w 0x26b622880d30952 0x30a42e581770111 0x54462e86490cc6 0x34c3f2830502aa) (w 0x110422184a9107e 0xcbc42a877f1806 0x249c43a80c90656 0x53c42e862f0f4e)) (q (w 0x1152064c1b110e2 0x30bc1a5842b135a 0x1ebc361892f0192 0x18bc5bc88590f62) (w 0x21c40a7885d17fe 0x1b0c52840c98362 0x21c44d6c62f0f62 0x10ac6194b178362))))) (q (q (q (q (w 0x6c44388bff10b2 0xc145074b77962e 0x300c221883f0fca 0x16fc58b8b7710aa) (w 0x64449388750492 0x18bc3d3876f0a7e 0xcac198814f10ba 0x21c406488610b1e)) (q (w 0x2bc461840c98362 0x30bc537842b0986 0x249c06484a90efe 0x18bc43a88590f4e) (w 0x3260d8887117fe 0x8120a7c3f50729 0xd2c5f441b183a6 0xcc6218846e8493))) (q (q (w 0x18542a98c3b0a9d 0x283e13a8b248887 0x2c5e1888275063d 0x2c96197832d17b5) (w 0x2d7a31fc67b0c7d 0x11425afc5390952 0x19f447a4b778996 0x12a43314b798996)) (q (w 0x300e27c866e97d3 0xae211bc237036d 0x1cc1ca4c1f860a 0x30be07481089853) (w 0x1d6a618c8ed0585 0x220c00b80110036 0x2ba618b8ae89867 0x30e60d6828f0565)))) (q (q (q (w 0x15d25fec42117f9 0x12341d64c3b8c46 0x120c31d4c3d879a 0x2ad62098ab49897) (w 0x313621780f30d29 0x2bde25f843115ed 0x1844305867d1501 0x104420b801698a7)) (q (w 0x237447682c098b3 0xb741104c5d91b2 0x3186330865d047a 0x319606282a90529) (w 0x2c1a3e4c7c90541 0x24da583c6250862 0x10042f449378992 0x12c230426184c2))) (q (q (w 0x1e9438188d90586 0xf9c1b04c758f62 0x320633d882298f7 0x2bbc641c9a10db9) (w 0x6140c1858104ea 0x1fec640886915df 0x2e9c26e48698592 0x2bc05882330832)) (q (w 0x5340ab811902ca 0xc6417d8ac100fe 0x1f743df81770ce6 0x38c030806909ce) (w 0x42408688cb01a6 0x1cbc36089d70c8a 0x108416186fd0e02 0x18d431c8809101a)))))))) (q (q (q (q (q (q (q (w 0x21a4243848508fe 0x6140c182c90ff6 0x5fe0c3881902fe 0x2ca26ecb5b0211) (w 0x121c4cc4635880a 0x1efe5c681088c8b 0x2ec2406ca830ac9 0x2d24087481988ee)) (q (w 0x1b043d448698c5e 0x117a541c1090f53 0x2fa421e4b4989ce 0x1a40874b5b8842) (w 0x2ec630c82b6971b 0x18c45f4cc050585 0x301e6038b34980b 0x32062d4861d12f5))) (q (q (w 0x5fe0bf861d0c79 0x1fea642c1b31451 0x5fe0bf8c8115de 0x1fee21584771869) (w 0x5fc577cc07103d 0x301e176866282ff 0x17f43da84a90b7e 0x320613c840d0a32)) (q (w 0x2efa5aec52d16b9 0x187c5454bbf91ba 0x321e38182c29517 0x19ec40f8be90c5d) (w 0x5fe0bf81850306 0x60e33c861108e9 0x18f240fc47d1331 0x322630e8be98cfe)))) (q (q (q (w 0x115a0bfc17f1045 0xdb42bd4c8b8696 0xf541ce4c8d83a6 0x32461ea854e991f) (w 0x6044a489251669 0x174a492c17f0ffe 0x32561f08c93847e 0x2b82596c4b11659)) (q (w 0x1f7264bc06b0d4a 0x18744f547dd89b2 0x208c33d89251012 0x199264dc5a31933) (w 0x16fc07082ed0fba 0x1dbc29d82a3053e 0x61459a86fd12ce 0x5fc3ff81870302))) (q (q (w 0x208c33d89251012 0x204a0bfcc990b02 0x14820bfc17f1936 0xf1425d41818a02) (w 0x5fe0bf8aee830b 0x10fa0c3c4050a2d 0x10ac35b47dd92d6 0x1ffe1ef85d48d6f)) (q (w 0xba2404c3e118f1 0x187431f42e98856 0x92623b82488c7f 0x2a9a409c5851561) (w 0x11fc17348238b0a 0x24961e98acc85cf 0x30f2553c61f1815 0x12043dc4ab18b5e))))) (q (q (q (q (w 0x1dc62c287708f73 0x6ea542c6491509 0x19f44d841bb8016 0x2b362d78b009363) (w 0x2d8a52bc62514ad 0x18242be4aef8c46 0x161c57245798af2 0x2a1633d8a848afb)) (q (w 0x1f620ddc0710375 0x21ca572c83b00ee 0x29fa580c83b00e2 0x6644ad4a7f8182) (w 0x12ac25883ac966b 0x2656295899496c7 0x19de0bf80df0ced 0x19945aa8611187d))) (q (q (w 0x3e418284d90cc2 0x8e44ef84569817 0x257c5aa86650c22 0x2d5626c80f9060a) (w 0x199461ecc9502ad 0x7141428c86987f 0x7141428c8298f3 0x1dcc2f6853a990f)) (q (w 0x321c0f28c7998f2 0x66429581c50b0e 0x31e42be4c878afa 0x14ac0e2858703ca) (w 0x16c42e18a0298f3 0x67c1514c9982fe 0x2f560bf8bd49937 0x257a64ec67d134d)))) (q (q (q (w 0x199264fc64b098e 0x23646184ca187b6 0x10a42304c3191ba 0x42447488ca9947) (w 0xb4416982be91d3 0x274e4e98562994b 0x329e44c857d1061 0x117a5b0c8a716c1)) (q (w 0x32ae2748ca9884e 0x139631584e50a31 0x1ba43aac75509d9 0x32be2e08538995b) (w 0x114a5d7c0fb175d 0x32c65d7845706ee 0x32ce312843108e9 0x177a65ac28d0585))) (q (q (w 0x8940d2424d849a 0x32e62f18578996f 0x19a633486670c35 0x29ea65dc5e30cf1) (w 0x29ee311857f0b72 0x198a65ec67b134d 0x8a45664cbf89a6 0x25a660c5f50bf6)) (q (w 0x14c23640978632 0x170c4a64cc3809e 0x5fc29f853b0796 0x189c1b48a7c998b) (w 0x30a61a68c2894fb 0x1972663c72b06c1 0x115a664c8410b96 0xf1428a4ccb8c2a)))))) (q (q (q (q (q (w 0x5fc0e04ccd8a2e 0x255e0bf89568383 0x1a22342c17f0d09 0x5fc4db468982fe) (w 0x1a4e0bf8692936f 0x1a424fdc17f13f5 0x5fc377469182fe 0x1bc60bf86f08ddf)) (q (w 0x1a3a501c17f1405 0x5fc35a468f82fe 0x25360bf894c8d6b 0x8325c0c17f1701) (w 0x5fc5a9420d82fe 0x260bf800896a7 0x2b7a59ec17f1679 0x5fc4dc4adf82fe))) (q (q (w 0x5fe0bf87c89373 0x1f2634886d90399 0x614667c6ed0ea1 0x222c62a888c830b) (w 0x2d762cc8b5c98ab 0x2442668c6910ddd 0x1a1434f4cd381d2 0x187465e4cd580d6)) (q (w 0x336623e8bb499af 0x1d8e27484ab0ec5 0x1e5a66dc0e311d1 0x227400d8011002e) (w 0x337e34983ac99bb 0xc8419383131701 0xb0c30085629703 0x1ec43d28703131e)))) (q (q (q (w 0x5540af815699c3 0x32861ec8ca082bf 0xbc671c3d30729 0x33961a280cd1826) (w 0x339e11f823d02ad 0x15e4461c18b1185 0x33c251812299d3 0x83c10c83088247)) (q (w 0x74c1b9857a99d7 0x13a43984ced8c4e 0xbd461b4cef89d6 0x33c607d8456986f) (w 0x33ce2db85bd0cbd 0xd8250fca1f0565 0x275267ac7310e4a 0x16dc6384cf7838a))) (q (q (w 0x168c2a84c718b76 0x33ee074810a99f3 0x310a5f5c62117d5 0x7140f44cfd8b72) (w 0x340606b8b3c99ff 0x321a5e9c35917a5 0x14ea681c6dd131e 0x340c0f24a6d94da)) (q (w 0x341e31186709a0b 0x2ac2684c06903d1 0x1a4c6634d0b8d26 0x22ec62487f4998f) (w 0x1c0c46c8a649a1b 0xd6431787b10f4a 0x22442bb8575037a 0x343e2dc85bb1832))))) (q (q (q (q (w 0x34462db85bd0cb9 0x75a689c4a909c9 0x168413f4d1580b2 0xae268bc21b042a) (w 0x30c19a4d1985da 0xbb44bf403d807a 0x86c10a827e9a37 0x229c49d85509a3b)) (q (w 0x16ec2db821f0436 0x2c6658c84609277 0x1e9446c87b10e06 0x348631185769a3f) (w 0x87c40e821514f5 0x7c461d481d8b76 0x34742dd85b9103a 0xc3c68788b683e3))) (q (q (w 0x34840f88d170ae6 0x7c62dd85b91a2e 0xae22b9c265064d 0x42406982b503ea) (w 0x2a4422b41f585da 0x9940fa8326903b 0x1ec436187170c1a 0xbd46864a918c5e)) (q (w 0x34362db85bd05da 0x10f401580dd13f5 0x10842548c75130a 0x280c45d88830cc6) (w 0xbb417982ef1a1a 0x16b42de85850ae6 0x249c38b886b0b6e 0x22bc1428a270f4e)))) (q (q (q (w 0x3763d8870303e2 0x343445d8b5b1105 0x64419d829f05da 0x37445385510a9e) (w 0x2244548884f050a 0x1e9c37c89270c4a 0x16dc2de862f0f62 0x3a44414a918b76)) (q (w 0x1ec436181091a1a 0x1c5c13283270c5e 0x15ca5adc62f0f62 0x18ac3d88d0d8e2e) (w 0x343e0f888af0b0a 0x18ac3d886c303e9 0x7c4457893b0b0a 0xa601481a083eb))) (q (q (w 0xc4c501879909b9 0x76c2d6822b0582 0x140428b889c8f33 0x16f4188867909ce) (w 0x201c3d84d178b72 0x161431581f50506 0x24ec68781f1115e 0x1172403cb5b109e)) (q (w 0x1cb42738359084e 0x10141f58679072e 0xc441898d170dde 0xcec1e5822f100e) (w 0x16f43cc853f0a76 0x14ac43585ad0b72 0x24bc4c787a70ede 0x7d41418a270f5e))))))) (q (q (q (q (q (q (w 0x236468787b10e06 0x24ec2c2862b0f4a 0x2d6c42781f1115e 0x1c2a1f5c8911522) (w 0xfac0fe8a9300e2 0x343c17681f50522 0x7d65ad884f1276 0x16e42de83111635)) (q (w 0x8ac117853a83fb 0x9940fe8abe87d7 0x7f20fac1f51522 0x189460141fd8c4a) (w 0x220a22ec5b90b7a 0x213c18484d911c6 0x296432e897b0622 0x16f410a8ba70cf6))) (q (q (w 0x18742db821f0b72 0x7d60fa88b71176 0x87e17782f30de1 0x34123ccc8e3109d) (w 0x201e2c381c50332 0x1ed2544c35d1511 0x7d413f4a918456 0x9fa0fac21b042a)) (q (w 0x2c6e10d821503b6 0x7d42c082651305 0xbb42b949838622 0x224406e884f0566) (w 0x19c438b860d0c4a 0x229c31689830f62 0x16042dc85bd0b4e 0x2c6c41c81ff03ee)))) (q (q (q (w 0x16a445b40dd83ea 0x7d458d883901ba 0x16a455f88b681bb 0x8540fa827f04ca) (w 0x30bc10645738436 0x1b0c3b7888307d6 0xbb43d887a71892 0x229c3da86330a56)) (q (w 0x16a42d388b70d06 0x9942db85ad0b7a 0x14442c081f1115e 0x49410d821504fe) (w 0x3742b98313062a 0x282c28a41f183ea 0x198c15984a90c1a 0x1ed43d782ed125e))) (q (q (w 0x1a0c437884f0c5a 0x7c43fa85a9116e 0x7dc0ff85730622 0x85428880dd04fe) (w 0x16dc10d85b90b7a 0x3760fa858104ca 0x7c60d086cd1405 0x37444e867d1175)) (q (w 0x16e41888c4283ef 0x1c0c0e282c483ff 0xbb432f42158f62 0x9942db85bd063e) (w 0x18c43d8871703fe 0x22740fb81f50b02 0x29a20fac8bb01ba 0x7dc0fa88b70c3a))))) (q (q (q (q (w 0x16e42de80dd113a 0x7d630682b281bb 0x25320fbc6f10f19 0xa74193421b8bb6) (w 0xc444f2889c84ff 0x19c431d84e70a36 0xbb42dc861d197a 0x16dc32e84a919e6)) (q (w 0x321a28dc8bb0b7a 0x15ce0cc8bf71322 0x28ba4a0c94111e5 0x146a4c1c1c504ea) (w 0x9c44a6451b8cf6 0x282e2e08a089323 0xa9228dc51b1175 0x16a441c4a698322))) (q (q (w 0x2e8c1934b1b8a36 0x19c4188898296b7 0x2c6c2dc85bd0c3a 0x146e28d859d115e) (w 0x146e28d867b1175 0x14542548ac30cc5 0x170c2e0894c9637 0x300e0cc829e9747)) (q (w 0x394643c0d715bd 0x343e17682a09a0b 0x14fa385c08d0e15 0x204a68bc19b067e) (w 0x7920e3c1c706ba 0x11ec37a48138a6e 0x16f41828cbe8deb 0x189c5ae4cbf8b6e)))) (q (q (q (w 0x1fd465f884e96bb 0x280c0e189fa997f 0x348613a85fc9a3b 0xbb438b8b1719f9) (w 0x19f43188cf30f62 0x146c45b88390b2a 0x301a58bc89d1176 0x16f458d4c078952)) (q (w 0x24bc3d887170b6e 0x20e42ca86330f5e 0x22ec28d88b7162e 0x94411686ee9637) (w 0xa2c57085630bfa 0xb0c34886930c02 0x19c03281e5196a 0x22bc2748cff038a))) (q (q (w 0x19e431286231122 0x16b42dc85bd0622 0x1ec4372870310d6 0x1eb43ca87a5131e) (w 0x2c5c41c85950c66 0x2c6c273851b116e 0x18cc3d88717064a 0x146c45b88390b2a)) (q (w 0x7fa41cc83904ea 0x31743d241ff8cfa 0x22be28d88b70c5e 0x22ba58bc4cb1a21) (w 0x11720ffc8bb03fe 0x22740ff88910cfa 0x7f444841ff9176 0xb04141861a88bb)))))) (q (q (q (q (q (w 0x2c6e5708516915f 0x2d4a679c33b1315 0x43421384070046 0x145428b8ccd0212) (w 0x24bc231845f0096 0x1ebc36188d91862 0x16b431987b10f4a 0x146c45b81ff10d6)) (q (w 0x644074895a99fb 0x31c42a8884f1106 0x16042c788a71276 0x20e42dd85b7114f) (w 0x117249dc51b116e 0xc8222ec93b19fa 0x16dc2de8515180e 0x1c5c22e88bb03fe))) (q (q (w 0x18cc3d7892f0f62 0x7fe49d851b116e 0x117607480e3197d 0x42228fc4810a3d) (w 0x1b0c44e88bb08ba 0x146c45b86330f62 0x220c33e8b1688bb 0x117644e88bb08ba)) (q (w 0x364073804713f5 0x33bc0848461021a 0x7fc43585ad0842 0x2dc57f870a913b) (w 0x101403b8af902ee 0x198c25484df0a32 0xed42de8c810fae 0x20e406e85b7077a)))) (q (q (q (w 0x1e543d7892f0a22 0x7f419082ed0f5a 0x22dc31987b10e2e 0x22440fe87990a36) (w 0x1ec43618b2d113a 0x1ebc49787a511b2 0x146c45b84390c66 0x29921dac45d1176)) (q (w 0x1aa1dec047008a 0x21ac2d68cef0d46 0x8c0ff883903b6 0x12d45cb86628b5b) (w 0x16f420485190952 0xef42d646a38b6e 0x16f4084810d1902 0x23643d886c30e06))) (q (q (w 0x1a8c3d687950f4a 0x22dc31987af125e 0x117645d845d0a36 0x16f40fe8625115d) (w 0x1174448842b0b76 0x22dc31987b10e06 0x7f61da88830a36 0x115c4b08387040d)) (q (w 0x1fd430584d9059a 0x38403081bd0cf2 0x434161831101a6 0x16f414288f30212) (w 0x139c41c80dd0b72 0x7f4427851b03fe 0x1c0c36183b51106 0x146c45b86330f62))))) (q (q (q (q (w 0x16ec2db88a71176 0x37641c851b116e 0xd520fec3c50bf9 0x72c54441ff81ee) (w 0x92c128856286ab 0xed611785fc870f 0x298a22ec4a90a31 0x42a28dc6f9124e)) (q (w 0x12c0f445ad80ca 0x16e61b085b7808e 0x16ee1f883e90bf5 0x2b622decafd0f61) (w 0x2a440d246a38cfa 0x2f5421e470b83ca 0x24842fb83c71562 0x1a4c367870b0abe))) (q (q (w 0x11842dd835d0d22 0x1ec437284211196 0x1e9446c87a7124e 0x1e5413a80d901ce) (w 0x1182385c6310f5a 0x2e2a3ccc69306ba 0x1c841d68343091a 0x1fc462788b28faf)) (q (w 0x2d6421e47f59132 0xd745fe4839867a 0x1bb43a884b8909f 0x1a4c2db84608973) (w 0xc142698ac88b6f 0x432376c62902f2 0x16c466f486b808e 0x220e0e2857d196a)))) (q (q (w 0x1c8c0ee8b410dd1 0x220c6638361196a 0x124c1e4833f077a 0x1c0c21f84410216) (w 0x1dbc49387b10d86 0xfb4610898f0f4e 0x2364465842108c2 0x1dc20eec6310f4a)) (w 0x16c464c8a03032a 0x15f44fd8313062a 0x1e944c781c7042a 0x42b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,207993875794555023565875363844),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(20,10773132750418941878293),(28,108313439240333),(30,7342691439533838475398),(60,1026920227353051177),(75,999912928475087002),(76,131401304367238),(77,1153060609605869629),(95,15384953880132746117139),(100,67),(102,972894631594926228),(110,235),(118,13208337187768912715823),(136,9335174021313602404500),(141,9224371956933029240979),(145,116010960257179),(152,623989487689483388551901184148),(157,8302034753247350726816),(164,108210667240147478123102255),(167,8228220748206714683528),(175,8228238752157111845004),(191,51177427936563469212387987540404125700),(192,1153045214430691488),(193,74357719556396108056346774),(194,2150165702038314504837535380291612),(195,193528073035870),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(216,70126220762165797121491079),(219,810742502202318980),(220,1026915284316102788),(221,8523422683936004055175),(224,2150190453584585897409895756611588),(227,108203325431501441642864647),(230,10847144907794660253702),(235,95668787273862),(236,126455515504774),(238,36573843421021260946415636),(241,10367286364749420593160),(248,262460819671553603842240454660),(250,1112492474403037348),(251,1652879341253935148),(254,13577290084190832402480),(255,8449599696438547423365),(262,32038784983802034472189980),(265,139104932864175),(266,7646768033199753301083684117561348),(269,2251609940426824538008949281472556),(271,1842030525804879918),(280,8120606749),(282,828761849185280148),(283,810740302977540228),(290,153937332477957),(292,125908847091925),(294,1648378493358686247),(301,1121527164602982497),(304,16040902799),(311,175925887344657),(319,1441181021038223381),(330,102266662445202),(339,131407076245695),(355,31435871731117794966093862),(368,9335178538108174377117),(371,1121523315238346888),(372,1121518367436087446),(381,8633927506343123763357),(383,9335106447525364908189),(387,176478126571600),(389,138551150149788),(391,136904701436071),(404,80273342496835),(408,9076798003793396162710),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(416,1459212463857246212),(417,1459221259950268420),(426,13209409045030117236743),(427,1026937276964839556),(431,1468220762757849127),(432,1468229558850871302),(451,13208337187768711503919),(465,139103321948317),(468,139104932839614),(470,15053020595190753755202),(472,923326993851793540),(474,13577272056596035665965),(475,932334193106534532),(477,986377388634980484),(478,1540401502701559815),(479,119860593524899),(491,12416516149),(494,105014636109975),(501,13134550210374361653293),(539,981902380739747986),(545,70126147096801536703266948),(558,193528878342224),(562,188022797295683),(563,1153058410315186401),(566,999917878962077846),(568,9187532518028922773672),(569,14497276039),(585,1531276106215890964),(592,136904768757976),(594,127558852821199),(604,262472305979671133941301526556),(622,8121024532),(624,1135030266232471708),(626,544992736026787920),(631,1153058409308528856),(639,8302025743848535875744),(653,15976758422209103831069),(655,8302034753247149424800),(659,9445872500154570481824),(663,15436906723),(665,186923151433795),(672,1153058410315161816),(674,140754200355032),(692,1391667813751791654),(695,436899746759032880),(697,486445391383273513),(700,1071984270166769830),(702,1612349146651205673),(726,153934379515911),(731,556758782783325891885875440006004530626564),(732,807226369962101599172454383657),(733,1657381843852976176),(734,3088404),(739,1639370194458083372),(744,138554371768524),(745,130307430383788),(746,138554371571884),(751,1648378493358686254),(756,131407076245678),(770,1544801748974714930),(794,6493907013966452818001),(795,56629009973289),(799,139104932790456),(802,16711950520),(803,222109603938362),(808,138000387637410),(820,1157556511042060466),(826,140753462083774),(827,1823994134915096582),(834,1751936540138848260),(835,8191340761509577015438),(836,1769950938648330244),(837,3481897),(838,2433032),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(842,7748447747163028619411),(843,1878051627853299732),(844,20804182054),(845,1445714860993806384),(846,436900846740570182),(849,1139545960756265150),(850,3350793),(852,3318029),(853,3350797),(854,3318031),(855,3350799),(856,3481873),(857,3547409),(858,1769972931565568044),(859,120960709206164),(862,3449113),(864,3514649),(865,3547417),(866,3186971),(867,3318043),(868,3547421),(870,3252517),(872,3350821),(873,3186983),(875,3252519),(877,3350823),(880,2892073),(881,47834259308564),(882,3547433),(883,14352044320389790793794),(885,47834460635156),(886,626466576951970530033281433721),(887,1819512527466643500),(888,1842030525603495980),(890,1013430876867526816),(892,3547445),(893,7969952822025031950483),(897,3547447),(900,3350845),(901,20106683061891506799789185740623388693),(907,3547457),(908,3187039),(910,3252549),(911,3318085),(914,3252551),(915,3285319),(916,3318087),(918,14942340130748496445506),(919,1878068121400131634),(920,14610298737421724516418),(921,3285359),(922,3318111),(923,80273342496875),(927,1585320401457291293),(928,1153060607593251003),(929,3514709),(931,4026925064),(934,66498484090639526938181777),(937,756685010740740136),(938,1765463836863447118),(940,1026900988382969956),(941,954843394345042004),(945,3579078225700204462100),(947,2891897),(948,138548264091780),(951,3416421),(952,544994935452770340),(954,138554371571901),(955,1657385142991847465),(956,1153058960070795454),(957,3481959),(959,186931204554819),(960,3285357),(961,1643868844672458756),(963,963850593599782998),(964,1035908187637710950),(969,1108004270019068102),(970,3481969),(971,1008886589873487968),(972,1012738319093439253098075930628),(974,1860053722890649650),(975,810728206269186100),(976,657604719426961424),(977,12081062043),(980,2302073),(981,1013432525396541492),(985,623997044066210344282984095880),(986,66527433293872),(987,126034354072493372836585513),(988,9335065928322052685958),(989,8117553784115428565140),(991,4161241108),(992,138548934582325),(995,140754200223928),(996,252559716987521837668862312452),(1003,67797524066769466065293509006912405508),(1006,1391662868097286164),(1011,1117012568181407864),(1018,9445768893166233845788),(1021,125908511531156),(1023,138554371711148),(1025,140754200363223),(1027,463926290513526825),(1028,16913375373),(1030,31435871780660140451610662),(1033,732893450322907290215616159782),(1036,118211795656837),(1038,7221082576900328431826064871538724),(1039,136904298913976),(1041,13208413752811003355174),(1045,9445872513899875238061),(1052,881516070503235683983752314957),(1056,9445872513899271258316),(1063,544992185599827975),(1067,77380587575316034992365765),(1069,77380587534779240031101076),(1071,77380587534781988810170516),(1073,544992733543440404),(1075,8449437547607555735699),(1076,8120336392),(1077,18791063559),(1078,66527433310268),(1079,544992733073637405),(1081,1116972980930379896),(1083,140751515803838),(1111,11438107360861863166014),(1119,12618036870511105556559),(1120,626473226892776360600414953525),(1121,8634116660276118233255),(1122,2892057),(1123,828761848849604741),(1124,6936804533563372576901),(1125,188022797295701),(1126,6383316631413488566420),(1127,8523332619641111781512),(1128,154487692648518),(1129,169330495422517),(1130,1108004270019068111),(1131,972895731106570438),(1132,3383639),(1133,13209264929842041241638),(1134,3383607),(1135,18858098726),(1136,4161183764),(1137,5704761397),(1138,391858252256002086),(1139,140753462083795),(1140,51682885672980),(1141,1121523316177961144),(1142,188022797295667),(1143,1121531562716471480),(1144,77380587570808037050065044),(1145,20804255797),(1146,140754468831452),(1147,999917878962176150),(1148,6936791021115222950025),(1149,123709488226454),(1150,972894631594459269),(1151,972894631594729605),(1152,20669964317),(1153,169330361147421),(1154,139104932954332),(1155,9187586561773535666345),(1156,13208364209916567396422),(1157,977380083239649332),(1158,1153058408301527209),(1159,423388948346871828),(1160,279256165802983444),(1161,32040039506532928642973762),(1162,140754468700348),(1163,2892087),(1164,1139534415548293293),(1165,1139547611433074904),(1166,139104932913368),(1167,1008925071840690272),(1168,13577348634285194215472),(1169,12654934865557425012774),(1170,9445872495206566863053),(1171,3416405),(1172,1153045214162190481),(1173,2892119),(1174,9076843046387410722982),(1175,3514721),(1176,2892097),(1177,176478126587984),(1178,1040450275608510614),(1179,1013428677710069965),(1180,140754468831420),(1182,122060287959175),(1183,139103322210492),(1184,4161241141),(1185,1112492474403037332),(1186,972894631258988692),(1187,9335178522163913654413),(1188,169330495365156),(1189,7464798320405253933122178593194032),(1190,262470492037476332793191841836),(1191,846777897163399315),(1192,959370087072440467),(1193,10921215642752396894246),(1194,968383332164452484),(1195,484579372508127609298420768501293839138852),(1196,2531449),(1197,66524010545172),(1198,66527433310225),(1199,9445872513898734067869),(1200,9335025395928627650708),(1201,454896551270359060),(1202,1044953874564694152),(1203,3416373),(1204,32988906012692),(1205,2793781),(1206,1108004270019068039),(1207,972894631258988691),(1208,270245118056202276),(1209,66498779274588898083504276),(1210,69219120699700039325655188),(1211,9076798002144061571207),(1212,139104932921528),(1213,9445854497302006636713),(1214,1044936279962443912),(1215,8120664112),(1216,1026919679208005684),(1217,6912720937),(1218,4464580490782332067860),(1219,138553766912105),(1220,2809876),(1221,544983389372448788),(1222,1013414380501647502),(1223,3383655),(1224,262470492037476332793191866414),(1225,9335052421375286984858),(1226,107598235332395619655786537),(1227,102770058244436240212721684),(1228,136904298922168),(1229,139103322153148),(1230,1026937271394050132),(1231,9445872513899069612189),(1232,27716370470),(1233,175929175973948),(1234,9076816019291618558130),(1235,1153060609338491102),(1236,1445688469291941908),(1237,21475328041),(1238,1220729),(1239,108211847831768195333365839),(1240,9335079445721628975314),(1241,1044961022799683748),(1242,9076816018191502762162),(1243,262468981064678267941168398340),(1244,767554864691482108957974118404),(1245,76170960756909156876255428),(1246,76171071437359852419358856),(1247,9335106447525834768546),(1248,3449129),(1249,3984965147611575386129),(1250,959382182504931349),(1251,169328817643556),(1252,262473514794756239832709087236),(1253,139102919516317),(1254,9335097462319832735940),(1255,9335097462319832735908),(1256,9335160511064274591891),(1257,108210298332288151586324518),(1258,170428463489062),(1259,3514711),(1260,1044961022799618212),(1261,1333121018595975206),(1262,188572754493532),(1263,130307430326444),(1264,9335160511064878760114),(1265,12544222866021097578525),(1266,436900847075967036),(1267,21542453286),(1268,1153058409375523029),(1269,1153058410315186389),(1270,74961075454361527884324984),(1271,23018749990),(1272,1657454962383061040),(1273,88515182559248),(1274,193520556818449),(1275,98966516178965),(1276,193528073035868),(1277,1787965337157812228),(1278,18790817809),(1279,21476286526),(1280,1044961022798503973),(1281,1783483730447679532),(1282,1126035162746568767),(1283,3023201),(1284,3984965147614998298672),(1285,31435797989182994630942768),(1286,141303956144228),(1287,29058629673),(1288,9224371956933029675165),(1289,120960977617053),(1290,120960977658013),(1291,9335160511064610136211),(1292,2531609),(1293,7674638254518985392264),(1294,1387155418031472676),(1295,11437828103597085458494),(1296,71333560125763489279221905),(1297,846776246755033139),(1298,9224227824150620029085),(1299,170431214927919),(1300,9335097462319832473764),(1301,4161060872),(1302,50583239688212),(1303,4161142822),(1304,175938773254204),(1305,27917778992),(1306,12544222866021097381908),(1307,102767992528900091460362322),(1308,2793492),(1309,138553766780969),(1310,50583239802900),(1311,50583239802909),(1312,1126035162746544318),(1313,135255903920318),(1314,193529012559964),(1315,1531332181376016466),(1316,9187532518029124100264),(1317,153935184723973),(1318,4026925076),(1319,4161142804),(1320,2293909),(1321,2293897),(1322,47834460635165),(1323,9445872502903752286414),(1324,1153060609338491070),(1325,20805312550),(1326,8117414157133615890579),(1327,20804427814),(1328,188022327517254),(1331,8560320698775009263749),(1332,1387199398966370324),(1333,1044961022799282285),(1334,267426484283635801780595769380),(1335,139102651064525),(1336,13134568226422339821604),(1337,15237506058024617959494),(1338,7674638264415596716168),(1339,9445854497301537136824),(1340,66497856833787026402869393),(1341,69823804902881143901438114),(1342,1040455223679320279),(1343,9076770979995400183955),(1344,1153058960070942910),(1345,991252),(1346,139104932700348),(1347,9335025395928627847325),(1349,136904701567160),(1350,3088727),(1351,544992735825420373),(1353,846777897163235461),(1354,6493974569610130817105),(1355,9076843046387410083975),(1356,1022420481855627428),(1357,1044962122512277639),(1358,1022418282630906004),(1359,1013428677844189334),(1360,9150431836806961201300),(1361,8449437547608159715461),(1362,1153058960070656111),(1363,9224493560170953719986),(1364,8560329700476370092167),(1365,1126035161672564847),(1366,1126035161671917631),(1367,66497856797758229383905413),(1368,15053034108739421585474),(1369,9187586561223779877033),(1370,1071978770998018193),(1371,116558702747783),(1372,9335065929974743187604),(1373,1117019159479001129),(1374,8560320698772593418404),(1375,8120680496),(1376,77380329307384902554321058),(1377,21476384816),(1378,1932097572764819485),(1379,1747442840008957956),(1381,13208337187768711561257),(1382,32946918338680239438708780),(1383,130307430383781),(1384,9335119979767877902493),(1385,170431214927879),(1386,7969930302377627287687),(1387,77380587620352029118365877),(1388,1153060609338359998),(1389,1126030763626258622),(1390,1657456070417514544),(1391,51509735027119074660946957828498800644),(1392,15053020599039849799746),(1393,153933574111237),(1394,1116968032187777040),(1395,16644513833),(1396,1126003273486475421),(1397,21476384809),(1398,202317321011248),(1399,76171551124778208997392574),(1400,118761685926095),(1401,1139529467276443853),(1402,968371786755506323),(1403,1139534415481462938),(1404,118209647976595),(1405,3547144),(1406,3547156),(1407,7674638256169058181253),(1408,9150242661430939549736),(1409,8560262142083242008711),(1410,1117010915222388856),(1411,120411020517574),(1412,1044953874766020741),(1413,4464580466589988847624),(1414,20804255763),(1415,1657454962383061072),(1416,136354743525417),(1417,1531277205727518788),(1418,1153060607727689918),(1420,1540401502702059582),(1421,123323420585954960468557890),(1422,1126035161202802799),(1423,8117540287063797440645),(1424,1117015317564457080),(1425,74357498236005667501834374),(1426,66527433515075),(1427,579421832369791269522193391749),(1428,53199119357155448965939336),(1429,53199119357155448965890183),(1430,193520556744781),(1431,1657384043681742928),(1432,202317321011280),(1433,13577290084190966644815),(1434,544991083806138388),(1435,18790817799),(1436,29058473991),(1437,127008492937429),(1438,3099395315889445421062),(1439,1108007568553975958),(1440,1603340298196131876),(1441,1139542110049312935),(1442,1531279404817883141),(1443,1837514832556367876),(1444,188031454339154),(1445,8121024520),(1446,1459212464192790532),(1447,170437120507942),(1448,13134568226422474448964),(1449,2150165702038093121384051967574020),(1450,9445872501803636400285),(1451,13134568226422339960883),(1453,436900847075950640),(1454,130857387729111),(1455,7221171720673890716718013046562884),(1456,1026940575633997924),(1457,123314344747336099095494722),(1458,10920940921525859852293),(1459,3514388),(1460,9298118379386046660742),(1461,10367538570177045381128),(1462,3837138962656104972296),(1463,103911969849392),(1464,13134824933800324931652),(1465,1121527164670107874),(1466,1603340298196131908),(1467,9335065929974743187652),(1468,139104060448981),(1469,70730204196258027511496836),(1470,1044953874094424145),(1471,53332622835720),(1472,1819630178432155689),(1473,76473708635052092945629341),(1474,981902380337037398),(1475,1837520880809984078),(1476,1108016365452378302),(1477,1531274456948449348),(1478,153934379515921),(1479,9335169515514481582200),(1480,74961370777932934717407352),(1481,959375034069352613),(1482,107598382910851808959504425),(1484,9261373541367982907558),(1485,2941239),(1486,197366498344998),(1487,1576312102623821902),(1488,1121517267924459668),(1489,269902968825080357342314709038),(1490,9445746397715736682656),(1491,139104932954300),(1492,468400752277372936),(1493,1153045214162182304),(1494,27716468789),(1495,7859209291242790887558),(1496,950360688592978068),(1497,1044953874564259973),(1498,9335174032859279851704),(1499,9335065929974743072916),(1500,70125962651884296510505096),(1501,70126110225840185393381574),(1502,633901773896644844117984641221),(1503,20871364656),(1504,1544795152576217168),(1505,436900847076171858),(1506,207264452165712),(1507,1026913082138239016),(1508,13577290084191100600337),(1509,486445940870971409),(1510,4058752123909836505136),(1511,986407079945396372),(1512,70126147029240945290018964),(1513,1044942874816946247),(1514,30225949706249592599789572),(1515,1153058960070656095),(1516,1153058409375654072),(1517,544992735355617350),(1518,1121526065091354820),(1519,9076770979996407218326),(1520,6678478045741919027240),(1521,68010194880076613185478804),(1522,10810269458237556883522),(1523,8265136760400524206236),(1524,1121531562716569784),(1525,136904567349432),(1526,1121518367436087431),(1527,106394032307158056092573788),(1528,1031448024491663570),(1529,9445872506202488479932),(1530,8449437547608159789189),(1531,1603340847884836900),(1532,436900847076204631),(1533,53332488708183),(1535,8120885315),(1536,23958855784),(1537,11363649245956354228265),(1538,66527433211942),(1540,8120680501),(1541,9445872502353392214173),(1542,169328817643540),(1543,2531348),(1544,3557179421),(1545,990910679573217413),(1546,118761685901447),(1547,53332018757661),(1548,1071984270166999255),(1549,18790916125),(1550,139104932921559),(1551,9334867750697129189524),(1552,22951944259),(1553,18791178269),(1554,29058834461),(1555,9076798001593970114695),(1556,7969952820925654245509),(1557,8302034753247350751389),(1558,990910679572783237),(1559,18791178293),(1560,227055460081702),(1561,981901280825409620),(1562,1031443076219551892),(1563,1387155418031472669),(1564,8449455565305607004329),(1565,1071984270166999238),(1566,71637267518359673010102420),(1567,633901773084911518938060529812),(1568,74357461333510320827990150),(1569,140753462108350),(1570,8560329700476840345736),(1571,140753461960894),(1572,9335178530960543547549),(1573,9445854497302006997205),(1574,959366236768223379),(1576,23018848306),(1577,139103322136766),(1578,70125593703468927250366550),(1579,1062977070777933988),(1580,1053966022494265479),(1581,1139534415548293277),(1582,227055460081726),(1583,13134550210372281212969),(1584,633901773896631326170330546338),(1585,9445746397716005191837),(1586,102266997989525),(1587,15101255815),(1588,1130540411641463015),(1589,42540427931310390674857142852433633428),(1590,9445859000901500125390),(1591,9445859002550767567054),(1593,1031445275444158612),(1594,1697904893777821703),(1595,990910679572709523),(1596,108209781791927237704228900),(1597,1468229559052197894),(1598,1031443076219043987),(1599,1044962122512498852),(1600,911230263721344437424438910993),(1601,19931742246),(1602,9335097462319832539309),(1603,421967749342159459622588177011004198264836),(1604,136904768757944),(1605,1031445275242807444),(1606,9076843046387410346119),(1607,8744801644812892143752),(1608,8560320698774741164228),(1609,130307430383757),(1610,15906668685),(1611,17614238560735379782372582666172153860),(1612,14610321265866765189166),(1613,11363649242107861958661),(1614,1139545961628704990),(1615,1153060607526084765),(1616,1153060606586691772),(1617,188022327394323),(1618,170428396429350),(1619,108207347366681900420472928),(1620,188022797328471),(1621,188022998655063),(1622,32040076422541273222185026),(1623,13134550210374361784388),(1624,66498779337645340180627590),(1625,999919528229519510),(1626,20804059155),(1627,10773348927599706152964),(1628,1044962120431952038),(1629,9224480049371601682607),(1630,1139547611433124062),(1632,7464199112388218563836118896836674),(1633,999917878961578119),(1634,484579704875981214396874133141171615416356),(1635,30830486412040401280090116),(1636,9445872513898734256301),(1637,1022438075987951764),(1638,193520556818509),(1639,12876304794493026664514),(1640,262463237744553761983627837444),(1641,382840057213919282),(1642,19948751844240868136501252),(1643,139104932970718),(1644,9335174032859279843512),(1645,51682885672989),(1646,1008926177124515936),(1647,262470492037476332790507159556),(1648,1697917539638370342),(1649,8154433770812364849288),(1650,7969952822025636069509),(1651,8744747577974843482260),(1652,589330189420618157237992784041),(1653,103915929854108),(1654,8560329705974398263431),(1655,119687567288493311217205314),(1656,8117526774614708363397),(1657,887275652884635668),(1658,262474119257666047147430658054),(1659,1396172513494868009),(1660,1121526064957112484),(1661,153937332576264),(1663,10920940922625371480072),(1664,3099395315891592929286),(1665,1337625720956297257),(1666,51509735027119074660960470826538598421),(1667,1153058959534121150),(1668,10920940892388331929617),(1669,269899643983874462136911577092),(1670,29059588156),(1671,1387212592636117012),(1673,995362045082476624),(1674,95668787273879),(1675,107598235323386772274356229),(1676,815249400095998013),(1677,12684566576),(1678,2150098843603384418182525842767876),(1679,207263780880446),(1680,1657384043480219689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751910,get4 s2751910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36407383ed198d 0x39c06c8215166e 0x30843d886c303ba 0x2364465842108c2) (w 0x26e210ac6310f4a 0x1bb441e46e9862a 0x20e44fd8cef1062 0x1dbc298852b06ba)) (q (w 0x232c21084611842 0x1f8406c80e701a6 0x236441b810901c6 0x1b0c3d389270f4a) (w 0x1bb610a86310f62 0x11841f68c21198d 0x36407388cb0842 0x1b0c3d288d90212))) (q (q (w 0x1bb637686310f62 0x1bb4391c3bd0219 0x1e9438186c311b2 0x7aa376c6310f62) (w 0x12c0f3488380d2 0x7aa0f3c06508c2 0x2f52448c02d04ea 0x32dc0f3489d8656)) (q (w 0x79e36885b70d26 0x11841f6848d09d9 0x2c940f3875d151e 0x236426e80e701b2) (w 0x18c43d886e50f4a 0x16de21082970dda 0x16dc5b18513165d 0x79c55887ad0f2a)))) (q (q (q (w 0x1b9426e80e701b2 0x2c9414b86ed0f62 0x1e9446c846107da 0x16de54784210c62) (w 0x13b41d5839f0fad 0x1d74547846107da 0x39c06c8b2503ce 0x1b943d288d909ba)) (q (w 0x249c14b86ed0f62 0x229e21086310f4e 0x229c28c83c30685 0x79c39087af125e) (w 0x137407380d9164a 0x1ec437287a511b2 0x16dc21e82970dda 0x108431887a7124e))) (q (q (w 0x1c861e48bd48b6f 0x2722453c02717a9 0x118408583ed004e 0x2a3c45dc493116f) (w 0x1b0c41b88290dda 0xf243d288d90f62 0x249c210843f0882 0x24ee2db86310f4e)) (q (w 0x11041e488bb1195 0x310245dc421087e 0xd7441a852d0c46 0x20a45ea89b98086) (w 0x1d52531c3591066 0x26e4344c3ed0d12 0x20cc4148a63073e 0x236423083591196))))) (q (q (q (q (w 0x36407386ed0842 0x16dc31887a51276 0xeb443586928eab 0x11841f688371052) (w 0x100a435c48d11b2 0x175c04a8017082a 0x2242fa87530442 0x55c08c8115022e)) (q (w 0x6d40d9817902a2 0xf3441e83051542 0x12a443583c1078a 0x18a44188755087a) (w 0x1b0c37688330ffa 0x1e543d389270f62 0x36407380d30f5a 0x139c49d80e30fc2))) (q (q (w 0x236423083591196 0x16dc21086310f4a 0xf0c272441581ba 0x1a4c1d68b63087a) (w 0x1054274810d008e 0x1ec436188371052 0x36407387a7124e 0x108423083ed1276)) (q (w 0x18c43d288d91196 0x7044ed44158b6e 0x236442688b68b6f 0xa243ce46ed8656) (w 0x22ec45385b50b66 0x23640ee86ed0216 0x1ec436185ad0f4a 0x11041e4832b0926)))) (q (q (q (w 0x1e9c4938421087e 0x77620a8a8f0c62 0x434032870b06c1 0x20fc10a81e70e56) (w 0x3a406c846107da 0x1b0c37287a511b2 0x2a3c21086310f62 0x11020eec1dd082a)) (q (w 0x249c21080e71122 0x18c43d886e50f4e 0xa920eec1dd00ce 0x13720f3c2f3033a) (w 0x1054413821581d2 0xc6452c441583ba 0x19e22d6c6230bc6 0x2bb2376c17304c2))) (q (q (w 0xb543ce470b84ea 0x16d42d9879c8eab 0xf9c1f785f490d7 0x64c17982a487cf) (w 0x22462e585548327 0x17d245bc08d00bd 0x1c84220493b8abe 0x93c0454721887e)) (q (w 0xafc16d879c8117 0xafe1e585fc849f 0x7f625c83cd03f9 0xde2aa8037046d) (w 0x7f62dd848d03f9 0x8de57082bf0759 0x32b215fc1c50acd 0x178c64e45678792)))))) (q (q (q (q (q (w 0x172c0db49b98c46 0x29960e2836094c7 0x882544c12b0641 0x3743d9422181ba) (w 0xbfe06e82fe8f67 0x26ea17dc0dd05f5 0x3744df49bb81ba 0x2a4606e8ac0937f)) (q (w 0x5a008c0dd0021 0x37400d401781ba 0x2ac606e8b268037 0x3182560c0dd16f5) (w 0x3742384ac981ba 0x292606e8a4888e3 0x33a258bc0dd18b1 0x3744614b2581ba))) (q (q (w 0x93e145824e81bb 0x1e7a3aac28b0ea9 0xfb465648c38022 0x2cbe18a86ee964f) (w 0x7a20eec1db03b9 0x339c2e94b598386 0xc140ab866307c2 0x105c2e94b7b8c92)) (q (w 0x192448c851d0cba 0x6c3b449198cfa 0x6c00b8788972f 0xf544204bd58022) (w 0x301e2d0839297fb 0x230a620c28518e9 0xada461c01b002e 0x17da627c18d0312)))) (q (q (q (w 0x6c3a94c598f2a 0xc641104c618022 0x32de03e804098e3 0x434349804708c1) (w 0x2f4265fc42101b2 0xeb25e8c1ad0b4e 0x1b0c2728cbf0786 0x14cc3d288d90f62)) (q (w 0x1e9c493843d0056 0x13a44c284210c56 0x324656453389d6 0x1ed41f586ee99cf) (w 0xa2c4ae8279062a 0x1a7c295806b0f3a 0x1a1434888a7198e 0x1b0c381810d077a))) (q (q (w 0x11843d3876f0f62 0x1e7631587a511b2 0x1182374c6e91405 0x1e9446c88a787da) (w 0x154a674c4210c56 0x31fa67ec2b90c2e 0x12543ce459b8b36 0x10f401580c919ce)) (q (w 0x36429987a7124e 0x77423083ed130a 0x108431587a511b2 0x22cc1ae86888f3b) (w 0x6b42d385530a5a 0x1e741cf833d1156 0xac41e80d908c2 0x249c46c843d0676))))) (q (q (q (q (w 0x18ac4c287a70f4a 0x32429981dd0842 0x4400b8b968d13 0xbbc17986ee8f3b) (w 0x339e0748852972f 0x18ac3d38927087e 0x211a344c4210d12 0x170c5014d1181d2)) (q (w 0x26fc0c882430a76 0xa0c14582b5056e 0x14ac427872f13f6 0x18c43d3876f0842) (w 0xae40fd83989a47 0x348c397828311f2 0x18c43d384210a56 0xe6414188f883f7))) (q (q (w 0x226466385a118ea 0x1fb418281fb06b2 0x116c21c88110912 0x18c420a86290842) (w 0x103c2fe41fb86b2 0xfac2e1827104de 0x1cbc4fd828b0dd2 0x1e64295884f0e76)) (q (w 0x1ec438187170842 0x1e9446c87a70ede 0x9be31887ad0f2a 0x12c374ca5b1501) (w 0x1cee3f88cc70c46 0x7ec33e899f04de 0x11841f68cad092a 0x1c0c06486890c92)))) (q (q (q (w 0x2d143d288d90f62 0x10fc06c80e301a6 0x249c21e833d0676 0x14cc21086310f4e) (w 0xc142d38cfc83f7 0x9be44b87ed035a 0x154c2eb86091939 0x1fbc2d381ad0bea)) (q (w 0xf2c137867d133e 0x1e542738cad0786 0xcec21f80d30f5a 0x18c43d38927087a) (w 0xf2e34486490842 0x11843eb87990e75 0x9bc33e899f0842 0xf2c3248927073e))) (q (q (w 0x1c0c29980c90d12 0x34c3d288d90f62 0x10fc06c80e30056 0x1e9c493843d0676) (w 0x236445384210c62 0x10840fd86310f4a 0x14ac29f41fb882a 0xf2e18c867484df)) (q (w 0xbfa3ebc0e91091 0x17d44be85d70796 0x148c202838b071a 0x134c33e81790a42) (w 0x139c49f865d0b7e 0xb3420a87ad0f2a 0x134c33e86490c52 0x10fc2998d1113ee))))))) (q (q (q (q (q (q (w 0x7ec31887a7124e 0x174a0fdc6890842 0x55c331807f0102 0x188c18c8cba8717) (w 0xf2e2eb8674871b 0x10562fa826b0bbd 0x3372299c2ff1229 0x39c65f4689898e)) (q (w 0x1e9446c87b10d86 0x13ac0648b630c56 0x2f6a427c4dd03f6 0x33a465648a78842) (w 0x1e6420a81fc968b 0x13b43ab875d0e66 0x123425c83c5079a 0x1e5422080e701b2))) (q (q (w 0x1eb41e4892711b2 0x18c425c87a70f4a 0x123421088a707da 0x2d120fec0c903f6) (w 0x7ec24681fd096e 0x21b20fdc84f0192 0x6b42cd41fd85da 0x105604880ae878b)) (q (w 0x882299c67d0a65 0x54403f8733822e 0xe2a3abc2ff02ae 0xad415d8613035a) (w 0x175c484475d860a 0x55c13d82fe909f 0x229e20c80810172 0x19825a2c1910a75)))) (q (q (q (w 0x3b41914bdb937e 0x31d61ea839681db 0x27ea65dc6170aa1 0x67414f4cbf867e) (w 0x7ec547419d85e6 0x93418a89d483f7 0x5c63049d58bbe 0x33a61358abe98c3)) (q (w 0x92c0e64cfd862a 0x349665a8b0d1a47 0x69c0448613128d 0xaec0ab82b50eba) (w 0xbac11040899192 0x251e39483608ebb 0x349e06c80e70d25 0x1dbc493852b1071))) (q (q (w 0x31fe0d68c7e9a53 0xa84695c22b0345 0x1c6439c4d2d8546 0x9e4289840f09da) (w 0xe9c2d78aed0bea 0x26142d883ab0742 0x6b45a088a48743 0xc143f943ab8322)) (q (w 0xe8406980e30572 0xa0c3d687951172 0x16cc21085b50e5e 0x18c43d3876f0756) (w 0x7ec0ee8837109a 0x2fa20eec215151e 0x38c3fb41fb8b52 0xeae07187ec8743))))) (q (q (q (q (w 0x103e33f84871219 0x13b62ab88090081 0xe522daca070bf5 0x12e238cc4170692) (w 0x9840b844b98792 0x2436041814c8e73 0x28a24c2c67b1229 0x32fc2204a8f8352)) (q (w 0xd743978d27051a 0x2fa649384210a56 0x2ba6110865115d1 0x16841c685e31731) (w 0x11025ccc1d10c46 0x118251cc4211472 0xfb41f483f11782 0x316c45e4bc1995a))) (q (q (w 0x34be2548cbf913e 0x210432e83d50a45 0x34c6324867d0a02 0x12bc52a8b2719b5) (w 0x77469787f7096e 0xe8451e4b278192 0x34ce0698a3c9a5f 0x134c18281790112)) (q (w 0x108444f8b271a5e 0xc8a044c1dd117a 0x170438b894d0626 0x1464504876b0b86) (w 0x1f9a191c40d04f2 0x157c65a4b278a0e 0x1e5467a85f513f6 0x144c677804311ba)))) (q (q (q (w 0xcfc35c86bf09d6 0x42437588e910e6 0x12c406980ef1472 0x77425987f70956) (w 0x1dbc5fb88b09a6b 0x17f40af8791071a 0x174c206827907c2 0x6440d387d915d2)) (q (w 0x34d45bd82bb02ee 0xc1446486630b7e 0x208425484b30fee 0xf860ee86490a62) (w 0xeb428c8d290ec1 0x10c4588d2715c2 0xa445748873071a 0x34c15d82b5034e))) (q (q (w 0x13a427588c9147a 0x34bc5e1830509ce 0x1084044864907c2 0x77445e88210192) (w 0xc141d087be8113 0x9e43ec43e185da 0x1b044eb88ba9a6b 0x34de37e8701124e)) (q (w 0x316a595c06d1655 0xf8450f4c5b89a6 0x12dc2578cac943f 0x29546978cdb07da) (w 0x316c3fb8421095f 0x77445e80c90a22 0x34ee2e582209a73 0x34f63fb84b31a5d)))))) (q (q (q (q (q (w 0x1e541888aab1981 0x287c1f684e70a26 0x1bac47484b10d7e 0x1d8c51e81091a6e) (w 0xc1415d81f501a6 0x22f421086491a7a 0x32469c889f03ba 0x287e0ee88a9035a)) (q (w 0x287a69bca290441 0x16840d840898112 0x30e454c8d368363 0x8141048253137e) (w 0x1dac4fc8392943f 0x27e6361833b06b2 0x30e62cf85e316e5 0x1a4a69bc2fb15d1))) (q (q (w 0x22fe45f83ad06aa 0x1e6a69cc3db0ba9 0x174c5d34d3f8e2e 0x95c1034d41950a) (w 0x351613885fc9a87 0x287e0d6897d143d 0xeb25abcb570581 0x12c6634d479a4e)) (q (w 0x236416284611a93 0x352e3b9876d0e06 0xb1a559c61f1565 0x222163c35d0396) (w 0x1c40d84d4d881e 0x187433d897a8363 0xa3c0d382209a9f 0x354617d82b50576)))) (q (q (q (w 0x1a4c5b387011619 0x2cae13e8b2a9aa7 0x248a6aac4e711d1 0x248e3cc835d0396) (w 0x3642108b6316a6 0x355e25584b101ce 0x13ac203835b0d39 0x2bc09e81709ab3)) (q (w 0x1dc0bb827b0122 0x90c17683230fb6 0x73c6a186788647 0xad43b4861300e2) (w 0xc6419188c9129e 0x355c5e184e709d2 0x3544210852b1ab2 0x34c62780e30ff2))) (q (q (w 0xbb4686874e8647 0xe0415a8461040e 0x30e465c861706b2 0x190419188b303a2) (w 0x22ac3fc861d1aa2 0x108406980e3189e 0x353445085a90192 0x3bc3b443238112)) (q (w 0x2e640218d5101ea 0x232641288b319ea 0x2fa46a983130c8d 0x1cc439688c906ba) (w 0x12c45b1833f0ff2 0x22ac51e8a390966 0x139c27584e90d76 0xc8c47481090dd6))))) (q (q (q (q (w 0x353445080c90842 0xc8c2d48d4e8647 0xd1c3ba43238112 0x18240fa85530aa2) (w 0x7d60d685a903f6 0x2a740fdc3890f65 0x16a432081ad17a2 0x14b40fd8c7e9193)) (q (w 0x7242b141fb8b52 0x183446441c98bb6 0x1eca464c1ad056e 0xb1403883111712) (w 0x3d42eb855f0ed2 0x144c3fc8cc101de 0x187427385310966 0xe5c03b87da9873))) (q (q (w 0x146419d8405081a 0x2cb44598c39145a 0x1dac30e864103f6 0x13a41ac88dd0f2a) (w 0x1ae435f86c309d6 0x228408488e90dd6 0x34c0fa85a90192 0x7d619180891192)) (q (w 0x313c5e888670665 0x16a46a781f483f7 0x134400d40898112 0x14ac49141f58982) (w 0xef445f8cf48647 0x1d840868461165a 0x1c0c36188d9131e 0x10843a2873d124e)))) (q (q (q (w 0x219e04488528e8b 0x25e2464cb5f0879 0x77442888670b52 0x349c57040898112) (w 0x267c25787f690cf 0x227c45e86490cfa 0xb240ee80c90842 0x88c0d044af8112)) (q (w 0x352c1c6854315d2 0x10ec5a983231162 0x208421080d901ce 0xc1425486630b7e) (w 0x248e0ee88bd0c92 0x23746a9804b0589 0x28e437586b9067e 0x2d8c36689230212))) (q (q (w 0x12c427384eb19de 0x1c0c5ab49238956 0x23a43a7876d0876 0x16fc49188cb18ba) (w 0x192418284a90cc6 0x1182491c1dd117a 0x1e3c45888d917d2 0x2ba42fe8b990f22)) (q (w 0x2534323822304e2 0x144c6778b630e5a 0x208421084e709d6 0x198c2df84ab0962) (w 0x22f432483050952 0x10343ec464783ba 0x1d7c5bd851702ee 0x232c47488d901a6)))))))) (q (q (q (q (q (q (q (w 0x248c18983150c8e 0x34f445e80c90952 0xb2445481db095e 0x191e21081dd0112) (w 0x21cc03a80830081 0x2ba40d382b90522 0x10c19188b1071a 0xcf467783ad13f6)) (q (w 0x39c3a2843d0676 0x13ac27480d301b2 0x191c5e18a3d09ce 0x34f445e8649060a) (w 0x32421088a9095e 0x77404482c91042 0xae406988e88107 0xb04141832105da))) (q (q (w 0x232c3a787030e2e 0xa0c68c8320895f 0x191e38b87030582 0x80c0ab827b0071) (w 0x21cc5808179039e 0x28a42a98221069e 0xae430b828f0522 0x34c1d0830509a6)) (q (w 0x169c0d6882103b6 0x12a40ee8cbe8073 0x248e13583248e8b 0xbc417b87150de2) (w 0x1efc1f683ad0d82 0x1fdc52a84b70212 0x227c01c848d0e8a 0x34ba01cc1dd117a)))) (q (q (q (w 0x1084257803918b6 0x77444f88bd035a 0x123425b8bc08073 0xcec2df8cdb145a) (w 0x1fdc1d085530aa2 0x1404339899f0c12 0xe418886490cfa 0x6b4210889f0b4e)) (q (w 0xb1201cc1dd117a 0x1afc46e87951276 0x349c08486eb0d72 0x2ba45cc88b1058e) (w 0x198c3fb85bf0b96 0x12a4259851316c6 0x139c32488210842 0xe6a163c1dd09d6))) (q (q (w 0xd3c1ac84051602 0x1dac2a984610a32 0x191c30b82910e9e 0x169c0d681db0572) (w 0xf8425782c71a66 0x122445e81ad0842 0xe421c845b0a22 0x179c33c42c783ba)) (q (w 0x284c3f3850f07c3 0x2532246c60d0c32 0xfb428987951a8a 0x42437588e90d7e) (w 0x2ba424682b901a6 0x198c2df85cb0b92 0x12c425587f7060a 0x77441084a90966))))) (q (q (q (q (w 0x195c24644af8c92 0x273c514855115d2 0xae4306861715b2 0x208406983a1060a) (w 0x27e451644b78c92 0x139c25b81090dd6 0xc542d384af1786 0x122416383110626)) (q (w 0x6b445e80390a22 0x116c21c82c90106 0x77404480c90842 0x19fc2d484668073) (w 0x77442880838c3a 0xbfa163c039108e 0x192454044af84be 0x1d16188861d0c8f))) (q (q (w 0x355a49dc4d318c5 0x21243df852b1ab2 0x167c2d282ed1096 0x19ec324863b0cc2) (w 0x187406484a910a6 0x77401c8851058e 0x22fc02587c893f3 0x23644c782c508c2)) (q (w 0x364073870d11ba 0xbfc3df83210486 0x18e4324866105da 0x12ac4fc88530fc6) (w 0x108425484b30962 0x214416388010192 0xe40ed81dd0112 0x2bc0b2814c8113)))) (q (q (q (w 0x2f2c3e2807702ee 0x2e9c2df8233047e 0x200406989f705fe 0xc645488a3d0632) (w 0x139c429867b0752 0x200421080891786 0x77442882c70c3a 0x264419340898072)) (q (w 0x1d3c42587171ab2 0xbb417f88cb0bc6 0xea452c866109ce 0x214c3f1867b0c92) (w 0x12a425984b10956 0x214a057c61d1002 0x2bc5e184e70752 0x2241888313062a))) (q (q (w 0x32401c8851058e 0x10da01cc1dd0842 0x188c64e4089818e 0x17843f340c78bc2) (w 0xb1e2878b2682cb 0x230a3dfc4b3147d 0xb324c8c4bf099e 0x2af410149f9852e)) (q (w 0x23b41504a298352 0x1b043a188ba91db 0x1bde37986f711b2 0x35223a1c6090aa5) (w 0x118446582c307da 0x103434e48bb8842 0x25ac61b4a2d86b2 0x25324b5c28513c6)))))) (q (q (q (q (q (w 0xc4c18a896703ce 0x12c401689c893c7 0x1bdc51e84eb1292 0x1bde4748a390ec6) (w 0x146251fc5a50c81 0x77445e4abd881a 0x2c9e17688d295d3 0x1a5a5abc06116f9)) (q (w 0x2ba234bc6fd0952 0x13a44f14ae98106 0x238c35d833d07da 0x30bc51c86eb11d2) (w 0x228401c80e910ea 0x21d407486f715d2 0xe42108ae91142 0x6240c582008def))) (q (q (w 0xd741ad8cde93c7 0x2d7e20685fa95d3 0xa8c390802d0881 0xc92390c967124e) (w 0x169c54d4b7d84f2 0x2f0625889c89537 0x12ac08986c50d95 0x2fc17982ef0346)) (q (w 0xa84151843f0006 0xa144b389270e42 0x2da362c42112d6 0x45e0496b8126) (w 0x108449386c5087e 0x2f0662888ca8d8b 0x2f46206893316f9 0x77437b867d113d)))) (q (q (q (w 0x253413585fc97d3 0xa8450e82ef0a6e 0x252a61cc0e903ce 0x2534121826b05fe) (w 0x79c2208c39050e 0x259c49387950ed6 0x1afc36184b10a26 0x34f40848a3d0d76)) (q (w 0x3a441088710842 0x192427484eb0072 0x30e60ee86f717d2 0x1aec49386c50881) (w 0x21c40ed84210212 0x13a4275803901d2 0x1b1661c81dd17d2 0xe45f4c0e911d1))) (q (q (w 0x133c3f346c58d8a 0x9e45e44c39897e 0x229e26d88a69793 0x14ca597c313165d) (w 0x1f7461b453389a6 0x12a426987f701d6 0x31462e589388fbb 0x122c25cc3ed0971)) (q (w 0x1f9c51c86eb147a 0x139c29184170822 0x5e409288710842 0x28646174523913e) (w 0x148a631c285186e 0x3a4210889f0fba 0x318c3fb8be9050a 0x1bc417988d28a47))))) (q (q (q (q (w 0x2d8c189831512ce 0x13ac4718a3d0d76 0x2fa429187dd8212 0x77443886f70842) (w 0x1b1601c80e90d8a 0x31fe362867b0ded 0x32fe0c8833b0b35 0x145a66fc2ff0cc1)) (q (w 0x1f72503c5f5140e 0x2fa407480c90842 0x124c25c84608fbb 0x249c4eb8441087e) (w 0xc4447986fd0e02 0x139c3ee861d15b2 0x3240748be918c6 0x1b1437b80390842))) (q (q (w 0x1be4593444198fe 0x117c254874f0cc2 0x12e60748421121e 0x139c339831111c5) (w 0x12e6324861d0972 0x1a5e47986971591 0xa8c379898f18f1 0x1bde14281991a06)) (q (w 0x15ea487c9ef08bd 0xd6447249ef86ca 0x2c9e2bb8575037a 0x2b62127c8dd049d) (w 0x31fe324867107fe 0x296a681c59d08cd 0x12644614d0d8e06 0x34ce2d184669a33)))) (q (q (q (w 0x2a4269ec413072d 0x2b6418c89bf18a2 0x153c53185529a87 0x35160c8859a94c7) (w 0x35261a781b50aa5 0x2f1a6a5c0590af5 0x16543f04bc78b2a 0x354e2ca87fc9a9b)) (q (w 0x15da6abc58f112d 0x16544134d5b8bc6 0x357e2ca88349abb 0x166e1a781af0b35) (w 0x1bfc345877b18f1 0x237465a4c798332 0x358e1b285789ac3 0x27b63f3841313d9))) (q (q (w 0x2a363178a8d1195 0x34ae4a48d2b11a5 0x256a6b2c5891145 0x356a65fc98b197e) (w 0x356e311822101ba 0x2f624e6c3471399 0x131c3304bd98596 0xc5e18b8c709acf)) (q (w 0x2c2638c23f0299 0x16b417f4d698826 0x340e30f8d029ad7 0x145a6b6c5e914b1) (w 0x1a45b64d6f880e 0x35ce3488b969ae3 0x34ea25cc67b0971 0xb2c4bc464d8c9a))))))) (q (q (q (q (q (q (w 0x168c4bc4d3b8b46 0x172426d865c9aeb 0x2a1468c86609aef 0xc4417683a918fe) (w 0x18743248325064e 0x1c3446c845e9a33 0x35e613a84211a32 0x16744c7857d1095)) (q (w 0xb2c68c89790e1a 0x32f42eb8275104e 0x209c6bc84e70c3a 0x34ec4244cbd8972) (w 0x1eaa25cc4b9197a 0x2eac4c885210a4e 0x12e633d84b88f57 0x199261fcd6b187d))) (q (q (w 0x193617f86610c9a 0xc2265ecc7f1ad9 0x2ff432e42dd85ba 0x34ee269864c97fb) (w 0x21446b5c8b50fb9 0x176410d4d6d8972 0x106404083e28437 0x35e62e4834709b6)) (q (w 0x227c33e88b50a45 0x12e44288d6d0a47 0x24ce49983269adb 0x198c3ec82ed081a) (w 0xb1c5c785c91af2 0x35ee32484e70a1e 0x10da6bec2c70719 0x29f2067c0cf0946)))) (q (q (q (w 0x140c659443788f6 0x29f63108cd88947 0x25a4cac5871329 0x165438540978a1e) (w 0xcbe19789b68e17 0x331a4dbc58d19fd 0x313c6a84cb3865a 0x272619589c8989f)) (q (w 0x2e8a663c32d19e9 0xcb45744ba38b5e 0x86e2d8821a95d3 0x34923b1c4270ec5) (w 0x1dc4534005800a 0x1236309848c914f 0x331211bc32b046d 0xea425b4b419682))) (q (q (w 0x22ee61088ba896f 0x253a196c32d0e75 0x8e44ef473b860a 0x198c30c84570a9a) (w 0xaec26c82b50c26 0x190a2a6c30501f2 0x182c22883db177a 0x181c265865d0906)) (q (w 0x2d52321c68114ee 0x5dc5954a779816 0x123618c848c9657 0x28f211bcaed046d) (w 0x1a046814aed8952 0x302e28789a696ab 0x19242108aed0cc1 0xbb45264c218cf6))))) (q (q (q (q (w 0x308613a8c21198b 0x26e656c89b91591 0x2b2266cc3351645 0x2b642d68cf595da) (w 0x192433d88e909ce 0x187c2108c210ffa 0x2b6412f8cf49843 0x205c47484e719ae)) (q (w 0x19ec324861d0842 0x2b6446e8a5a99eb 0x23a408484e70d72 0x139c2eb8cd694b7) (w 0x19ec0e28a5a99ff 0x139c6a14d258c3a 0x33d66928cf49aa3 0x34962438d551231))) (q (q (w 0x20e4586833f117d 0x263c18888331192 0x249c3b788dd11b2 0x1aec35c8ad91a86) (w 0x13a4375855d0ab6 0x23a452d810909ce 0x1ff441b86490842 0x34cc5768d248abb)) (q (w 0x33d441a855d1062 0x19ec30e80c90842 0x350a2aec4b91842 0x16fc62c48c98a02) (w 0x12c6634aed8e26 0x13ac375884d14b6 0x1f72610c8e909d2 0x308462cc28510d6)))) (q (q (q (w 0x1ae4361876b165a 0x187c2ac84210212 0x2b2454286889843 0x2b645cc85e105fe) (w 0x19243f684e719ae 0x211c4088c6317d2 0x19ec2ae8c210c3e 0x30862108c588d13)) (q (w 0x187452d855b0071 0x1ae4610884d1096 0x1a5a2adc1090dd6 0x139c56c83110632) (w 0x20445f4861d0c92 0x19ec210855b108e 0x1574041855d0d12 0x1a2654782208ab7))) (q (q (w 0x15742d48d4f0ab5 0x15761b383968ab7 0x156c44f855b1ad5 0x1a5c28885228d2f) (w 0x34d2291c55b10a2 0x1a5e1638d7b1af2 0x296e20b84110021 0x2ad25f4cb9b0ac9)) (q (w 0xbaa62cc50f0bc2 0x8ac1064c638242 0x34962c581e499eb 0x34dc1c688b1038a) (w 0x88c17b822b0fee 0x1a2c3b58b2d129a 0x1afc3618313062a 0x22d40848a4f149a)))))) (q (q (q (q (q (w 0x13a413a882110e2 0x148c47484e709d6 0x34d62ad883b0c92 0x159a4c4c98908bd) (w 0x108451c8d2f0926 0x29541f68871116a 0x1fdc08486bb124e 0x227c33e8649133e)) (q (w 0x156c2918d350acf 0x1240454a5591d2 0x2b9413c8b7d0142 0x1c541cc86af00c2) (w 0xcec2898b630d62 0x28f435f86c106b2 0x122408486eb1472 0x22d4210843908b6))) (q (q (w 0x76c275851110e2 0x295445a86c50b02 0x1ae2024c55b11d2 0x1242b340a19342) (w 0x126474855b0a46 0xc920fbc1f70bbd 0x1c5445d81e9057a 0x1b0446e88d90d16)) (q (w 0xaf608686b90d7e 0x2d8c5708a0b0759 0xc8c03282bc8a47 0x180447242bd9a4e) (w 0x2efc1604323901a 0x12ac3af8b1a8ab7 0x108422f8bc311b2 0x13ac27485228acf)))) (q (q (q (w 0x10842c882bd0ace 0xaf613a80d901ce 0x159c3a78b391a4d 0x2cb2291c42108be) (w 0x32cc1d684611256 0x36407384211a4e 0x1abe07187de8bbf 0x1294008801719b1)) (q (w 0x1f42375c61d0b3a 0x18465980b30afa 0x2cdc08689fd08c2 0xfdc21080e701b2) (w 0x1b044eb85d704c2 0x1c044d38c6f0ef6 0xb0427384eb0dfe 0x1bac65e83111782))) (q (q (w 0xa4433d861d0c92 0x8fc15c82830c2e 0x83c10882390466 0x327c49c8a851a82) (w 0x203633d80d3060a 0x38c3f982bd0fdd 0x17da406c80d0192 0x1e54162810d03be)) (q (w 0x1c4438988dd0d7a 0xc442eb83250e1a 0x2f0c27383a9134e 0x108433d861d04ea) (w 0x16fc324895f0952 0x77e33d83051272 0x24ae33d861d1aa1 0x1fcc2914a0b8d5e))))) (q (q (q (q (w 0x3240ef8a0b01c6 0x77e6b68049101a 0x203633d861d1a85 0x14ac2c18839117d) (w 0x249c3b7877b13ae 0x1bf437f8701106a 0x185c14882c10dd6 0x2f0c15c84e90506)) (q (w 0x10844198d410472 0x24e43fe88371052 0xc44324895f0952 0x2a1464f8c6118fe) (w 0x1bae33d861d060a 0x12a43758d511785 0x38c06c87e112be 0x124069842101ce))) (q (q (w 0x19ec30e8d6d0c92 0x24e20efc1df0ffa 0xc14324895f15a2 0x22d415e88a88dd7) (w 0x77c024883b10e2 0xf045c7848c857b 0x349c33c83ad0bce 0xa3c02182210632)) (q (w 0x139c27584e910e6 0x148c4a1894f056a 0xaf40d981b5059e 0x34c1d083051542) (w 0x22d46b686490092 0x77c41d882110e2 0x10341838b7c83bf 0x143c18c83e0857b)))) (q (q (q (w 0x1b744a982b8860f 0xf864878c310506 0x1fc246c0931ad1 0x175c2f08ca68a47) (w 0x143c37f8cd70ef6 0x31fc14183110582 0x1bac5428cdd0572 0x34c1d58305193e)) (q (w 0x12444b867b0c3a 0x1b766b681df113e 0x14b42cb85e116e5 0x162c49583e08dd7) (w 0x33743758899038a 0xeac1828c9f1aee 0x204432480d30842 0x35b436e82750cf6))) (q (q (w 0x77c44f88310092 0xf8607187e083bf 0x275c2be8cff08bd 0x1ba437f87010ef6) (w 0x38c3f787f1038a 0x187432486810842 0xf8432482e116aa 0x232236ec64905c2)) (q (w 0x1b7432482e10d5e 0x12425c861d0d02 0xb3c15a42e183be 0x2144182895f0c26) (w 0x34c1d080e909a6 0x19f417081df0092 0x317438641df83be 0xd9462c42e1864a))))))))) (q (q (q (q (q (q (q (q (w 0x236435e87228973 0x1b76386871111ba 0x3a4192884d0bbe 0x344417084eb09d2) (w 0xb140258cb28dd3 0x2c3421080e708c2 0x12406486e88dff 0x1104074884c8dd3)) (q (w 0x1243eb81df0b06 0x1e7c08a814c8faf 0x131c558823f1656 0x30fc4538ba71a82) (w 0x1f142d6817705fe 0x9e407488011096 0x8fe4fb80d304ca 0x3a442680af1785))) (q (q (w 0x2be1d484e70842 0x1ba41888313062a 0x344406487d7047e 0x8fe33d81df0092) (w 0x1e7c32684c70035 0x166c54d86eb0b5a 0x1ba63248d771002 0x118459684e915d1)) (q (w 0x1c5446c892f1196 0x14623ebc4210e1a 0x12a416088bf922e 0xbb4106866105a6) (w 0xc4c05749178642 0x9ac2f989170622 0x212c3eb8d1904e2 0x27dc09286490dd2)))) (q (q (q (w 0xe441f80d901ce 0x124074884d03be 0x187448d40af8cf6 0x3444057823e8be7) (w 0x5e43d540af8092 0x12407489f7090e 0x77c6a780af0d02 0x1fc2057c1df0b52)) (q (w 0x3a4428423f81c6 0x1f62374c0af0092 0x1b0c0bb810d00c6 0x349c254874f16f6) (w 0x10842b38bc308be 0xe8443888b501a6 0x422b3c0af0092 0x2e3c3318a130b9e))) (q (q (w 0x186414884a510e6 0x10c0d382b90c2e 0x13a41c685df1a6e 0x34c2b384e709d6) (w 0xc142c0882110e2 0x22c432480490742 0x77c36288a90b06 0x1bc22b3c0af116a)) (q (w 0x1a222efc27104d6 0x12dc30b828f0632 0x159c0d686970572 0x12406983a1060a) (w 0x77c36285811042 0x227c37480af116a 0x1ba41d08c5b015e 0x20c2024c0af0092))))) (q (q (q (q (w 0x18a416740af8b2a 0xa9225bc04903bf 0x3ac17a898b1402 0x1ec437c81dd0b02) (w 0x165441b40eb8c5e 0xf0c27489c88acf 0x146439f802b07d2 0x1a26259843d087e)) (q (w 0x1a5e057867d1191 0x1f7227fc41109fd 0x1240ee8d5d0ace 0x35342d685328d8b) (w 0x2f1c2968d5301d6 0x1240ee85891abe 0x357436280af0cfa 0xcd2075c04903ba))) (q (q (w 0x34dc2f18c3b06da 0x1a246a645338e76 0x1ebc493892f0a66 0x354c210862f0f4e) (w 0x32142988567096e 0x16045e3852d1a92 0x77407585891abe 0x354c31186970092)) (q (w 0x7745e385891abe 0x32ca075c0eb0092 0x118408684eb077a 0x108406c80e7151a) (w 0x23643d886c30e06 0x227225bc62f0f4a 0x11c25b83c30b0a 0x364230810d0a32)))) (q (q (q (w 0x23643d886c303ba 0xac3d7892f0f4a 0x1e9c493843f087a 0x882299c4210c5e) (w 0xce22b3c9bf0e82 0x1a2600b801b0022 0x1242ac84b71505 0x1b162c78d648d2f)) (q (w 0x122374c60f0cc1 0x188c35147419506 0x139c1f686ff0622 0x1c0c46c8a8d08c2) (w 0x1d0431787b10f4a 0x156421086971aae 0x1bfe02481dd0d8a 0x20523d5c58f0fdd))) (q (q (w 0x162442547d78b1e 0x344465f8846922f 0x12437f80eb0d2e 0x77461089168d2f) (w 0x246c6888a829237 0x12431787a50d2e 0x1bfc65f80ea8d2f 0x2a4248dc0e90092)) (q (w 0x188c6ad82190a02 0x2a3c48d88010cfa 0x3ac0ee85810a5a 0x1a5e02486970dfe) (w 0x2c341a1871f165d 0x1c8401682f30792 0x262c4ad8c0d087e 0x249c3d886f90e06)))))) (q (q (q (q (q (w 0xa144358c410f4e 0x3a4210862f0f4a 0x14c40ee8697122e 0x1a5e02480c90dfe) (w 0x1a5c0248cf30789 0xeaa390c0eb0dfe 0x139c66e87970236 0x2a6c2528a8d096e)) (q (w 0x6b44e785590b36 0x249c21e86490952 0xf1419d84210f4e 0x1a5c37f852d0c5e) (w 0x1d040ee858101d6 0x12dc44c491b8092 0x1d0448d81dd0b12 0x195419644b78092))) (q (q (w 0xa0c15c83050cb2 0x39c23088bb07da 0x108454680d901c6 0x160429685510ab2) (w 0x1c0c3d288d9035a 0x1a5c069862f0f62 0x12dc39080eb0dfe 0x22ea196c04903ba)) (q (w 0x36407383051446 0x1c0c0d68589047e 0x18bc3d288d90f62 0x1bfc34b874101a6) (w 0x12419681dd01d6 0xa2460782a28093 0xcb6214898881d7 0x5fa25bc8d10211)))) (q (q (q (w 0x5fe0f382a5033e 0x31820f3c6811895 0x145a32ac4c309aa 0x231408445b58b6a) (w 0x298c01d8aae8d2f 0x13642cc834b1366 0xec22c46ff8a5a 0x192441588f48e43)) (q (w 0x20ae1f68cb28e83 0x30ca468c09302e5 0x26ca47ac4bf099e 0x17f248dc52d0b32) (w 0x592495c22d044a 0x173c16386791426 0x130c26a87e682cb 0x187c2cf81e692a7))) (q (q (w 0x143c28388c283cf 0x262664087ca92bf 0x262e11c82330405 0x275e26584d30fd1) (w 0x1bba500c0471965 0x26e2505c2f105ee 0x1924311867d0a02 0x9a613483249373)) (q (w 0x1ad24ebc9d71371 0x1f2436a842910d6 0xef411582d1039a 0x42c606824b004a) (w 0x1be446c88f30586 0x1ec43d287030d86 0x324142895b0c5e 0x28e60788a5c9447))))) (q (q (q (q (w 0x26e252ac0f110e5 0x132c0f38a5d9042 0x187c340864683cf 0x23cc18881e7110a) (w 0x12408486b911ba 0xc6c534820083cf 0x343c542420184ca 0xea463f850719ba)) (q (w 0x89419346478cf6 0x174a531c2f3054a 0x1cb42988a698782 0x109c2758d2d02ca) (w 0x13642308463083e 0x7343fb80010096 0x1b3436b82f51182 0x8045978a03064e))) (q (q (w 0x192431185a114c6 0x22d444282cd113e 0x76c02480c90ab2 0x1c5446c86bb12ce) (w 0xc5418983110d82 0xa1416181bd11e6 0x42435c88dd03ce 0x1c9c3a841659506)) (q (w 0x240c02584bb18f6 0x14546668517084e 0xea4273845f08c6 0x79c0b2861f0c8e) (w 0x1dac47982c30622 0x1b0c4b388dd11b2 0x12408486bb0d72 0x5961428a830ab2)))) (q (q (q (w 0x21442cf890b0be5 0x5960248a8302ca 0x12444284cb14b9 0x275457085f883cf) (w 0x1e3406484eb09d2 0x145c63d84628403 0xc9c46085bf0402 0x1bc4394864904ea)) (q (w 0xc4c18a8b2f0386 0x1dac0c988f30586 0x237446c87950e2a 0x1afc36086c312ce) (w 0x227c08486bb0d72 0x22d4442883b03ce 0x64e14285590092 0x64c2ce867b17b1))) (q (q (w 0x27aa0c9ca8302ca 0x34620e1c61f0b3a 0x424360867b0e2a 0x209c541885104ea) (w 0x337a0b2c1650326 0x19ec0e1419389b2 0x79e240885e8387 0x79c100c48118e5)) (q (w 0x215c47841e78996 0x191e26c896108b2 0x1daa36bc27912fd 0x2842359c0a30d66) (w 0x1c9e26c864b085a 0x1a2c38a827f03d5 0x9fe08686bf0d82 0x10bc21683bf0669))))))) (q (q (q (q (q (q (w 0xd941b6834d068a 0x12141cd839d08a6 0x62c19b47518b3a 0x1854217857b152e) (w 0x114c22c803306f2 0x187c2ce84850ea2 0x1d466b38c328067 0x26e20fec31103f9)) (q (w 0x19f40f3478d8996 0x80432348578fda 0x191e33e84d90902 0x64e32485ad0325) (w 0x2e024eac25113e1 0xef434887c9172e 0x23cc1618315021a 0x1c5c38186c311b2))) (q (q (w 0x226c31787b10f4a 0xa140648647113e 0x215c06b80e50ab2 0x191e0b280d301c2) (w 0x191c40589d710f5 0x191e0b280e10092 0x794032824b1ae5 0xc944bf829d03d6)) (q (w 0x1f846a6885784ea 0x1f943f980d701ca 0x18bc3d886e50e2e 0xef43e449d781c2) (w 0x434161831513e3 0x275c0ed828511e6 0x1f9406b80e50ab2 0x23643d886c30e06)))) (q (q (q (w 0x3843fb862f0f4a 0x24418c826294bb 0x1d5c2f181d104f6 0x185c2524a8d82ee) (w 0x11842758a00955f 0x262c2e94a0188be 0xd1465c82ff1892 0x115c4b08c8b06ee)) (q (w 0xe242d084d90c92 0xe2626c845712c2 0x4546248c9302a9 0x6ec0e8833305fe) (w 0x322c1c4834d068a 0xe2626c864908ae 0x1684500897d083e 0x1b0c2ac810d00c2))) (q (q (w 0xb343d288d90f62 0x25f606b80e501a6 0x262e06483bd19a9 0x1a4c1768ae11295) (w 0x1c2c13a806512fe 0x2f1c0648c811316 0x280420f84271916 0x1b0c38184d9021a)) (q (w 0x24bc3d288d90f62 0x18bc3d687950f5e 0x25f406b80e501a6 0x297431786490ab2) (w 0x8824bec1650c8e 0x3124558ca250b9e 0x19b42f187e705fe 0x18542168b27094a))))) (q (q (q (q (w 0x16841c48619083e 0x20840c986230c92 0x2cdc18a8d728327 0x1c5c3618325064e) (w 0x1d5c1a28d7c95a3 0x1f6420f817708ae 0x19242ac80691402 0x42410c82109b2)) (q (w 0x129411c81b7085a 0x322c1a589cd0a9e 0x1604588852d1236 0x2b443a7882104fe) (w 0x34c0c9883b04ea 0x22d426c80d701ca 0x25f4166828510e2 0x64e323816514ba))) (q (q (w 0x24c1b284130805 0x35c072885684ff 0x18bc3d886e50e2e 0x92c39187c90b2a) (w 0x236414288f30586 0x1ec43d287030d86 0x215444088850c5e 0x3942ac80490326)) (q (w 0x335a0c9c16501ae 0x64a323c5e10a1e 0x2a143a848218386 0x202c2d6864705fe) (w 0x20843f4867b0c92 0x64c0b280e10092 0x26044ae87c48327 0x19e42968ab50622)))) (q (q (q (w 0x188c2f084a506ca 0x2364500810c8c8f 0x18bc3d887a50d86 0x210c1a28457083e) (w 0x47c3cf47518092 0x115c25381bb069a 0x191c461842d1916 0x1d440ddc95f0b42)) (q (w 0x1e3442386490ab2 0x191e40080491086 0xc9459b8677165d 0x1ed438b86c305ee) (w 0x18bc6ae82750f62 0x34c1668647104e 0x37c06a883f109a 0x191e0c9885102ca))) (q (q (w 0xc4415e827f0f89 0x230c2f0850f0cf2 0x191c25484c309aa 0x1e3442386230c92) (w 0x64c02488431002 0x191e26a88c284ff 0x1eb449787951901 0x27344c0862f0f5e)) (q (w 0xe240dd87c50c2a 0x211c32485a1151a 0x6ee26c88010f1a 0x1f140bb86ff0715) (w 0x1ed436182ed13fa 0x18bc6ae82750f62 0x136416681bb104e 0x594069827f0fc6)))))) (q (q (q (q (q (w 0x214432480491086 0x130c32341658326 0x210c0e181648377 0x117a0b2c0490326) (w 0x5dc3ab41c38852 0xe2626c8a8c84ff 0xe2e13a82790f85 0x5a323c08d0161)) (q (w 0x300a37fc3d107ee 0x64448d4751850a 0xa941448b3c8eaf 0x130c21684508513) (w 0x42450c8c0c9043 0x16340e28c0490af 0x6643b8495f850a 0x259c46c88ec92fb))) (q (q (w 0x23b608486bb0d72 0x297620f85ff1039 0x18c2568c0d309b9 0x10b430d4b2799c2) (w 0x6340c783bf1657 0x192418c8ac89673 0x23b607088ec967b 0xa142b9809b1805)) (q (w 0x15ce1428c108137 0x239416185ff17d1 0x15f25aac3230c06 0xc442eb82c51736) (w 0x2e6e0e283a919ae 0x20c444b897d1131 0x11424bec847113e 0x135466e4bc18c22)))) (q (q (q (w 0xef43484bd98986 0xb0a5f4c0d701ca 0x14e4300852b0f92 0x3541de84570676) (w 0x137408680d301be 0x1dbc3d886c30e06 0x18c43d288d90f4e 0xc4c5f486ee980b)) (q (w 0x67426e810d062a 0x1b0c381828511e6 0x1e9446c87b10df2 0x7145aa419d8c62) (w 0x7541b8857e97d3 0x2d2456c43718bca 0x34c22b860b083e 0x1c0c4798c0d0622))) (q (q (w 0x1e9446c87b10df2 0x29cc18883ca8bcb 0x14721e5c7a51a3e 0x2d262408a738822) (w 0x33ac16e85e90ce9 0x308606080fc9823 0x30fe24084170a39 0x120c2658c6b0221)) (q (w 0xefe1df83368223 0x31a620caf31081 0xd6458c40c789fa 0x1ae42bc88dd11b2) (w 0x28ae515810d037a 0xf2c46c84e708c5 0x282c5c043cb8f4a 0x312e25a85189703))))) (q (q (q (q (w 0x2e0418a82670649 0x31ae06f8b5298b3 0x14ac0bf8d010a71 0x59441a890906ba) (w 0x20dc41385f10bde 0x1be402488291066 0x1e944c787a70ede 0x1c5c1908327048e)) (q (w 0x24bc28b8ccd0f62 0x5fe5e386330f5e 0xf04639c72d165d 0x13ac2748c7b9082) (w 0x20dc0bf82710c92 0xc8419382751052 0x2f1c31987b10e2e 0x101c2568c7282ff))) (q (q (w 0x20a441b87e104e2 0x145c666827514ee 0xc843d7892f0a2a 0x18cc3d88717064e) (w 0x5fe176817f178e 0x20dc138864918f5 0x13ac27482751052 0x1c5c193832102fe)) (q (w 0xbb45e386330f62 0x1024189894c82ff 0x91c414883704e2 0x13ac2748275048f) (w 0xc9c19085150a32 0x24bc17687b10e2e 0x12a45e386330f5e 0x9ac505417f82fe)))) (q (q (q (w 0x1cb4597832510da 0x145428c84e90812 0x174c3f083e50446 0xf7c25484d90caa) (w 0x1c5c32489390cc2 0x18cc3d7892f0f62 0x31ce41b8829178e 0x24bc28a84a91229)) (q (w 0xae248ac6330f5e 0x9442fb4c7b94a2 0x327e566894d1927 0x139c49c8add0ce9) (w 0x9d41928311122a 0x1eb43ca87b10e2e 0x31cc5e389158c66 0x34c645417f82fe))) (q (q (w 0x31ce31187f095bb 0x5a5e0cbc10cc1 0x7145934ca786e2 0x145425485e4997f) (w 0x209c31787af125e 0x19da66cc34b05da 0x30c408484630096 0x1ec43d286c311b2)) (q (w 0x21b43198271165e 0x9642bb4cdf8f6a 0x14b431185e31a0e 0x15de2c085891abe) (w 0x29dc4df87e119be 0x1ff441482ed19b2 0x2b7a66cc649106e 0xc5418982710e06)))))))) (q (q (q (q (q (q (w 0x25fc3d880e501ae 0x215c1428941106a 0x20a441381650c5e 0x24bc6254857906e) (w 0x91c18987af129a 0x1ed4436863304e2 0x26fc3f082430aee 0x13ac274885714ee)) (q (w 0x1ff441b864919b2 0x91e176817f1052 0x15de13a85950f69 0x262a123c2ed048e) (w 0x42408680df01aa 0x198464084d90fc2 0x1ec436187030c92 0x1ebc49787a511b2))) (q (q (w 0x245431987ad0f2a 0x129432a4857848e 0x19246af86610a5a 0x215c2c085950b12) (w 0x2dba0bfc24702fe 0x5fc057883104ea 0x215e1888c46848f 0xbd42fb831f0bae)) (q (w 0x1eb438b879504ea 0x2bc418862d0f62 0x1fb45ec89390b7e 0x91c324866109b2) (w 0xb3c56b491582fe 0x9d4192831118fe 0x18a431687b10e2e 0x19845ec80af1062)))) (q (q (q (w 0x5fc42382470c92 0xc7e42b831e9317 0x79436680250349 0x176c0e289b71406) (w 0x22643118c0a834b 0xc7c17b82f1034a 0x1b943ca85f70bae 0x226c3d887ad0e2e)) (q (w 0xd9c1cc431f84ea 0x14c418f86328bb7 0x2bc41889151316 0x1fb45ec89390b7e) (w 0x91c324866109b2 0x9c4597417f82fe 0x198a123c3270642 0xc7e1768a0b13aa))) (q (q (w 0xa8242bc7b5064a 0x84097491593ae 0x1b2436180df021e 0x6845a685428043) (w 0xb5c16c89150042 0x17c450586ef0642 0x1c7442b826b04e2 0x2b8439687310da2)) (q (w 0x145428b84ad080e 0x20dc4148049199a 0x1dbc3d886f90e2e 0x1e543d7892f0f4e) (w 0x4be092862f0f5a 0xbb439684091295 0x67216bc7b510ae 0x11822f8c8371052))))) (q (q (q (q (w 0x34c5a9804714ba 0x840d08109021a 0x33bc4a686cd05b2 0x13a427586c3096a) (w 0x4cc010807a8d9b 0x1aac48ac2d90da3 0x14642048ae1129a 0x20a419085f10d9a)) (q (w 0x1ec43648717106e 0x1e9446c87a70ede 0x13ac31787af125e 0x102462545f189d2) (w 0x1454254812e8d9b 0x4be31787af125e 0x9ac1388a0b0be1 0x32043d8871705ae))) (q (q (w 0x13ac39687ad0f2a 0x1ebc49786cd1052 0x18bc324812f09d2 0xbdc59745f1906e) (w 0x1c5c41b87b5064a 0xc8249cc62f0f62 0x9c44a68a0b122a 0x17c4254893904d6)) (q (w 0x13a439683ad0d56 0x3204366812f09d6 0x20dc4148bc70c92 0x24bc3d886c90e2e) (w 0x18bc3d687950f5e 0x32a40c2412f9066 0x145428b8407030b 0x20dc4148049199a)))) (q (q (q (w 0x136407c8b7a8be3 0x1aac0ce88268d57 0x192464087c302ee 0x1e5409787e1178e) (w 0x18bc3d787ad125e 0x4be4148833106e 0x1eda25dcccf0975 0xa260cc8c030512)) (q (w 0x24e626c8c3d1891 0x292a4c5c06715c5 0xd6c48449b780ce 0x99c55f49d58bb2) (w 0x1ec438b8b81062a 0x170469042678c5e 0x276c1258b9693af 0x2afc396831e93b7))) (q (q (w 0x12b413a84070aee 0x333428a85170952 0x1e9446c859308ca 0x1e5438587af125e) (w 0x1a4a18fc62f0f5a 0x16e40328a5d9946 0x7940f488230336 0x2534392824b04a2)) (q (w 0x1ec43728cef075a 0x13ac3d2898f11b2 0xbc417b8abf09d2 0x9d42c9862f0aee) (w 0x1eb43ca870b0192 0x1b34324831f0c5e 0x18bc3d7892f025e 0x145465484ba83d3)))))) (q (q (q (w 0x1ebc497831f8092 0x18bc3d288d908ca 0x1eb43ca870b03d2 0x275a411c12f0c5e) (w 0x35bc41189d78812 0x1ebc497812f0b26 0x208e31787ad0f2a 0x2d3417c85c31729)) (q (w 0x1cb438e870513b6 0x13a42758cef0dce 0x27cc355470585a2 0x1c7662f87e5107e) (w 0x2afc28c8b650e09 0x9d43d886e50aee 0x24bc640871d0976 0x1e9c3b786490f5e))) (q (w 0x1e5438584eb0b26 0x7a4097862f0f5a 0x275c024882309d2 0x18bc2c987ad0f2a) (w 0x1e9825e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1396277519539568659),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1950091625946628101),(20,10773132750418941878293),(25,9187519001181854236820),(27,71335072983970160288530573),(28,6235476935654773530676),(30,7342691439533838475398),(36,16979255381),(60,1026920227353051177),(65,16711950505),(68,981902380739747989),(69,1216014784571498502),(75,113811198836890),(76,131401304367238),(77,762648444787428043440544718889),(80,18858000422),(87,1008898683628757088),(95,15384953880132746117139),(99,139103724904655),(100,67),(102,972894631594926228),(103,117661972979867),(110,1040433780048076967),(117,29139474219027),(118,886461786031288140784453779503),(136,77380587629359780612186260),(141,9224371956933029240979),(145,116010960257179),(151,626466576509190099626546094120),(152,623989487689483388551901184148),(157,8302034753247350726816),(164,108210667240147478123102255),(167,8228220748206714683528),(175,8228238752157111845004),(178,139103724535895),(191,77380587516760990008942679),(192,1153045214430691488),(193,74357719556396108056346774),(194,465523892125564754041012533449404111667228),(195,193528073035870),(201,1139537711398051893),(206,36573917221516051382550581),(208,10773132750418941878276),(209,10773348923201055662084),(210,3300675004493310593619959092091441839813787689),(216,1040432680335081607),(219,810742502202318980),(220,1026915284316102788),(221,9335047913926496256052),(224,2150190453584585897409895756611588),(225,188022797295635),(227,108203325431501441642864647),(228,1612345848116297775),(230,10847144907794660253702),(235,95668787273862),(236,126455515504774),(238,66527433515093),(239,12416516217),(241,10367286364749420593160),(243,1153060607929000084),(244,626466576509190099626814611543),(248,262460819671553603842240454660),(250,1013431426018943123),(251,33551602663459632861003820),(253,69217792390001096586739844),(254,105016045019240),(255,8449599696438547423365),(256,1031448024491663508),(262,32038784983802034472189980),(265,139104932864175),(266,66527433498677),(269,33551491928950896100589612),(271,1842030525804879918),(272,102266259734690),(280,8120606749),(282,828761849185280148),(283,1010270297069634516180458315824),(287,1035913683047981077),(290,153937332477957),(291,222122824515644),(292,125908847091925),(294,1648378493358686247),(295,1860040527677186086),(301,1121527164602982497),(304,16040902799),(307,1819520777025036317),(308,175926021578769),(311,13134550211474074664996),(319,76472675441733133644497041),(324,69292256519968721237301196279978991622),(330,102266662445202),(339,131407076245695),(350,53332488470545),(351,13208364209916567142441),(355,136354408792184),(363,2256096863058528855355612798018232916075336608822027747357),(366,860291444757594268),(368,51682885484592),(371,1121523315238346888),(372,1121518367436087446),(381,851279847053607069),(383,1139514621251829917),(387,137455463948463),(389,138551150149788),(391,136904701436071),(395,12819202210),(399,479174402253213264042118708289358334017564),(401,3837386685927465205798),(404,80273342496835),(406,51682885140499),(407,32039670540121858879045636),(408,9076798003793396162710),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(416,1459212463857246212),(417,1459221259950268420),(426,13209409045030117236743),(427,1026937276964839556),(431,1468220762757849127),(432,1468229558850871302),(440,9076838540037728886919),(451,13208337187768711503919),(452,626467483203559336742069895313),(453,11275468849),(454,137454457438383),(464,1116978477548609557),(465,139103321948317),(468,139104932839614),(469,1008892084881104917),(470,15053020595190753755202),(472,923326993851793540),(474,13577272056596035665965),(475,932334193106534532),(477,986377388634980484),(478,1540401502701559815),(479,65894242622850078675615876),(482,1040457421158785193),(485,13909998010263126335558),(491,12416516149),(494,105014636109975),(496,756690505009790997),(499,1657384043480211527),(501,13134550210374361653293),(519,136904298660009),(522,6494042131851214160008),(539,127008694296791),(544,761166618121920597),(545,70126147096801536703266948),(558,193528878342224),(562,188022797295683),(563,1153058410315186401),(566,999917878962077846),(568,1121523315976626344),(569,14497276039),(582,932333093527847048),(585,1531276106215890964),(592,136904768757976),(593,120410953269398),(594,127558852821199),(599,9335128966624020021405),(603,51682885550100),(604,15503843473),(605,262471399174598936929398964252),(622,8121024532),(624,1135030266232471708),(626,544992736026787920),(630,623991905946860888497117528197),(631,1153058409308528856),(639,1013430876934627488),(653,15976758422209103831069),(655,8302034753247149424800),(657,7637731257222756966536),(659,9445872500154570481824),(663,15436906723),(665,544988887400505429),(672,1153058410315161816),(674,140754200355032),(678,1139527816062607517),(685,4161159216),(686,8560226112736332939399),(691,77380587498728999716487330),(692,1391667813751791654),(695,436899746759032880),(697,434205),(699,8120664105),(700,1071984270166769830),(702,1612349146651205673),(717,127008962322565),(726,140754468790447),(730,4058752123909970722864),(731,402911936794673563889425295793762731180036),(732,807226369962101599172454383657),(733,1657381843852976176),(734,3088404),(739,1639370194458083372),(744,138554371768524),(745,130307430383788),(746,138554371571884),(749,8560262141533351903367),(751,224857241894961),(754,7647102322349469481921068197707829),(756,131407076245678),(760,7140255007943015822872371903397916),(761,139104932921560),(770,1544801748974714930),(794,6493907013966452818001),(795,56629009973289),(799,139104932790456),(801,1139547610023633080),(802,16711950520),(803,7674566190327542120583),(806,77380587539282836839481501),(808,138000387637410),(810,9335047913926496157736),(820,1157556511042060466),(826,140753462083774),(827,1823994134915096582),(834,1751936540138848260),(835,8191340761509577015438),(836,124809201172684),(837,3481897),(838,2433032),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(842,7748447747163028619411),(843,2891796),(844,20804182054),(845,1445714860993806384),(846,436900846740570182),(849,1139545960756265150),(850,3350793),(852,3318029),(853,9335079439122209964189),(854,3318031),(855,89620667342869),(856,3481873),(857,13023761630398553096200),(858,1769972931565568044),(859,120960709206164),(862,3449113),(864,3514649),(865,3547417),(866,126459139006569),(867,3318043),(868,3547421),(870,193520556679197),(872,71950226139749677850309261346683961360),(873,3186983),(875,8120664081),(877,3350823),(878,21542658055),(880,2892073),(881,47834259308564),(882,3547433),(883,14352044320389790793794),(884,1153060608063275196),(885,136904701681871),(886,75566940559948561356423318),(887,1819512527466643500),(888,1842030525603495980),(890,1013430876867526816),(891,463926290513469460),(892,3547445),(893,7969952822025031950483),(895,1076480171736342663),(897,3547447),(900,3350845),(901,202318260559913),(907,3547457),(908,8302007723402040770693),(911,3318085),(912,8117540287062857785477),(913,1540401515654209543),(914,3252551),(915,1139532766214004893),(916,3318087),(918,14942340130748496445506),(919,1878068121400131634),(920,14610298737421724516418),(921,783720904035377307),(922,3318111),(923,80273342496875),(924,8818579617206003564698),(925,1139511872942481555),(927,1585320401457291293),(928,140754468700333),(929,1112516666678870180),(930,1153060609539711039),(931,4026925064),(934,66498484090639526938181777),(936,1387164214594281513),(937,756685010740740136),(938,1860040527677202491),(939,127008962682917),(940,1026900988382969956),(941,954843394345042004),(942,619027450555899340452879679642),(945,436899197473169428),(947,2891897),(948,138548264091780),(951,3416421),(952,544994935452770340),(954,138554371571901),(955,1657385142991847465),(956,1153058960070795454),(957,3481959),(959,186931204554819),(960,3285357),(961,1643868844672458756),(963,963850593599782998),(964,1035908187637710950),(966,1139537714418983074),(969,1108004270019068102),(970,3481969),(971,1008886589873487968),(972,1012738319093439253098075930628),(974,138553096519884),(975,810728206269186100),(976,657604719426961424),(977,12081062043),(980,2302073),(981,1026906485068472348),(985,76171514145718916993065096),(986,66527433293872),(987,126034354072493372836585513),(988,9335065928322052685958),(989,8117553784115428565140),(991,53332018872349),(992,138548934582325),(995,140754200223928),(996,252559716987521837668862312452),(1003,125355265302633),(1006,477434892654387253),(1011,1117012568181407864),(1018,9445768893166233845788),(1021,125908511531156),(1023,138554371711148),(1025,140754200363223),(1027,463926290513526825),(1028,16913375373),(1030,9335174023513229402274),(1033,732893450322907290215616159782),(1036,118211795656837),(1038,7221082576900328431826064871538724),(1039,136904298913976),(1040,1139531116745236676),(1045,3763563672035219521540),(1052,881516070503235683983752314957),(1056,9445872513899271258316),(1063,13208945174268498190406),(1067,549957455923040209481360717117321323610141),(1069,77380587534779240031101076),(1071,77380587534781988810170516),(1073,544992733543440404),(1075,262472608100423056806797025286),(1076,8120336392),(1077,227056332455986),(1078,66527433310268),(1079,544992733073637405),(1081,1116972980930379896),(1083,140751515803838),(1089,10920940892388331913233),(1096,9335083949869669654692),(1102,3689691126247949647876),(1107,626459623562386836869090541713),(1111,11438107360861863166014),(1115,7305658333200229924999),(1117,846844682385747892728970231812),(1119,170980568432720),(1120,626473226892776360600414953525),(1121,981897982156111924),(1122,2892057),(1123,828761848849604741),(1124,77380587615848981729812642),(1125,188022797295701),(1126,6383316631413488566420),(1127,8523332619641111781512),(1128,8191286718314249896081),(1129,169330495422517),(1130,1108004270019068111),(1131,972895731106570438),(1132,3383639),(1133,13209264929842041241638),(1134,3383607),(1135,18858098726),(1136,4161183764),(1137,5704761397),(1138,391858252256002086),(1139,140753462083795),(1140,51682885672980),(1141,1121523316177961144),(1142,423386197755600925),(1143,1121531562716471480),(1144,77380587570808037050065044),(1145,20804255797),(1146,9335065932723455115348),(1147,999917878962176150),(1148,6936791021115222950025),(1149,123709488226454),(1150,972894631594459269),(1151,972894631594729605),(1152,20669964317),(1153,169330361147421),(1154,139104932954332),(1155,9187586561773535666345),(1156,13208364209916567396422),(1157,977380083239649332),(1158,56825896815999337094086789),(1159,423386199231971366),(1160,279256165802983444),(1161,32040039506532928642973762),(1162,589416252536829360949844221490565189181456),(1163,1035926878462746676),(1164,76472970819354883570466997),(1165,127008962683044),(1166,139104932913368),(1167,1008925071840690272),(1168,13577348634285194215472),(1169,21475344431),(1170,9445872495206566863053),(1171,3416405),(1172,1153045214162190481),(1173,1657381842846064677),(1174,9076843046387410722982),(1175,3514721),(1176,2892097),(1177,436900846270644272),(1178,1040450275608510614),(1179,1013428677710069965),(1180,626473226154803001119393161364),(1181,9445872500154973225117),(1182,122060287959175),(1183,139103322210492),(1184,4161241141),(1185,1112492474403037332),(1186,972894631258988692),(1187,1824013929413140486),(1188,169330495365156),(1189,7464798320405253933122178593194032),(1190,262470492037476332793191841836),(1191,846777897163399315),(1192,959370087072440467),(1193,9335169515514951745656),(1194,968383332164452484),(1195,484579372508127609298420768501293839138852),(1196,2531449),(1197,66524010545172),(1198,66527433310225),(1199,66527366127657),(1200,9335025395928627650708),(1201,454896551270359060),(1202,1044953874564694152),(1203,3416373),(1204,32988906012692),(1205,7674777876553801015432),(1206,1108004270019068039),(1207,972894631258988691),(1208,270245118056202276),(1209,66498779274588898083504276),(1210,69219120699700039325655188),(1211,9076798002144061571207),(1212,139104932921528),(1213,9445854497302006636713),(1214,614087781132900660422919422048),(1215,8120664112),(1216,1026919679208005684),(1217,6912720937),(1218,139104932823228),(1219,138553766912105),(1220,61151627840759841105760759754349355092),(1221,153934379589637),(1222,1013414380501647502),(1223,3383655),(1224,9335065932723052249140),(1225,9335052421375286984858),(1226,13134545706772720951337),(1227,102770058244436240212721684),(1228,136904298922168),(1229,139103322153148),(1230,1026937271394050132),(1231,9445872513899069612189),(1232,27716370470),(1233,175929175973948),(1234,9076816019291618558130),(1235,1153060609338491102),(1236,1445688469291941908),(1237,21475328041),(1238,1220729),(1239,108211847831768195333365839),(1240,9335079445721628975314),(1241,1044961022799683748),(1242,9076816018191502762162),(1243,153935184994309),(1244,1139537714419040418),(1245,9298203974172413624516),(1246,76171071437359852419358856),(1247,1139514621721690274),(1248,3449129),(1249,3984965147611575386129),(1250,959382182504931349),(1251,169328817643556),(1252,32040223973969267557703684),(1253,139102919516317),(1254,1139538264443338957),(1255,9335097462319832735908),(1256,9335160511064274591891),(1257,108210298332288151586324518),(1258,13208337187768913027151),(1260,1044961022799618212),(1262,188572754493532),(1263,130307430326444),(1264,9335160511064878760114),(1265,1044936280432255139),(1266,436900847075967036),(1267,21542453286),(1268,1153058409375523029),(1269,1153058410315186389),(1270,614084153469781915569363230840),(1271,9076843046387410657446),(1272,465557787601701684596250829162286296408068),(1274,193520556818449),(1275,98966516178965),(1276,16644513845),(1277,1787965337157812228),(1278,18790817809),(1279,21476286526),(1280,846781818058660489623374995460),(1281,1783483730447679532),(1282,1126035162746568767),(1283,4058770142156972343376),(1284,3984965147614998298672),(1285,1819512527667970077),(1286,141303956144228),(1287,29058629673),(1288,9224371956933029675165),(1289,120960977617053),(1290,120960977658013),(1291,9335160511064610136211),(1292,2531609),(1293,7674638254518985392264),(1294,1387155418031472676),(1295,76473118411300978417803400),(1296,71333560125763489279221905),(1297,4464571480832016187412),(1298,9224227824150620029085),(1299,170431214927919),(1300,70126147164342885991891080),(1301,8781695141198728511496),(1302,896269658469621777),(1303,4161142822),(1304,175938773254204),(1305,27917778992),(1306,12544222866021097381908),(1307,102767992528900091460362322),(1308,8117526762517664342163),(1309,138553766780969),(1310,50583239802900),(1311,9187586560124268249257),(1312,1126035162746544318),(1313,135255903920318),(1314,193529012559964),(1315,1531332181376016466),(1316,1121523316177952936),(1317,153935184723973),(1318,4026925076),(1319,4161142804),(1320,2293909),(1321,2293897),(1322,74961259836229473207877752),(1323,9445872502903752286414),(1324,1153060609338491070),(1325,123709689569413),(1326,123625283020393905364451332),(1327,20804427814),(1328,188022327517254),(1329,1441321209106374676),(1330,12027628455864977121286),(1331,8560320698775009263749),(1332,130307430121549),(1333,1044961022799282285),(1334,267426484283635801780595769380),(1335,139102651064525),(1336,13134568226422339821604),(1337,9445746397716005191887),(1338,7674638264415596716168),(1339,1153060607123431581),(1340,66497856833787026402869393),(1341,69823804902881143901438114),(1342,1139547610023649464),(1343,9076770979995400183955),(1344,1153058960070942910),(1345,991252),(1346,139104932700348),(1347,9335025395928627847325),(1348,1441203012210237461),(1349,136904701567160),(1350,626467483461813753774003617937),(1351,9335097462319832473769),(1352,9445840973305092604066),(1353,846777897163235461),(1354,6493974569610130817105),(1355,9076843046387410083975),(1356,1022420481855627428),(1357,127008962322567),(1358,1022418282630906004),(1359,1013428677844189334),(1360,9150431836806961201300),(1361,8449437547608159715461),(1362,1153058960070656111),(1363,9224493560170953719986),(1364,8560329700476370092167),(1365,1126035161672564847),(1366,1126035161671917631),(1367,127558852665523),(1368,42041906555944420478323907749364383901),(1369,1121523315305283753),(1370,1071978770998018193),(1371,116558702747783),(1372,9335065929974743187604),(1373,1117019159479001129),(1374,193520556802065),(1375,8120680496),(1376,8043748802220791185540),(1377,21476384816),(1378,1932097572764819485),(1379,1747442840008957956),(1380,77380587633858430155210914),(1381,13208337187768711561257),(1382,32946918338680239438708780),(1383,130307430383781),(1384,10000212072),(1385,170431214927879),(1386,7969930302377627287687),(1388,1153060609338359998),(1389,1126030763626258622),(1390,1031445275242807317),(1391,51509735027119074660946957828498800644),(1392,15053020599039849799746),(1394,1116968032187777040),(1395,16644513833),(1396,262474421489161483201370275844),(1397,21476384809),(1398,1445785779896647728),(1399,76171551124778208997392574),(1400,118761685926095),(1401,1139529467276443853),(1402,968371786755506323),(1403,1139534415481462938),(1404,118209647976595),(1405,3547144),(1406,3547156),(1407,7674638256169058181253),(1408,9150242661430939549736),(1409,8560262142083242008711),(1410,1117010915222388856),(1411,120411020517574),(1412,1044953874766020741),(1413,4464580466589988847624),(1414,20804255763),(1415,1657454962383061072),(1416,136354743525417),(1417,1531277205727518788),(1418,1153060607727689918),(1419,123709689569415),(1420,1540401502702059582),(1421,123323420585954960468557890),(1422,1126035161202802799),(1423,8117540287063797440645),(1424,1117015317564457080),(1425,74357498236005667501834374),(1426,71939646596761015184359593),(1427,544996035031523366),(1428,53199119357155448965939336),(1429,9224480046622621474994),(1430,193520556744781),(1431,222108462866476),(1432,202317321011280),(1433,13577290084190966644815),(1434,544991083806138388),(1435,18790817799),(1436,9224480039474923405475),(1437,127008492937429),(1438,1153060607593275554),(1439,1108007568553975958),(1440,59152755433121046056936128967443071012),(1441,1139542110049312935),(1442,13134824933800324931682),(1443,1837514832556367876),(1444,9445746397716005167311),(1445,8121024520),(1447,170437120507942),(1448,13134568226422474448964),(1449,2150165702038093121384051967574020),(1450,468430991934406694),(1451,1044953874093973513),(1452,10920940892388331683847),(1453,436900847075950640),(1454,130857387729111),(1455,13577299091390355341329),(1456,1026940575633997924),(1457,123314344747336099095494722),(1458,10920940921525859852293),(1459,3514388),(1460,9298118379386046660742),(1461,10367538570177045381128),(1462,3837138962656104972296),(1464,13134824933800324931652),(1465,1121527164670107874),(1466,1603340298196131908),(1467,9335065929974743187652),(1468,139104060448981),(1469,76472970796814341418229908),(1470,21475344401),(1471,53332622835720),(1473,76473708635052092945629341),(1474,981902380337037398),(1475,1837520880809984078),(1476,1108016365452378302),(1477,1531274456948449348),(1478,153934379515921),(1479,9335169515514481582200),(1480,74961370777932934717407352),(1481,959375034069352613),(1483,1819512527668027438),(1484,127008492609705),(1485,9335174019656952094761),(1486,197366498344998),(1487,1576312102623821902),(1488,1121517267924459668),(1489,32946955232168386186657838),(1490,9445746397715736682656),(1491,139104932954300),(1492,468400752277372936),(1493,1153045214162182304),(1494,27716468789),(1495,7859209291242790887558),(1496,950360688592978068),(1497,1044953874564259973),(1498,9335174032859279851704),(1499,9335065929974743072916),(1500,70125962651884296510505096),(1501,70126110225840185393381574),(1502,633901773896644844117984641221),(1503,20871364656),(1504,77380587498748243787415740),(1505,436900847076171858),(1506,207264452165712),(1507,125355600846953),(1508,1657384043480358929),(1509,486445940870971409),(1510,4058752123909836505136),(1511,986407079945396372),(1512,53332622688273),(1513,1044942874816946247),(1514,1035947774888738918),(1515,1153058960070656095),(1516,9335061429123894853728),(1517,77380587633858429484122274),(1518,1121526065091354820),(1519,9076770979996407218326),(1520,6678478045741919027240),(1521,68010194880076613185478804),(1522,10810269458237556883522),(1523,8265136760400524206236),(1524,468430991934406697),(1525,136904567349432),(1526,1121518367436087431),(1527,106394032307158056092573788),(1528,1031448024491663570),(1529,9445872506202488479932),(1530,8449437547608159789189),(1531,1603340847884836900),(1532,436900847076204631),(1533,53332488708183),(1534,9445872513899271258321),(1535,8120885315),(1536,23958855784),(1538,2453371927309674513482367604589356662573563933),(1539,8523368653935823323305),(1540,8120680501),(1542,169328817643540),(1543,2531348),(1544,633894821540024756092106277020),(1545,990910679573217413),(1546,118761685901447),(1547,53332018757661),(1548,1071984270166999255),(1549,18790916125),(1550,139104932921559),(1551,9334867750697129189524),(1552,810733704968315012),(1553,18791178269),(1554,29058834461),(1555,9076798001593970114695),(1556,7969952820925654245509),(1557,8302034753247350751389),(1558,990910679572783237),(1559,18791178293),(1560,227055460081702),(1561,981901280825409620),(1562,1031443076219551892),(1563,1387155418031472669),(1564,9335169517714511872120),(1565,1071984270166999238),(1566,71637267518359673010102420),(1567,9445746397716005167309),(1568,633901773896604304574244364498),(1569,140753462108350),(1570,8560329700476840345736),(1572,9335178530960543547549),(1574,959366236768223379),(1575,6789217066326523355284),(1576,1153060608197230765),(1577,139103322136766),(1578,70125593703468927250366550),(1579,1062977070777933988),(1580,1819630178432000029),(1581,139103321890973),(1582,227055460081726),(1584,981897982156013608),(1585,9224358429639392583858),(1586,102266997989525),(1587,15101255815),(1588,1130540411641463015),(1589,2150165702038093121384052504567814),(1590,9445859000901500125390),(1591,9445859002550767567054),(1592,71635791567149200395419796),(1593,135800155848732),(1594,8744801638765108428936),(1595,990910679572709523),(1596,1400676115739484201),(1597,1261111261904912548),(1598,1031443076219043987),(1599,1153060609338237118),(1600,911230263721344437424438910993),(1601,19931742246),(1602,9335097462319832539309),(1603,421967749342159459622588177011004198264836),(1604,136904768757944),(1605,1031445275242807444),(1606,9076843046387410346119),(1607,8744801644812892143752),(1608,8560320698774741164228),(1609,13577290084188818898991),(1610,15906668685),(1611,17614238560735379782372582666172153860),(1612,14610321265866765189166),(1613,11363649242107861958661),(1614,1139545961628704990),(1615,4103481413535201544968136076846042264111546412),(1616,1153060606586691772),(1617,188022327394323),(1618,170428396429350),(1619,74357461319995124302078087),(1621,188022998655063),(1622,32040076422541273222185026),(1623,13134550210374361784388),(1624,66498779337645340180627590),(1625,3763487110841554223108),(1626,20804059155),(1627,59243416400319521383055493),(1628,1044962120431952038),(1629,1062977070777655460),(1630,9445872511700381974702),(1631,544996035031523369),(1632,7464199112388218563836118896836674),(1633,999917878961578119),(1634,12683968532),(1635,32040297760945562395926534),(1636,9445872513898734256301),(1637,1022438075987951764),(1638,193520556818509),(1640,262463237744553761983627837444),(1641,382840057213919282),(1642,19948751844240868136501252),(1643,139104932970718),(1645,51682885672989),(1646,1008926177124515936),(1649,8154433770812364849288),(1650,7969952822025636069509),(1651,138550545391637),(1652,8120680495),(1653,103915929854108),(1654,8560329705974398263431),(1655,119687567288493311217205314),(1656,8117526774614708363397),(1658,32038784983802034472132636),(1659,1396172513494868009),(1660,1121526064957112484),(1661,153937332576264),(1662,991279),(1665,140754200355041),(1666,51509735027119074660960470826538598421),(1668,10920940892388331929617),(1669,269899643983874462136911577092),(1670,29059702822),(1673,995362045082476624),(1674,95668787273879),(1675,107598235323386772274356229),(1677,12684566576),(1678,2150098843603384418182525842767876),(1679,207263780880446),(1680,1657384043480219689),(1681,10847144917140509089798),(1682,10920936388788704559140),(1683,1842018981268070406),(1684,126034354081518715711144013),(1685,93098061459272188368846852),(1688,1139536065151598752),(1689,1153058410315161825),(1691,815247201609728157),(1692,138554371514540),(1693,77380587539285585618550941),(1694,8560221604188903317640),(1695,3023169),(1696,1139547610224754860),(1697,77380587615848981528486050),(1698,1040457421158686757),(1699,262470492295739762522475110406),(1700,1044961022799421573),(1701,74357498236005667501695111),(1703,1139547610493132969),(1705,92369916469353),(1707,1026943868463816800),(1708,56631359103055),(1709,70126220951326327857029282),(1710,810740300024455220),(1711,1035920281392980070),(1712,27716272147),(1713,1071984270166843558),(1719,193520556818511),(1720,3837138962656104972305),(1721,262463237855265752722788368388),(1722,139104932896952),(1723,9445872513899338244253),(1724,1139536613564719249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b617b826d064d 0x1c5c25484ad05ad 0x1e543d7892f0f62 0x327a16bc6330f5a) (w 0x101c16b851509d2 0xbb417b82f11296 0x21844528577064a 0x4bc0f482750c92)) (q (w 0x1ebc49787b10e2e 0x2f1c31987ad0f2a 0x2184452831e8b27 0x5dc3558848863f) (w 0xc7c274872d172e 0x101c2df85f704a2 0xc94176894b1892 0x9d443088a50aee))) (q (q (w 0x1e9446c87b10e2e 0x1eb43ca8c810fa2 0x192431987af125e 0x2f1c09785930fde) (w 0xf3428c41e983d2 0x1e540f484091a42 0x18cc3d787ad125e 0x32ca097c12f178e)) (q (w 0x43406a80650f32 0x1e9446c84610212 0x7a63d886c31316 0xc7e20f8add09b9) (w 0x9fc05b82571569 0x1184069806106b2 0x1ec43618109021a 0x104c04987a511b2)))) (q (q (q (w 0x10642098c608b27 0x1c1630a85548d57 0x1c7627484ad0a29 0x1bc43f2cacd1925) (w 0x101c19282f705e2 0x1c5c13a857715c2 0x145c3d687950f62 0x18cc3d7892f199a)) (q (w 0xbdc3f28a0a9047 0x118c0238b528fcb 0xb640108109021a 0x9c4505894d10da) (w 0x20dc396885704d6 0x1e543d886c30e2e 0x1194366871d0f5a 0x145425487a511b2))) (q (q (w 0x1ebc4978517080e 0x1c2c41142d98c66 0x1e9446c846505b2 0x24bc38e87ad0f2a) (w 0x91a16cc6330f5e 0xb5c13588239416 0x19243d887170a32 0x1b3441488370e5a)) (q (w 0xb5e31987af125e 0x282c4a6891510d9 0x1ec4364826b04e2 0x1b3437386a70e5a) (w 0x1a9e31987af125e 0x1a9c3da87e50649 0x20dc39682d70a26 0x1b343d887171052))))) (q (q (q (q (w 0x1ebc49786491902 0xb5e31987ad0f2a 0xbdc17880c9193d 0x1c2c13a8577064a) (w 0x192416c84eb05ae 0x4bc298871d0d9a 0x1ebc49787b10e2e 0xb5e31987ad0f2a)) (q (w 0xb5c3d288d90be1 0xb6631987af125e 0x101c16c870b0309 0x145428b8ccd08ca) (w 0x24bc3d288d90092 0x18cc3d687950f5e 0x164c630418585ae 0x1ff4319831f1af2))) (q (q (w 0x5dc273872709b2 0x1f843248c810f86 0x1e543d7892f025e 0x61416b86330f5a) (w 0x17dc0e2824c85af 0x8ac117878b03ca 0x10241688c9f0e5a 0xbb4324894b0192)) (q (w 0x9d43858577064a 0x61427584e905ae 0x1b9438b812f0a62 0x1e543d7892f0f62) (w 0x322a0c2c6330f5a 0xcda126c61b0556 0x934217842d002e 0x153c2528d490cae)))) (q (q (q (w 0x188c48d8165139a 0x357c1a586490a5a 0x4bc288817f0b12 0x4be0c28d530b02) (w 0x145c28a84ad15c1 0x93618a8922830b 0x1cb416bc2471416 0xc7e0de820285b3)) (q (w 0x11963968b97048d 0x12ea2f8c6cd05b1 0x1a4a353c5f5079a 0x25aa3c5c0e501ae) (w 0x320466a47e58826 0x43407280d7077a 0x32409781db0212 0x1ec436187030c92))) (q (q (w 0x1ebc49787a511b2 0x215e31987ad0f2a 0x32448ac71d0be1 0x4ac04e87b492d7) (w 0x145c28a800919aa 0x1e9446c80c90386 0x8c31987af125e 0x8c06a8cd493af)) (q (w 0x164c45388c293b7 0x1f1426c872702ee 0x19e22c9c8010fc6 0x229e2eb855f18e6) (w 0x1ebc49786a70a31 0x229c64b87ad0f2a 0x9c449046a78fe6 0x1435a8ae10abe)))))) (q (q (q (q (q (w 0x1a940bb86d30faa 0x1ac49c86a10d3e 0x1a9c26c830512ea 0x92c18883130b26) (w 0x10a465a8b0d08c2 0x13a464089db0012 0x8c4eb84e709d6 0x42408680d3077a)) (q (w 0x32409781db0092 0x1ec436187030c92 0x1ebc49787a511b2 0x215c31987ad0f2a) (w 0x32cc0728a228497 0xfbe02583ef0abe 0xe5a2c9c7290db1 0x287a34fc5a70696))) (q (q (w 0xcec4b946a78b4e 0x16fc3b885390322 0x26ca29cc52b0cc6 0x9c2a147298b4e) (w 0x162412547f3804a 0xf541e8854e90af 0xb0c4f8810c87a3 0xc5438186c311b2)) (q (w 0x39406b87b10f4a 0xa14511862f1812 0x1624064884b114f 0x92c09781db02ca) (w 0x18bc5708bc492e7 0x12c0e684270db6 0x30c4231845f062a 0x1fba4bac8d918ba)))) (q (q (q (w 0x101c3e8896b0712 0x42428b80d3081a 0x25d438686b90ebe 0x22942ac812f03b6) (w 0x32d21c4c24b0b1e 0x240d38233063e 0x8c1de8d371892 0x42408687ef00c2)) (q (w 0x12438b86c30be2 0x26fc4528649052e 0x1ebc49788d911ba 0x1604097862f0f62) (w 0x2d8218fc24b0b1e 0x69c2e782b9155e 0x34c3938d371892 0x1d7c2f881090fde))) (q (q (w 0x26fc18f870d0d72 0x139c27584e91732 0x19242c788a50712 0x160409786c50fae) (w 0x271428a431f8496 0xe2635c875f0212 0x34c6a186590571 0xe264ba838892d7)) (q (w 0x139c3d4896b0211 0x185442b88ad0712 0x155c3a18617031e 0x16040ed834b0e52) (w 0x4bc18f81ad0496 0x4bc18f81ad1236 0x1fc2097c0c912e6 0x4419b424b8b12))))) (q (q (q (q (w 0x6240c78728863f 0x246c0d681648713 0x25ae33b810890af 0x14e40c886111039) (w 0x207629586291542 0x9d42658ac3127d 0xe4a4b9c7b10e2e 0x216c5fe83590896)) (q (w 0x192433e83cb1362 0x18a42d584810996 0x1624319812f1062 0x19f459e8c528797) (w 0x132c1e58bf110b7 0xf2e09788310ffa 0x170433182ed0511 0x225c423897d0b7e))) (q (q (w 0x346c528881c8513 0x1be436180490512 0x263c0e387a70ede 0x18cc3d882750f4a) (w 0x16241e588970c92 0x1bba144c629025e 0xbc417b838712d6 0x13643f68327064a)) (q (w 0x14ac0e382750512 0x4bc44d885d112e 0x263c3d886c30e2e 0x16241e586330f4a) (w 0xa262168a12838f 0x198c2df81a50bed 0xc9c17682f105ee 0x1ec437287171136)))) (q (q (q (w 0x14c431987ad0f2a 0x157240ec64904ea 0x348466e8061080a 0x10bc216833703d6) (w 0x6d42a585bf0b92 0x2e0c3318c8b0322 0x20743f6830501f2 0x9d4324895f108e)) (q (w 0x1b9409788110c52 0x18cc3d687950f62 0x1e1240ec34b0b12 0x2b342e3842703d2) (w 0x1e543bb85f7078e 0x9d419382f70f5a 0xbdc0d287b10e2e 0x9d4437832705e2))) (q (q (w 0x13645ec87ed07ca 0x1b940e38531103a 0x226c31987b10e2e 0xf2c2c4812f10ba) (w 0xe740298392834b 0x7a64b98632838f 0x6960d283cb0b12 0x226441a8d5f03d1)) (q (w 0x13720d2c12f034a 0x2b4c34841e981c2 0xebc60843cb965e 0x34c4280884102f2) (w 0x192433e893f0e82 0xd74231481d8996 0x226c42e819c90df 0x42433b8822833b))))))) (q (q (q (q (q (q (w 0xc1407c853892d7 0xd544b5453989b2 0x211c29c87ed12e7 0x1c5c1c3819d0a73) (w 0x1e9c3b787b10d86 0x18cc3d2898f11b2 0x192444d885d0a56 0x23cc29c419d825e)) (q (w 0x1b0c38187170392 0x23643d3876f0f62 0x14ac31987a5131e 0x674097889b10ba) (w 0x1254397419d8c92 0x70c146886b195a 0xd0438d86850852 0x2fdc5a883c1005a))) (q (q (w 0x2de433e85bf1082 0x1e9c3b7812f0092 0xd545ff84cb0a56 0x1e944c789d511b2) (w 0x1b140ce86490c66 0x19f42f28632833b 0x225c265893f05da 0x90c4b94341825e)) (q (w 0x212453b85670fde 0x8f42e983db0682 0x132c5bc867d127e 0x225c4308815114a) (w 0x1b0c38b812f033a 0x1e944c788d90f62 0x8020cec6c50c66 0x1854394434181a6)))) (q (q (q (w 0x17960d6853997e2 0x16fc2fb83ef08c1 0xf2c20f854f04e2 0x35c07284571996) (w 0xd2c2d384dd01a6 0x217414288f30586 0x23643d887031136 0x18cc3d687950f4a)) (q (w 0x76c11887ed09b2 0x3e46654231825e 0x7244b587ed09b2 0xd541a587290a52) (w 0x1b0c38b889b10ba 0x1e944c788d90f62 0x8c442381ad0c66 0x1372118c589025e))) (q (q (w 0x67411884cb0682 0x2c5c1ce419d834a 0x6762c4819c8463 0x4bc0ce881d1131) (w 0x216c6024341852e 0x212c3fa89bf0486 0x19f449f85bf0682 0x21940d281db16f2)) (q (w 0x4bc44c84cb102e 0x5a1a0c19d1146 0x25845db842d068a 0x13fc52884810f72) (w 0x7a43f881790902 0x4bc44c84cb102e 0x67431587b10d86 0xfbe391896a83d3))))) (q (q (q (q (w 0xd040f485e51095 0x67444c84cb034a 0xd0636281e9825e 0x6bc3c480710461) (w 0x2fc429c8821085e 0x16041a084810696 0x67444c84cb03d2 0x2c8a0cec12f034a)) (q (w 0x220a0d2c60d0c2e 0xfac10641e984ee 0x99c59b86768463 0xb3c2a687ed0212) (w 0x20c444d885d0c52 0x1b0c0ce8165025e 0x672133c62d0f62 0xef44b5434182ca))) (q (q (w 0x226c42e810d19fa 0x1ec436187030e2e 0x4bc31687a511b2 0x1b641f3894689ff) (w 0x24214800508c2 0x42408683bd0046 0x12432486630b7e 0x76c42e819d0ab2)) (q (w 0x23643d886c30e06 0x18b43d687950f4a 0x1fb418284d9052e 0x4bc133834109fe) (w 0x3232002c12f1aae 0x99e30a860b0b42 0xf9e3318acf0571 0x13fe3dc8ca7137d)))) (q (q (q (w 0x210229cc3db0cc5 0xf9a293c5270c92 0x1854216834509fe 0x2edc30586110c32) (w 0x13fe24084cb1572 0xd143fe8aeb07cd 0x2edc27f86110c32 0x294424084cb1572)) (q (w 0x18cc3d887170d86 0x13fe0028341033a 0x1ee40c589ef1671 0x184430a8267068a) (w 0x168455c8bb70c16 0x1b0c52885e58902 0x67427f86330f62 0x26b42f244ff800a))) (q (q (w 0x67400284ff178e 0x33741b68d3c800b 0x10bc2168337152e 0x294464544ff8c16) (w 0x1b940f487cf09fe 0x195c31987b10d86 0x4bc0bf8831015e 0x273442b81910312)) (q (w 0x14b42cc834b0a9e 0x67448d8341036a 0xdb41c940af800a 0x20840798337162e) (w 0x132c2408be317e2 0x172c1a081b5015e 0x16640c4854f10ae 0x14296891b0696)))))) (q (q (q (q (q (w 0x1c5416c4005833a 0x31241ed83e6815f 0x2a1c22c86110c32 0x3e42a683050c72) (w 0x1edc519412f89b2 0x67665085d282ff 0x7a627c847b08d5 0xd061b485a10af5)) (q (w 0x2a8a1f3c47d0941 0x16742ba44ff81f6 0x6fe0df8d1c8ba7 0xa1406b80e50586) (w 0x18e633e8a568bcb 0xdf45fe8d4910e5 0x2fc45fe468598ce 0xc2236cc4bf0c96))) (q (q (w 0x18243308cc90d0a 0x47c090833108da 0x192c1d98af702b2 0x12fc28e852102f2) (w 0x221421686d88767 0x1241d988928d0b 0xece25f851d0d0a 0x34ca342cd3f0bf1)) (q (w 0x192c25f8bfd0c3a 0xece25f851d0766 0x1f2c13c8d1b0cc1 0x12fc3258049000a) (w 0x6240da83ba8db3 0xdd41be83310e86 0x1f321becc6708da 0x2ff41be86d78dae)))) (q (q (q (w 0x14740bd83b30db2 0xc240ac811f05da 0x8f429081790242 0x192c25f86610cba) (w 0x47c57b86d6823f 0x1b64325866105da 0x12fc290817b0766 0x4866008b50823f)) (q (w 0x5660c6818f0c35 0xdf642180491089 0xece00280490eb5 0x2e92290c4f714e5) (w 0x12440546d789ee 0x12461946d9901e 0x18542bf471b970a 0x32722bfc62708d6))) (q (q (w 0x18940f447238c4a 0xa26262828883d3 0xdbe2f0836f1875 0x1ede08680230211) (w 0x1ee60e5835d16a9 0x1af458687b70d25 0x1fb6386871111ba 0x1a8e31284f90d45)) (q (w 0x15923fac6490cc5 0x20760868045008e 0x434145804519a1 0x33a416082c50f6e) (w 0x1ec43818b0d0d86 0x186423548218c5e 0xcdc23548578c1a 0xc443514861866a))))) (q (q (q (q (w 0x1bc43c285c690cb 0x251e2cb85529107 0x2586024800510f5 0x15ea4b9c079105d) (w 0x189c1b4818b031e 0x140c4614975901e 0x141be497d8a12 0x29f436c4845908a)) (q (w 0x17cc69c46d98c86 0x62410885530aa2 0x19ec65e49c5831e 0x10ac0ac49d78c3a) (w 0x13e439141598c92 0x56631281588e47 0x4ea4edc5c90aa9 0x172461e413b89a2))) (q (q (w 0x60a4f7c4db0cc6 0x60e31283fd0802 0x18c21fec425087d 0x6244ec44258b1a) (w 0x8442a885d5031e 0x7324ecc18f0312 0x5643c341cd808a 0x3c43983b313e3)) (q (w 0x20024f9c0150032 0x34c07486af183e 0x1582357c189031a 0x16f21afc56306be) (w 0x287e2c4862b0d5e 0x1abc03c8b350f3d 0x16643ac85a10ea6 0x287c40b83b312ea)))) (q (q (q (w 0x202c00a800f0032 0x64007887313e6 0xa024f9c825002a 0xa0610289e300ee) (w 0x278e3fe85a90592 0x1243c3847f1389 0x27162d189b31016 0x540078019102a)) (q (w 0x27cc412818f0312 0x1be41428c9a943f 0x1fce07287f30ee6 0x259c3b78a711935) (w 0x1fcc087419f833e 0x39450f819f0d76 0x1244018786833f 0x27123f9c9b31016))) (q (q (w 0x62400a800f0032 0x200e4f98825031e 0x18843fe85a9120d 0x643c3807908fe) (w 0x17ca483c015001e 0x1243ad89c5890a 0x27cc00a8019001e 0xac3b7853c943f)) (q (w 0x9d45b28b6d0dbe 0x1d4c29580670336 0x27cc2ce85a90f12 0x3c00c88030eb2) (w 0x1d6c24285f3002a 0x200440189070092 0x640078825033e 0x2b0a0cfc9f3002a)))))))) (q (q (q (q (q (q (q (w 0x1edc3608ba70e2a 0x63c0c48cf88a7b 0x16fc13a853c8dbf 0x8444f189f3033e) (w 0x27cc10b818b0312 0x844140453d904a 0xa0610b818b0312 0x3941428c0f1935)) (q (w 0x241e13a8b6c9007 0x1e7c36f88030eb1 0x640cf85bf0a7a 0x67e4f98015001e) (w 0x5962ce816512e9 0x5400780190fe5 0x14f62d1818f0312 0x9e410180770f41))) (q (q (w 0x54007801904ca 0x275a36fc18b0312 0x1b7a10bc2170622 0x27cc13a87fd0b52) (w 0x61467789f08dbf 0xa144fd80090d9a 0x1d6c2ad87ed161a 0x42408680450d5e)) (q (w 0x237435e892f058a 0xc9438687110e2a 0x201400a800f0032 0x25d22adc6df1036) (w 0x1abe4f9859d143e 0x67c4f982170ab5 0x20920cfc8250d5e 0x1d642c1881702ca)))) (q (q (q (w 0x160414082c90712 0x3c00a89f3033e 0x85c47141658032 0x202c3ee8975104a) (w 0xa04164879f02ca 0x206c00a800f0032 0x5964f9819f0b02 0x205c40a86af13b1)) (q (w 0x5943a9858b0b22 0x160400a800f0032 0x19fc4084165833e 0x5944088d0302ca) (w 0x2fcc0ce8bc0833f 0x50c293419d8996 0x217c0ce82af0612 0x84424184cb0a7a))) (q (q (w 0x209434086d9043a 0x334a0a1c1651022 0x13ec49d801d05ea 0x11f40cf8217050a) (w 0x50c40580490f0e 0x20940b288110d02 0x6400780150f3e 0x20444128c5b003b)) (q (w 0x279c18e419d82ca 0x67407f82b905da 0x1d4c10b81c504ea 0x1b640a1801d0592) (w 0x640cf8789104a 0x62400a800f031a 0x21b200ec1651022 0x62c1a0414390ca))))) (q (q (q (q (w 0xecc3c38627031e 0x64007801d10e6 0x3fc15b81df002a 0x744398189031a) (w 0x5640078019002a 0x7443983b30f0e 0x67600a8019001e 0x6240c689ad0571)) (q (w 0x6400a801d10e6 0x16240a1419f801e 0x67c176819d0f12 0x59440883b30f0e) (w 0x6400a801d10e6 0x27643eb4143801e 0x50c186419d8b02 0x31ea0cfc211043a))) (q (q (w 0x1ec43618189031a 0x50c0ce819f0c5a 0x64007801d10e6 0x9e41934143802a) (w 0x6362d382ce8313 0x59440883a31049 0x50e0a18825060a 0x1ff40cec6270681)) (q (w 0x62c2c48595102e 0x3c00e8873031e 0x20920c5c0150032 0x3c00e88730766) (w 0x1f7a0c7c0150032 0xbb417a88250746 0x18cc3d886f9181a 0x74439880b01d2)))) (q (q (q (w 0x1e1c0c581430f3e 0x5400c800f031e 0x209200ec1651022 0x63c3c3801d02b2) (w 0x3e00c800f002a 0x5623f85a90be5 0x21cc19487371041 0x9d43a98271002a)) (q (w 0xce4457401d864a 0x1924312800f066e 0x1da400e870d11ba 0x17dc2c48788803b) (w 0x88c138822f14f6 0x36434886ef048e 0x42408681bd008a 0x1b0c3ca82c30f6e))) (q (q (w 0x1ec43d687170e06 0xca439b83390c5e 0x1d6a0a1c00f066a 0xa3c2eb814308ee) (w 0x186c33c88730506 0x21843b486490752 0xce418a83130a1a 0xc440078625066e)) (q (w 0x11dc4304143803a 0x2d820acc00f0c4a 0x28743a987891a8a 0x259c2ca85890b1e) (w 0x30bc07486bb09ba 0x186c14181590eb6 0x189419b83330672 0x3c1dd83b1076e)))))) (q (q (q (q (q (w 0x21cc0a1879f0c92 0x7418887690752 0x9c4410401d8a1a 0x39c3484143864a) (w 0x11e422a415981b2 0x1cc4392835e82cb 0x63e2ce8b228317 0x26ea0cfc07f0299)) (q (w 0x187c0c741df8b46 0x8462428450831f 0x192433d859d18dd 0x146427384050726) (w 0x424361876b0a2a 0x2ddc06984a919ba 0x1f9c24284550422 0xccc3b483b30e36))) (q (q (w 0x745c28337066a 0x3c1d883b70776 0x8762d289ba842f 0x2caa140c31117ad) (w 0x19f408f42b78c9e 0xc7620c8396861b 0x14e2194cc911375 0x3b21c4c60f07b2)) (q (w 0x1ec438b852b070e 0xb02076c7a5131e 0x221d1c6b50626 0xece0648b0d11e6) (w 0x255c0f0822503e1 0x3b44bf886d05b6 0x1dbc2958003000e 0x522001c6310f4e)))) (q (q (q (w 0x834003c52b070e 0x125400182d507d6 0x35c05e872f10d6 0x1c5c2958b4b09ba) (w 0x263c3d3876f0f62 0x85a001c6310f4a 0x2c5c00d80ed8022 0x19fc0c04149882e)) (q (w 0x1bc3234181890e 0x120c088885e83c3 0xf6c5de863a8223 0x1164478860b0c22) (w 0x1dac48a41f188a6 0x42436086c30e2a 0x1a340f542db9ab2 0xeee04680b283d7))) (q (q (w 0x12560e2852b14d9 0x432293c03f0e41 0x349229cc9c71432 0x16a44f5453d84ea) (w 0xfc01d81648ab7 0x53c23641658856 0xfec1ff846c829f 0x1a366a58b228c77)) (q (w 0x1abe26b84c50021 0x8a6117822912fd 0x316236cc42f0df5 0x14b44a346df8cee) (w 0x1c8626284528df7 0x114a28fc4cd0a3d 0x1d8239bc42f01e6 0x2d9a28dc76b0a36))))) (q (q (q (q (w 0x384488475b81c6 0x26644504769850a 0xee427147878c7e 0x40449a4789875e) (w 0x2b041b180108f43 0x1e7c50b80dc8faf 0x33b43138a8f0682 0x357448b852d0b36)) (q (w 0x15e21a0c5811302 0x156c165479f8bc2 0x1f76429867b0c3a 0x18a43ee890b0c7d) (w 0x14923eec8530872 0xdf23efc63b02c2 0x563ee8853002a 0x11fc42982cb0c7d))) (q (q (w 0x214c00a87dd06fa 0xdf6219801c802b 0x62e59689af0315 0x21023eec5a90595) (w 0x2db23f9caf317e2 0xcda0cdc19b01ce 0x101c48948039986 0x204613b8d08900b)) (q (w 0x146240bcd6115d1 0x1ea408646978d2e 0x206e4be88f68f53 0x344a420c1af0e51) (w 0x101420888470682 0x1014272485f908a 0x264442384a910c3 0xd04422485f90be)))) (q (q (q (w 0x217e429885f0683 0x235a39cc7390cf1 0x21961fb83f311ce 0x188423c842b08d5) (w 0x2af4498818890d7 0xd2c30a81de915f 0x2142473c485186a 0x422478c85f002a)) (q (w 0x1ec4361890b93ee 0x541a08850922b 0xae01589c88683 0x11b40378101042d) (w 0x2144422839b1612 0xac21f4917802a 0x33042ff8513087a 0x85a015cb2d0316))) (q (q (w 0x32c0d2859b8b36 0x10c4251861b00b2 0x15ec2f089cd1186 0xda45ae852d0b32) (w 0x5442888450c4a 0x1e8c30d41a58c92 0x72c06c8cd48947 0x1edc084810d038a)) (q (w 0x11dc421883f164e 0x192464087b10d86 0x1ebc497847b108e 0x211431987ad0f2a) (w 0x21440d2884b0682 0x12ac4894931802a 0x17bc27285171277 0x25f433c8311157e))))))) (q (q (q (q (q (q (w 0x320448a87c51af2 0x212c31286490bb2 0x2cb449885d716ba 0x1ebc3d6892f0f2a) (w 0x11dc42388430c66 0x116c426883f08f6 0x544288341108a 0x1394596893a9263)) (q (w 0x9242f788430a2e 0x269c1888657157e 0x20fc2e4897d0cf2 0x1764312845b109a) (w 0x1ebc4978723108e 0x2d74425862b0c92 0x21441a088450bae 0x7f43314657802a))) (q (q (w 0x139427384a90cf2 0x1ebc49786490a2e 0x12a452241fd8c56 0xbb418887f50cf2) (w 0x7f42f78327157e 0x211c32486250cae 0x24bc3d887170e46 0x21142eb862b0f5e)) (q (w 0x7f600a88510682 0x10ac1248af10375 0x24c400a8851108a 0x1394203802a8377) (w 0x122c26387e30e7e 0x211422d884d107e 0x249c42181fd0a62 0x24bc3d2898f0f4e)))) (q (q (q (w 0x18b43d687950f5e 0x21440d2884b0376 0xae2548341002a 0xac4618d791229) (w 0x24bc64087c51086 0x1eb43ca86490f5e 0x2bc41a081bb0c5a 0x24c400a8851108a)) (q (w 0x139c16e86788bdf 0x1f8c1f1873f0476 0xd1c6bc84190cc6 0x192442286250b92) (w 0x18b43d7892f1086 0xd0400a88510376 0x158430082c08477 0x19e4235831106b2))) (q (q (w 0x24c42f7823b12fa 0x1c0c422862503fa 0x1f143d2898f0f62 0x19243d7892f1902) (w 0x212c31687ad0f2a 0xd0400a8851034a 0x230c3eb8ab48477 0x32043e2880112fa)) (q (w 0x1e5432487af125e 0x10c41a0862d0f5a 0x5442888450476 0x1f8c4fb8a348caf) (w 0x107c32b8d791277 0x1e9c49388430476 0x1ebc4978c810f8a 0x18b43d687950c92))))) (q (q (q (q (w 0xd0400a88510376 0x210c6bc89f68477 0x200a32bc7c50376 0x25f43eb839500e6) (w 0x10fc21e833b0cae 0xac2f7841f0866 0x211440084a910be 0x1e9c49388431262)) (q (w 0x1ebc4978c810f8a 0x18b43d687950c92 0xd0400a88510376 0x1ec40308afa8057) (w 0xd0400a88510c5a 0x101c1148acc8bdf 0x9d43bb85f70812 0x1f5c2d3848b104e))) (q (q (w 0x200441f8395073a 0x1e540fe89310a62 0x17bc1a0862d0f5a 0x8a600a8851108a) (w 0x210c21e833b10c2 0x6ec31687a7124e 0x10f600a88510682 0x17fc23583590ac1)) (q (w 0x28543eb45ef883e 0x12cc3f1802b1002 0x263c4be85ef087a 0x694425862d0f4a) (w 0xd0449881fd0c4a 0x210c00a8851108a 0x15243fa45ff8376 0x179c114891705fe)))) (q (q (q (w 0x17fc58388c30826 0x17bc21e84b30fc6 0x7f4498880112fa 0x263c42188450c4a) (w 0x24bc64087c50f4a 0x1eb43ca86490f5e 0x69442581bb0c5a 0x8ec1a0801510a2)) (q (w 0x33ac33142298056 0xebc2e48d790bd2 0x1f1411d802b0452 0x1ebc49786491902) (w 0x69431687ad0f2a 0xae1a0801510a2 0x34ec25489f7087d 0xa9c12f85210bde))) (q (q (w 0x1c8c351867d09f2 0x24c4400802b108e 0x210c422862503fa 0x1e944c787a7124e) (w 0x69442581bb0c5a 0xae1a0801510a2 0x23c43618a8d1215 0xfc31883970f62)) (q (w 0x85c42182090076 0x40c0808b3b059a 0x209c2d080770a1a 0x99413c82750f8a) (w 0x21141b483411002 0x83201fc01510a2 0x17dc4bf80e30b86 0xc5433c85d70212)))))) (q (q (q (q (q (w 0x212442683110626 0x1b0c32488450c4a 0x18c43d687950f62 0x5442883410056) (w 0x6ee20d8928834b 0x2cec42181a5157d 0x5442888450a1a 0x1a8201fc03f034b)) (q (w 0x335403580bd0746 0x13745a587b7103a 0x2124295884d107e 0x263c3d886c30e06) (w 0xfc425862d0f4a 0xac1a0801510a2 0x9d413c826b04e2 0x1bbc33b820c817b))) (q (q (w 0x137440e82d107d6 0x2f41928327000e 0x1c5c361876f131e 0x18b43d887a70f4a) (w 0x20fc01f884b0a56 0xac4248341109a 0x17da01fc01510a2 0x2f631285c3163a)) (q (w 0x213410681251229 0x210c2738b3e83fb 0x1bc410681fd030a 0x2f40d2884b000e) (w 0xc4416886a3108e 0x213441f8325064e 0x192442286251092 0x263c3d88717007e)))) (q (q (q (w 0x1e543d7892f0f4a 0xd0401586330f5a 0x206a05ec01510a2 0x2114215847714de) (w 0x80a0d2c01510a2 0x24240de85ed168a 0xda4425852b0aca 0x206c23a837f06b2)) (q (w 0xac424834112fa 0x5442888450c4a 0x209c03b8265007e 0x7f613c87c504ea) (w 0x62c19f85ed16a1 0xb4c3978423065e 0x2454092820d05aa 0x20fc29589af103a))) (q (q (w 0x2124422845b109a 0x1b0c01f81a51086 0x263c3d3876f0f62 0x18cc3d7892f0f4a) (w 0x5442883410056 0x62e05e826b04e2 0xe24650866b1831 0xda42d088cf08ea)) (q (w 0x13e431c42298c4a 0xb360c588470477 0xf0420c82291096 0xfc42281fd075e) (w 0x1e944c787a70ede 0x5442883410c66 0x1f1413a882700ee 0x8a617680bd04f2))))) (q (q (q (q (w 0x214442285590599 0xb361e083af002a 0x99c4678349066d 0x1064166884b06d2) (w 0x9d441380771002 0x10cc05e82790f8a 0x5442888450452 0x212c2d0836e84cf)) (q (w 0x23ec4238b2d0316 0x185421882671186 0x69442188450452 0x18cc3d7892f007e) (w 0x209c00a88510682 0x1d720c5c0bd04ea 0x2dc17f807f026e 0x60c2f389150166))) (q (q (w 0x186421888c30826 0x20044be81fd0cf2 0x69442186490c4a 0x263c3d3876f007e) (w 0x209c03b82650f4a 0x211413c87c504ea 0x286a09bc01510a2 0x1dc20f893b0102)) (q (w 0x212a0c1c419108e 0xd641b485d71212 0x60c28684750cf2 0x21b418886a3026e) (w 0x9d43e288270316 0x263c05e826504f2 0x18cc3d387a5124e 0x189401588490682)))) (q (q (q (w 0x192400a8851108a 0xae01f81a51086 0xd2c21780f108ad 0xae0158852807f) (w 0x2fb417480c10669 0x8ac2a140bd90d6 0x60e2628a10826f 0xf6228803d094d)) (q (w 0x31b205ac08d0169 0x97c4d3418b8c9e 0x69632486731592 0x11e460980bd1741) (w 0x263c42741fd8856 0x15ec1bc86fa8453 0x14b42d181f303f2 0x944ad42678c3e))) (q (q (w 0x782166ca4b01ca 0xdc1f141e18832 0xb5621a89a4806f 0xae2174c4351369) (w 0xd060d98551047a 0xd262a98a670665 0xd261a481b5042d 0x276a1d1c43113c1)) (q (w 0xd4e0da801106a6 0xade2f082b7002d 0x106e07780f5042d 0x10f64168049105d) (w 0x85a22bc1b31121 0x124449452186da 0x31d45ee4543910a 0x187c54b836d068e))))))))) (q (q (q (q (q (q (q (q (w 0x26ea2a4c52d0b2e 0x1c0c1de456587be 0xef63d288d90f62 0xd861b085931a45) (w 0x164e4c58b3713f5 0x6d415a8291042d 0x12c1d945ed8576 0x347c08482c50f6e)) (q (w 0x17be3d886c30e06 0x17fe1608d230585 0x1f9a31cc67d0349 0x5c232bc4bd0992) (w 0x16246af46a1822e 0x1d7626588f48df7 0x30fa186c4f30619 0x120449b47c58992))) (q (q (w 0x174e30f85d28fc7 0x2192088c6810221 0x10b40c148018a12 0x16be2d788828307) (w 0x27ba1b0c04b06c1 0x9cc6b848038c92 0x3ae06b80ea84e7 0x66a24ac5870929)) (q (w 0x161440e419b80ce 0x166e54d859a8b0f 0x22ca40dc5951079 0x12440d481d8b12) (w 0xa0c45d481b83ba 0x34c07380d90682 0x15441a385bd0baa 0x1c0c2c081ad078a)))) (q (q (q (w 0x16243d288d90f62 0x1244c3881d0a5a 0x339c2de434183ba 0x206c024862f0682) (w 0x46408a80ec8683 0x16f627c8638878b 0x222c31cc04910f9 0x209e1a785529037)) (q (w 0xb44160483f8b32 0x166449642d385a6 0x1162421c6270a5a 0x782422c52d0aca) (w 0x3c463b41e18102 0x21261648ab2908f 0x212e024800510fd 0x20b2426c2ff1891))) (q (q (w 0x207a427c83d000a 0x1f7614b83e70fba 0x214a207c40f1079 0x20f420782c90fba) (w 0x11042c08466881f 0x20f420788951172 0x221a207c67f0c3a 0x187433f840f0ab6)) (q (w 0xf645dd440f907a 0x1a45d444418726 0x7140dd87db08cf 0x12842a285811166) (w 0x103c13a84870cfe 0x103e63c82c28377 0x236a3eec19103d5 0x1ec43d28703131e))))) (q (q (q (q (w 0x10962c681c5084a 0x129a09dc13b0fad 0x2fc22c6c1190982 0x22f240fc42d097a) (w 0x214e0dd88518682 0x42459b8b2d1a8d 0x1b0c3af84e909d6 0x298442fc74f11b2)) (q (w 0x21d445c818f06b2 0x214c45088510a5a 0xc443434861907a 0x15460b8a2f0ff2) (w 0x1a342bd833b037a 0x15241b681df0f3a 0x187441e827510c2 0x2284428852d0dd6))) (q (q (w 0x336c3fc41df90a6 0x1540ba81190d0f 0xdb43ce868d0af6 0x2144375861d0a92) (w 0x12ac43340558a5a 0x2f0c4748b370d3a 0x29843a786c30842 0x22e402a818f06b2)) (q (w 0x2284428852d10ea 0x15641e81df10a6 0x77c02a831105c1 0x1a1a02ac83d04ea) (w 0x139c41282cb1a6e 0x173430e866b0c7a 0x141c3ce834717ba 0x228412d85e300aa)))) (q (q (q (w 0x15642886eb10a6 0x77e41e8a3b0b02 0x20f40ef858b1165 0xb8657085f483bf) (w 0x1d7c03286931635 0x12ac57d80e701b2 0x2f0c474874f11b2 0x28022a4c4211196)) (q (w 0x914084810d01b2 0x22e42a445cd8842 0x214c450883d10ea 0x1afc34585b88d0f) (w 0x1c9442f84610b9a 0x12c434384eb19de 0x77c21088751172 0x214c450883d04ea))) (q (q (w 0x28043458b588b73 0x173406c86bf1966 0x217c51e84eb08c2 0x9d421085490336) (w 0x21d445c88ab0b72 0x77c41e88531142 0x66c2cb80548337 0x2bf202ac8511166)) (q (w 0x2f343cd84b116a6 0xc8c1ad87b90eee 0x21d42a484e90842 0x9d45d480671172) (w 0x22840ef8055038a 0x2aaa0cdc83d10a6 0x104c3ce819b0c9e 0x25941cd87db080a)))))) (q (q (q (q (q (w 0xc445d4806100d2 0x152451784e70c3a 0x214443a88b904ea 0x2284210832306b2) (w 0x77c02a81c510a6 0xd1c18e45b9907a 0x193c08c8738863b 0x1a8403f82208b9b)) (q (w 0x2ad420085e70162 0x1fe40bb85cd0f3a 0x20941cb833b182e 0x26ec2eb8b888163) (w 0x2c420283850336 0x18403487db063a 0x28bc5d484e70622 0x16e430e82750a92))) (q (q (w 0xd642ac88751172 0x214c45084210646 0x21442d181df038a 0x1a4a058c055107a) (w 0x237468b83ad196a 0x1aec35c876f1a52 0x66e29581c50842 0x326413881950929)) (q (w 0x1a444fd83870dde 0x93c65a82c50ac6 0x14ac0e288dd131e 0xeb46938108849f) (w 0x93c39e876d1072 0x1ee4274819b048a 0x714210832306b6 0x170c29d419b8a56)))) (q (q (q (w 0x1a441c386ef032a 0x1c0c3bd8245058a 0xa3414586b90eda 0x243c618874f0e96) (w 0x22ac295819b1196 0x21d445c87b90162 0x77c42988a10842 0x15641e8055038a)) (q (w 0x2c632785070ce5 0xc54258871508c9 0x238c51e86c109d6 0x1d8c210810911d2) (w 0x228443a88b901d2 0x34dc3fc419590a6 0x10844128a3d0966 0x22844288195002a))) (q (q (w 0x313c3fc419b90a6 0x69c0cd80d301c6 0xb24103820903a2 0xe42c08851002a) (w 0x66e45c8055032a 0x1f6c59284e71459 0x86413d85e31732 0x22e401c8581041e)) (q (w 0x214c4508055032a 0x106c0d381b083bf 0x1fe20d8cc4f1a6e 0x20940ef81b10f7e) (w 0x65400a82c90842 0x214c450885100aa 0x249c51b419b8336 0xbb435d88f9129e))))) (q (q (q (q (w 0xa4413c874714a6 0x1c403b82170fb6 0x10840cd806100ea 0x1540ca80150592) (w 0x66e42988a110a2 0x2a6417d8ab703b1 0x10e441287b3153a 0xb24104820504a6)) (q (w 0x22cc2c188ab035a 0x160442880150336 0x22e402a81950072 0x12cc17688ae8363) (w 0x1f6c14887f90566 0x1dc10b81fb0836 0x6b40d8807500e2 0x66c45985831156))) (q (q (w 0x214c45088b90072 0x1540ca80150592 0x1a3423a401590a2 0x14b421886270a0a) (w 0xd1c63a854e8073 0x1a4c677818480ab 0x13720cac00913f6 0x1614090419b8cee)) (q (w 0x6c63738ac68243 0x2c620ecc36d1605 0x11620efc8dd11b2 0x19fc69941fb86a2) (w 0x7e41ea8556840b 0x7e61a389650726 0x185422180311365 0x33e06784a28413)))) (q (q (q (w 0x2c2a127c6490d05 0x147a016c027005a 0x62a129c50102f2 0x11ec09d418b8772) (w 0x222456287ea8277 0x12fc2678b848517 0x13cc27e8b84851b 0x17602e83988647)) (q (w 0x19ca1a8c0f316d1 0x221a1adc6230c9e 0x1431c43858966 0x10064ac88d2870f) (w 0x1d6421682df01a1 0x2440468b610442 0x34640a816b0126 0x2d840c182e30441))) (q (q (w 0x205404981690122 0x2d820b4c08100fe 0x5c40b5c2890a1e 0x51c06881690307) (w 0x4f40bb807f00fa 0x14145b040d18102 0xc5c068413d8a16 0x100a068c07f102a)) (q (w 0x25c5b040a7814e 0x100a04bc4c5027e 0x1642f382630156 0x5c0b180ab80b6) (w 0x24404b8a390eb2 0x20403e80d102ee 0x14c05341478232 0x17c1f980b6814f))))))) (q (q (q (q (q (q (w 0x96412f8255014e 0x46400b814702e6 0x25c51c81510eb2 0x34403e808102ee) (w 0x13143dd405f8122 0x2040b5805e812f 0xc5c287817080bf 0x205402f8221022e)) (q (w 0x25c5b0809300fe 0x17e040817701a2 0x4e404081770305 0x17c0788759011a) (w 0x1fc40a831700fa 0x222c02488aa80bf 0x17c43e8081027a 0xa4c0a58a2480bf))) (q (q (w 0x8843ac86530236 0x24c048808d16c2 0x1f4040807f102a 0x2ac3ac408d80be) (w 0x46408a822116c2 0x2340b886a102e6 0x20403f8177102a 0x1fc18b805f00fa)) (q (w 0x5dc0f0405f902a 0x225400a8886811b 0x2ae281818a814f 0x34607b80f1042d) (w 0x103a09cc0f711f9 0x3a437b413d838a 0x4f6142813c828f 0x16320a5cc67042d)))) (q (q (q (w 0x183457a416989ea 0x4040788115167e 0x5ac09c821682d7 0x4e623b842b127a) (w 0x193c281811b12a9 0x5ae021889c8237 0x60e3178c250f61 0x32da0f0c3e90a31)) (q (w 0xd043f4425580e6 0xd0443f42598fd6 0x1f5c23a42df911a 0xfce66684ba85c7) (w 0x2222207c84b1119 0xe1c445442192c2 0x154411e8c70870f 0x1d6c38a423d919a))) (q (q (w 0xac44228bdc8887 0x23ac2cb891b0696 0x128e3428326892b 0x6a27ac47f014d) (w 0x10d455342e985d2 0x11fc62244fd8c9e 0x15260dd88a08a3f 0x22222c6c4871111)) (q (w 0x126c55345b98092 0x2774231449b8ca6 0x18e613c84a288c7 0x194e6168847042d) (w 0x85a342c1c30b25 0x1faa343c399069a 0xaa345c7e90092 0x185449a468d80f2))))) (q (q (q (q (w 0x18a423f891e8d3b 0x131c26d8c328d43 0x1bde02480148dcf 0x1ce61a283d3180d) (w 0x1cf614880f30571 0x1d2e22c80fb0595 0x1d665cb8b2f1245 0x1d6e215847908a1)) (q (w 0x7ea3b1cc690cf1 0x80a0fdc0110d5e 0x64413287db00ee 0x1b7429c87470312) (w 0x3240de87c9008a 0xc540ed80e501ae 0x2b8422e45399282 0x239421384850ca6))) (q (q (w 0x1a443788043008e 0x4341938247044a 0x1b04497870d053e 0x1bf438088dd12ce) (w 0x167c06485390586 0x22e407280d7050a 0x156405380e10ff2 0xc5422d82970326)) (q (w 0x23ca023c9410626 0x1214329429f977e 0x22e459786910086 0x143c3b1445d8192) (w 0x117229cc61f0bc2 0xa2429c879d09ae 0x64c053829f0622 0x1d3214fc45b052e)))) (q (q (q (w 0x9e426b87db02ee 0x117614485390f3a 0x21c0ab815d02a9 0x24c594408789ae) (w 0x1e7413c87db02ee 0xa2422e8317010e 0x4340308265001e 0xc6c47987010d82)) (q (w 0x11c17682f3053e 0x39406b80d30b3e 0x3843fc845b014e 0x1e72023c2970326) (w 0x1cb43fc83c10512 0x118427584e91206 0x1b542ff804b096e 0x29c59786b50a72))) (q (q (w 0x76c06485591172 0xa5c0c9845b0b3e 0xb0c46c86bb12ce 0xc4c18a8311050a) (w 0x42435c88dd11e6 0x1b044b3871514c6 0x11e02381090d76 0x29a025c2ed048d)) (q (w 0xac6a78849090a 0x21e22d859f008e 0xe6a14fc2791265 0x11761cc85790dfe) (w 0x7da29cc5b910f5 0x7438d45b9862a 0x132c00880170036 0x121424a401d899e)))))) (q (q (q (q (q (w 0x1ad62168720892b 0x1e4a36aca971551 0x1a7423847018c2a 0x19ec0d2469d88fe) (w 0x24418c81708e37 0x34dc17d819e8e43 0x67e07781150e42 0x1c840a6807f1a6d)) (q (w 0x3b600b80ec829b 0x29a3b1ca5b1611 0x1c04238477b923a 0x21243bd861f06d2) (w 0x167425044718056 0x104458b831e8e03 0x2640b9431f882e 0x5f45b9866d0cd6))) (q (q (w 0xd940fd80111766 0x212419b818f020a 0x10b430a859d0a8a 0x3c224842f0856) (w 0xdb454b83988133 0xefe00883be83f7 0x185422381fb0131 0x2eba04cc61f0b3a)) (q (w 0xcd220bc455001e 0x9d43e14335801e 0x1464132809d016e 0x28ac386875f064a) (w 0xc440b0816703be 0x21244b9861f0cf2 0x15ac62685490b3a 0x130c24c849d093e)))) (q (q (q (w 0xcd4148801b05aa 0xd141a5837506f2 0xd941b4836d082e 0x23fc254861f06b2) (w 0x130c2a4409d8132 0x1564314891e82cf 0x20bc080869c86cb 0x1b641a5884900f2)) (q (w 0xe3468a857886eb 0x6fa1bcc5e10a1e 0x28bc52781eb0046 0x1fe413a859105e2) (w 0x88c41e88b91156 0xbb439e81911726 0x8e1a580bb0192 0x77c35e87b71965))) (q (q (w 0x1c3438886dd09d6 0x2ec011832113ca 0x4345ab85188047 0x1c4438a86bd125e) (w 0x111e33d8a30882f 0x1a4403281e3166d 0x1462032c0c9037e 0x1edc361876b15c2)) (q (w 0x22e459786f100ca 0x1cf40c88b930446 0x111c176831b107a 0x8c18a8313082e) (w 0xde400d848b098a 0x151406485590cf6 0xd1405d84a90b3a 0x4c0c7860f0db2))))) (q (q (q (q (w 0x83c5c940239092 0x15e40a081d70e7a 0x6c33d85e10262 0xdd40118695179e) (w 0x1b64079834506ca 0x16742a288490026 0x1daa011c09d0132 0xfd428c86791a1a)) (q (w 0x6f4028839b080a 0x12942f0860f0af2 0xb1420288be80cb 0x6f402883110736) (w 0xb0a098c5790cf2 0x1b541418405117e 0x5060de856d0cd2 0x43403088b71771))) (q (q (w 0x5b20f1c76b0d86 0x7641cd817d009a 0x5040f18519080a 0x126424e849f0262) (w 0x1940668017098a 0x187c2ce85450952 0xf4c037841c8283 0x1dda0f1c3930732)) (q (w 0x1e5441e88ab0b22 0x175c20285190eca 0x127402781310736 0x113c00b81410932) (w 0x125403281e3068a 0x1514424867b042e 0x27404c88ff0952 0x1c04011859d0c3e)))) (q (q (q (w 0x28ba032c02b08e2 0x15e430781bd140a 0xfd41fb82750aea 0x167430f83d3002e) (w 0x1e7c00b41319062 0xe4c1cd834500a2 0x1e5c0b3859d0262 0x23fc04e802300ca)) (q (w 0x11c401588490132 0x16422e40238e02 0xd343a54059809e 0x26606485f080cb) (w 0x13ac27488b90ff2 0x1c543b585170cf6 0x3e408486c10d86 0x1bfc2ba409d81a6))) (q (q (w 0x114c22c8615085a 0x1e604e80788263 0x246c03c867b1079 0x212420281310562) (w 0x167430f86410a8a 0x19ac336817280f3 0x14407c857902fa 0xe6c019804f009a)) (q (w 0x16742a2807903b2 0xce40c7403386ca 0x190403287370066 0x1484424861f0b3a) (w 0x1c04011873700ca 0x187c2ce864108e2 0x2ec2011c02b1092 0xce58f80fb0a4e)))))))) (q (q (q (q (q (w 0x13440fa84c101d9 0x19600d80ec809b 0x8c243801510f5 0x8c24388890a72) (w 0x25ea00ac02308fe 0x1fb203cc61f0b3e 0x121400a409d8dba 0x5c1df40158046)) (q (w 0x1c5441b8098802f 0x266361876b0d82 0x3b627484ad17f1 0x1c3435c8a890211) (w 0xac23f89728263 0x20ba0a0c0150046 0x11fc43c416788fe 0xc441d4417d890a))) (q (q (w 0x165c0a0418f89ce 0x19ec27a41d98b3e 0x126a0fac0230872 0x159c1108065051e) (w 0x32144e686eb0bc6 0x1e40a0852d04b6 0x13d402481d903ea 0x54011802b0872)) (q (w 0x141c5484079801e 0x187c37585cb1866 0x27416c41418b5a 0xd6c3458ae10622) (w 0x30cc373848b0a0e 0x1f2c20484070972 0x21f42c88bcb1412 0x2a145d385bf0282)))) (q (q (q (w 0x9d42d689bf17b6 0x324242882d1102 0x21c22d800f0056 0x8c03c817d002a) (w 0x121444340158c92 0x27433d8014813b 0x13d200ac02300f2 0x16b45ed4079890a)) (q (w 0x12a403c867b0c92 0xac011800f002a 0x1a2c2638064802b 0x334c17682f5150a) (w 0x187c1d481a50622 0x19ec0078015050a 0x198424c80648047 0x276324867b150a))) (q (q (w 0x1a2c259851b0a29 0x8c273809d05fe 0x3c00a85e30bc2 0xbb4287809c8047) (w 0x296466b831119a6 0x54142861f0046 0x5f4242847f0cf6 0x8e00a82970326)) (q (w 0x5414b81930b19 0x50423e86a08283 0x1da2011c5590046 0xa344dc414185ea) (w 0x136c032417d818e 0x8c48e41d9898e 0x7d617789108047 0x96e26184d500c9))))) (q (q (q (q (w 0xe6c1fb8b0700c9 0x29245ae81f904ce 0x7e6475859d06d2 0x8f418781771771) (w 0x129c6ad84e11452 0x10d406780c50526 0x874032834b09fa 0x12940fc80230c3e)) (q (w 0x14b45b9866b0cce 0xb2c133859b0b3a 0x23ac00a829709de 0x323c5ee40cf801e) (w 0xb2c13380cf068e 0x23ac2ce8015052e 0x7e614982e8819f 0x90405480a502d9))) (q (q (w 0x31406586b50616 0x19a41cd8bb90f46 0x7b40f981ef01ba 0x174c2bd8b230cd6) (w 0x19040118015052e 0x4c2a2859d0c3e 0x21c2a440a5886a 0x5414b82cb112a)) (q (w 0xda430f86410046 0x8c1ab85d1014a 0x7e4006859d019e 0xb52006c01b0c3e) (w 0x1904108845518ca 0x21e21a859d0c3e 0x29a052c6f71111 0x7cc28f40a98046)))) (q (q (w 0xb2c054859d033a 0x21c062c015052e 0x190400d81f9001a 0x304a006c59d0c3e) (w 0x2c1a043c42d134a 0xd5c00880a906d2 0x187c32080cf018a 0x2b40b740a98b3a)) (q (w 0x2dcc2b8841d0406 0xa5417284990076 0x10b410884550f46 0x441a68087073a) (w 0xdb4082833500ea 0xa5c165800d06d2 0x167430f8641002a 0x118152)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2454429084703590005661436813213715),(2,139102516093015),(3,13209309965838315200559),(4,207993875794555023565875363844),(6,616563963369139368128933363859),(7,163),(8,616563963369139368128933363911),(10,16711999540),(11,981900731069595794),(13,119860593524883),(14,1139534415615705294),(16,1950091625946628101),(17,16980582631),(20,10773132750418941878293),(21,1474612),(22,4464580478135330742277),(25,8117540287062052610181),(27,4787215711312213236697871265726632),(28,70126220964855271566917800),(30,340319257460493890709275695937201821098118),(31,1031445275242373267),(35,9187518973136522108981),(36,16979255381),(37,222122825195626),(38,123709890871453),(42,8560320698774472671368),(44,70126220915314025257164935),(46,8560262135484091793543),(47,1026907036435193956),(50,14631420108),(60,16913473753),(65,16711950505),(68,981902380739747989),(69,1216014784571498502),(70,112710479126663),(75,8080633274370245238932),(76,84933237370835113045458973),(77,762648444787428043440544718889),(78,1139547609889358012),(80,18858000422),(82,123159664394325),(83,16913187028),(84,616563963369139368129336033484),(85,1153056759973896407),(87,129358973813875800636145693),(88,140753998930110),(90,7674638256168252833927),(94,75263823593770421912248452),(95,15384953880132746117139),(99,139103724904655),(100,67),(102,972894631594926228),(104,117108525670534),(117,3557064723),(118,53332421566493),(136,1139547610023633044),(141,66499000721092221556990084),(143,9445872500154973249752),(144,544994935452770372),(145,116010960257179),(151,77682819084262887344480413),(152,226505636954141),(155,107598382910851808959635501),(156,122060220833949),(157,557140121105158535093331165341),(158,56631627259945),(160,4161183773),(161,1441218408326119486),(163,463926292661051433),(164,123709689569486),(165,123709487726724),(166,4503160452175312940403766284419217),(167,65289927291495658212737160),(172,1824004582758588422),(175,8228238752157111845004),(178,1121514519010779269),(179,1121515615501860904),(180,1126023616599310493),(181,4981071301650388500484),(190,9335092956520376451158),(191,31435797858561011438977065),(192,136904298954912),(193,8120868893),(194,123323420585954960468361245),(195,193528073035870),(196,21475328017),(197,1153056759973920987),(198,136355080085689),(199,139104931799103),(201,1139537711398051893),(202,3925075450783618377343316166826187305271738372),(205,14942407692438682705926),(206,1040455773166313638),(207,67102061439637713155416209),(208,10773132750418941878276),(209,10773348923201055662084),(210,9445872511699845349538),(216,262470492258846274375257702404),(219,810742502202318980),(220,1026915284316102788),(221,16913473761),(223,262463237744544753136515039236),(224,2150190453584585897409895756611588),(225,188022797295635),(227,1044953874766004359),(228,1612345848116297775),(230,10847144907794660253705),(235,95668787273862),(236,139103053660317),(238,66527433515093),(239,227054990180414),(240,1585320401524457551),(241,574471886228748638149097848967),(243,1153060607929000084),(244,123709488251078),(245,468400752277356552),(248,77380587629354832205881492),(250,279255616047169556),(251,33551602663459632861003820),(253,74357498236005668710023303),(254,9187478468785342161058),(255,8449599696438547423365),(256,1031448024491663508),(258,136905708314849),(260,574473397090852727759310225545),(262,32038784983802034472189980),(264,1121517267790217412),(265,139104932864175),(266,66527433498677),(267,9798992004),(269,33551491928950896100589612),(271,1842030525804879918),(272,102266259734690),(276,15238087022376548868166),(280,59152796005368800585425309070459781148),(282,828761849185280148),(283,1010270297069634516180458315824),(285,1139537164663185614),(287,1035913683047981077),(290,153937332477957),(291,222122824515644),(292,125908847091925),(293,1035913684323213340),(294,2621487),(295,141304090525920),(297,123709354016925),(298,7231862353554629075077),(300,963886878959804444),(301,139103053717710),(304,16040902799),(308,175926021578769),(310,175924880678941),(311,13134550211474074664996),(313,468396903650983953),(319,76472675441733133644497041),(320,1153058960069877823),(324,14698586269),(325,129665559258870089339551829),(326,9335065932723589333078),(335,436900846270644241),(339,131407076245695),(347,609138741169542762024836415623),(350,53332488470545),(351,13208364209916567142441),(355,136354408792184),(358,153939748495365),(361,20804247611),(363,222122824515613),(364,96717976684280812919078941),(365,32040334685963854337515540),(366,860291444757594268),(367,1035945576267456614),(368,8276134275408240586413769463906370),(369,609133602755144512689226924182),(371,1121523315238346888),(381,851279847053607069),(383,1139514621251829917),(387,137455463948463),(390,139103322202328),(395,12819202210),(398,8560320687229130383496),(399,8302016733900568805522),(401,1013432526067826774),(404,9298203974172413665476),(406,51682885140499),(407,32039670540121858879045636),(408,9076798003793396162710),(409,887298196832829572),(411,950348591616016516),(416,8120885333),(417,1459221259950268420),(420,574473397570477072627467960454),(424,1135024216233648262),(425,76473007717344430653874309),(426,13209409045030117236743),(427,1026937276964839556),(431,886463599641382996314285588558),(432,3763487110844574400551),(439,1044962122311327951),(440,9076838540037728886919),(446,118211661054084),(450,1135023660840230941),(451,1139536064412590180),(452,1139535514053419196),(453,11275468849),(454,137454457438383),(464,1116978477548609557),(465,9335160511064878801074),(468,139104932839614),(469,1008892084881104917),(470,15053020595190753755202),(472,923326993851793540),(473,93694850352376715713495044),(474,13577272056596035665965),(475,932334193106534532),(477,7674638247921580048519),(478,207263780380679),(482,927853683961716870),(485,6287809451552621441090624690470916),(488,1044961022799651021),(491,12416516149),(494,105014636109975),(496,756690505009790997),(499,136904768757975),(501,13134550210374361653293),(503,6937376459776095602610327454597149),(505,58488181990143066294456934038170517532),(510,1531274456545263635),(512,66526158225461),(519,1139537163924217958),(522,6494042131851214160008),(525,99516339626118),(528,1139533865389334624),(530,66527366266921),(539,127008694296791),(542,1139528367697362984),(544,70126110248360382821957830),(545,21542641693),(555,9335083949869669720237),(561,436900847076171846),(562,792313664997628419433094881326),(563,468400752277372945),(566,999917878962077846),(569,14497276039),(582,932333093527847048),(585,1531276106215890964),(592,136904768757976),(593,495455338007855152),(594,127558852821199),(599,9335128966624020021405),(603,51682885550100),(604,15503843473),(605,262471399174598936929398964252),(622,8121024532),(626,544992736026787920),(630,623991905946860888497117528197),(639,8449568153646822473861),(657,7637731257222756966536),(663,15436906723),(665,544988887400505429),(670,1333122117302272036),(672,1153058410315161816),(673,1139547059529613432),(676,16913473632),(678,1139527816062607517),(685,1153058410315030697),(686,8560226112736332939399),(690,76171071437373599133704388),(692,1391667813751791654),(695,436899746759032880),(697,434205),(699,8120664105),(700,1071984270166769830),(702,1612349146651205673),(703,71939609662750368669941926),(707,108209191577182775024566279),(713,14647975838707683139602),(726,140754468790447),(727,4021840609816753848364),(730,4058752123909970722864),(731,402911936794673563889425295793762731180036),(732,33551602663459633196646444),(733,1657381843852976176),(734,9335160510515190096034),(739,1639370194458083372),(742,74357424408493127189659805),(746,138554371571884),(749,8560262141533351903367),(751,224857241894961),(754,767554863326387013758646296597),(756,131407076245678),(758,8449455563656137965702),(759,1697904893912137756),(760,871606505633623526136498110493),(761,139104932921560),(767,11438305440068817715206),(770,1544801748974714930),(794,6493907013966452818001),(795,56629009973289),(796,495455338007855121),(797,1076479072627450006),(799,139104932790456),(801,1139547610023633080),(802,16711950520),(803,7674566190327542120583),(806,77380587539282836839481501),(808,138000387637410),(809,990910679572783238),(810,9335047913926496157736),(811,9150598491986426708088),(826,140753462083774),(827,1823994134915096582),(834,983027764680769056539849072669),(835,70125667490463916739330182),(836,124809201172684),(837,1139528367697264668),(838,1026874047126208553),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(843,53332488618004),(844,20804182054),(845,1445714860993806384),(847,8449568166842102784136),(849,139103322169534),(850,3350793),(851,9335083926778918805640),(852,3318029),(853,981899629007347752),(854,3318031),(855,995412629462950021),(856,3481873),(857,13023761630398553096200),(859,120960709206164),(862,3449113),(864,3514649),(865,3547417),(866,126459139006569),(867,3318043),(868,3547421),(870,193520556679197),(872,71950226139749677850309261346683961360),(873,3186983),(874,74357498236005668710121607),(875,9445746394417134690464),(876,972894630655205523),(877,3350823),(878,21542658055),(879,96717976576174077742587910),(880,2892073),(881,47834259308564),(882,3547433),(883,9335047913376740253780),(884,1153060608063275196),(886,75566940559948561356423318),(887,1819512527466643500),(888,1842030525603495980),(890,1013430876867526816),(891,712789),(892,3547445),(893,126455112474729),(896,136904701649112),(897,3547447),(898,1062975420302393508),(900,3350845),(901,202318260559913),(907,3547457),(908,8302007723402040770693),(909,9335174032859078557858),(910,1585320401255981085),(911,3318085),(912,999895335282360465),(913,139104194666711),(914,3252551),(915,1139532766214004893),(916,1031448573777354916),(918,14942340130748496445506),(919,1878068121400131634),(920,14610298737421724516418),(921,783720904035377307),(922,3318111),(923,990910679572979859),(924,69823620516520045720420521),(925,1139511872942481555),(926,959370086870974611),(927,1585320401457291293),(928,140754468700333),(929,1112516666678870180),(930,1153060609539711039),(931,4026925064),(934,66498484090639526938181777),(936,1387164214594281513),(937,756685010740740136),(938,1860040527677202491),(939,127008962682917),(940,14906410421716286611500),(941,1121517267924459716),(942,1139534415615606868),(945,8560302679978654875781),(947,2891897),(951,3416421),(952,544994935452770340),(954,138554371571901),(955,1657385142991847465),(956,1153058960070795454),(959,186931204554819),(960,3285357),(961,1643868844672458756),(963,136903694680160),(964,1135030266232430748),(965,1842008535035191302),(966,1139537714418983074),(970,3481969),(972,1012738319093439253098075930628),(976,1040450275608510611),(977,12081062043),(980,991240),(981,1026906485068472348),(986,66527433293872),(987,2293765),(988,57181517570055),(992,138548934582325),(994,1153045214564884685),(995,140754200223928),(996,252559716987521837668862312452),(1003,981902929958592674),(1006,743151116342337544),(1007,5192888661883874720889247201091775),(1009,123709354033357),(1010,932341890627543176),(1011,1117012568181407864),(1014,1842148723640483846),(1017,633901773896590793775362253010),(1018,139104060407996),(1021,125908511531156),(1023,138554371711148),(1024,1153040266292764879),(1025,9334975842585475784852),(1026,262472608284913018291815546946),(1027,463926290513526825),(1028,16913375373),(1030,9335174023513229402274),(1032,1333122667058085905),(1033,732893450322907290215616159782),(1035,8376897640729629046573416151564292),(1036,118211795656837),(1037,1139536064413335652),(1038,138553901129833),(1039,125909182669013),(1040,544993833457795116),(1041,1819630178432040989),(1043,1044961022799282309),(1045,3763563672035219521540),(1055,1040457423171911813),(1056,1031448573777354885),(1057,127008962699430),(1062,76473782525628771802038429),(1063,756671263690883112),(1067,999917878962077875),(1069,1139534415548539042),(1073,544992733543440404),(1076,8120336392),(1077,1121518367436087494),(1078,66527433310268),(1079,1540287703718486023),(1081,1116972980930379896),(1083,140751515803838),(1107,4464571480832888709160),(1115,7305658333200229924999),(1120,626473226892776360600414953525),(1122,2892057),(1123,828761848849604741),(1124,77380587615848981729812642),(1128,8191286718314249896081),(1130,1108004270019068111),(1131,972895731106570438),(1132,3383639),(1134,3383607),(1135,18858098726),(1136,4161183764),(1137,5704761397),(1139,9298280535365206507668),(1142,423386197755600925),(1143,1121531562716471480),(1145,20804255797),(1147,999917878962176150),(1148,6936791021115222950025),(1149,123709488226454),(1152,20669964317),(1154,139104932954332),(1155,468396903650983944),(1158,56825896815999337094086789),(1161,32040039506532928642973762),(1164,76472970819354883570466997),(1165,127008962683044),(1168,13577348634285194215472),(1170,9445872495206566863053),(1171,3416405),(1173,1657381842846064677),(1175,3514721),(1180,626473226154803001119393161364),(1182,122060287959175),(1183,139103322210492),(1184,4161241141),(1185,1112492474403037332),(1186,972894631258988692),(1188,169330495365156),(1189,7464798320405253933122178593194032),(1190,262470492037476332793191841836),(1192,959370087072440467),(1193,9335169515514951745656),(1194,968383332164452484),(1197,66524010545172),(1198,66527433310225),(1199,66527366127657),(1201,454896551270359060),(1202,1044953874564694152),(1203,3416373),(1204,32988906012692),(1205,96724396223269458797633542),(1206,1108004270019068039),(1207,972894631258988691),(1208,270245118056202276),(1211,9076798002144061571207),(1212,139104932921528),(1215,8120664112),(1217,6912720937),(1218,139104932823228),(1219,138553766912105),(1220,61151627840759841105760759754349355092),(1221,153934379589637),(1222,1013414380501647502),(1223,3383655),(1225,9335052421375286984858),(1226,13134545706772720951337),(1227,102770058244436240212721684),(1229,139103322153148),(1230,1026937271394050132),(1231,9445872513899069612189),(1232,27716370470),(1233,175929175973948),(1235,1153060609338491102),(1236,1445688469291941908),(1237,21475328041),(1238,1220729),(1239,108211847831768195333365839),(1240,9335079445721628975314),(1241,1044961022799683748),(1243,153935184994309),(1244,1139537714419040418),(1245,9298203974172413624516),(1246,76171071437359852419358856),(1247,1139514621721690274),(1248,3449129),(1249,3984965147611575386129),(1250,139104932921557),(1251,169328817643556),(1253,139102919516317),(1254,1139538264443338957),(1255,9335097462319832735908),(1256,9335160511064274591891),(1257,108210298332288151586324518),(1258,13208337187768913027151),(1259,1139547610358988974),(1263,130307430326444),(1268,1153058409375523029),(1270,614084153469781915569363230840),(1274,193520556818449),(1276,16644513845),(1277,1787965337157812228),(1278,18790817809),(1279,21476286526),(1281,1783483730447679532),(1283,4058770142156972343376),(1284,3984965147614998298672),(1285,1819512527667970077),(1286,141303956144228),(1287,29058629673),(1289,120960977617053),(1296,71333560125763489279221905),(1299,170431214927919),(1303,4161142822),(1310,50583239802900),(1311,9187586560124268249257),(1312,1126035162746544318),(1313,135255903920318),(1315,1531332181376016466),(1318,4026925076),(1319,4161142804),(1320,2293909),(1321,2293897),(1322,74961259836229473207877752),(1323,9445872502903752286414),(1326,123625283020393905364451332),(1327,20804427814),(1329,1441321209106374676),(1330,12027628455864977121286),(1332,130307430121549),(1333,1044961022799282285),(1335,139102651064525),(1338,7674638264415596716168),(1339,1153060607123431581),(1340,66497856833787026402869393),(1343,9076770979995400183955),(1344,1153058960070942910),(1345,991252),(1349,136904701567160),(1352,9445840973305092604066),(1353,846777897163235461),(1354,6493974569610130817105),(1356,1022420481855627428),(1358,1022418282630906004),(1359,1013428677844189334),(1360,9150431836806961201300),(1362,1153058960070656111),(1366,1126035161671917631),(1368,42041906555944420478323907749364383901),(1370,1071978770998018193),(1371,116558702747783),(1373,1117019159479001129),(1374,193520556802065),(1375,8120680496),(1381,13208337187768711561257),(1382,32946918338680239438708780),(1384,10000212072),(1386,7969930302377627287687),(1388,1153060609338359998),(1389,1126030763626258622),(1391,51509735027119074660946957828498800644),(1392,15053020599039849799746),(1394,1116968032187777040),(1395,16644513833),(1396,262474421489161483201370275844),(1398,1445785779896647728),(1399,76171551124778208997392574),(1400,118761685926095),(1401,1139529467276443853),(1404,118209647976595),(1405,3547144),(1406,3547156),(1407,7674638256169058181253),(1408,9150242661430939549736),(1410,1117010915222388856),(1411,120411020517574),(1415,1657454962383061072),(1416,136354743525417),(1417,1531277205727518788),(1418,1153060607727689918),(1424,1117015317564457080),(1425,74357498236005667501834374),(1430,193520556744781),(1431,222108462866476),(1432,202317321011280),(1433,13577290084190966644815),(1434,544991083806138388),(1435,18790817799),(1437,127008492937429),(1440,59152755433121046056936128967443071012),(1441,1139542110049312935),(1443,1837514832556367876),(1444,9445746397716005167311),(1447,170437120507942),(1448,13134568226422474448964),(1449,2150165702038093121384051967574020),(1450,468430991934406694),(1453,436900847075950640),(1454,130857387729111),(1455,13577299091390355341329),(1457,123314344747336099095494722),(1461,10367538570177045381128),(1464,13134824933800324931652),(1466,1603340298196131908),(1467,9335065929974743187652),(1468,139104060448981),(1469,76472970796814341418229908),(1470,21475344401),(1471,53332622835720),(1474,981902380337037398),(1475,1837520880809984078),(1476,1108016365452378302),(1477,1531274456948449348),(1478,153934379515921),(1479,9335169515514481582200),(1480,74961370777932934717407352),(1483,1819512527668027438),(1485,9335174019656952094761),(1486,197366498344998),(1487,1576312102623821902),(1489,32946955232168386186657838),(1491,139104932954300),(1492,468400752277372936),(1493,1153045214162182304),(1494,27716468789),(1495,7859209291242790887558),(1496,950360688592978068),(1498,9335174032859279851704),(1505,436900847076171858),(1507,125355600846953),(1508,1657384043480358929),(1509,486445940870971409),(1510,4058752123909836505136),(1512,53332622688273),(1513,1044942874816946247),(1514,1035947774888738918),(1519,9076770979996407218326),(1520,6678478045741919027240),(1522,10810269458237556883522),(1523,8265136760400524206236),(1524,468430991934406697),(1525,136904567349432),(1527,106394032307158056092573788),(1528,1031448024491663570),(1530,8449437547608159789189),(1531,1603340847884836900),(1533,53332488708183),(1534,9445872513899271258321),(1535,8120885315),(1545,990910679573217413),(1546,118761685901447),(1548,1071984270166999255),(1549,18790916125),(1550,139104932921559),(1552,810733704968315012),(1553,18791178269),(1555,9076798001593970114695),(1556,7969952820925654245509),(1557,8302034753247350751389),(1558,990910679572783237),(1559,18791178293),(1560,227055460081702),(1562,1031443076219551892),(1563,1387155418031472669),(1564,9335169517714511872120),(1565,1071984270166999238),(1568,633901773896604304574244364498),(1569,140753462108350),(1572,9335178530960543547549),(1576,1153060608197230765),(1578,70125593703468927250366550),(1579,1062977070777933988),(1580,1819630178432000029),(1582,227055460081726),(1584,981897982156013608),(1585,9224358429639392583858),(1587,15101255815),(1589,2150165702038093121384052504567814),(1590,9445859000901500125390),(1598,1031443076219043987),(1599,1153060609338237118),(1600,911230263721344437424438910993),(1601,19931742246),(1602,9335097462319832539309),(1603,421967749342159459622588177011004198264836),(1604,136904768757944),(1605,1031445275242807444),(1610,15906668685),(1617,188022327394323),(1618,170428396429350),(1621,188022998655063),(1623,13134550210374361784388),(1624,66498779337645340180627590),(1626,20804059155),(1628,1044962120431952038),(1629,1062977070777655460),(1630,9445872511700381974702),(1631,544996035031523369),(1633,999917878961578119),(1634,12683968532),(1635,32040297760945562395926534),(1637,1022438075987951764),(1638,193520556818509),(1641,382840057213919282),(1642,19948751844240868136501252),(1643,139104932970718),(1649,8154433770812364849288),(1650,7969952822025636069509),(1651,138550545391637),(1653,103915929854108),(1656,8117526774614708363397),(1658,32038784983802034472132636),(1659,1396172513494868009),(1661,153937332576264),(1662,991279),(1666,51509735027119074660960470826538598421),(1669,269899643983874462136911577092),(1680,1657384043480219689),(1683,1842018981268070406),(1685,93098061459272188368846852),(1689,1153058410315161825),(1691,815247201609728157),(1695,3023169),(1696,1139547610224754860),(1700,1044961022799421573),(1703,1139547610493132969),(1707,1026943868463816800),(1708,56631359103055),(1713,1071984270166843558),(1719,193520556818511),(1721,262463237855265752722788368388),(1722,139104932896952),(1723,9445872513899338244253),(1724,1139536613564719249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec0e981f30d0d 0x3416580a90022 0x187c3208015052e 0x362ce84a50b3a) (w 0x15e41cd81f30595 0x5414b83ff07ea 0xda4235859d0c82 0x2c1c34440118c3e)) (q (w 0x4630a83690022 0x304c25380c30665 0x11c165403b88a2 0x19040088549112a) (w 0x5414b861f001a 0x2252006c59d0046 0x1ce41b48011808e 0x8c2a480150422))) (q (q (w 0x42023c00d068a 0x152400a80470856 0x18543d040118046 0x1d4038819d0762) (w 0x4405382e703e6 0x342ce861f0c82 0x29a006c023104a 0x341658a8b11de)) (q (w 0x8c00a82970c3e 0x117a006c7010b3a 0x32008c4611056 0x2af2006c02300f2) (w 0x13200acb8d118a 0x121c33f81811756 0x1c8c40087de8047 0xaa023c4f90476)))) (q (q (q (w 0x132c3f940878592 0x2b6340811e8153 0x316219810108dd 0x2fc41ce842f063d) (w 0x192065c34b103e 0x132c05687c51692 0x238c43c40ad8d02 0x3760e2853c819f)) (q (w 0x62a08fc4a11061 0xf4229416d8c4a 0x62a0b7c64b0986 0x606006861d09e6) (w 0x11520c5c50f11a1 0xd04416419d8c22 0x7ce1f0810883df 0xea0fcc93d0ea5))) (q (q (w 0x31843258505127a 0x10ac23b8a6f0d6e 0x20f44278655105e 0x318201dc82d0ffa) (w 0x20ea10ec9cb1af2 0x20ea11ec835001a 0x7be243848103de 0x3346728a7f0ea5)) (q (w 0x189453f40cd8856 0x11440278ce284cf 0x31845ef8345019a 0x10ac23b8af10c4a) (w 0xaa066c477160e 0x4d40b940f981f2 0x142c630413582ea 0xa46148802a82e7))))) (q (q (q (q (w 0xa4e45c80051101 0x81a14ac5cf07c5 0xaa164c2030562 0x69c01542cb8602) (w 0xace159802a834f 0xaa16ac8c70055 0xae401542b5856a 0xaee15d802a8573)) (q (w 0xaa07ec29701f9 0x3bc01540f581ea 0x3ce079802a81df 0xaa157c2af0055) (w 0xac401540fb81f6 0x6ae0d5802a8563 0xc22172c8f90055 0xaa401542e7852e))) (q (q (w 0xaae155802a8553 0xaa147c28f0055 0x6b401542e985fa 0x6ce0d9802a835b) (w 0x6da0dac1b50055 0xab401541b7852e 0xbf6182802a855b 0xaa180c3030055)) (q (w 0xa5c3d142fb85f6 0xc16549802a8607 0xaa11ac2350055 0x2a640154309937e) (w 0xc3e54e802a8617 0xaa18fcaf90055 0x2d0c01543339542 0xce64cf802a866b)))) (q (q (q (w 0xaa1adcbe10055 0x2064015436597ea 0xde6658802a86eb 0xaa1cdca770055) (w 0x33c401543b1975e 0xf8e14b8cea877f 0xaa1fac9190055 0x2dec01543ff9a6e)) (q (w 0x10764a1802a882f 0xaa21acd4f0055 0x232401544478a9a 0x113e406802a8893) (w 0xaa22ecc850055 0x352401544718e76 0x64e14b8192892b 0xaa16ec29705b9))) (q (q (w 0xa5c61044998d4e 0x4be097802a8937 0xaa24ec7370055 0x2544015449f8db2) (w 0x129e14b8ce68943 0xaa1a4c3490055 0xa5c01b435386a6 0x106e20d802a806f)) (q (w 0xaa261c5ed0055 0x115c01544c789fe 0x82614b820888af 0xaa14bcbb10055) (w 0xd4401544d58e7a 0x67e0cf802a86a3 0xaa0a6c14d0055 0xb2401540338066)))))) (q (q (q (q (q (w 0x9c01289968057 0x2214006887e8593 0x13be296883e89c3 0x13ce26284d700c9) (w 0x188c33c824f0ce9 0x13d602386a2849f 0x13f60e28b9d0af9 0x13fe27080491119)) (q (w 0x8e415c828309fa 0x335c1888ba70bae 0x14045408a910612 0x10f440d83d70426) (w 0x20c33f800d001e 0x1924088861d176a 0x34cc0dd84f50376 0x3433f84870c3a))) (q (q (w 0x178461c85bc8107 0x11a109c7230c4a 0x13d6351867d08f6 0x1a8c23d8213008d) (w 0x79c33e800f0a86 0x11e04188bd0cfa 0x20e0378c2910e5 0x5220f3c5d70945)) (q (w 0x29e41ff41498822 0xc7c0a5421385f6 0x52421b816c8823 0xd220b6c4f90a4a) (w 0x14b42cc839306da 0x185461a44a3893e 0xe7402983b10692 0x1c12029c49f0726)))) (q (q (q (w 0x3ec02084551012 0xe4e24f8873036a 0x19e2285c30f0aa5 0x17842d0857f07ba) (w 0x1854308846d094a 0xf761b4862708d6 0x5360a6872105f5 0x295228dc50d1125)) (q (w 0x11dc578451f985a 0xb7443b45218856 0x14743a085c90fce 0x19f44cd8b79061a) (w 0x236435e86848a4b 0xcb2293c70d0e22 0x101c16c432d81aa 0x145428b8ccd095a))) (q (q (w 0x149c2c986c30ed6 0x149e1968871116a 0xc9417883151405 0x9b445a82751356) (w 0x10ac3f145278a4e 0x6401e801a8a73 0x126c07e88fb08da 0x10ac23d86071826)) (q (w 0x6c27883310a72 0x4c24e80c111f6 0x85a00dc53908f6 0x319c215847b1826) (w 0x30b40a5401b8036 0x114c00d80f108f6 0x19200dc42b08f6 0x6c26484bd0a42))))) (q (q (q (q (w 0x12fc26787d68037 0x52e1478c62807b 0x1e1212cc2590fed 0x6b42ab43318e12) (w 0x1d1467b44538b4e 0xa1461b86f311ba 0x11b6006888d0d02 0x197c0ec830705fd)) (q (w 0x138a24ec6490cba 0x104c56a43d387a6 0x13262658420897b 0x5e217842d002d) (w 0xede1db80710ab9 0x138e28786091711 0x31f21ddc06f0775 0x7145d440f181e2))) (q (q (w 0x4c58082750b16 0x136445e44f180c2 0x3dc27888728a73 0xd2c29c803f1996) (w 0x41a07bc52d1162 0x22c414281c50142 0x1c458082090b32 0x116432981ff01a6)) (q (w 0xd2c078853908a2 0x13644dd41ff80c2 0x76c580803f09ae 0x153c0188239036e) (w 0x3dc0ff83911366 0x1dd417240f78696 0xcca0ffc34b08a6 0x155a104c5470eea)))) (q (q (q (w 0x9d42c582090fba 0x14b445881ff1076 0x135c26c89bb0413 0x1841a5803f0522) (w 0xb961c880f701f2 0x13644dd86170411 0x3e4030834b09ae 0x270a104c39101ee)) (q (w 0x15ec3ec88b10b16 0x1440c885bf1602 0x153c24a860b00de 0x332c64583491366) (w 0xe0444f82e50412 0xd2c00784810722 0x2a92028c0f701f2 0x103415e8bcd0622))) (q (q (w 0x20ec04182750fb2 0x7fc2c0838f0706 0x185444f89bb0d06 0x133426c860b0c32) (w 0x30d40ce89450952 0x3e402880f108b2 0x2b92028c34b01ee 0x1c5417a89ab0312)) (q (w 0x184070810f0d82 0x1d1a041c0510fee 0x9e458084d505da 0x20ec5728075035a) (w 0x4a455e40f180c2 0x1ac44978b8d0146 0x1c4438987150d7a 0x2af207bc40d04ea))))))) (q (q (q (q (q (q (w 0x103409581270d66 0x4b435880a2824f 0x49c08780150d7e 0x9d420680f70312) (w 0x3de36681948147 0x49e0ed82cf0941 0x262c0878b3701ed 0x1c4438a86bd125e)) (q (w 0x2ec09382ed1356 0x1f64039806f10e6 0x21c421c80f10146 0x1443fb8061116a) (w 0x146c47b40838106 0x30444984770856 0x28e04188930ff6 0x28c10b851b1985))) (q (q (w 0x224c3fd8477005e 0x2dac08340838106 0x1f6413b80a3838a 0x14c03788b10b02) (w 0x3f458082170946 0xd2c00780d3005e 0x524240805100c2 0x11c041889f103e)) (q (w 0x22f2017c083113e 0xd2c017842f16ee 0xbe041889f0902 0x1b34028c0d50329) (w 0x1ae43af81091316 0xdd407982168107 0xd9c1c940bb8ff6 0x5241ca84cb0cae)))) (q (q (q (w 0x1204017834b103e 0xc440bd898c8183 0x7140348a2f0fb2 0x16c02b82750146) (w 0x22c419b80d31076 0x80401985810b4e 0x14c1ca84a317e2 0x207c0a480c1093e)) (q (w 0xbc1a5800f0902 0x34c20f86e280af 0x20ea02dc45908a2 0x6b43a782ed141e) (w 0x111414b8461056a 0x17c2051c619083e 0x13a4060c7150ed6 0x12dc3fb86c10d86))) (q (q (w 0x322c06980f90212 0x22d44388d590146 0x15c44f82491126 0xd2c1b688b100b6) (w 0x16e1ac82491126 0x332c217837f0691 0x16c1d8837908b2 0x2aea02dc34b001e)) (q (w 0x16fc690830906e2 0x153c20289bb00ca 0xd2c007839700aa 0x26ac3898795005e) (w 0x71445840a385da 0x28c2c0859903ca 0x9d44d587111382 0x6b443982ed1076))))) (q (q (q (q (w 0xa5c26382b50322 0x1854217842d088a 0x28e02d860b0c32 0x3c62a587f51179) (w 0xa0c0e289a10105 0x22d443880f10566 0x20ec13a8cc5113e 0x16642d380839162)) (q (w 0x15c12488930872 0x10c07c87f701a6 0xefc64580f310e6 0x34c66240f18696) (w 0x17f457e879a81ef 0x22f407b87f50b7e 0x3f606982750b16 0x114c24c83d51379))) (q (q (w 0xadc61d41078696 0x246c02a82ab0c46 0x20ec07e88b10a5a 0x3c41cb8405020e) (w 0xefc64580f310e6 0x16c017834b0146 0x10c04187f680ab 0x34c07c85990b4e)) (q (w 0x1164019839910e6 0x224c02d8055093e 0xbc1a584390492 0x1024574403380ae) (w 0x23744978cb50a32 0x2d6c386871509d2 0x1560e282751356 0x6441418c8301b9)))) (q (q (q (w 0x15417682bb056a 0x2fa40e28ba900ce 0x159202ac2750b16 0x1664252854f04b6) (w 0xd2c02a88b10a5a 0x227c01984a9116a 0x96c45e405580ae 0x5443987d9097a)) (q (w 0x34c07d80f3089a 0x227c017834b00aa 0x15601984a900ae 0x11dc05d851b1279) (w 0x26f202ac0551126 0x169c229849907be 0xd2c01980551076 0x1744394033805e))) (q (q (w 0x135401580fb089a 0x17543ba82330572 0x176c439402b87be 0xae426a80fb089a) (w 0x185c015865b12a6 0x169c0d684530e52 0xca015c02f0696 0xae0158055859e)) (q (w 0x15e36086c30181 0x22c445a887105b5 0x3e415887f71236 0x924449803301a6) (w 0x144084405b8056 0x1464c58b370d9a 0x332c02a81ad0e51 0x156015834b00b6)))))) (q (q (q (q (q (w 0x227c240818d0195 0x3c019802b00aa 0x172445e402b805e 0x149445e4033806e) (w 0x5c1b383f90a3e 0x2fc410086150066 0xe742d383950056 0x227c40f81490902)) (q (w 0x22f2019c34b005e 0xce44f80330996 0x1560848b370f15 0xd643b581870d3d) (w 0xbc3db84b70d86 0x16e019802b01ca 0x162c0338197120d 0x22c4072805b1076))) (q (q (w 0x16e45e802b0326 0x21c402bc0570211 0xac072805d916a 0xcc02d84e909d6) (w 0x104c04f87d88107 0x81c1db83cf04ca 0x22c03285190b4e 0x1ab41e084091076)) (q (w 0x2cbc23281bd038a 0xa1447083150586 0x21c41a5800f13f2 0x400f802f116a) (w 0x13a427581931162 0x139c39384d9007e 0x1afc35886b911ba 0x259c53186c30ed6)))) (q (q (q (w 0x1fdc36087150d76 0xcc45e805b0106 0x394084802b01ca 0x126c0a740018056) (w 0x11dc4a984d906c6 0x444987fb0492 0xac017834b003e 0x14844a94001917a)) (q (w 0x17200fc8bd0492 0x13643fb80ed01c2 0x224c0c988b11ab2 0xac01988bd003e) (w 0x2fc363811280b7 0xc4c1e58b2f0852 0x356414288e100ae 0x1ae446c8cab11ba))) (q (q (w 0x259c360871514c6 0x22c402bc1090d76 0x7c44988bd0326 0x22d401580330002) (w 0x21041db405d90e2 0x20e1a5800f0b4e 0x1e142fb82f30b8d 0x162c02a89ab04ea)) (q (w 0x35e403280831076 0x27d428b87d9080a 0xcc4388531199a 0x7c44981931162) (w 0x1ae438688bd0056 0x1d6202ac78f0ebe 0x10c348824705e6 0x35c000870d020a))))) (q (q (q (q (w 0x16c0698c8b085e 0x17443888b5003e 0x2e5c31c40838056 0xa1451385bf0fb2) (w 0x194183884d04fe 0x2ba457086910782 0x32ac230879906ba 0x3c04188dd11b2)) (q (w 0x184430580d70002 0x34c645841f085a 0x224c0c988b100b6 0x21c445a8033003e) (w 0xac02e80e10fee 0xc445d64083917a 0xac04185d70cf2 0x34c64586110c16))) (q (q (w 0xc5a045c05b00ba 0x1c3419088c10b96 0x175c33c83110116 0x322c30586110106) (w 0x3c02d805d01a6 0x19202ec8bd0056 0x17244f640838826 0x2df446082650fb2)) (q (w 0xfc0158321064a 0x17e2045c8bd09b2 0x9e40318abd1a16 0x5dc02a87d9081a) (w 0x182c33c86ed0bae 0x34c06b8c8b1996 0xd2c6ac8109021a 0x22c4019800110e2)))) (q (q (q (w 0x17400f88930326 0xac3c7875f0d72 0x22c18884d9007e 0x1c3445e87270c92) (w 0x15660d87f6807f 0xfe35c802b007e 0xa943668be50345 0x9d413889670ed6)) (q (w 0x42452686bb0d86 0x19e202ec0e105ea 0x9c417985c503ce 0x2b7c30583ad15c2) (w 0xc440e58c8b0d26 0x289c18980d301ae 0xa1402b88f30586 0x16c65586491ab2))) (q (q (w 0xcc00088b510e2 0x224c45e81931162 0xfc46c88dd003e 0x1364645403f8056) (w 0x17420f80d30fee 0x1b0c6ac845f0212 0x14c457085170ed6 0x40e18693116a)) (q (w 0x64c458886f10e2 0x224c01f84e7117a 0x32ac0158033003e 0xcc00f889311b2) (w 0x1fdc6bc82c68003 0x139c4fa87d90a4e 0x16e245806480af 0x10e40928d790976)))))))) (q (q (q (q (q (q (q (w 0x20ec34f83f900aa 0xbc45a887100ae 0x1ae438688bd0056 0x27d43ec8ccd0a2a) (w 0x1d7c28b8407080a 0x139c00f88930002 0x85a000c033007e 0x2cc26a801f80e6)) (q (w 0x113c64a82390776 0xbb417a8265174e 0xc8419283f70f86 0xc44153831716fa) (w 0x1ff466b83a904c2 0xbe002883b001a 0x35ba019c6f7109d 0x14140b9403f89d6))) (q (q (w 0x15e26b874c80ab 0x17620180930f85 0x20f432a83630199 0x1d4a031c033105e) (w 0xec49e836304ce 0x18c35b8c1300aa 0x10ac41e847715e6 0xce21c8033105e)) (q (w 0x154032816f08d5 0x1ff457988d512da 0x20ec31084790856 0x147201dc83d0066) (w 0x2b40dd40558292 0x18e019883b0906 0x1fb43ca85bf05c1 0x1b743898ba701da)))) (q (q (q (w 0xc5c1eb802f0602 0xea41888829106e 0x18fc66b87fd0bae 0x20ec41e85f30b02) (w 0x20c401d882f0066 0xcc41d848500c6 0x18e30e871a805f 0x20f401787e109b2)) (q (w 0xbe3fe80331076 0x22e24285a30be5 0x2612049c0331076 0x132c08883d7055e) (w 0x27e019883b0c86 0x12a41d685c11795 0x1edc0f8869319aa 0x3b404c8a51021a))) (q (q (w 0x1f846ac87b9065a 0x20bc41488370736 0x121401784e70076 0x20d404988330b06) (w 0x19ec04f8831001a 0x18fc1eb80331076 0x20f4019883b090a 0x10c16784c2805f)) (q (w 0x30bc03580d305fa 0x18a43d484dd0f6e 0x20b431787b10d86 0x20f457086a5005e) (w 0x27d428a85170956 0x24bc39f87e10df6 0x20a441b862f0f5e 0xce2ac802f105a))))) (q (q (q (q (w 0x142428185c918c1 0x20f4031843d120a 0xbc3fe80331076 0x189427c81a48067) (w 0xbc3fe843d0cfa 0xce0198831107a 0x5a201dc61d0409 0x55a035c64f0862)) (q (w 0x20ba03ec07d01ea 0x26641680938dee 0x4744c9409f805e 0x172c63082210862) (w 0x27343fa84a50cd6 0x1ff417f864d0a5a 0x27c4218b5d04ba 0x1f8401988350b32))) (q (q (w 0xbc41688310e7e 0x52436a8b228147 0x1664296843708f6 0x28a056c3690c4e) (w 0x3441d883d0ece 0xcc41a809f015a 0xda42cc80388067 0x27341b78c608073)) (q (w 0x20f401c85990a5a 0x2df4188824e8073 0x2faa04fc00d0a22 0x18c41e40a387ae) (w 0x2b601984e70ffa 0xe641ce83d10fad 0x10c430a85530062 0x2ab41924031869e)))) (q (q (q (w 0x1014355838b1242 0x172401b8352817f 0x18541b187d7107a 0x1eb43ca80bf069e) (w 0x160431687b10e2e 0x2b441d87fd0062 0x20d431286110862 0xde01984e70072)) (q (w 0x2fc01b8a530729 0x1eb438b86c30f2a 0xc42c0862d0f62 0xcc27387fd069e) (w 0x20ec21886110c4a 0xc601c8835015a 0x10cc018893d066d 0xc601984e70ffa))) (q (q (w 0xd6c02083830a15 0x1f5a01bc34f036a 0x1ff45098037010a 0x139c018846b12ee) (w 0x30bc1f086250066 0x1ec436182cf0212 0xbc41686290c5e 0x25dc47b81010ea6)) (q (w 0x189401984e70062 0xc4056883a8063 0xbc0f9882c8063 0x1061f2821c806f) (w 0x1bec64087c31226 0x12ac258883d0c92 0x116c41488370a32 0x24bc01b87ad0f2a)))))) (q (q (q (q (q (w 0x18bc3d886c30f5e 0x20ec01c802f105a 0xc423d883108fe 0xd6c12a40858066) (w 0x103461787c3036a 0xdc005834f010a 0x20b431787b10d86 0x20c423f883b005e)) (q (w 0x1d4a042c03108f6 0x2e2c06c80e702d6 0x30bc4898109063e 0xbc4168829106e) (w 0x144c20480ad88b6 0x1e9c49380370a62 0x20ec31787b10d86 0xc423d883108fe))) (q (q (w 0x12c448940bf8066 0x20dc05f85190956 0x20c422d80331052 0x18bc3d7892f08f6) (w 0x11fc41d802f105a 0x16ea042c0850062 0x20f402086fb0716 0x1b0c01b87ad0f2a)) (q (w 0x20ec01c862f0f62 0x214019803108fe 0xc6017882d0126 0xbc41683e11505) (w 0x155417e87fe8067 0x6d416a82bb061e 0x2e1a01bc031069e 0x2b4021839f1a4e)))) (q (q (q (w 0x20a418f80370ea6 0x249c3d886c30a62 0xc425485150f4e 0x34c41787af125e) (w 0xfa4084802f105a 0x12a416785330a2a 0x1b0c01986290062 0x18bc3d7892f0f62)) (q (w 0x12a428c802f105a 0x18bc3d7892f0062 0xe63618c2e806f 0x20b4020c62f0f62) (w 0x150201bc037005e 0x19ec30e804902ce 0x20b401b883b107a 0x168c08f4037805e))) (q (q (w 0x20b41a0883b03de 0x12601b8831005e 0xb3c042c5a307cd 0xdc4188049105e) (w 0x13442608c608127 0x2b601b88310062 0x2fe3d886c303e5 0x20bc23d810103f1)) (q (w 0xd9401b88310092 0x1f5c47d84f710ae 0xcc26884c1015a 0x1ff40498beb1076) (w 0x124417847b0062 0x20f2049c0371062 0xdc418803109a6 0xcc051883a8063))))) (q (q (q (q (w 0x12441780930062 0xce28680628063 0x18a40118145008d 0x1f5c1ee84410b56) (w 0x1ff426884c1009a 0x13e423d8031005e 0x8e27c847b1856 0x8c0a4830d1079)) (q (w 0xb445d1402388f6 0x17f42fd85bb04a2 0x1ec438b83250f6a 0x24bc28b87ad0f2a) (w 0x1aaa01bc6330f5e 0x20f401b838b1396 0x20a45e384e50956 0x8c41880311066))) (q (q (w 0xde202802f105a 0xea466b83f7054d 0x20ea024c00d107a 0xde2868049006e) (w 0x28f411c80d30571 0x107c5d38d4107ae 0x12a446b82ff10ae 0x18c52b825f07f6)) (q (w 0x1f1c28683a919ae 0x3441e81670cf6 0x20b422d80310ffa 0x17ac5fb4049805e) (w 0xccc395819106be 0x42461780d31a4e 0x1e9c3b7882909ca 0x1e944c7852b0b0e)))) (q (q (q (w 0x20b431987b10d86 0xc4419883b005e 0x24e6938a82809b 0x14ac2c3804d16c6) (w 0xc44198829106e 0x263c3d886c308b6 0x20b441d86330f4a 0x172026c3e5005e)) (q (w 0x13441a85e1013e 0x18cc3d88717006e 0x12441d8031178e 0xde1b180231062) (w 0x1b0c01b8c2f05f9 0xc45e386330f62 0xbc41680491076 0xbb420082fc806f))) (q (q (w 0xbc10a882c809b 0x34c0bb841680bb 0x76464087c309ba 0x1ebc4978649006e) (w 0x17431987ad0f2a 0x12441d8031178e 0xcca01bc0231062 0x1374069843b16e2)) (q (w 0x14540ec86630b7e 0x13401b84e70a12 0x24bc02e883d0c92 0x18cc3d387af0ede) (w 0x20c4024883b178e 0x20b401888330046 0x160c11e4023805e 0xc60188833178e))))))) (q (q (q (q (q (q (w 0x1c8c35184af0cc9 0x4da01bc4d30cfa 0x8c04c4049845e 0x1bdc4164023805e) (w 0x13d441e404d805e 0x176006804d105e 0x2ac52b8be700c5 0x266310800d0cf6)) (q (w 0x13441787fd0a1a 0x174011802f107a 0x20b405f8632809b 0x13441d8023005e) (w 0xc3402a40238062 0xbe23d84f90cfa 0x2f5200ec4bf0039 0x24fa018c7e7001a))) (q (q (w 0x1982026c0c70eba 0x1563248cbd07c6 0x9c2e08693168d 0x17fa013c53f0a76) (w 0x1b4c34c8cfb008a 0x1fe2022cd2b0d96 0x1be4022405d870a 0x18bc3d887030d86)) (q (w 0x27e1b481e8808b 0x28f2022c2850089 0xee426f40a38c06 0x140403140ad875e) (w 0x22430d40bf901e 0x13f414180470113 0x175c224888b0a5e 0x31fc236866f0622)))) (q (q (q (w 0xa3443c83230fd6 0x2fc26584cf09a6 0x1874314880f0302 0x34446867b0c92) (w 0x15a404d40bf8046 0x19ec324888b0d1a 0x8c006888d038a 0x18f204dc0bf1112)) (q (w 0x19ec30e83d70b46 0xab42ab40bf8136 0x19404e85c9068e 0x18f463f83a90162) (w 0x3142060c67b0b46 0x30418c83170612 0x187404d80bf0cf6 0x35dc173409b901e))) (q (q (w 0x83c10c809d00ca 0x275c63f83a90162 0x19ec30e8649001a 0x10d42ad80ce817f) (w 0x19ec30e809b0b52 0x27417689688183 0x3041888c7f0752 0x10d443c80e9050a)) (q (w 0x187404d85a90ab6 0x16fc503409b8cf6 0x32e07489688183 0x2e12066c21f15c1) (w 0x33e52086790a1e 0xbaa06cc1ad0045 0x184c15a40f1851e 0x40651f802281fb))))) (q (q (q (q (w 0x22a2083c59503b9 0x3d415c410f8002 0x29bc0b787d68223 0x542089c36b0856) (w 0x192077c11501de 0x1b9a08ac5030a12 0x1bdc149411d89b2 0x49e33f8180823f)) (q (w 0x2752094c40f09fd 0x1894055412b8b06 0x4b628483dc8157 0xe6a09bc47b02d9) (w 0x16c40fb412f825e 0x53e0068aee828b 0x16e20a8c32b0361 0x640cf41578b62))) (q (q (w 0x59e006824e8033 0xa7a0b4c5070b99 0x5dc0a6416b881a 0x5b63148046829b) (w 0x12720b7c1770425 0x39c1644173801e 0x5ee295858681cf 0x8a0c0c27d0045)) (q (w 0x16940114187834e 0x65e2d48022831b 0x8a0cfc5a70045 0x9ec01141a38b42) (w 0x1de03b8022834f 0x8a036c06d0045 0x6ac011407180e2 0x6b60e780228357)))) (q (q (q (w 0x8a0d8c1d10045 0x6a401141cf83a6 0x6be0d780228353 0x8a03ac0750045) (w 0x21c01141d183da 0x8e1018022810f 0x6e20e9c1db03ad 0x76c0db41b983b6)) (q (w 0x75e0ed83d6836f 0x6da0edc0d90aa5 0x6de2a785530472 0x39408580250545) (w 0xc642f18166804b 0x58c165890c8217 0x3d607a8161062e 0x58e23a837708dd))) (q (q (w 0x15441a386091642 0x155c1a78b050aae 0x22d400688ac83cb 0x7b64d4824683cf) (w 0x4a20f7c4fb10f1 0x7ce22d8193000a 0x46a0fbc6af1859 0x14840fb8b07098a)) (q (w 0x65c0eb839a8237 0x15243c385f30cf6 0x18045a78ada83f3 0x263c15f8acb0bae) (w 0x15e20ffc1c511ba 0x2f7a100c36d039e 0x1902027c36b009e 0x6da101c197010e)))))) (q (q (q (q (q (w 0xfb422f41b78c2a 0x65c477420588c2 0xd2c0db8210840f 0x83c2f441b78b46) (w 0x1c0c0e289d28413 0x83e3d2898f0f62 0x2a7a0d2c01d0349 0xbc01e847b02c2)) (q (w 0xf609b86a3001e 0x6a403f81810481 0x172c0d48550826f 0x84e2ef83ac8353) (w 0xae210cc2270769 0x106c10b82830356 0x6ae18f81030582 0x19210ec6190571))) (q (q (w 0x2d405b8081011e 0x2d60d38220811f 0x2d7a113c5d715b5 0x19f401e423384f2) (w 0xc4c1388c86807b 0x1c0c43687b510c6 0x1b0c1668cfd050a 0x8e62c4862d0f62)) (q (w 0xbbc56f80d709b9 0x33f4166823905e6 0x1ec438186c3050a 0x215444085890c5a) (w 0x4da11cc04110fe 0xc1c03241378b96 0x35e409b89cb07fe 0x8f6324862505fa)))) (q (q (q (w 0x5c420984190789 0x1bb41308103016e 0x25fc188826515b6 0x2de0bb862510da) (w 0x186420d836b184d 0x1bba0b8c2b30576 0xcbc0ac82470eaa 0x1dc419f85c309ba)) (q (w 0x1dbc38b80c904de 0x5ec67e852b0f4e 0x1e944c787b10d86 0x17243fa42418c56) (w 0xb8c0818216849f 0x185c30c8495139a 0x97e56882b884ab 0x3c0cf80d904aa))) (q (q (w 0x9564e5831f05fa 0x194401808d0835 0x17c03b8177091a 0x95402fc2fd0fa2) (w 0x3204312850d1396 0x1eb43ca87af125e 0x58a12ac6490c56 0x76c24a82170206)) (q (w 0x185c30c829103b7 0x36412f4261833e 0xcd4011425f84c2 0xc2418c81a715b6) (w 0x67c06c807704be 0x14340c187ef0f7a 0x3204007862504aa 0x1eb43ca87af125e))))) (q (q (q (q (w 0xa212ac6490c56 0x564367824707d6 0x26bc0bd824109ba 0x19212fcb2d0053) (w 0x32412f42678b9e 0x1dbc3d886c30e2e 0x24bc3d2898f0f4e 0x954295862b0f5e)) (q (w 0x24c39542558472 0x16cc2b1835f0396 0x3240ee83a70b62 0x24e31587a5131e) (w 0x176411784ab1599 0x8cc5e48abd0312 0x31b429183168397 0x97e0bb800f0ce6))) (q (q (w 0x97c307861103b5 0x67c0e587db00ee 0x72e18f86251156 0x6244ae83130461) (w 0x184c02582b883b7 0x137412f80d302b2 0x1f6c12080770322 0x14ac0bd89af03b6)) (q (w 0x2cb428687f90396 0x954341818319fa 0x189411c86290126 0x1ec436187170192) (w 0x1e944c787a70ede 0x1eb43ca87af125e 0x8bc2d7404b8c56 0x175c49085f70816)))) (q (q (q (w 0x33f4188831315b6 0x1c5c0c4895d04f2 0x18ac3d687950f62 0x8f41d58a828127) (w 0x3c44b80930f9e 0x24e28688a10c92 0x3240ed817b12d5 0x1dbc3d886c30e2e)) (q (w 0x263c29581c90f4e 0xa520acc62b0f4a 0xc5c1bd84db0102 0x11d4237816305c6) (w 0x1d540d5841f0dda 0x5dc05b82310626 0x189409282fd1396 0x1dbc3d887030f4a))) (q (q (w 0x1924007862b0f4e 0x137205bc0770a1a 0x228405b81ab8756 0x5643e7852b1136) (w 0x226c049852b0392 0x1e944c782390096 0x12340ec404b8c56 0x34c0a68417027e)) (q (w 0x1dc11e817709ba 0x60c3e9850d0fe2 0x226445986491902 0x1ebc49782390096) (w 0x3c31587ad0f2a 0xfc458787f48097 0x24e25484ab1226 0xae209fc33d195d))))))))) (q (q (q (q (q (q (q (q (w 0x6b4067841b0c1a 0xffc0d3802304ba 0x3646bc8137062e 0xbf4324880f033e) (w 0x14ac014413780ee 0x32043e681371116 0x1e9c3b786c30c92 0x1eb43ca87a5131e)) (q (w 0x1c5c3d7892f165a 0x60c3f5862b0f62 0x29c0ee8859111e 0x774444888d0472) (w 0x308c3fc40298096 0x12e31987b10d86 0xe54254841f148d 0x4ec03a86f503d2))) (q (q (w 0x1ac0bc84110292 0x11ec00784f90096 0x13d431987a7124e 0x962025c2390052) (w 0x19f432483391846 0x18b43d886c30c52 0x192419c406b814e 0xa4025806a826f)) (q (w 0x294415c40298472 0x189413080d905fa 0x1ec4361881d0a1a 0x92a025c6c50c5e) (w 0xa411c804b0306 0x1ae0c187f88097 0xa40538589081d 0x8f43e540298096)))) (q (q (q (w 0x24bc40586491902 0x18cc3d687950f5e 0x21fc2c48239110e 0x1f2a025c02910f6) (w 0x8e43248c81016e 0x1e543d7892f1102 0x1e944c781c90f5a 0x21fc2c4852b0c5a)) (q (w 0x12c43e88870052 0x29aa025c02910f6 0x17644d785f50a52 0x9c403d40b7880e) (w 0x1b243da80210266 0x1ebc49786cd0f62 0x87423a40218c66 0x1ee1b58103156e))) (q (q (w 0x37c15c828315bd 0xbc426e80d301aa 0x1aa401082ed05ee 0x1c0c38b8cfd1046) (w 0x125c2c486330f62 0x2dc16c84ad0a2a 0x24bc3ca86cd1902 0x1ebc3d68717131e)) (q (w 0x36431987b10f4a 0x162442a8881033e 0x208c0bd819a816f 0x1c5c361898f000e) (w 0x21f431687b10f4a 0x220411c8649016e 0x1fa443f858910aa 0x221c014887b0096))))) (q (q (q (q (w 0x13d4443404b8052 0x70a025c0290096 0x1edc00484290006 0x263c0bd88d90212) (w 0x18cc3d886c30f4a 0x16fc65d82b88007 0x99419385f705da 0x328c0de855f0046)) (q (w 0x34c0048061196a 0x1c5c08487b7021a 0x1e543d886c30e06 0x263c1aa80d90f5a) (w 0x162431987a511b2 0x2de0928855033e 0x4ac09288550005 0x162431987a5131e))) (q (q (w 0x21e411c80b710fa 0xe014887f0096 0x25ac10583151041 0x263c05bc58906aa) (w 0x1e9438b86c311b2 0xc3f486330f62 0x21fc42a88810b12 0xe014804b10f2)) (q (w 0x2cb428b809309c9 0x85c0d784ee8053 0x194110843113a2 0x14b40d189cd0352) (w 0x12e42181b1039e 0x1ba4331866d1561 0x188c2bd85790c2e 0x1a62049c2ff0c92)))) (q (q (q (w 0x7640328093037a 0x272c31787b10e06 0x39c2c780448257 0x1e9c43486f9124e) (w 0x3a410a862f0f62 0xcda022c0030ab2 0x2a7c3b1843300b2 0x11ec21b8369013e)) (q (w 0x12a073c1a300b3 0x68c311852d094a 0x73c20d816e8097 0x12942bd85e303b2) (w 0xda40d186231832 0x1fbc4e5805e8267 0x272c032405f8306 0x44209dc4130832))) (q (q (w 0xe2429f83570322 0x14a409d83970676 0x68c03b81330c2e 0x3c001804b06d2) (w 0x11417e87a70ede 0x1c403a82168267 0x5660e68ca48277 0x253436d810d048e)) (q (w 0xcec5898ae10e5a 0xffc111813b072e 0x101c286831f0216 0x33f45968029080a) (w 0x32422d855905fa 0x1c0c38b83690346 0x1e9c49387b10d86 0x1eb43ca87af125e)))))) (q (q (q (q (q (w 0x11400780030c5e 0x10ec03b8bee82df 0xcec0c184dd0f7a 0x5e631787af125e) (w 0x12cc39f81e105b1 0x25320cdcb2d0192 0x434123804902b2 0x101c570872d0db6)) (q (w 0x143408583090052 0x33f459681791626 0x32422d855902de 0x1c0c38b83690346) (w 0x1dbc49387b10d86 0x24bc640805f0f4e 0x1eb43ca86490f5e 0x3c001804b0c5e))) (q (q (w 0x1dc1cb4049808a 0x2dd43ea84050676 0x320402f80491662 0x11432483690346) (w 0x1dbc00780030096 0x1e543d7892f0f4e 0xffa024c62f0f5a 0x1fd41f280650b9e)) (q (w 0x139c48989cb0216 0x2cb417684a90956 0x62455e89f50f56 0x163c452805f0306) (w 0x114064845b0092 0x1c5c00780030096 0x18bc3d7892f0f62 0x1fc0c080b88093)))) (q (q (q (w 0xc4c106405f82ee 0x88c0c4895d19fa 0x49409983ff0f9e 0x14340858897008a) (w 0x355c31887b10e2e 0x12444d800f0096 0x1246ab81ab0006 0x126001800f0096)) (q (w 0x210c27781cf042d 0x1f6c2df8a208267 0xfc413282790bea 0x145c25589130b76) (w 0x56659688b909ca 0x1014206805f0fb5 0x61c099898702b2 0xc7c17d8a910276))) (q (q (w 0x24bc3ca850d0216 0x1ac31787af0f5a 0x18a402486831142 0x1140018623001e) (w 0x33a024c0c908b6 0x273418b83ff0bc6 0x1924311852d0352 0x277c3fa406b8346)) (q (w 0x12e402f839d03b2 0xa43e6840500ee 0x1ac445858f1902 0x12240c1868b05fa) (w 0x1eb449787950346 0x223c324862f0f5e 0x18a437b80a710b2 0x1240228003001e))))) (q (q (q (q (w 0xa421088a08053 0x19f40d240298092 0x31c0d2404589f2 0x12627c86230cfa) (w 0x73c0368103116d 0x3c073406b86e6 0x39e014800300db 0xd04001800f02f9)) (q (w 0x129403240298052 0x39c01480a68267 0x39e007804a8053 0x56601488870006) (w 0x42c09584b91311 0xda4480850d0fd2 0x1be449787950346 0x18cc3d887af0f5a))) (q (q (w 0x192443d8003001e 0xa40ac899d110e 0x1b3401f82d88257 0x15640f9403f8e3a) (w 0xa409588790006 0x2a42095c12b014e 0xdc4e585ad04ce 0x240443c87e903de)) (q (w 0x3c33e80c703e6 0x4ac00186230ab2 0xa431787b10df2 0x9fa01bc029110e) (w 0x2a52095c41b023a 0x5662fb85f504ca 0xe5c48983d900b5 0x139428a8405080e)))) (q (q (q (w 0x125c010405b8952 0x6142fa851315c2 0xc4c0b386f10bae 0x25fc43682710622) (w 0xf6c032402199fa 0x101457083970916 0x17d41f88b9e82df 0x1bc40c2816f0a32)) (q (w 0x16fc01082f705e2 0x1aa439a805b0fea 0x4ac3f486cd1046 0x12e403580770612) (w 0x320428687cb0216 0x1eb438b892f0f2a 0x18bc67e87b10f5e 0x68c1b4804b133a))) (q (q (w 0x2204001800f0c92 0x21ec22d803710aa 0x8601488870052 0x85c13f85e30401) (w 0x137403e80ef01a6 0xbf40bb84b9023a 0xfc64087e90f96 0x1eb438b892f0f2a)) (q (w 0x3c31987b10f5e 0xdc32488551102 0x16e00181a30052 0xe3432c814b0441) (w 0x19418b85070162 0x2734252855108ba 0x16c4ce852d01b2 0x1924311800f0346))))))) (q (q (q (q (q (q (w 0x8443c8003006e 0x98a010c02910f6 0x6c418c8091034e 0x8444340378bc6) (w 0x744dc40218052 0x84001800f018e 0x8ea001c029110e 0x1fd200ec67d0dae)) (q (w 0x35e403240218b7e 0x14b42cc89cc8053 0x6fc40985f680b7 0x32fc188822680d7) (w 0x18cc3d88703058a 0xcc417c407d838a 0x175c2fb822f0b8e 0xc9418882d115b6))) (q (q (w 0x31e13a89ab165a 0x116c06385310d19 0x1eb43ca87b10e2e 0x165431987af125e) (w 0x31e32480410006 0x124c29b80dd047d 0x90c4a685af1626 0x16fc33180ad0bd2)) (q (w 0xc4456d85d70bee 0xc941f482ed05e2 0x1dfc27289ab04da 0x494259873f0d9a) (w 0x1b9438b8275018e 0x24bc3d389270f62 0x1eb43ca870b0f5e 0x192400185950c66)))) (q (q (q (w 0x31e3c085c6815b 0x83417c80070e0e 0x24842fb83c7045e 0xc441688adb0bae) (w 0x9d42ca89ab064a 0x1e944c787b10e2e 0x18cc3d687950e16 0x10432480030b2a)) (q (w 0x297a077c0ad1132 0x12a41fe843f0382 0x175c2fb85bf0cc6 0xbb4178831115b6) (w 0x262c4d5826d064a 0x217444c80ef01c6 0x1c0c38b8275015a 0x1e9c49387b10d86))) (q (q (w 0x18cc3d687950e16 0x143432480030b2a 0x171c3c18b12815b 0x17dc203822f159a) (w 0x143433a40ef9242 0x2cb418880ef0bae 0x1ed419282450a62 0x22cc43a86830d1a)) (q (w 0x24bc3ca80ad1142 0x1eb438b86c3124e 0x18cc3d887a70f5e 0x116c020862904ea) (w 0x309a056c0030b2a 0x1a32077c21712aa 0x244c245806500b6 0x198c25485150efe))))) (q (q (q (q (w 0x175c2f085f70b7e 0xc444a58167080e 0x26ac596832505da 0x1c5c13a80ad08b6) (w 0x1c2c3d389270f62 0x1ebc49787ad0f2a 0x10400185950c66 0x6aa095c50d0c92)) (q (w 0x17dc2df866303b2 0x19240b385d70bc2 0x26ac17687ad0f2a 0x1c5c13a83250622) (w 0x14342ca86330f62 0x4ae09580ad0006 0x8340a782230ca1 0xc44168850d0216))) (q (q (w 0x9d419287b519fa 0x1040568183001e 0x18cc3d887171172 0x2b600185950256) (w 0x7a2077c00f01dd 0x109403e83590c22 0x106c261407d89f2 0x4de33e81368257)) (q (w 0x2b403e84f51165 0x6e203ec0030b2a 0x18414b82350e32 0x19426e810d01a6) (w 0x10dc09688570b32 0x1f41b48059013e 0x18cc3d886c315ce 0x1654020800f0c52)))) (q (q (q (w 0x2b423d84f90006 0x1f630c80ee80b3 0x1ed467e8ca519e9 0x10413a80dd0306) (w 0x1c0c0838059111e 0x165431587b10dca 0x1644468003038a 0xd0a04fc003020e)) (q (w 0x55c01680db00d6 0x2c4c249871f05e2 0x9b462c8577157e 0x1fac2dd86cd0336) (w 0x222444788590516 0x1ec43728717020e 0x1ebc49787a7124e 0x165431587ad0f2a))) (q (q (w 0x75465c402d84ea 0x88c1ff859906da 0xbb4168812b041a 0x1ed41928ae719fa) (w 0x9d401681250d1a 0x223c020800f0c52 0x1c5c08380591112 0xc2ca862b0f62)) (q (w 0x16ba016c09f0ab2 0x15f406e83c7045a 0x175c16f85fb0bee 0xc5456c8c430c46) (w 0x9d42ca83110626 0x1404053867d0006 0x1e540018275064a 0x1eb438b86e5131e)))))) (q (q (q (q (q (w 0xb431687b10f4a 0xb602c80030b2a 0x1894391863b0089 0x1a342f284dc8083) (w 0x8bc20485af0a62 0x19e42eb85f70eee 0x14341888313062a 0x1c5c3818795064a)) (q (w 0x1ed431987b10f5a 0x215444088870c92 0x21ec312845b0b2a 0x166001802d04ea) (w 0x14b40fd85e303a5 0xd1c5ae88430b32 0x83c316406b8c4a 0x1242eb831110fe))) (q (q (w 0x3c44387230d46 0x164001802d0b2a 0x257c0f988868093 0x12401688790006) (w 0x141c08c814c80b3 0x1c1c06385f6813f 0x83417c8251000e 0xa443e40ad85a2)) (q (w 0x8ac1ff8771060e 0x5a40568223045e 0x263c007855902ee 0x1c5c19283110f4a) (w 0x1443f48c810f96 0x1b0c43c888110aa 0xbb44a584090f62 0x221c32480590f6a)))) (q (q (q (w 0x1eb43ca87af125e 0x9d42ca80490c66 0xa6016887b0006 0xa42038409198d) (w 0x2420e894b1946 0x2cdc3db82ed01a6 0x1ed401f810915ce 0x2154440862904ea)) (q (w 0x24bc3d886c30e2e 0x1643d687950f5e 0x236465588870c92 0xc2ca86330f4a) (w 0xb4024887910f6 0x2b846638a5c8053 0x7ca028c4070812 0xc024887912be))) (q (q (w 0x2dc16f4059805a 0x1fa44d582ed009a 0x23644c78059026e 0x1ec43d287170d86) (w 0x165442a88810c66 0xa4443804910f2 0x11aa001c003005a 0x189453781150226)) (q (w 0xa623b800f0856 0x189463689ad0339 0x2ac032834508ee 0x1a0c28680030a42) (w 0x6c00186290052 0xb60018b3b0006 0x46c4aa896f0fad 0x3c290847703ee))))) (q (q (q (q (w 0xb6286802c8093 0x8ca026c28703e9 0xca02ccb7d1a7e 0x65c60e4033801e) (w 0x1c5c4ff80b88157 0x1dac0bb84190102 0x2f4428b8ae50fb2 0x2e408b80b4815b)) (q (w 0x1064040805f02a6 0x16457287d902ee 0x101c3f380ad07e2 0x293a02cc00f07ca) (w 0x13425884ab0426 0x272c02c404d81d2 0x12a466982ed009a 0x1e6a02cc8b5050a))) (q (q (w 0x20618d85fb0072 0x7b2056c2850196 0x2b8405ac72d043e 0x2b6c2eb80ad080e) (w 0x16418883150a1a 0x3a405588b50c92 0xa1406484b10956 0xbb412787e680b3)) (q (w 0x272c0268cd307ca 0x16425485831152 0x2ae1428871116a 0x24c0de88df0211) (w 0x14344e5810b0fce 0xda4074804d07ca 0x144425480ab1162 0x21c445a80590b02)))) (q (q (q (w 0x2d45b14093801e 0x2b614284b10956 0x9e4176819112e1 0xd1c3ec87f50aae) (w 0x2d64548d790b92 0x17e205cc2850195 0xc6c01c879b0042 0x22c408582ff0172)) (q (w 0x101c3f380b50b06 0x3a42eb80ad07ca 0xa1428689cb15b6 0x22d42c085110952) (w 0x3c188864910e2 0x17e2010c0590126 0x13429a84070bba 0x259c3ca88a91292))) (q (q (w 0x22c438787130096 0x16418a80ab064a 0x841358871116a 0x160460e4021801e) (w 0x2212010c0590042 0x12a401980210052 0x2c840898b908043 0x10ac23b8a6f1826)) (q (w 0x43a025c885001e 0x12a02cc8b10b06 0x8425487f70966 0x1542e782dc8097) (w 0x18c4c2867b022a 0x3c310800d120a 0x8602580210952 0xd1408a404b917a)))))))) (q (q (q (q (q (w 0x12a40fe875b00ab 0x2bc40324093801e 0x101c05640ab9426 0x238c07483150102) (w 0x20643a88b90172 0x154c1ea86150155 0xd3c0d7839d0aae 0x86c04085831156)) (q (w 0x1d405c82f305de 0x143423980c5042e 0x21d402e86210952 0x12ac258847f032e) (w 0x344598093110e 0x2faa010c04b0042 0xa445e404b83ae 0x264c18183a280bb))) (q (q (w 0x16c1b780650862 0x206313852d0b32 0x1f9c0a985cf0e65 0x42c0bb84b9192a) (w 0xbb43ec87f51396 0x22a40cc896304e6 0x22c407485110102 0x221425987f7001e)) (q (w 0x8425488bd00ba 0x19ac04040938a1a 0x2d74421825d0c9a 0x12cc3fb80931622) (w 0x22f402e88851162 0x20600784a90042 0x2b4026820b165d 0x3a425884ab0e5a)))) (q (q (q (w 0x101c2ec85b4809b 0x22142c58275009a 0x21c4010805d0102 0x7fc3c7404d916a) (w 0x139c48983ed0b76 0x9d42c58649009a 0x22f443888b508b6 0x221425884ab0042)) (q (w 0x16da026c08100ba 0x1dcc17982ef0dca 0x162c13a899502fe 0x24e25480328103) (w 0x2ae026800d1166 0x9d412488071155 0x842548033110e 0x22aa056c0ab009a))) (q (q (w 0x12a401981470096 0x2ac0268021015a 0x188423f85408043 0x8404985488067) (w 0x6340d78826809b 0x12a401788bc8127 0x860268021113e 0x2fda017c1a70829)) (q (w 0x108c51e404d8ede 0x145428c84071226 0x1daa055c0e9165a 0x21c422d80ab0072) (w 0x1744428021116a 0x108c4024039913e 0x10fc59685150a32 0x1aec36189270ed6))))) (q (q (q (w 0x882056cc2f0157 0x3c17f40b5801e 0x31e00783088173 0xffa065c00f0fad) (w 0x3c3c640db801e 0x41e00789b881d3 0x216a087c00f04fd 0x3c05e4113801e)) (q (w 0x4560078316817b 0x14a08cc00f03f9 0x3c0314053801e 0x266007809880c7) (w 0x11207ac00f01e9 0x3c0204045801e 0x3e007809e8083 0xe601c803d1179))) (q (q (w 0x7435181610081 0xf60558108803b 0x13cc435805508a1 0x8242ea40418092) (w 0x183c18883d50cf2 0x24c0a08557073a 0x143405e816500ea 0x1fec310800d0ff2)) (w 0x148412484f30696 0x12623f81970be6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354811519096),(1,1736825),(2,139102516093015),(3,13209309965838315200559),(4,207993875794555023565875363844),(6,2040039),(7,986374639990218804),(8,103366921104700079951888388),(10,436899744141443089),(11,117112150016204),(12,8191075030988949168180),(13,15101255893),(14,1139537164663193815),(15,80274080735366),(16,118205553811509),(17,8560081975006121230376),(18,1387262620415180805),(19,59152755433121045835521140392040931334),(20,16980304085),(21,1117018615964434484),(22,1761401),(23,6457081081462711713832),(24,981897982155620454),(25,140754200338647),(27,127005338247208),(28,136353871233077),(29,16711983329),(30,32040113302516423205601300),(31,106397278519729434141409309),(32,75263602232841540619321501),(34,1139545960756207822),(35,15100706936),(36,9187509991233819156520),(37,1121522215725473833),(38,1878060425154437156),(39,9076770979996406718599),(40,56826647007792228429851712042479697924),(41,70126147119328882568233012),(43,64382863906313925882445969),(44,1117019165720248425),(45,139103724937421),(46,136353871995000),(47,7674624743720103247912),(49,139104932839644),(50,14631420108),(53,8523427205130166575145),(54,127008694263848),(56,9195020328),(58,9195003944),(59,9731907624),(60,16913473753),(61,4990022472863338703673550387077172),(62,9076798001591889313924),(64,2150190464163055853005164232458244),(65,119860794851473),(66,136904567431383),(67,136901613223976),(68,619044376919506660841263349909),(69,139104932896981),(70,112710479126663),(71,539804727765020336780639010951),(75,8080633274370245238932),(76,76473745578102379408687260),(77,139104932773974),(78,1139547609889358012),(80,18858000422),(81,50583239548948),(82,123159664394325),(83,16913187028),(84,77380587633861180612321490),(86,262472608174214538900286119956),(87,129358973813875800636145693),(88,140753998930110),(90,12483674284),(91,59489890187825688598336259914054778909),(92,139100905914525),(93,1031442526463115316),(95,1139547610291879989),(96,8744252144078453194832),(98,1108007568621101203),(99,139100905914420),(100,67),(101,119861197504711),(102,262472608100405034161615052846),(103,75566940595972961268645974),(104,117108525670534),(108,125905154768936),(109,95669055627316),(110,162734633459748),(115,1139537714687434792),(116,139103724904661),(117,3557064723),(118,53332421566493),(119,9076798001593969688708),(120,9224227824150619832372),(121,117107988783156),(122,860273850625073204),(123,12684795952),(124,117108525670452),(125,117107988668468),(126,1130506872912248884),(128,9187586560124268249128),(131,139103724904668),(133,127008627212463),(135,9335043388883103547537),(136,6936777502618954014772),(137,139103322210515),(138,1564844),(140,1121518367771648213),(142,1139532215585316948),(143,8121049175),(144,544994935452770372),(145,116010960257179),(147,16711950555),(148,1139537163924963430),(149,8449455563654527238196),(150,127008090284239),(151,9335174022962869411892),(152,226505636954141),(153,1044962122311352524),(154,8191210138977971642510),(156,122060220833949),(157,9799016488),(158,56631627259945),(159,13134550210374361849933),(160,4161183773),(161,1441218408326119486),(162,4095636594410358423596),(164,15101280465),(168,32039855012066195602448388),(172,911172231297010827590519062632),(175,8228238752157111845004),(177,9076798001593970106518),(181,53332622671889),(182,16711950484),(184,609133602644342436760695054388),(185,1153060609338474653),(189,13209129831199069216775),(194,123323420585954960468361245),(196,21475328017),(197,932349587208978577),(198,136904835899432),(199,139104931799103),(201,139103723774005),(202,3925075450783618377343316166826187305271738372),(203,16712015912),(207,15638241320),(208,10773132750418941878276),(209,15638257704),(211,97318524297256),(212,9335097462319832473640),(217,125905692565556),(218,125905155432500),(219,75264081870705449968771113),(221,16913473761),(223,262463237744544753136515039236),(227,1044953874766004359),(228,1612345848116297775),(231,127004801294376),(232,101716034101288),(235,12415574057),(236,139103053660317),(239,227054990180414),(241,574471886228748638149097848967),(242,614089594669226572198767263864),(243,8053940326),(245,468400752277356552),(248,77380587629354832205881492),(252,1121515068766527584),(256,1071984270166253608),(257,1121531561641410600),(258,188022327492687),(259,1121531561441165352),(262,32038784983802034472189980),(264,1121517267790217412),(265,32039854985043497655418929),(267,9798992004),(268,1657381842846195757),(276,15238087022376548868166),(283,1010270297069634516180458315824),(291,222122824515644),(292,125908847091925),(294,2621487),(297,123709354016925),(301,139103053717710),(307,1139541012484047021),(308,175926021578769),(310,175924880678941),(320,1153058960069877823),(324,14698586269),(327,12550823988),(328,12013690932),(340,101716839276596),(341,98417364869172),(345,846777896962129972),(346,846777896961998900),(348,846774597487591476),(349,846777896022474804),(361,20804247611),(363,222122824515613),(364,96717976684280812919078941),(372,139100906020916),(382,139100905775156),(384,139100905906228),(386,846777894210412596),(387,137455463948463),(389,1022420481855488052),(398,8560320687229130383496),(399,118208037281844),(404,9298203974172413665476),(424,1135024214086041652),(432,3763487110844574400551),(446,118211661054084),(451,1139536064412590180),(464,1116978477548609557),(470,15053020595190753755202),(473,93694850352376715713495044),(478,207263780380679),(489,9298167940976811319452),(499,136904768757975),(501,13134550210374361653293),(503,6937376459776095602610327454597149),(505,58488181990143066294456934038170517532),(506,76472970819354883570466868),(519,1139537163924217958),(525,86321663098932),(526,1112492474402766900),(528,1139533865389334624),(545,21542641693),(547,1139527816062410804),(555,9335083949869669654580),(561,436900847076171846),(563,468400752277372945),(568,1139511871331786804),(569,14497276039),(586,1044961022799028276),(594,127558852821199),(595,138544169787413),(604,15503843473),(605,262471399174598936929398964252),(609,8449455563653923258420),(612,9335047914476721348704),(622,8121024532),(624,116556286443604),(625,130857119113406),(630,623991905946860888497117528197),(634,139103657795799),(656,14430150863),(663,15436906723),(673,1139547059529613432),(676,16913473632),(695,436899746759032880),(697,434205),(699,8120664105),(700,1071984270166769830),(733,1657381843852976176),(756,131407076245678),(759,1697904893912137756),(761,139104932921560),(770,1544801748974714930),(794,6493907013966452818001),(795,56629009973289),(797,1076479072627450006),(799,139104932790456),(802,16711950520),(803,7674566190327542120583),(809,990910679572783238),(827,1823994134915096582),(838,1026874047126208553),(839,1751958533056086060),(841,1842008532686258180),(843,53332488618004),(844,20804182054),(845,1445714860993806384),(852,3318029),(862,3449113),(864,3514649),(865,3547417),(868,3547421),(870,193520556679197),(872,71950226139749677850309261346683961360),(878,21542658055),(879,96717976576174077742587910),(880,2892073),(882,3547433),(888,1842030525603495980),(891,712789),(892,3547445),(897,3547447),(901,202318260559913),(907,3547457),(913,139104194666711),(914,3252551),(918,14942340130748496445506),(919,1878068121400131634),(920,14610298737421724516418),(929,1112516666678870180),(936,1387164214594281513),(938,1860040527677202491),(939,127008962682917),(951,3416421),(956,1153058960070795454),(964,1135030266232430748),(965,1842008535035191302),(970,3481969),(986,66527433293872),(987,2293765),(988,57181517570055),(992,138548934582325),(996,252559716987521837668862312452),(1010,932341890627543176),(1018,139104060407996),(1032,1333122667058085905),(1035,8376897640729629046573416151564292),(1037,1139536064413335652),(1077,1121518367436087494),(1078,66527433310268),(1107,4464571480832888709160),(1132,3383639),(1134,3383607),(1136,4161183764),(1139,9298280535365206507668),(1142,423386197755600925),(1145,20804255797),(1147,999917878962176150),(1152,20669964317),(1154,139104932954332),(1161,32040039506532928642973762),(1165,127008962683044),(1170,9445872495206566863053),(1173,1657381842846064677),(1175,3514721),(1180,626473226154803001119393161364),(1184,4161241141),(1186,972894631258988692),(1197,66524010545172),(1198,66527433310225),(1202,1044953874564694152),(1204,32988906012692),(1205,96724396223269458797633542),(1212,139104932921528),(1215,8120664112),(1217,6912720937),(1218,139104932823228),(1223,3383655),(1229,139103322153148),(1233,175929175973948),(1235,1153060609338491102),(1237,21475328041),(1239,108211847831768195333365839),(1240,9335079445721628975314),(1241,1044961022799683748),(1243,153935184994309),(1250,139104932921557),(1251,169328817643556),(1253,139102919516317),(1255,9335097462319832735908),(1268,1153058409375523029),(1274,193520556818449),(1277,1787965337157812228),(1278,18790817809),(1281,1783483730447679532),(1284,3984965147614998298672),(1285,1819512527667970077),(1286,141303956144228),(1299,170431214927919),(1313,135255903920318),(1318,4026925076),(1323,9445872502903752286414),(1330,12027628455864977121286),(1332,130307430121549),(1338,7674638264415596716168),(1370,1071978770998018193),(1374,193520556802065),(1389,1126030763626258622),(1392,15053020599039849799746),(1395,16644513833),(1396,262474421489161483201370275844),(1398,1445785779896647728),(1405,3547144),(1407,7674638256169058181253),(1410,1117010915222388856),(1411,120411020517574),(1416,136354743525417),(1418,1153060607727689918),(1424,1117015317564457080),(1430,193520556744781),(1433,13577290084190966644815),(1434,544991083806138388),(1435,18790817799),(1440,59152755433121046056936128967443071012),(1448,13134568226422474448964),(1449,2150165702038093121384051967574020),(1450,468430991934406694),(1467,9335065929974743187652),(1471,53332622835720),(1479,9335169515514481582200),(1485,9335174019656952094761),(1489,32946955232168386186657838),(1491,139104932954300),(1492,468400752277372936),(1505,436900847076171858),(1508,1657384043480358929),(1509,486445940870971409),(1513,1044942874816946247),(1524,468430991934406697),(1525,136904567349432),(1531,1603340847884836900),(1533,53332488708183),(1534,9445872513899271258321),(1535,8120885315),(1546,118761685901447),(1548,1071984270166999255),(1558,990910679572783237),(1560,227055460081702),(1568,633901773896604304574244364498),(1572,9335178530960543547549),(1578,70125593703468927250366550),(1579,1062977070777933988),(1582,227055460081726),(1589,2150165702038093121384052504567814),(1599,1153060609338237118),(1600,911230263721344437424438910993),(1604,136904768757944),(1610,15906668685),(1617,188022327394323),(1621,188022998655063),(1626,20804059155),(1634,12683968532),(1635,32040297760945562395926534),(1642,19948751844240868136501252),(1643,139104932970718),(1662,991279),(1666,51509735027119074660960470826538598421),(1695,3023169),(1708,56631359103055),(1713,1071984270166843558),(1721,262463237855265752722788368388),(1722,139104932896952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1bcc1e982291485 0x504150839d0622 0x1fe41ac8075069a 0x4e443582170f82) (w 0x143423980c50232 0x22cc14283e70c42 0x3423f81970be6 0x148423f804080ab)) (q (w 0x38402a40418856 0x22cc50687f90b06 0x17cc02089e9001a 0x106024847f032e) (w 0x22e444384a70159 0x65c2f980c908b6 0xf9c450804108fe 0x8423f81970be6))) (q (q (w 0x4f445540218072 0x18fc00688b30083 0x8402581d708fe 0x64c45e40218072) (w 0x335201cc0211126 0x940868bc901ae 0x1b0c37c87910212 0xf245a887730ede)) (q (w 0x12609e8285079a 0x124424786051955 0x1bdc14280490976 0x1262b9852b0f72) (w 0x25a434b83150199 0x2bea025c28511c2 0x14645e5876b19aa 0x1e2c1d68ae10b82)))) (q (q (q (w 0x12e02580e501ae 0x22a409e804917f6 0x150c02c87b90002 0x356445a8871117a) (w 0x8444980391162 0xe617a88ec8003 0xa6428b89a317ed 0x1cbc3af81090536)) (q (w 0x236438b86c30ede 0x123c655874f0e92 0x356429584bb0922 0x1be401240398072) (w 0x10a43b58ae90d86 0x2f0c28a8603084e 0x94a012c03908c6 0x2a201cc2890292))) (q (q (w 0x19f426581130902 0x444f88bd0c92 0x15634d83268003 0x221401086f71125) (w 0x112c1ca40018002 0x43a02ccc4117fa 0x17846b1409389b2 0x17cc0eb8196813f)) (q (w 0x1fa424287f90c7e 0x843f580010dee 0x26c44a40a98ae6 0x2ae0cb89c48137) (w 0x92056c00d1166 0x12c012c4e9073e 0x17ca024c5830092 0x2ac00040bd832e))))) (q (q (q (q (w 0x84430a83288157 0x336242834b073a 0x1c406680491155 0x65c37b86530086) (w 0x356445c80c9090a 0x1ee402540498a92 0x71a025cd590b06 0x34c0688697080a)) (q (w 0x336242834b11ce 0x33445580250095 0x152402484a909ae 0x65c06480ab1172) (w 0x8404d80ad0dee 0x7c2012c0010152 0x121433d898501ee 0x405484d904ea))) (q (q (w 0x32ac11b4049804a 0x1db43b788d90f22 0x19c01386930102 0x14ac0cc80eb03d6) (w 0x30b402181b71156 0x21d413a86f70ca6 0x356403c858b1172 0x332013c00d1166)) (q (w 0x12a426b80410b46 0x3445980a9004e 0x12400080210136 0x12140fc4025804a) (w 0x9605480250002 0x1dc0bb8c95005d 0x5ac18887cb017e 0xbb405c84e71282)))) (q (q (q (w 0x9e4c28063120a 0x1bf414e804d1035 0x250447085bf0b96 0xc440b981150582) (w 0x19ec013811d18fe 0x4a405482850c3a 0x26c37b8887001a 0x1452013c0210002)) (q (w 0x9c43d402f87e6 0x404d86f7004a 0x35d440d40278042 0x34094813d03ae) (w 0x9c020c0210002 0x26c37b8025110e 0x2f2010c0210002 0x401081bb090e))) (q (q (w 0x40dd80250082 0x24405a40018042 0x9620788b28043 0x9e3fc80050fd5) (w 0x2252020c02d1119 0xb44444043805a 0x12e1428d048093 0x2026c02d111d)) (q (w 0xdc087406389ba 0x1fac64084d90f9a 0x34c001802d0c92 0x1e543d7892f00c6) (w 0x1ec437c89010f5a 0x2222031c0010c66 0x18c001802d01d2 0x222a031c0010082)))))) (q (q (q (q (q (w 0x18c0214081805a 0xb400040638002 0x14b402d81328153 0x1fac144858f0102) (w 0x400185810ae6 0x18c054888d112a 0x45ff88a680b7 0x12942f084e280c7)) (q (w 0x16e031805a8157 0x222a031c4190105 0x459a895b0eae 0x33f46b985768107) (w 0x39406b86c3166e 0x216431780830f62 0x40c98003111e 0x4054802500b6))) (q (q (w 0x64448d88aa8107 0x6fa056c9c70ea2 0x1a6418980d705e6 0x21d44798109015a) (w 0x26dc37c87031172 0x431787b10d86 0x16c0128083014e 0x12a02dc0010152)) (q (w 0x289c06482f305de 0xc4c0254083850a 0x25fc19089c7044a 0x1b0c38b81090106) (w 0xa1451380c90df2 0x431787b10e06 0x20e08f888e8097 0x24c03181a714e9)))) (q (q (q (w 0x24e03b828902ee 0x2a400080830095 0x1bc047400180b6 0x1faa025caff042e) (w 0xa24032405b805a 0x67c62b408f8156 0x12e031804a8153 0x15e04b805700c9)) (q (w 0x25e00082fd1891 0xbc3a1860f0501 0xd2c0cf89b30766 0x24bc3db80b71956) (w 0x1c0c36188d9131e 0x1ec43d287af0e2e 0x1ee46ac863309ba 0x22e443a84390b12))) (q (q (w 0x10c28886290d06 0x92017c00101b2 0x116c06c802f1236 0x862017c0010086) (w 0xc5410680dd00a2 0x2cdc655803f0322 0xaec19282d30f6e 0x1b9446c892f0f2a)) (q (w 0x34c38b87030d86 0x1ec43d287af0f5a 0x2b9c176863309ba 0xbc2bb859504ea) (w 0x10c45c88750c52 0x6c44a402f8002 0x9a01fc02f1142 0x23644c780b70072))))) (q (q (q (q (w 0x1ec43d287170d86 0x22e443a85890c66 0x14a055c45b1142 0xd2c24085990652) (w 0x2ac01280010a5a 0xfc22d802f1142 0xdac0388398804b 0xd2c05d8477033e)) (q (w 0x12045bb402f8002 0x15845e985f4807f 0x45403b80cf0bae 0x1e944c78bc90f9a) (w 0x162431987ad0f2a 0x14a401f8889000a 0x172c2e4860f0c2a 0x1d0c62a89b30b7e))) (q (q (w 0x14c41a5819f0152 0x94002802f01b2 0x305412d402f8002 0x9412480bb08ee) (w 0xc544b5403f8002 0x111c59b83250fd6 0x21643148ae704ea 0x18cc3d886c30e2e)) (q (w 0x2a600080050b2a 0xfc012802f0106 0x40438100804b 0x168c0278398805f) (w 0x11e41a580bb06d6 0xaa01fc0010c42 0xfc012c001004a 0x1b0425a80ae8057)))) (q (q (q (w 0xba01fc1090d2e 0x13e012861d00f2 0x3e41a8878903c5 0x2fa422a821106b2) (w 0x168c02983290c2a 0x26c0dd80790696 0x34459858b0056 0x22c000804f004a)) (q (w 0x8145324025804a 0x27ec2148cb51946 0xc2015c0c90e4a 0x4b40358369160e) (w 0x9400140319162 0x25409a82b4809f 0x42405180a080a7 0x185408880ee80d7))) (q (q (w 0x418f86090c2e 0x1942f38ada80f3 0x19244e5811501b6 0x1e44e781a90002) (w 0x22f444982fd0a1a 0x36401288850dee 0x1e6027819f0002 0x185c30c81630aa5)) (q (w 0x22e000819f01b2 0x424a837d0c35 0x95c1c080228143 0x45452185e904ba) (w 0x172c2e483630196 0x18540f288f708ea 0x67c06c808b0142 0x189445e80e70c92))))))) (q (q (q (q (q (q (w 0x221437b88930a1a 0xe5a011c001004a 0xd3c202839d08d2 0x67c582869700ea) (w 0x45404a817480eb 0xc0406382e90246 0x4c005807b01de 0x189428680750046)) (q (w 0x36437b88bd1126 0x22143fb84b30742 0x13c03c8001004a 0xd1c59080ee8047) (w 0x1d60008553092a 0x186408a805301b5 0x40c0b880ef0366 0x11c4095800b0a1a))) (q (q (w 0x224c17e862515ce 0x9444286f7117a 0x2e000804f0046 0x24450482570c69) (w 0x45405a85bf15b6 0xd42c084570aaa 0x3bc03a834f060a 0xacc30c8291051e)) (q (w 0x22f432482bb0616 0x1bdc449850d0c4a 0xd60008025110a 0x130c15a801300f9) (w 0x840ba40138002 0xaac07f80c305d6 0x6d408a8b050026 0x1fdc25980350366)))) (q (q (q (w 0x143431288bd0c92 0x9444286f71126 0x2b9c13a8cc50002 0x1fdc25980150fb2) (w 0x2214011800b0742 0x13b2005c04f004a 0x106c0da834f00e6 0x11fc18f8473042e)) (q (w 0x221a009c0010b46 0x5601980250cf6 0x1b94489879b0b75 0x9d4034881116fe) (w 0x22e400987db081a 0x162c0e280330cf6 0x12ac5f5808708b6 0x8600080150962))) (q (q (w 0x12cc010867b0ff1 0x2042010c0150066 0x1aa011cabd0dc2 0x1f6c00987f901c6) (w 0xcc01080230cf6 0x21c2c581c5002a 0x22ca00ac00117d6 0x3401980150cf6)) (q (w 0x21c4bc80a6802b 0x2c00a85a3004a 0x192010c0010192 0x187433d80b118fe) (w 0x1f2c18e88870047 0xd64188806100d2 0x21e45aa89831752 0x9d400a85a3004a))))) (q (q (q (q (w 0x26a01ac58b038a 0x1bc00f40538dee 0x2ad412b80da803f 0x191c032807f06ce) (w 0x5dc00c801f011a 0x14c01a401f8002 0x32400580150042 0x84029887e8043)) (q (w 0x340648025002a 0x415a400b8016 0x8600082b8802b 0x3ca01ac00101f1) (w 0x407d40698002 0x1be00081a080d7 0xbf2039c0010551 0x418040758002))) (q (q (w 0x1ee00080c680f3 0x83203ec001063d 0x4004407f8002 0x22e000868c8013) (w 0x1072046c00101b5 0x409740918002 0x26e0008194812b 0xfd2050c001088d)) (q (w 0x400c40a38002 0x2b6000841a8033 0x3c2043c001010d 0x407e40af8002) (w 0x2de00082028163 0x3a05cc00101e9 0x152445e40018002 0x29c0298542801f)))) (q (q (q (w 0x2ee0018884814f 0x3a05ec049113d 0x1b400580bf89ea 0x30e00580bd009e) (w 0x9406180031125 0x9437b80ba8187 0x11fc05240c38186 0x9443d861d005e)) (q (w 0x21c64480c30016 0x227a017c0c3031a 0x156405f40a58006 0xbc027847b0062) (w 0xc6012800b014a 0x9400180a70175 0x119c3e740318062 0x714019867b0026))) (q (q (w 0xc400688990b16 0x4e005802f04ea 0xc400980991141 0x214005850d004a) (w 0x14c43d40138062 0x4c018800b004a 0x29a005c0310076 0x1ac10b40138006)) (q (w 0x272c025402580d2 0x2da017c07d02ee 0x22aa018c62108fe 0xce00588a9070e) (w 0xee59b87b70055 0x12e34786cb00dd 0x24e2027ccc703bd 0xca034c00b00ea)))))) (q (q (q (q (q (w 0xce00588a9005a 0x1faa035c0350125 0x1c026806b12d6 0x1ec4361817b0e2e) (w 0x32043e687a5131e 0x1eb43ca87af125e 0x108432485850c5a 0x28a035c0c90052)) (q (w 0x1be28084cb0902 0x1ae005804300d6 0x48449583c302a1 0xc4c5a08ba30096) (w 0x1c4d781430f6e 0x1b0c38b852b1956 0x23643d3876f0f62 0x1ebc49787a5131e))) (q (q (w 0x10e431687ad0f2a 0x140558585023e 0xc01980c900d6 0x1402e8892800b) (w 0x17c0d3808c800f 0x12e3ec8405005e 0x1f409d89f50a2e 0x2af4025851880bb)) (q (w 0x2cb402e89130956 0x224c03e813b116a 0xfac169807e8097 0x4fc0e4872d048e) (w 0x1fa035c52b0b06 0x1dbc3af83eb0eaa 0x994017407d8ec2 0x2160c483270fb2)))) (q (q (q (w 0x1dbc03e842300d5 0x12c3b587610e06 0x21405d88b50192 0x156427a80bd0fee) (w 0x22f400385830392 0xcc29580051126 0x1fd41f680c080d7 0x17642038b8f0ac2)) (q (w 0x160c295806b07ca 0xcc2ac84f5017a 0x22f43fb80751126 0xbc3ec406b800a) (w 0x12c2dd826504f2 0x263c497878f00ba 0x3243fb806b0efa 0x13d405e80bb0b06))) (q (q (w 0x22f401980070ab2 0xf2017c0051126 0xbc071803d8966 0x2f405d88b50192) (w 0x22f4003855909ea 0x12a017c0051126 0x263c49787f7135e 0xbc38687150886)) (q (w 0x156427a8583017a 0x22f4019852b0192 0x1c05d80051126 0x2d4c1118a68800f) (w 0x1edc65581c900fe 0x23644c782d30212 0x1e6c3c787030d86 0x10345e58bc900aa))))) (q (q (q (q (w 0x25c3ec85bf04f2 0x14ac3fb80350126 0x116c2a18649116a 0xcc2c187b91ab2) (w 0x140648007117a 0x102401f402f8016 0x12e16b82d90cee 0x1edc36680d50135)) (q (w 0x1c5435e892f0212 0xbc076804b0e22 0x22d40648d590f72 0x1c00285830dee) (w 0x1bc44f402f8066 0x1c22d8543005e 0x160058005117a 0x232003c31504d1))) (q (q (w 0x1dc031803700be 0x8bc189807e805f 0x163c5e4895d0312 0xa2401787cd000e) (w 0x1e54016800300b6 0x18bc3d887170f5a 0x1e0058081009a 0xbe16c8ae11665)) (q (w 0x454059815b015d 0x17dc2e78265016a 0x514031806502b2 0x61401783a50916) (w 0x192417b82f10de2 0x2c64a85bf00f6 0x12b424b86d08067 0x9c43788185005e)))) (q (q (q (w 0xcc436897f0626 0x96c03d87f50b7e 0x1f3403b84b9006e 0x33f416b8c810d52) (w 0x10c324858f0d9a 0x1b244978795000e 0x1ec43d787ad0e2e 0x134001802d0c5e)) (q (w 0x2c04080050082 0x10c2648106800f 0xc06480070092 0x1e0028041005a) (w 0x328c65a820506c1 0x17bc1de80090852 0x1c0c084810d0f6e 0x1e9446c87b10d86))) (q (q (w 0xc31784390192 0xb0c30180108013 0x1edc06a83bd0f92 0x24084810d19fa) (w 0x1ec436187030192 0x1431787a511b2 0x7440104007800e 0x15e430b80ad002a)) (q (w 0x68c1b48c190402 0x2344e582668013 0x17842f181d90cc6 0x22f432480750012) (w 0x1c44980051162 0x2f41d0803c8013 0x324014806d09c2 0x224c00288b1116a)))))))) (q (q (q (q (q (q (w 0x22f400380090fee 0x173c0474009800e 0x45c0ae810b016a 0x136464a815502be) (w 0x192403a8069012e 0x68c2888035117a 0x2c00280071162 0x5662e81308023)) (q (w 0x1c0c36188d907dd 0x863b5875f0e2e 0x2934017c6dd18d5 0x1bc410982d905ee) (w 0x8428b8185080e 0x3b400a83150626 0xbc01f4015896a 0x5428984eb05b2))) (q (q (w 0x317200ac0ed096a 0x14543af8021062a 0x15bc1358020805f 0x1b7402740338a32) (w 0xcc20482d90e1a 0xce01784eb01da 0x293446c80df00a1 0x84c505870d0dba)) (q (w 0x1b3428c872d05b2 0xcc18a83130042 0x3b400a802f09d6 0x1445a80110fee) (w 0x4600380c90012 0x4401bc01309c1 0x1c004845b000a 0x5c4d888bc8023)))) (q (q (q (w 0xdb4038809f12ca 0x11c2408025039e 0x227c00288b10346 0xdc00580070022) (w 0x1c004845b000a 0x1e30e8206800b 0x1a004c03100a5 0x25e2003c005010e)) (q (w 0x21c0038887032e 0x160028009000a 0x20c3fc86df0211 0x272003c0050192) (w 0x19c4287811500f2 0x19ec324861d19ae 0x2c404887788013 0x1f6c069817700ae))) (q (q (w 0x1c34182ed0622 0xc944fe84dd166e 0xb413a80a90f6a 0x1b0c38b862915ce) (w 0x1eb43ca870b0f62 0x1e00285950c66 0x1b342fb8d3f05b1 0x19e40108ba30bae)) (q (w 0x188c18883150626 0x22a413a88b10066 0xbc27584e701da 0x14005808b116a) (w 0x1b3401587308023 0x1c3401088dd11b2 0x2ea4025831500ce 0x440e287b90c6e))))) (q (q (q (q (w 0x54076802f09d6 0x22f432480a10fee 0x32413a88b515ce 0x4600580050116) (w 0x1f9400c801f0209 0x18c032850f0316 0xd40008177128a 0x1c3436688168003)) (q (w 0x1fe4076804b0042 0x32445c87db0002 0xc446ac81c508b6 0x22c13a8637062a) (w 0x7c2000c0050016 0x19ec63f825b00b2 0x18403380010c92 0x119c5d483590622))) (q (q (w 0x7145aa87b90c6e 0x121430e808b04ea 0xca000c0050016 0x1fc400a802f031e) (w 0x40f388b3012a 0x22c0648011001a 0x600380050016 0x16442c5800d1145)) (q (w 0x4600580051622 0x22c44480291141 0x200ac0050016 0x5e45080018022) (w 0x1ec1928aed174d 0x4463f83070622 0x19ec30e864904ea 0x2600280090bae)))) (q (q (q (w 0x1841a289250729 0xc445d483590046 0x226431b81c517d2 0x227c00684850cf6) (w 0x1c13a80110002 0x60028015002e 0x280c01d899b0085 0xc9412682ed05a2)) (q (w 0xe4013826d0f6a 0x1c5c38186c311b2 0x20c31687b10f4a 0x44a003c0050036) (w 0x144400789b10996 0x44003800b0902 0x6000800504ea 0x30c4176870d1355))) (q (q (w 0x2e6c00484e7013a 0xc27080bb038a 0x443d808b10fa 0x4443800b000a) (w 0x13d43248088800f 0x1cc443800b0a5e 0x1c0b681270c8a 0x405d800d0c3a)) (q (w 0x2c04580bc800f 0x2600386f7000a 0x1c8c02285e10039 0x18940048003117a) (w 0xe004847b0002 0xc00380010025 0x295c05c863a8007 0x19ec58a8099134e)))))) (q (q (w 0x60008621001a 0x2c002845b0115 0x85c000800e800b 0x18a40028473018a) (w 0xc286847f0c42 0x3400e81ba8003 0x14c001800108fa 0x70006)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h16 h27 h28 h32 h44 h56 h58 h59 h62 h64 h79 h91 h100 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,(R (R Z1232 u96 96) u120 120),(R u100 Z2260 100),Z3302⟩,⟨(R u79 Z551 79),Z1543,(R u127 (R u79 Z2418 79) 127),Z3578⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1853 100),Z2647,Z3814⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u121 Z3028 121)⟩,⟨⟨(R Z378 u16 16),(R Z4139 u62 62),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3352⟩,⟨(R u79 Z660 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2484,Z3641⟩,⟨Z904,(R u37 Z1876 37),(R u100 Z2683 100),Z3840⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,Z1128,(R (R Z2141 u44 44) u58 58),(R Z3102 u122 122)⟩,⟨(R u65 Z434 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2359,Z3437⟩,⟨Z707,(R Z1734 u36 36),(R Z2566 u58 58),Z3712⟩,⟨Z943,Z1905,(R u56 Z2765 56),Z3899⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R u85 Z1171 85),(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3207 u122 122)⟩,⟨(R u12 Z471 12),(R u85 Z1481 85),Z2378,Z3510⟩,⟨(R u79 Z756 79),(R Z1788 u36 36),(R Z2615 u59 59),Z3759⟩,⟨Z1001,(R u101 Z1941 101),(R u127 Z2849 127),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,(R u56 Z2025 56),(R u121 Z2936 121)⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),(R Z2272 u76 76),Z3319⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R Z1547 u96 96),(R u127 Z2425 127),Z3604⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1859 100),(R u56 Z2652 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4020,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u57 Z2080 57),Z3052⟩,⟨⟨Z394,Z4145,Z394,Z394⟩,Z1317,Z2329,Z3378⟩,⟨Z689,Z1659,Z2488,Z3649⟩,⟨Z922,(R u37 Z1882 37),(R u100 Z2693 100),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1133 21),Z2150,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u65 Z443 65),Z1435,Z2366,Z3458⟩,⟨Z715,(R u100 Z1751 100),Z2579,Z3718⟩,⟨(R u27 Z954 27),(R u37 Z1910 37),Z2796,Z3905⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4091,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u32 Z1190 32),Z2205,(R u127 Z3242 127)⟩,⟨(R u12 Z475 12),(R u85 Z1493 85),Z2383,Z3519⟩,⟨(R u79 Z768 79),(R u100 Z1799 100),Z2630,Z3763⟩,⟨(R Z1014 u28 28),(R u37 Z1960 37),(R Z2855 u120 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u100 Z2042 100),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z334 79),Z4128,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1271 121),(R u37 Z2284 37),Z3325⟩,⟨Z618,Z1553,Z2435,Z3616⟩,⟨Z883,(R u100 Z1864 100),(R u56 Z2660 56),Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u121 Z2102 121),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,Z1328,Z2340,Z3395⟩,⟨(R Z694 u16 16),(R u37 (R u1 Z1678 1) 37),Z2541,Z3665⟩,⟨Z926,(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R Z2164 u122 122),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z455,(R u21 Z1449 21),Z2370,Z3496⟩,⟨Z720,Z1756,(R Z2589 u122 122),Z3746⟩,⟨Z969,(R u101 Z1932 101),(R Z2800 u120 120),Z3910⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4097,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u56 (R u32 Z1197 32) 56),Z2220,(R u127 Z3259 127)⟩,⟨Z492,(R u32 Z1503 32),Z2409,Z3525⟩,⟨(R u79 Z774 79),Z1810,Z2639,Z3780⟩,⟨Z1022,(R u37 Z1972 37),(R u56 Z2875 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u100 Z2050 100),(R u121 Z2944 121)⟩,⟨⟨(R Z349 u69 69),Z4134,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1294,(R u101 Z2304 101),Z3337⟩,⟨(R u79 Z648 79),(R u127 (R u79 Z1599 79) 127),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620⟩,⟨Z898,(R u100 Z1868 100),(R u100 Z2676 100),Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1109 85),Z2117,Z3097⟩,⟨⟨Z405,(R Z4158 u62 62),Z405,Z405⟩,(R Z1339 u122 122),(R Z2353 u62 62),Z3432⟩,⟨Z702,(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58),Z3689⟩,⟨Z932,(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R Z2169 u122 122),Z3199⟩,⟨(R u12 Z463 12),(R u21 Z1461 21),Z2374,Z3505⟩,⟨(R u79 Z751 79),Z1765,Z2594,Z3755⟩,⟨(R Z988 u91 91),(R u101 Z1936 101),(R u56 Z2812 56),Z3915⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4114,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u56 (R u32 Z1202 32) 56),Z2252,(R u127 Z3263 127)⟩,⟨Z504,(R Z1525 u62 62),(R u127 Z2414 127),Z3570⟩,⟨(R u79 Z807 79),(R u100 Z1848 100),Z2643,Z3787⟩,⟨Z1029,(R u101 Z1995 101),(R (R u56 Z2883 56) u64 64),(R Z3959 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,Z2009,(R u57 Z2928 57)⟩,⟨⟨Z290,Z4119,Z290,Z290⟩,Z1235,Z2261,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u79 Z556 79),Z1544,(R u127 Z2420 127),Z3579⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1854 100),(R u56 Z2648 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4013 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u57 Z2070 57),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z379 u16 16),Z4141,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),Z3353⟩,⟨(R Z669 u69 69),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2485,Z3644⟩,⟨Z906,(R u37 Z1878 37),(R u100 Z2687 100),Z3854⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1129,(R (R Z2143 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨(R u65 Z437 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2361,Z3439⟩,⟨Z709,(R Z1735 u36 36),(R Z2567 u58 58),Z3713⟩,⟨(R u27 Z944 27),(R u37 Z1906 37),(R u56 Z2766 56),Z3900⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4088,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1180,(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3209 u122 122)⟩,⟨(R u12 Z472 12),(R u85 Z1482 85),Z2379,Z3512⟩,⟨(R u79 Z762 79),(R u100 Z1796 100),(R Z2616 u59 59),Z3760⟩,⟨(R Z1010 u28 28),Z1957,(R u127 Z2850 127),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u56 Z2027 56),(R u121 Z2937 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4125,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 (R u27 Z1248 27) 57),Z2276,Z3321⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R Z1549 u96 96),(R u79 Z2426 79),Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1861 100),(R u56 Z2654 56),Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u121 Z2093 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z395,(R Z4146 u62 62),Z395,Z395⟩,Z1322,Z2330,Z3380⟩,⟨Z690,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3651⟩,⟨Z923,(R u37 Z1885 37),(R Z2695 u120 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),Z2152,(R u121 Z3137 121)⟩,⟨(R u65 Z446 65),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2367,Z3488⟩,⟨Z717,(R u100 Z1752 100),Z2580,Z3721⟩,⟨(R u27 Z956 27),(R u37 Z1911 37),Z2797,Z3907⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4092,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u56 (R u32 Z1191 32) 56),Z2217,(R u127 Z3245 127)⟩,⟨Z478,Z1496,Z2387,Z3521⟩,⟨(R u79 Z771 79),(R u100 Z1800 100),Z2632,Z3764⟩,⟨(R Z1015 u28 28),(R u37 Z1961 37),(R u56 Z2862 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u100 Z2044 100),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z335 79),Z4130,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1280 121),(R u37 Z2287 37),Z3327⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 (R u27 Z1554 27) 32),Z2437,Z3617⟩,⟨Z894,(R u100 Z1865 100),Z2662,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z402,(R Z4152 u62 62),Z402,Z402⟩,(R Z1336 u122 122),Z2342,Z3399⟩,⟨(R Z695 u16 16),(R u101 (R u65 Z1692 65) 101),Z2547,Z3666⟩,⟨Z927,(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨Z459,(R u21 Z1452 21),Z2371,Z3498⟩,⟨Z721,Z1757,(R Z2591 u122 122),Z3750⟩,⟨Z972,(R u101 Z1933 101),(R Z2802 u120 120),Z3911⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4098,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u32 Z1199 32),Z2221,(R u127 Z3260 127)⟩,⟨Z495,(R u32 Z1511 32),(R u127 Z2411 127),Z3563⟩,⟨(R u79 Z775 79),Z1811,Z2640,Z3783⟩,⟨Z1023,(R u101 Z1985 101),(R u56 Z2878 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u100 Z2055 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z353,Z4135,Z353,Z353⟩,Z1296,(R u101 Z2307 101),Z3339⟩,⟨Z651,(R u32 Z1608 32),Z2462,Z3632⟩,⟨Z899,(R u100 Z1869 100),Z2677,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1110 85),Z2135,(R Z3099 u122 122)⟩,⟨⟨Z406,(R Z4159 u62 62),Z406,Z406⟩,(R Z1340 u122 122),(R Z2354 u62 62),Z3433⟩,⟨Z704,Z1712,(R Z2563 u58 58),Z3696⟩,⟨Z934,(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),Z2170,Z3204⟩,⟨Z466,(R u21 Z1462 21),Z2375,Z3506⟩,⟨(R u79 Z752 79),Z1782,Z2604,Z3756⟩,⟨Z989,(R u101 Z1937 101),(R u56 Z2813 56),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4115,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1214,(R u100 Z2254 100),(R u127 Z3291 127)⟩,⟨Z505,Z1532,(R u79 Z2415 79),Z3572⟩,⟨(R u79 Z812 79),(R u100 Z1849 100),Z2644,Z3789⟩,⟨Z1030,(R u101 Z1996 101),(R (R u56 Z2884 56) u64 64),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z291,Z4121,Z291,Z291⟩,(R u57 (R u27 Z1239 27) 57),(R u100 Z2263 100),Z3317⟩,⟨(R (R Z562 u76 76) u91 91),Z1545,(R u79 Z2421 79),Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1855 100),Z2649,Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4014 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u57 Z2074 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z383,Z4142,Z383,Z383⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2322 101),Z3359⟩,⟨Z671,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2486,Z3645⟩,⟨Z908,(R u37 Z1879 37),Z2688,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),Z2147,Z3105⟩,⟨(R u65 Z440 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2362,Z3441⟩,⟨Z710,(R u100 Z1749 100),Z2568,Z3715⟩,⟨(R u27 Z945 27),(R u37 Z1907 37),(R u56 Z2769 56),Z3901⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4089,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,(R (R Z2196 u11 11) u59 59),(R Z3210 u122 122)⟩,⟨(R u12 Z473 12),(R u85 Z1484 85),Z2381,Z3515⟩,⟨(R u79 Z764 79),(R u100 Z1797 100),(R Z2618 u59 59),Z3761⟩,⟨(R Z1011 u28 28),Z1958,Z2851,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2031 56),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3322⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R Z1550 u96 96),(R u127 (R u79 Z2427 79) 127),Z3614⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1862 100),Z2656,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R u121 Z2096 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z399,Z4148,Z399,Z399⟩,Z1325,Z2333,Z3388⟩,⟨Z691,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3661⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2700,Z3862⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),Z2156,(R u121 Z3138 121)⟩,⟨(R u65 Z449 65),(R (R (R Z1443 u76 76) u91 91) u96 96),Z2368,Z3491⟩,⟨Z718,(R u100 Z1753 100),Z2586,Z3722⟩,⟨Z959,(R u37 Z1913 37),Z2798,Z3908⟩⟩,⟨⟨⟨Z173,Z4093,Z173,Z173⟩,(R u32 Z1193 32),Z2218,(R u127 Z3246 127)⟩,⟨Z484,Z1500,(R (R Z2406 u15 15) u63 63),Z3522⟩,⟨(R u79 Z772 79),(R u100 Z1801 100),Z2633,Z3775⟩,⟨Z1017,(R u37 Z1969 37),(R u56 Z2863 56),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),Z2046,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z343 79),(R Z4131 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1282 u91 91),(R u37 Z2290 37),Z3328⟩,⟨(R u79 Z645 79),(R u32 (R u27 Z1558 27) 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3618⟩,⟨Z896,(R u100 Z1866 100),(R u56 Z2665 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4027,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1107 85),(R u121 Z2109 121),Z3088⟩,⟨⟨Z403,Z4156,Z403,Z403⟩,(R Z1337 u122 122),Z2344,Z3403⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),Z2554,Z3668⟩,⟨Z929,(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R Z2167 u122 122),Z3193⟩,⟨(R u12 Z460 12),(R u21 Z1456 21),Z2372,Z3500⟩,⟨Z722,Z1758,(R Z2592 u122 122),Z3752⟩,⟨Z981,(R u101 Z1934 101),(R Z2803 u120 120),Z3912⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4099 u62 62),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u56 (R u32 Z1200 32) 56),Z2222,(R u127 Z3261 127)⟩,⟨Z502,(R u32 Z1512 32),(R u79 Z2412 79),Z3564⟩,⟨(R u79 Z776 79),(R u100 Z1845 100),Z2641,Z3784⟩,⟨Z1026,(R u101 Z1986 101),(R (R u56 Z2880 56) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R Z2061 u120 120),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z372,Z4136,Z372,Z372⟩,Z1305,(R u101 Z2310 101),Z3341⟩,⟨Z654,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2482,Z3635⟩,⟨Z901,(R u100 Z1870 100),(R u100 Z2681 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),(R Z3100 u122 122)⟩,⟨⟨(R u1 Z414 1),(R Z4165 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u27 Z1352 27),Z2356,Z3434⟩,⟨Z705,Z1729,Z2564,Z3707⟩,⟨Z936,(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122)⟩,⟨Z469,(R u85 Z1475 85),Z2376,Z3508⟩,⟨(R u79 Z753 79),Z1785,Z2610,Z3757⟩,⟨Z992,(R u101 Z1938 101),(R u56 Z2816 56),Z3941⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1220,Z2255,(R u127 Z3293 127)⟩,⟨(R Z506 u76 76),Z1533,(R u127 Z2416 127),Z3574⟩,⟨(R (R Z829 u76 76) u96 96),(R u100 Z1850 100),Z2645,Z3791⟩,⟨Z1032,(R u101 Z1997 101),(R (R u56 Z2885 56) u64 64),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1040,(R u56 Z2019 56),(R u121 Z2935 121)⟩,⟨⟨Z293,(R Z4122 u62 62),Z293,Z293⟩,(R u57 Z1242 57),(R u100 Z2266 100),Z3318⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1546,(R u127 (R u79 Z2424 79) 127),Z3602⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1858 100),Z2651,Z3822⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨Z392,Z4143,Z392,Z392⟩,Z1315,Z2325,Z3372⟩,⟨Z688,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2487,Z3647⟩,⟨Z920,(R u37 Z1880 37),(R u100 Z2689 100),Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z2148,(R (R Z3129 u62 62) u63 63)⟩,⟨(R u65 Z441 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2365,Z3447⟩,⟨Z714,(R u100 Z1750 100),Z2574,Z3716⟩,⟨Z946,(R u37 Z1908 37),(R Z2778 u62 62),Z3904⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4090,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u32 Z1187 32),Z2201,(R u127 Z3239 127)⟩,⟨(R u12 Z474 12),(R u85 Z1490 85),Z2382,Z3517⟩,⟨(R u79 Z767 79),(R u100 Z1798 100),(R Z2619 u59 59),Z3762⟩,⟨(R Z1013 u28 28),(R u37 Z1959 37),(R u127 Z2852 127),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R Z2033 u36 36),(R u121 Z2939 121)⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,(R u121 Z1268 121),(R u37 Z2281 37),Z3323⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z1552 u96 96),(R u127 (R u79 Z2428 79) 127),Z3615⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1863 100),(R u56 Z2658 56),Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u121 Z2100 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1326,Z2336,Z3390⟩,⟨(R Z692 u16 16),(R u37 (R u1 Z1677 1) 37),Z2537,Z3663⟩,⟨Z925,(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),Z2161,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u65 Z450 65),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2369,Z3495⟩,⟨Z719,(R u100 Z1754 100),(R Z2588 u122 122),Z3724⟩,⟨Z968,(R u37 Z1914 37),Z2799,Z3909⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4094,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u32 Z1196 32),Z2219,(R u127 Z3258 127)⟩,⟨Z491,(R u32 Z1501 32),(R (R Z2408 u15 15) u63 63),Z3524⟩,⟨(R u79 Z773 79),Z1808,Z2636,Z3776⟩,⟨Z1020,(R u37 Z1970 37),(R u56 Z2869 56),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u100 Z2048 100),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z346 79),Z4133,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1288,(R u37 Z2291 37),Z3331⟩,⟨(R u79 Z647 79),(R u127 (R u79 Z1595 79) 127),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3619⟩,⟨Z897,(R u100 Z1867 100),Z2675,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),Z2112,Z3096⟩,⟨⟨Z404,Z4157,Z404,Z404⟩,(R Z1338 u122 122),Z2347,Z3417⟩,⟨Z699,(R u101 (R u65 Z1703 65) 101),Z2560,Z3670⟩,⟨Z930,(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z3871⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4082,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R Z2168 u122 122),Z3198⟩,⟨(R u12 Z462 12),(R u21 Z1458 21),Z2373,Z3501⟩,⟨Z723,Z1763,(R Z2593 u122 122),Z3754⟩,⟨(R Z983 u91 91),(R u101 Z1935 101),Z2806,Z3913⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4100 u62 62),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u56 Z1201 56),(R u100 Z2251 100),(R u127 Z3262 127)⟩,⟨Z503,(R u32 Z1514 32),Z2413,Z3569⟩,⟨(R u79 Z805 79),(R u100 Z1846 100),Z2642,Z3786⟩,⟨Z1028,(R u101 Z1987 101),(R (R u56 Z2881 56) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,(R u85 Z1073 85),Z2064,(R u121 Z3027 121)⟩,⟨⟨(R Z377 u16 16),Z4138,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),Z3351⟩,⟨(R u79 Z657 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2483,Z3639⟩,⟨Z903,(R u37 Z1875 37),Z2682,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),(R Z3101 u122 122)⟩,⟨(R Z429 u11 11),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2358,Z3436⟩,⟨Z706,Z1732,(R Z2565 u58 58),Z3708⟩,⟨(R u27 Z941 27),(R u101 (R Z1904 u69 69) 101),Z2753,Z3898⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,(R u85 Z1170 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R Z3206 u122 122)⟩,⟨(R u12 Z470 12),(R u85 Z1478 85),Z2377,Z3509⟩,⟨(R u79 Z754 79),(R Z1787 u36 36),Z2613,Z3758⟩,⟨Z999,(R u101 Z1939 101),(R Z2832 u63 63),Z3942⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R (R Z1230 u96 96) u120 120),(R u100 Z2257 100),(R u127 Z3296 127)⟩,⟨(R Z507 u76 76),Z1536,(R u79 Z2417 79),Z3577⟩,⟨Z830,(R u100 Z1852 100),Z2646,Z3792⟩,⟨Z1033,(R u101 Z1998 101),(R u57 Z2926 57),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
