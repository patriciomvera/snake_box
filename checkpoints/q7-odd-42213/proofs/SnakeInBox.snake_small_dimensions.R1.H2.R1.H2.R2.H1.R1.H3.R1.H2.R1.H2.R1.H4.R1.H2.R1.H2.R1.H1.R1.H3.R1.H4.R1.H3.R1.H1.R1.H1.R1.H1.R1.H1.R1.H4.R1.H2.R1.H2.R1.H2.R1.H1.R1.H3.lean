import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553498501216) (lf 57349) (lf 57349)) (lf 401453) (lf 16846119067) (lf 141304358969569)) (node (lf 13892722831) (lf 139100905906333) (lf 9371954918371161194702) (lf 3342661)) (node (lf 14966595735) (lf 13356277897) (lf 15638257833) (lf 3473789)) (node (lf 26940786663461) (lf 12396644407632502292496) (lf 1666398938913718322) (lf 13087604776))) (node (node (node (lf 73733) (lf 16913358972) (lf 73733) (lf 73733)) (lf 12550840499) (lf 68725718491165) (lf 3514795)) (node (lf 1204243) (lf 17114325167) (lf 9445746397715736690848) (lf 3408215)) (node (lf 303139) (lf 1044953874766004360) (lf 8389501029) (lf 16644177936)) (node (lf 368675) (lf 14295916691) (lf 2056315) (lf 125356405981236))) (node (node (lf 10134560903) (lf 12416606375) (lf 121510330736797) (lf 3227943)) (node (lf 1237015) (lf 55531042086981) (lf 130307497435301) (lf 3391845)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 8523735143) (lf 138548935098396)) (node (lf 12685025453) (lf 52232641372183) (lf 208915598884956) (lf 15436636262))) (node (node (lf 9731907717) (lf 136351858458792) (lf 123710025195735) (lf 3473717)) (node (lf 12550627475) (lf 56630687948871) (lf 131407143297191) (lf 3408241)) (node (lf 56628003282983) (lf 14027448519) (lf 7449944145) (lf 15301640227)) (node (lf 12819243183) (lf 15101272277) (lf 69827243532351) (lf 16644735060)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 401425) (lf 68725987057755) (lf 141304291852512)) (node (lf 927837190414786694) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3342663)) (node (lf 855771900466610318) (lf 15637995657) (lf 16712016041) (lf 3383707)) (node (lf 10920940892388331929608) (lf 15101206733) (lf 1859795) (lf 125355600674856))) (node (node (node (lf 4630814725) (lf 17047683198) (lf 4630814725) (lf 4630814725)) (lf 12550824083) (lf 139103322218715) (lf 3457297)) (node (lf 945853788618670227) (lf 21475344432) (lf 15504023779) (lf 3539287)) (node (lf 1351843) (lf 1679555) (lf 8389500973) (lf 10940022812)) (node (lf 1417379) (lf 8043744303020015894674) (lf 8523833435) (lf 16644472884))) (node (node (lf 11208417415) (lf 12416508055) (lf 9298167940976811344028) (lf 3424553)) (node (lf 14429642899) (lf 14295867589) (lf 1062975421309026468) (lf 3539301)) (node (lf 125905692598437) (lf 15906513101) (lf 8523735087) (lf 12080021539)) (node (lf 11611185293) (lf 1540282755446259734) (lf 141304224653533) (lf 2031683))) (node (node (lf 86321394720901) (lf 12685107355) (lf 140202833862871) (lf 3326271)) (node (lf 121506840682651) (lf 14430101703) (lf 1071984270166769830) (lf 3539313)) (node (lf 11745435815) (lf 14966972615) (lf 7315529777) (lf 876579)) (node (lf 11745419407) (lf 1117015867454570708) (lf 1720444884831944766) (lf 125358687682646)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 97318457409680) (lf 53332555767885) (lf 3227907)) (node (lf 97316510998665) (lf 8523341871) (lf 141302345490641) (lf 3260747)) (node (lf 999903581619536014) (lf 14564335753) (lf 909419) (lf 3506559)) (node (lf 128105521225897) (lf 1728595) (lf 141303956185305) (lf 16644374568))) (node (node (lf 11074117765) (lf 101716973740197) (lf 139103053766813) (lf 3375385)) (node (lf 237573) (lf 581699) (lf 13134568226422340206660) (lf 3375457)) (node (lf 1351717) (lf 1794243) (lf 139104127590605) (lf 13087506460)) (node (lf 1532079) (lf 121510599237843) (lf 16980598971) (lf 14228676692))) (node (node (lf 1122313) (lf 104465954128022) (lf 53332690034775) (lf 3195179)) (node (lf 1761431) (lf 14295801989) (lf 61029942616135) (lf 3457383)) (node (lf 99517413499013) (lf 8707854109071898083468) (lf 140203773452495) (lf 1335363)) (node (lf 8707709976289488437388) (lf 999917878962077846) (lf 1153060609606910172) (lf 17046683715))) (node (node (lf 95118293049477) (lf 16845856923) (lf 17114603743) (lf 3440961)) (node (lf 846764701413228684) (lf 14430036103) (lf 57731273498665) (lf 3252619)) (node (lf 15503532199) (lf 16040714383) (lf 1657385143260282928) (lf 2031651)) (node (lf 8781505959783715618958) (lf 8255152219) (lf 141304358887615) (lf 16644751446)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 53332555702301) (lf 3326211)) (node (lf 7674638247921714299016) (lf 17114325179) (lf 141302345375905) (lf 3391829)) (node (lf 15100813457) (lf 972891882010476680) (lf 1958123) (lf 98965710602256)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 140754200363192) (lf 13087703092))) (node (node (lf 1105927) (lf 103366442524850) (lf 139103322218701) (lf 3490073)) (node (lf 696325) (lf 1630403) (lf 128108474425509) (lf 3490145)) (node (lf 55528894308389) (lf 5436448837) (lf 1135037413930598604) (lf 125354795368476)) (node (lf 1417261) (lf 118761551708356) (lf 9372081034554964132026) (lf 15033983072))) (node (node (lf 2751602697) (lf 12416622761) (lf 69825498701903) (lf 3326251)) (node (lf 10537361555) (lf 125907840311429) (lf 13208337187768711561254) (lf 3342701)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 1076488969238724782) (lf 14362001443)) (node (lf 4228243495) (lf 136903762043093) (lf 1153060608667254972) (lf 125358553464916))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 140202699579599) (lf 3547567)) (node (lf 990895282853224588) (lf 127008023044231) (lf 15638257893) (lf 3375485)) (node (lf 127005338427527) (lf 5436465169) (lf 1007699) (lf 17046683683)) (node (lf 401455) (lf 14967070931) (lf 1153061708313116862) (lf 126458870415456))))) (node (node (node (node (node (lf 286725) (lf 139653010145376) (lf 286725) (lf 286725)) (lf 3288670225) (lf 9224371956933029675162) (lf 141304224751841)) (node (lf 113811198713999) (lf 851282596235411612) (lf 1843297) (lf 3211591)) (node (lf 10403111055) (lf 15638077639) (lf 16712016101) (lf 3506557)) (node (lf 10920688686960707141640) (lf 15101206735) (lf 2056419) (lf 116559507521576))) (node (node (node (lf 4630585349) (lf 17046683755) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 105181121531399715726983244) (lf 3547567)) (node (lf 188435) (lf 21475344432) (lf 9445746396616225063072) (lf 3424599)) (node (lf 319523) (lf 745549) (lf 7315693645) (lf 138548129792016)) (node (lf 483373) (lf 14698602707) (lf 8523849851) (lf 126455917625396))) (node (node (lf 11208302727) (lf 12416606359) (lf 139103053717661) (lf 3309863)) (node (lf 5838659603) (lf 55531042021381) (lf 1062977070778040516) (lf 3424613)) (node (lf 88255274378863047984037892) (lf 7315628109) (lf 7449927759) (lf 139648446742556)) (node (lf 11879686285) (lf 1540282755446358086) (lf 208915598770268) (lf 1925187))) (node (node (lf 11342520453) (lf 1531963) (lf 140202833862875) (lf 3506485)) (node (lf 981886983818403986) (lf 56630687883271) (lf 1071984270166999238) (lf 3441009)) (node (lf 56627600613383) (lf 14966989007) (lf 7449747505) (lf 15302156388)) (node (lf 11879702671) (lf 136904298930389) (lf 69826438225983) (lf 138552693194836)))) (node (node (node (node (lf 1106053) (lf 16644866148) (lf 1106053) (lf 1106053)) (lf 97318524493969) (lf 53332555816989) (lf 141304157634784)) (node (lf 1187857) (lf 1135011022027194524) (lf 193520556818512) (lf 3162443)) (node (lf 999887088542466190) (lf 15638143173) (lf 1117020816129425576) (lf 3408255)) (node (lf 10920940892388331913224) (lf 14027432081) (lf 1859763) (lf 126455112319016))) (node (node (node (lf 9463472261) (lf 139654889193596) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 123709890977949) (lf 3522833)) (node (lf 237587) (lf 21475344432) (lf 8634112179769926238370) (lf 3277149)) (node (lf 1368227) (lf 1794253) (lf 68726792429645) (lf 92369446043676)) (node (lf 1532077) (lf 1744981) (lf 8523833403) (lf 138550545711156))) (node (node (lf 13355901063) (lf 12013854871) (lf 9298167940976811278492) (lf 3457321)) (node (lf 14429642899) (lf 15369609413) (lf 1062977070777794724) (lf 3359079)) (node (lf 99517145063557) (lf 15906480325) (lf 69826438291535) (lf 12080930868)) (node (lf 15906218149) (lf 999917878962176198) (lf 141304224653501) (lf 2031811))) (node (node (lf 112709673787525) (lf 16845873339) (lf 15101321431) (lf 3350935)) (node (lf 103914386186381) (lf 15503843527) (lf 1071983720075411622) (lf 3359091)) (node (lf 96218610196615) (lf 16040714439) (lf 7047094321) (lf 1925155)) (node (lf 16040452263) (lf 1794139) (lf 1720444884026638398) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 15772467302) (lf 1204359) (lf 1204359)) (lf 97318457376912) (lf 68725987057749) (lf 3252619)) (node (lf 114908697043081) (lf 1432213954964701230) (lf 123710025113761) (lf 3293515)) (node (lf 999903581216882830) (lf 15638077577) (lf 876643) (lf 3539327)) (node (lf 128105521160329) (lf 5839167571) (lf 141303956185273) (lf 138549740404776))) (node (node (lf 13221601413) (lf 103915996995749) (lf 123709890928845) (lf 3408153)) (node (lf 434205) (lf 680003) (lf 13134568226422340206628) (lf 3408225)) (node (lf 29140078370853) (lf 1925339) (lf 139104127590573) (lf 116558702215196)) (node (lf 1925295) (lf 119311307530437) (lf 17114816731) (lf 14362001475))) (node (node (lf 1140924423) (lf 101167016493206) (lf 69825498701915) (lf 3244331)) (node (lf 14429642887) (lf 15369543813) (lf 61029808136231) (lf 3506535)) (node (lf 125906229502117) (lf 1695823) (lf 140203773452463) (lf 1597603)) (node (lf 3288719399) (lf 999917328870719638) (lf 1153060609606910140) (lf 17047249022))) (node (node (lf 112710479093893) (lf 9224227824150620029082) (lf 140202699612375) (lf 3473729)) (node (lf 990879889489084556) (lf 15503777927) (lf 7047274537) (lf 3449251)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 1657385142991847472) (lf 2031779)) (node (lf 1450033) (lf 14967087323) (lf 1153061709118554334) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 2031723) (lf 1597587) (lf 1597587)) (lf 3557187603) (lf 68725987057693) (lf 3350935)) (node (lf 7674638256168252850316) (lf 1564847) (lf 9445746397716005191888) (lf 3424597)) (node (lf 123705863938193) (lf 1044949476048404616) (lf 1925347) (lf 13087408144)) (node (lf 8560118005452542083208) (lf 5839151123) (lf 140754200232120) (lf 116560312827956))) (node (node (lf 2617319431) (lf 101167217918116) (lf 123709890863261) (lf 3522841)) (node (lf 696373) (lf 1728707) (lf 130307497681061) (lf 3514795)) (node (lf 55528088969221) (lf 6241787981) (lf 1067481769849749676) (lf 126454307012636)) (node (lf 3288703013) (lf 120960574963908) (lf 2072701) (lf 15301640259))) (node (node (lf 9740061023700435124228) (lf 16711622837) (lf 69825364451415) (lf 3277107)) (node (lf 12550643867) (lf 125908377182341) (lf 13208364209916567142438) (lf 3285391)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 1144045712696787118) (lf 14362632278)) (node (lf 7449600047) (lf 15101272279) (lf 2089087) (lf 126458065109076))) (node (node (lf 9731956871) (lf 103915996946589) (lf 14967038159) (lf 3178821)) (node (lf 10805797015) (lf 8486466157489704943750) (lf 128108608659625) (lf 3391869)) (node (lf 15503515783) (lf 6510223437) (lf 1007667) (lf 17046986878)) (node (lf 3288703017) (lf 16846151899) (lf 1148555359906676926) (lf 15033262176))))) (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 401449) (lf 1810525) (lf 141304291885304)) (node (lf 11745222791) (lf 1135011022429913260) (lf 53332690051153) (lf 3227975)) (node (lf 14966546583) (lf 15638143175) (lf 136904835899561) (lf 3539325)) (node (lf 10920940892388331929636) (lf 14027448465) (lf 2056403) (lf 117659019165736))) (node (node (node (lf 303109) (lf 17047576702) (lf 303109) (lf 303109)) (lf 1532083) (lf 105181121517887267174711324) (lf 3383707)) (node (lf 14161207443) (lf 21475344432) (lf 1859683) (lf 3473751)) (node (lf 417827) (lf 12175328519692063703106) (lf 7315693613) (lf 139647641436176)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 8389615707) (lf 12080472116))) (node (node (lf 13355786375) (lf 12819308711) (lf 139103053652125) (lf 3375401)) (node (lf 5838659591) (lf 11953868503918561476612) (lf 1062977070778040484) (lf 3457381)) (node (lf 99517413531813) (lf 14027432133) (lf 7449927727) (lf 11274616867)) (node (lf 15906250925) (lf 1540282755446358038) (lf 141304224768237) (lf 1597547))) (node (node (lf 11342585993) (lf 12819341499) (lf 15101321435) (lf 3522869)) (node (lf 1286173) (lf 12027664488512300269574) (lf 1071984270166999206) (lf 3457393)) (node (lf 10846892702916925472774) (lf 16040730831) (lf 7315726417) (lf 15435874339)) (node (lf 16040468655) (lf 16711885013) (lf 1720444884832075870) (lf 139652204838996)))) (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 97318390276241) (lf 68725718605909) (lf 3162371)) (node (lf 10035389090457605750792) (lf 1564735) (lf 193520556802128) (lf 3195211)) (node (lf 999903581619568790) (lf 14564237449) (lf 1925227) (lf 3441023)) (node (lf 101716168335525) (lf 15101206673) (lf 1728691) (lf 11275165736))) (node (node (lf 11074084997) (lf 3557187621) (lf 139103053766869) (lf 3277077)) (node (lf 434195) (lf 2621488) (lf 1876069) (lf 3211615)) (node (lf 1466531) (lf 1695939) (lf 68726792429613) (lf 98966515908636)) (node (lf 1925293) (lf 6241820741) (lf 17114833147) (lf 139650057355316))) (node (node (lf 13356032135) (lf 12819161239) (lf 9298167940976408625308) (lf 3506473)) (node (lf 1237127) (lf 13758931077) (lf 1892455) (lf 3408231)) (node (lf 125906229469349) (lf 15906611405) (lf 69826438291503) (lf 548899)) (node (lf 15906349229) (lf 999917878962176150) (lf 141304224522429) (lf 16912449603))) (node (node (lf 95118293082253) (lf 16845889723) (lf 140202833862863) (lf 3375425)) (node (lf 121506572230797) (lf 13893165191) (lf 1908841) (lf 3391859)) (node (lf 127005338443943) (lf 13893165199) (lf 1657385143260479568) (lf 1335403)) (node (lf 16040583343) (lf 6376104027) (lf 141304358985967) (lf 14362173526)))) (node (node (node (node (lf 1335431) (lf 16644882534) (lf 1335431) (lf 1335431)) (lf 97318323159184) (lf 53332555767837) (lf 3260675)) (node (lf 6493974569610265067656) (lf 1564859) (lf 141302345474209) (lf 3342667)) (node (lf 10805813393) (lf 15638143113) (lf 1007723) (lf 10939924496)) (node (lf 6789194545579406164104) (lf 6107603027) (lf 141303956054201) (lf 139649252048936))) (node (node (lf 13221798021) (lf 103916265447589) (lf 139103322218709) (lf 3424537)) (node (lf 696349) (lf 811075) (lf 13134550210374361710628) (lf 3440993)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 130307497500845) (lf 117658213859356)) (node (lf 1925307) (lf 990910679573217476) (lf 17114816699) (lf 14362894422))) (node (node (lf 2751537159) (lf 104465954029718) (lf 53332690001999) (lf 3260715)) (node (lf 188425) (lf 125908377247941) (lf 13208364209916567371846) (lf 3539303)) (node (lf 125905692565637) (lf 5436465223) (lf 131407143362735) (lf 14227767331)) (node (lf 4228259887) (lf 123709622509781) (lf 1153060609606779068) (lf 117661971955796))) (node (node (lf 918820095555379332) (lf 103916399665309) (lf 14967070935) (lf 3506497)) (node (lf 990895282853224602) (lf 118211393151111) (lf 7047258153) (lf 3187075)) (node (lf 11745419399) (lf 1712209) (lf 1657384043480219696) (lf 16912449571)) (node (lf 3288719401) (lf 16846135515) (lf 1153061709118554302) (lf 139652339056726)))) (node (node (node (node (lf 873787397950718084) (lf 2031851) (lf 873787397950718084) (lf 873787397950718084)) (lf 11289668610479358230546) (lf 68725718556749) (lf 3416479)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 8302034753247350751392) (lf 3539285)) (node (lf 123156108116112) (lf 1044953874094915720) (lf 2056427) (lf 116557896908816)) (node (lf 8560118009301034123400) (lf 14430150867) (lf 136904768684216) (lf 117659824472116))) (node (node (lf 4764803079) (lf 103366241173668) (lf 139103322218653) (lf 3227941)) (node (lf 5704491013) (lf 1859779) (lf 130307766132933) (lf 3539297)) (node (lf 55528894341157) (lf 7315529805) (lf 1135037413930401964) (lf 10469859356)) (node (lf 7315267629) (lf 120960776315076) (lf 1711436586065690716) (lf 15302418532))) (node (node (lf 9731907719) (lf 16711622825) (lf 69825364418639) (lf 3309875)) (node (lf 14698127515) (lf 8412670172895966150788) (lf 128108608413863) (lf 3342703)) (node (lf 8412526037914533249156) (lf 7449731143) (lf 7449976913) (lf 15033172003)) (node (lf 7449468943) (lf 136904298930391) (lf 69827243663455) (lf 14227955796))) (node (node (lf 113809185431687) (lf 139100905971885) (lf 17114587351) (lf 3227973)) (node (lf 10805764239) (lf 14027382981) (lf 16712016103) (lf 3416479)) (node (lf 8486285992611741450374) (lf 5436448785) (lf 811091) (lf 98967321215016)) (node (lf 3288703017) (lf 14967070875) (lf 141304359002361) (lf 15772418144))))) (node (node (node (node (node (lf 286739) (lf 15301697636) (lf 286739) (lf 286739)) (lf 3288670225) (lf 53332555817045) (lf 141304291885280)) (node (lf 13892968591) (lf 1135011022429913244) (lf 193520556818524) (lf 3293511)) (node (lf 14966546575) (lf 14564253833) (lf 15638241449) (lf 3359103)) (node (lf 10920940888539839889416) (lf 123709085573265) (lf 2056371) (lf 123156577386536))) (node (node (node (lf 565253) (lf 16913465468) (lf 565253) (lf 565253)) (lf 1466515) (lf 123709890978005) (lf 3178761)) (node (lf 14161240211) (lf 2621502) (lf 6913040483) (lf 3490135)) (node (lf 811043) (lf 1695949) (lf 8389501005) (lf 10469269532)) (node (lf 1433773) (lf 14698569875) (lf 8389615675) (lf 15772057652))) (node (node (lf 11208351879) (lf 12819308695) (lf 9298167940976811344076) (lf 3408169)) (node (lf 1237139) (lf 11953940561512599404548) (lf 1044961022799544484) (lf 3506533)) (node (lf 95119098552453) (lf 14832771277) (lf 8523735119) (lf 11275624488)) (node (lf 12684992677) (lf 1540278906820018198) (lf 141304224768221) (lf 1925315))) (node (node (lf 756683911430455428) (lf 12685107379) (lf 123710025162959) (lf 3277119)) (node (lf 6241361933) (lf 12027736546106338197510) (lf 1044962122311188646) (lf 3482023)) (node (lf 10847144907794593103878) (lf 14027448463) (lf 7315726385) (lf 15436374118)) (node (lf 12819226791) (lf 16711950553) (lf 1720444884832075838) (lf 123159664394326)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 97318457409704) (lf 68725718605853) (lf 3187075)) (node (lf 10035389090457605734408) (lf 8523341883) (lf 141302345490653) (lf 3244363)) (node (lf 999903581619568782) (lf 15638143185) (lf 893035) (lf 3473791)) (node (lf 101716168319113) (lf 1008921229322190992) (lf 137454121795762) (lf 15771959336))) (node (node (lf 13221568645) (lf 169328347856932) (lf 121510733455517) (lf 3326229)) (node (lf 696339) (lf 565315) (lf 59930162274341) (lf 3318163)) (node (lf 1859747) (lf 1794255) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 1433763) (lf 1531274456545771588) (lf 16980599003) (lf 14227767363))) (node (node (lf 7305658333200028598407) (lf 104465954128038) (lf 1826911) (lf 3522857)) (node (lf 14429642887) (lf 15369674949) (lf 57731273482311) (lf 3424615)) (node (lf 125905424130181) (lf 15906480269) (lf 110621361574202983892762670) (lf 1597475)) (node (lf 15906218125) (lf 972895731106496662) (lf 139104127525053) (lf 16913031292))) (node (node (lf 112710479126669) (lf 12550824091) (lf 15101321423) (lf 3408193)) (node (lf 121508719730829) (lf 15503909063) (lf 7047274597) (lf 3506547)) (node (lf 11342766215) (lf 16040845519) (lf 1657385143260479536) (lf 1925283)) (node (lf 16040452239) (lf 6241869907) (lf 141304358887647) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 68725987057741) (lf 3293443)) (node (lf 7674566190327676371080) (lf 17114325179) (lf 141302345441441) (lf 3178833)) (node (lf 15100813469) (lf 1044953874766020804) (lf 1941739) (lf 92368640737296)) (node (lf 8560118009301034123428) (lf 5704933395) (lf 140754200363224) (lf 12080144436))) (node (node (lf 882795696314450053) (lf 846777897163571364) (lf 123709890928797) (lf 3473689)) (node (lf 434181) (lf 1614019) (lf 13134568226422339960868) (lf 3473761)) (node (lf 29139809902597) (lf 1679437) (lf 139104127393965) (lf 123155772080156)) (node (lf 1053944579064430754) (lf 120960776315090) (lf 16846119099) (lf 15033172035))) (node (node (lf 2751537157) (lf 104465551376534) (lf 69825498701911) (lf 3309867)) (node (lf 18790662152) (lf 117111747289221) (lf 13208364209916567371814) (lf 3309933)) (node (lf 125906229436549) (lf 6376005711) (lf 140203773255855) (lf 14228414548)) (node (lf 7449485359) (lf 14564384981) (lf 1139548160517701820) (lf 123159530176596))) (node (node (lf 918828891648401540) (lf 139100906021045) (lf 17114587355) (lf 3522881)) (node (lf 990895282651873420) (lf 127007486173319) (lf 136904835916005) (lf 3219847)) (node (lf 15503581351) (lf 6510223439) (lf 1007715) (lf 16912769148)) (node (lf 3288719401) (lf 14832853147) (lf 1153061709118423230) (lf 125359358771296)))) (node (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 1482931) (lf 68725718556701) (lf 3449251)) (node (lf 7674638256168252833928) (lf 2089151) (lf 9445746397716005191840) (lf 3359063)) (node (lf 1335331) (lf 1044953874766020744) (lf 1941613) (lf 125353990062096)) (node (lf 8560118009301034107016) (lf 14698586323) (lf 1153058409375531192) (lf 123157382692916))) (node (node (lf 4765048839) (lf 103366442524836) (lf 139103053717709) (lf 3309861)) (node (lf 10182981059645553131524) (lf 1613893) (lf 128108474179749) (lf 3375461)) (node (lf 55528894275589) (lf 6241755205) (lf 1957999) (lf 16644276252)) (node (lf 11879686309) (lf 1761367) (lf 208915598884972) (lf 15435874371))) (node (node (lf 11342520455) (lf 136901614280873) (lf 12913153249393756520526) (lf 3391797)) (node (lf 120407060603027) (lf 1630279) (lf 127008828350631) (lf 3375473)) (node (lf 1368103) (lf 7449862223) (lf 7449976881) (lf 15033720928)) (node (lf 11879702695) (lf 16711885015) (lf 69827243663423) (lf 15772319828))) (node (node (lf 11745239183) (lf 139100905971869) (lf 17114587343) (lf 3293509)) (node (lf 12819112087) (lf 14564253893) (lf 136904835915945) (lf 3441021)) (node (lf 1384489) (lf 6510223377) (lf 811059) (lf 11274838056)) (node (lf 3288702993) (lf 14698569883) (lf 141304359002337) (lf 16644833376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20b617084550785 0x942417c6f30d69 0x52c11f4831843e 0x20d62d185e89067) (w 0xeba41bc3930789 0x17a241cc5bd0af2 0x140418d483b8af2 0x1b0637e86c0907b)) (q (w 0x1a7c1e4483f8dc2 0x210606b86310c4a 0x1a7a421c4790795 0x1bf437d48458e12) (w 0x16f4424c6b3108f 0x14ac20b884b890e 0x213e0f78088909b 0x179a428c58b09c9))) (q (q (w 0x1f404c48538a82 0x17ca42ac33500f2 0x211431848578b0a 0x11bc232833490b3) (w 0x21762c283b690b7 0x16b42e8485f8ba2 0x218e384870690c3 0x63c11c48658df2)) (q (w 0xba41e8418f847a 0xb441dc486788ce 0x1b82435c58510d3 0x15b42de886d908e) (w 0x89c11280e290df 0x21c62fe886081c7 0x21ce3d487ab0f5a 0x1e6a43ac4a709a9)))) (q (q (q (w 0x167a43bc7a907ca 0x1bf433748798a12 0x21f637b868c90f7 0x1ac243fc5ad0ba9) (w 0x220e38388818e12 0x1bae31286eb0b01 0x1a92442c5fd0b2d 0x952443c6d10dce)) (q (w 0xa7c1284889853e 0x223637e86989117 0x1a7a447c5070985 0x5c427348819102) (w 0x224e35d86b89123 0x225e24588958cea 0xf3a44cc87b0cbd 0x1bcc34d489b85de))) (q (q (w 0x22762bc85e48d37 0x174a44fc2c90769 0xbc41e848a18b5a 0x6da452c47d1147) (w 0x4a40a2814d1012 0x22a6384866c914f 0x6da455c7090df1 0xb241de48ad828a)) (q (w 0x101428f85d6915f 0x22ce38486de9163 0x14242ce48b58d96 0x22e616787a0916f) (w 0x1a4a45dc6b10915 0x69419286570d5e 0x22fe1118238917b 0x8fa460c2f10039))))) (q (q (q (q (w 0x186c32c48c3828a 0x20ec1e14659834a 0x15fe2bf84b4918b 0x6da463c27f0ba9) (w 0xa3415548c98b62 0x233622183b69197 0x233e21784410669 0xc7a468c21f0471)) (q (w 0x6da469c31d068a 0x1bf432f48d5837e 0x1dcc3e5801c91af 0x236617883ce8f97) (w 0x13a246dc2270039 0x9fc11c48dd82e2 0x23860b4825491bf 0x1c1a471c297036d))) (q (q (w 0x239615588a99152 0x1662473c8990559 0xae446048e98bfa 0x23ae2c683ce9183) (w 0x23b6094812b0335 0x1b2a477c51f0bb1 0x16a42f448f18e12 0x23d62c6825291e7)) (q (w 0xcd247bc5af0805 0x195c0d248f98862 0x22ce45987068caf 0x5cc0ce48fb8bce) (w 0x37c20148fd8a02 0x22a442940df874e 0x4ac096825291ff 0x237e10f88de9203)))) (q (q (q (w 0x1bfa467c8cf076d 0x14842e149038de6 0x241e20d85c0920b 0x167412d80b30f39) (w 0x242e22088ae9213 0x233e467839f066a 0xab2484c9090e6a 0x1a404a490d840a)) (q (w 0x244620285c0921f 0x163a489c8650b7d 0x21ec37d49158b8e 0x197c37e864690f7) (w 0x81427a822f030a 0xd2c29e465f8272 0xff61fe8480922f 0x2466088810906d2))) (q (q (w 0x246e2c785c7076d 0xcd248ec2cf098d 0x96c2ce491f873e 0x44a491c3e51243) (w 0x4c40c24925848a 0x1a8e37986a2924f 0x24ae1e189298e1a 0x1842496c5ad0be5)) (q (w 0x24329892f8de2 0x131c0e5853c9263 0x72c0cf49338986 0x6da49ac53d038a) (w 0x1bcc324493784fa 0x24da49dc6e31273 0x24f611c893784ee 0xc94004892f0d1d)))))) (q (q (q (q (q (w 0x44c08a80e2925f 0x122a49fc2510222 0x22b411d49419126 0x250e16d8932915b) (w 0x12ca4a2c6f10d1d 0x87c11d49478aee 0x252e22b83c29293 0x253606e84310805)) (q (w 0x9e613c8281036d 0x3e247cc44511f1 0x37a4a7c8f904f2 0x1a419a801d0b5e) (w 0x45447c894f00de 0x254e09c84b492a3 0x2a230cc61b0c31 0x71448b461b8446))) (q (q (w 0x534262819f098e 0x16cc2c7491784be 0xa540e381b692ab 0x87c418823b0472) (w 0x2566112858e92af 0x1a9a4adc6b3090d 0x16842f446a78d76 0x257e09c818492bb)) (q (w 0x8940db496189ea 0x2596358848692c7 0xf0c4b3c69f0c4a 0x25ae209839312d3) (w 0x12041fc85af0b1d 0xcd429b81b692db 0x17642ea85af0b62 0x123229bc8f904f2)))) (q (q (q (w 0x225415348499092 0x256a4b7c48711f3 0x256e2e086fb0c3a 0x17d422785a10826) (w 0x17d24b8c2450bf2 0x25c42cc4973853e 0x165a4b8c4e109ba 0xf942cb497587b2)) (q (w 0x1f624bcc7d512ef 0x16fc4b0851f0986 0x187430f86fb0c92 0x814156866f0ce2) (w 0x1e0c2fa88770b42 0xbfc0b8824504b6 0x57c2cb859907ca 0x25c426e84e109be))) (q (q (w 0x25ee2da81b692e3 0x16fa4bec3e50fa9 0x2606156897f90f6 0x122a4bcc4dd12f1) (w 0x1ae42f285bf0aba 0x187431087070df6 0x19b433786750c4a 0xf943c149838b46)) (q (w 0x260c4c2c2ad040a 0x261e29485be9307 0x165c4bc84571305 0xf943f2497989ba) (w 0x13742cb89791307 0x188c31d497982e2 0x25e617789788c77 0x26024c4c4750799))))) (q (q (q (q (w 0x25e24c5c2050a42 0xdfc245497992e2 0x263e29085bc931b 0x1bfa4c8c0b50e59) (w 0x184400449938d36 0x2ec4bc46118c26 0x265606d810c8c27 0x1e744b5c45712d5)) (q (w 0x166412d82df05de 0x25e626e89790c26 0x16644bc825b0f59 0x184e26e89710c26) (w 0x16f24b8c05901ad 0x258c12849798682 0x8da4cbc12b02ee 0x20bc3244999843e))) (q (q (w 0x894136858e905f 0x5dc09581b7132e 0x193e311864e84db 0x19924cdc16d036d) (w 0x24c40d246238c46 0x24c60a989988ccb 0x1df24cec25b1291 0x194c0d2499f8176)) (q (w 0x268e2bb84b09343 0x6da347c68f0649 0x170a13ac27b04ea 0x9ac45649a590f6) (w 0x1702456c51d0b0e 0x1a6437d83af0af2 0x1b9c37246998c3a 0x15d44d3c6b70dcb)))) (q (q (q (w 0x113c2fd49a9891a 0x26b606e84029357 0x25824d7c5b308ee 0x71c11c49b1840a) (w 0x264605d89909367 0x9ca4ccc25b1331 0x96c41849b581b6 0x26e629984c4936f)) (q (w 0x1836307860d0011 0x2672307c66f0559 0x13d440649bb8262 0x8e413a8740937b) (w 0x8e24dfc821016a 0x87c12d89c184ea 0x2716052858e9387 0x26fe12d821f137d))) (q (q (w 0x192a4e3c12b02ee 0x272e31b89c98dce 0x271c4e6c0bb0f55 0x273e20a8486938f) (w 0x17ea4e8c0c10791 0x275622789d3853e 0x8e24ebc5650919 0x222a4ecc21f04b6)) (q (w 0x25ea4edc21f04b6 0xfe41d4497b8a3a 0x25ec2c785fb014a 0x26740e389db049a) (w 0xeac095821f13b2 0x121c2d089aa87f3 0x188437d86b90b82 0xab433786750c3a))))))) (q (q (q (q (q (q (w 0x81437dc29f0c3b 0x5c40bb83f90efa 0x104c26f84e10572 0x26ae05a874287f3) (w 0x20943d681771386 0xb7c4b5812b07f2 0x5dc4e143f98176 0xafc1d749c38256)) (q (w 0x2d44e1873493b7 0x1fbc05d879d13bb 0xfe64e382ef07f2 0xcd24e3c66f1219) (w 0x4544a749df81ba 0x18d63798634929f 0x236c4b649e18ce2 0x1c644a7895100d2))) (q (q (w 0x10541bf82eb0e5a 0x189435884870916 0x115c4a5869f02ee 0x1e743d687a70726) (w 0x4ac24182df0572 0xab246dc4df009a 0x1a7c312894f8cda 0x1cac3a182051296)) (q (w 0xb7c0b8825b11be 0xfe42fe80bb11b6 0x252a4f1c39305de 0x278a4f2c45712ce) (w 0x1fbc4ee49e3816a 0x17f405d88db13c6 0x17d24eec2ef07f2 0x2ec46d49e38b5a)))) (q (q (q (w 0x138412d824513c6 0x13741fc89dd0b32 0xbbc4be43f985de 0x165c336898491b7) (w 0x2cc43b497d89ba 0xae429b83e50e66 0xe442c782eb0a3a 0x25f4312869f0786)) (q (w 0xfe426f82df08ae 0x4ac120825b0b2e 0xfe44c184dd0b32 0x5dc12289e30b2e) (w 0x5c427084dd0b32 0x13742cb83f911b6 0x25f617787d48a6f 0x171419a82cb0985))) (q (q (w 0xe443ec858f0b5e 0x1a7c324894b1362 0x1ac435a86250c3e 0x1f943ef82df0572) (w 0x2cc39945c58bfa 0x1f7c15c89510c3f 0x1714245837f0e3a 0xbac3ea896d08ae)) (q (w 0x5dc120878305de 0x4ac241879b02e2 0x137c26e804d02be 0xfe429b85fd0fca) (w 0x8144a745c584b6 0x184235ac7830c93 0x69400e8653003e 0x9b412881b9044e))))) (q (q (q (q (w 0x314146828f0522 0x20ec1c8839b0182 0x1a7c383894b0792 0x236c22b86b50c4a) (w 0x4ac16f82b902e2 0x1ebc3aa84df009a 0x17f43f287df0fba 0x14dc26e85c50b3a)) (q (w 0xbac484426d87f2 0x171626e82b90fde 0xcd2329c3e504d9 0x163c2d785c7113e) (w 0xcd420288ae8b8f 0x171c1c8839f13ca 0x1ad616f82b90f1e 0x171a383c43f0779))) (q (q (w 0x26c440448db923e 0x236c28b87a70986 0x1e9a383c6450e0e 0xb3c46d88091362) (w 0x1c1e32287070592 0xe442c7851d0b8d 0x1c1c312869f1296 0xbbc17585c50d6a)) (q (w 0x5c4329859d0482 0x13740af82df0572 0x171629b826d09be 0x233c2e3c0b30e85) (w 0x1eb441282eb07ca 0x14dc2fe82b90b8a 0x1374491453784da 0x9b613685370b8b)))) (q (q (q (w 0x131a29bc3e50b39 0x278406b465385b6 0x106c37d46b5855a 0x1ae424384570fca) (w 0x106c15686750c42 0x1f8c270897d040a 0x188613683f90b8a 0x171431081710f05)) (q (w 0x270c399462187f2 0xfe42e287df0c42 0xcd41d389548c43 0xae43f282eb0596) (w 0x1bee1fc87df09be 0x89c37d85db0c0d 0x130c2628035003a 0xae428f85210fb2))) (q (q (w 0x184c026812b0906 0x137426f826d0fc6 0x8144c0461387f2 0x1f8c0b887830df7) (w 0x184e30983f904da 0x189434f89d50785 0x1f9410282ad0cda 0x184c2bc85a10b46)) (q (w 0x1f8c0b8878309c2 0x25f41fc82df04da 0x36407a43f987f2 0xae41f288ce8c27) (w 0xf24440848a8c4b 0x1c1e16d83bc8d3f 0xbac31280b30e81 0x233e136882107f2)))))) (q (q (q (q (q (w 0x161446dc2c90771 0xcd42d986069213 0x120c15c83e51212 0xfe413682eb0a3a) (w 0x1e1422b87949213 0xe84113858e923f 0x254606c80a8929f 0x18724aac3a1044e)) (q (w 0x115c3d6861d840a 0x1aec33a890c92db 0x25b4243897d8d72 0x1df4312872d0836) (w 0x1884270879d0f4e 0x91412e82ef05d6 0xfe426e83e50b3a 0x18743a1496d8166))) (q (q (w 0x10141de498393ca 0xe441688983130b 0x1cd44a7858f003a 0x18944b689090e56) (w 0x137c15c82df0256 0x90412e82ef09c2 0x1341758977048a 0xfe426e83e50b3a)) (q (w 0x279430e88249213 0x741c882d1130a 0x1fbc3c7894f0b1e 0xb7c09589090a3a) (w 0x13427084df0572 0x914120825d05de 0xfe426e83e50b3a 0xfe446787aa87f3)))) (q (q (q (w 0x1232136c26d0c42 0x1c2432243f9912a 0x188606e80f48c3b 0xf32384c2030e45) (w 0x9bc2c748cf873a 0x15a4156426f84e2 0xc9443e86ac84e3 0x9a613482848d5b)) (q (w 0xab2044c1e90111 0x1ae435d82858cea 0x80c15646b9891a 0x16fc373870090fb) (w 0x197c4d8857b0c96 0x71c144464b8a42 0x242605283a88cbf 0xa1e14381ab0515))) (q (q (w 0xa2e2f288b30add 0x17ca4b6c54903ee 0x14d4261498388e2 0x1e7c400864b0fee) (w 0xcd417f83e70f0e 0x16cc4bd83690b2e 0x278c2fa85f90a3a 0x5c40bb824504b6)) (q (w 0x137415c812b02be 0x166413684e109be 0xf9c2cb498589ba 0x9b44c2880313bb) (w 0x96c2cc498589ba 0x4341b689de93c3 0x277e15c885b0222 0x5624f3c46b0939))))) (q (q (q (q (w 0x130c263802d0a6a 0xf9c1c482cb0642 0x27ae05d87e493d3 0x203c4f48933059e) (w 0x4ac0af87950c96 0x8ac41284df09ba 0x9b440186031056 0x131226fc171130a)) (q (w 0xef24f4c4c70696 0x24843d649ed857e 0x200c1f384dd09be 0x264c1d744dd84da) (w 0x1cdc31287d689bf 0x9b43fe80b30176 0xbac4c284dd0c02 0x171405a87d68c4b))) (q (q (w 0x18943cf89c30e6e 0x261426e86010ffa 0xf642ce44dd84da 0x189647d856e8b8b) (w 0x146c3e389090b1d 0x135247dc51d0666 0x26161e389098afa 0x17924c9c07f0139)) (q (w 0x22cc2b949c38a82 0x1bcc38649ef8bca 0x27ce1f1859a93e3 0x27d627b84a909cd) (w 0xf2a481c9030d85 0xf3a4fbc3a308c2 0x17da4fcc0cb074a 0x22ac36549fb88e2)))) (q (q (q (w 0x129c29084d70b7e 0x27f6281859c9157 0x13412949ff87ce 0xdac2ad4a018096) (w 0x152c2a688bc9407 0x15bc45a84d48a9b 0x281e25484e4940b 0xf9c504c4fd0b39)) (q (w 0x15bc37986e29417 0x79c0be46e38d9e 0x28362c688f504a2 0x22aa371c6e309ad) (w 0x15ba455c5a30a82 0x15dc26a4a0f907e 0x284e1c484a29423 0x1bcc3614a158872))) (q (q (w 0x27c64f886ce8d87 0x216a4f7c5a313dd 0x1b4242dc7990f4e 0x10ac24f46d18dce) (w 0x18743654a1788c2 0x1b2e29085be8c3b 0x1672362c6e70d89 0x99432f4a1989ee)) (q (w 0x7c232fc23b0472 0x5dc12741f180fe 0x28761c883c69437 0x1f6a1eac3d5119d) (w 0x78446a48cf8a82 0x287e02284e691ab 0x8ea510c58b046d 0xd3c03c4a238b16)))))))) (q (q (q (q (q (q (q (w 0x186630c8008944b 0x442513c46907a1 0x1ec04e4a2980fe 0x238e14e88e29457) (w 0x8ea516c1b10511 0x14fc2fa4a2f82ae 0x28ce0f5824e9463 0x28d62d6829d0bea)) (q (w 0x87c41881e704a5 0xaa445485ea946f 0x135a51cc5410553 0xbcc18f4a3b894e) (w 0x26ce4d9823a947b 0x28e251fc4690799 0xa3412a4a41840a 0x15042b74a4382be))) (q (q (w 0x19de33c8676948b 0x20c2523c28d049d 0x16842eb4a4991c6 0x29360df820e9497) (w 0x17024abca3712ad 0x2041b94a4f8b46 0x87c51a893694a3 0x2956024824e94a7)) (q (w 0x1b3a52bc9f10bd5 0x10d41db46cf8de6 0x296627988148de7 0x19f2489c9131069) (w 0x19f61638325128a 0x17444a2c5830991 0x6dc14c85f694b7 0x23242ea4a5d92f6)))) (q (q (q (w 0xc40e4815a9193 0x213e1b8884e94bf 0x297a023c0470111 0x14742dc40898252) (w 0xbee15c82fa8b73 0x12aa2acc5190ab1 0xaec1d444ab857a 0xb7615b82dc8753)) (q (w 0x5f2433c3db10cd 0x14642ad417d8256 0x14e628b85388ab7 0x14f229dc5170a75) (w 0x4a40ad453d8a2e 0x566094815882b7 0x23520aec12902b9 0x146450148d58252))) (q (q (w 0x14be287852e9407 0x59a0b2c12302c9 0x49410e41678246 0xb1e15782c6843b) (w 0xb9a172c2b105c9 0x4840a042e78562 0xb1615782c48283 0x50a2a7c5110a9d)) (q (w 0x33c45241438242 0x23f602f88fc914b 0x24d252fc25d116d 0x45c4ef49358a2e) (w 0x22ae27788aa93bf 0x21522a6c5110a99 0x185c0044855802e 0x2630a80088c2f))))) (q (q (q (q (w 0x69230ac6510349 0x196c10e41a58caa 0x87632e821c8ca3 0xc9232ac68b0649) (w 0x1a44192465b8d1a 0x1a2e34983248cbb 0x1602192c6950649 0x1bbc2c0468d8dda)) (q (w 0x1a3637e868c8b03 0x18e2314c6e70c51 0x19e431546398d76 0x195637a86548c57) (w 0x196a30ac6f70c29 0x1bc431e465b8dee 0x190637886408c7b 0x2233cc6f10d09))) (q (q (w 0x1b6c0d240098db6 0x197636d865c834b 0x1a1a33fc6af0cfd 0x1abc30b46858d5e) (w 0x1a1e357868a8c2f 0x18ba334c66b0cd1 0x1f1c00e462f8cd6 0xcb6196801c8cd7)) (q (w 0x7215dc2bb0039 0x1d3c00e42b7856e 0x1a463e2801c8d17 0x7215cc2b90039) (w 0xca400e42bd857a 0xcc6198801c8653 0x72349c7810039 0x1ec400e46958f7a)))) (q (q (q (w 0x1aee3e7801c8d5f 0x7236dc7d30039 0x1f0400e46e78f6a 0x1bbe3dc801c8ddb) (w 0x72378c7990039 0x1cc400e46f58e36 0x6e00d8334803b 0xcd237bc7530669)) (q (w 0x5c19a40118022 0xcd63b786f6802f 0x12aa335c76f0cd5 0x47c34544ab825e) (w 0x1a463b686908d17 0x1a4a15ec12f0579 0x1d8c34a46938e8e 0x1abe3ab86ae8d2b))) (q (q (w 0x1b6a35dc7770d75 0x1d6c37346db8ef6 0x1bb63b386ec8dcf 0x1bc2377c75f0ddd) (w 0x1c5437a46f18e96 0x76394801c8deb 0x245a37bc99704a9 0x2c42a46fd8a0a)) (q (w 0x4e42bf822e8e2b 0xe8416882ba8aff 0x1c6e21a83b7077a 0x8ec4d9802d02b5) (w 0x235c360857e8e63 0x5c00d87ca8aff 0x12ca3a7c81d0022 0x15dc33787538d82)))))) (q (q (q (q (q (w 0x4e4290898b055a 0x197c127476f89ea 0x1e660e685d48f03 0xd2c2c287b18a76) (w 0x217c1db83bd0f6b 0xa2411c47b9886a 0x16d62c385b51366 0x1ef60a682230475)) (q (w 0x1e8a3e0c8e304a1 0x1ec42e847c58a82 0x1f1e1da834b0f63 0x62c3e7c93b0ae9) (w 0x1f4e103805906fe 0x121a42ac8e7045d 0x8143b748e7880a 0x245e33d82c48edf))) (q (q (w 0x12cc25886550276 0x1694209841706ee 0x1b2c2e185750aee 0x19cc36088470dca) (w 0x148427a82ad0cde 0x22407c493b840a 0x12cc2bb85bc9317 0x24ba4cbc6c1108e)) (q (w 0xab21cac397072a 0x1cd21cbc6350ce2 0x1fca497c27f016a 0x1fb43d9892f1276) (w 0x5840b18664925f 0x29862d685f68ccb 0x8e2531c15f0309 0x114c4794a658442)))) (q (q (q (w 0xddc1bd832491e7 0x29a6291856c94cf 0x15d2535c585079d 0x2432458c48d1162) (w 0x8844da4a6d8cee 0x15cc2f1848a94df 0x143c288856e94e3 0x48c090818494e7)) (q (w 0x88c2d7827294eb 0x1f2c3a781b701b2 0x1b403d808100fe 0x27c04e806900de) (w 0x253253bc81d0ee6 0x25362d784750746 0x88c1d280c90151 0x1743e54a7981b2))) (q (q (w 0x29e41ba8a7700c2 0x29ee374856e94ef 0x29c635e86e914e1 0x1b5e34386d70a5d) (w 0x122c20884590649 0x121a53eca67091a 0x101c22988f31106 0x2a0627a880a94ff)) (q (w 0x2a0e2038453090d 0x23ba542c47d14c1 0x23be2468575080a 0xab2543c1310479) (w 0x293411e4a898cee 0x4c4028818a949b 0x5dc20288c89517 0x15042f18815090e))))) (q (q (q (q (w 0x149453d881d0ee6 0x2a0c53e86590372 0x1f2440d87710d7a 0xa4406882571512) (w 0x87c3f8828d051e 0x29dc0ef8a4c9193 0x5fc068811504ae 0x29ee1bf8721043e)) (q (w 0x239e473895d0ba9 0x7143a780810135 0x4542ea85d3088a 0xbbc40a495d80da) (w 0x16142d083d310a6 0xa5414d81b712ba 0x113c068894d14f6 0x1c8405a873f11ce))) (q (q (w 0x224c477837506fe 0x19cc33a88630dca 0x20a446482ab0cda 0x20743b984830c12) (w 0x293453b48c98fe2 0x7ac1bf8721022a 0x11f406885fb04ae 0x1cfc473c5ad043e)) (q (w 0x23243f8817f016a 0x2a1c0c248ef851a 0x57c2b986e90c9e 0x3442fd82570a7e) (w 0x23bc10f87f108fa 0x23be46485ad051a 0x2d439f829f11cd 0x19d437288931162)))) (q (q (q (w 0x5fc47782ab0ce6 0x202c46485ad0fe2 0x18b2464ca810fc2 0xf5c1db462d8012) (w 0x23be06883cc91cf 0x25761ce847d07ae 0x1752526c2ed0631 0xba44214a77869a)) (q (w 0x29f621f889e94f7 0x1d3c543c42d076d 0xe741eb8a7b14fa 0x121c20283b6951b) (w 0x12ac17783cb089e 0x1d3a547c39d103a 0xf34548c47b08ea 0xf5c549ca7d01a2))) (q (q (w 0x232646487f1073a 0x135254ac0ab0c2d 0x205454bc4a70a82 0x1f2a54cc2df05de) (w 0xf3c2c780d310d6 0x2a6410f8a8f13f2 0xe741eb8a8d1052 0x202c54080b50fc2)) (q (w 0x19b433a88f11126 0x9fc3f8873f055a 0x5c36d486b9192 0x27a36dc8250022) (w 0x28aa464c06900c2 0xdec2464a2b80ba 0x2a3e177873a951b 0x21aa451c0cf1145))))))) (q (q (q (q (q (q (w 0x104c246486b840a 0x14542df881e9537 0x168c3654a9d8a1e 0x14842098996953f) (w 0x2a864238904932f 0xf4246cc0cf11b1 0x169c2e04aa388f6 0x232451587ca954b)) (q (w 0x241648288269457 0xa342f185f91051 0x14fc227860b0556 0x1b94449856f090e) (w 0x1c1438087030cee 0x209c2908483120a 0x32406787ca8bc7 0x202c54085e2920b))) (q (q (w 0x239a2f1c20510d6 0x2a9e3f088e7873a 0x209c2f184050826 0x179a2f1c86b0fe2) (w 0xeba435c1d503ae 0x8f2554c2b3055e 0xbbc1e54aab843e 0xb1430c8680955b)) (q (w 0xf32557c2af004e 0x7c2558c39d07ae 0xa7c53041f18536 0x2ad628984b29567) (w 0x16f255bc0d11561 0x14ac19c8ab99346 0x18b631680be9577 0x75e0eb81d31475)))) (q (q (q (w 0x2af61ad835f09a9 0xb1255fc6810589 0x11f44154ac18672 0x2b1625384b09587) (w 0x2b1e19f8343096d 0x1aac05780ab0849 0x2b26347865d0c22 0x2b2e11e85870ba9)) (q (w 0x2b3628a85110bc9 0x1792567c2ef09c5 0x2b4622c848b06b2 0x16fa55ac50f1569) (w 0xa3c153452d8a5a 0x268e4d185be95a7 0x1a5256ac035056d 0x2b5e008801b002e))) (q (q (w 0x17da0dec1bd0b85 0x15c0c54ad98c16 0xf5c44d4adb8276 0x15dc5684add873a) (w 0x262e4c58aaa95bf 0x2b52570c28d0bd1 0x34412b4ad58252 0xb7c22783d095c7)) (q (w 0x2b9e2d585e695cb 0xae2574c15f04ad 0xcf441c4aeb8036 0x19e4347433d8672) (w 0x7d40fd865695db 0x4400b86e695df 0x17a2578c7ef0036 0x28aa579c66d10c6))))) (q (q (q (q (w 0x199c1494a2b822a 0x2bce57982a68ccf 0x1d3a57ac8630bd5 0x12c257bc4450862) (w 0xce42de8af99206 0xe745564afb8a56 0x14fc2f24aad87ae 0x27c07e809895fb)) (q (w 0x2bfe16f83d081fb 0x256a532c26b14c9 0x25fc1534b018b46 0x1164229868692ff) (w 0x1164229868e9607 0x209400d86da960b 0x2bd657a86b08db7 0xeda583c47d0fc9))) (q (q (w 0x121a584c39d07b2 0x3444454b0b912a 0x22862fe88a0961b 0x35a587c21f1619) (w 0x2c460c489cb9396 0x17ea589c5210ae9 0x104c2434b1586d6 0x2c6620d8486962f)) (q (w 0x146428e85f31049 0x2c7609887d29637 0x2bae17482f115d5 0x2c7e11e808901e1) (w 0x21a2590c9a70911 0xb341904b23873a 0x26941564b258716 0xab2593c529134b)))) (q (q (q (w 0x11ec1e54b2990f6 0x17418f4b2b85d2 0x234c16e831c965b 0xae4217833491a7) (w 0x184592401d803a 0x12ae28d84aa964b 0x2cbe18f802f062d 0xaaa598c2dd062d)) (q (w 0x96c2f14b338cda 0x249e49c8926966b 0x267459bc9b302b5 0x28dc129817d0016) (w 0x13f40bf821f01a2 0x178c1ef8b350b3a 0x2ce60f68558966b 0x228259dca61125a))) (q (q (w 0x96c2cd48a194ee 0xb341c5831894ef 0x23fc1554b3d80c2 0x6042b748ff8b46) (w 0x2cfe37284b31476 0x220e24388830bc9 0x27625a0c5a30bc9 0x286a5a1c25b14a6)) (q (w 0x1ecc49d4b458536 0x2cd43f487f30fda 0x1f5449789d8968f 0x178c12d87e90a6e) (w 0x17f45a14b49966a 0x173456a83bc9687 0x255c11c83a1019a 0x166c10f891b133a)))))) (q (q (q (q (q (w 0x24bc3ea83e504b6 0x1fa427e84ab13b2 0x2cd42f187ef0eb6 0x156a2f1cb471692) (w 0x75c155491b86ca 0x50631e814083af 0xb9231ecabd0915 0xb0441c492f807e)) (q (w 0x14ae423888d0a56 0x20e61ac835509a9 0xac04d463d8c7a 0x7fc156402b813a) (w 0x2af60b4824e83ff 0x1392064c0c90d29 0x13762ed84e309ba 0x1126226832b0891))) (q (q (w 0x1282226c2cf02b5 0x2d262378b478706 0x2d2e2a085a310dd 0xa2e2a085a30515) (w 0x166a5a6c6030b35 0xda417d4b4f8c02 0x14842d1862496a3 0x2d4e17789f88c4b)) (q (w 0x1ec25aac4350779 0x14844d14b57897a 0x287e0218a1e96b3 0x2be62908af90b85) (w 0xf125adc4430e55 0x1a4a5aec4871102 0xdfc2ba4b5f808a 0x8241bf89a896c3)))) (q (q (q (w 0x2d962a085ea96c7 0x15cc5b3c9a70919 0x2dae22788a296d3 0x2d725b6c9030b85) (w 0x11325b7c95b0af2 0x288c263444d85a2 0x183433d82c69447 0x212642485c28cf7)) (q (w 0x139259bcb370475 0xc92136c4e304da 0x12a4261462f8c5e 0x7b45194b7189ee) (w 0x31c06686929467 0x2dd61ce83ce96e7 0xf945bbc44d0779 0x2dee0bd89f496f3))) (q (q (w 0x295610f8a55136d 0x16b42fe8a530ba9 0x2df6024817c94a7 0x2dfe27b84a904d9) (w 0x13525c0c4f70b31 0xc5a443c3c9110e 0xed25c1c3df05de 0x140c29b4b85873a)) (q (w 0x2e261ef859c970f 0xf7c5044b8b8a06 0x2e3616783b49413 0xf845bb4b8f87c2) (w 0x23c44c24b778476 0x9ec4984985908a 0x129c27784b29263 0x40408280f29723))))) (q (q (q (q (w 0x11441cc8b5c8203 0x6f415641058812 0x2e4e254858e837b 0x2dfa554c4131551) (w 0x115c4e74b958a7e 0x2e5e16883bc939f 0x12725ccc1190939 0xbac2714b9b871a)) (q (w 0xb3c1dc4b9d8aa2 0x2e860e58158973f 0xc72260c4c10775 0x110c2eb4ba385de) (w 0x2cc65978b30974b 0x254a5d3c443172d 0xf325d4c2b5055e 0x17f45304bab87b2))) (q (q (w 0x2ebe27e8596975b 0x165a5d8c4791755 0x140c2cb4bb38c02 0x2ede33b86c8976b) (w 0xef25dcc4f70b2d 0x12c1e64bbb8866 0xd2c29d4bbd8796 0x2f061ef8596977f)) (q (w 0x2ef61ce83d91779 0x2f0e258883f0ad9 0x126a5e2c117093d 0x12f42cb4bc788de) (w 0x17da25ec85f16aa 0x2d242f9c5f31672 0x2f2616784c29673 0x2f2e1ce83d714f9)))) (q (q (q (w 0xef25e6c3890939 0xe841db4bcf859e 0x2f4e0e7853c97a3 0x131a5eac3a1173d) (w 0x11bc24e4bd78952 0x23de23088f697b3 0xd241da85850ba1 0x45c24e4345868a)) (q (w 0x73429e4bdb8876 0x2f7e27f859c97bb 0x15ca5f0c3df0b35 0xbac18f4be3840a) (w 0x2f9e0b9819a97cb 0x2e125f4c2f309c5 0xe8c4c44b85859e 0x2fae1d183cc9313))) (q (q (w 0x16242638ba10985 0x2fb60b8819a9743 0x166a5f7c29f04ad 0xa7c1274bf18bfa) (w 0x2fd60b8825297e7 0x1f420e4c1c902b1 0x113c2d085dd13a6 0x5344a445dd8a7e)) (q (w 0x96411c4bf784b2 0x2fee13f823c97f3 0x14045fec0630335 0x3006030831897ff) (w 0x5c008801b0d5d 0xa645374c038fbe 0x29be0f2855a8533 0x8de0a68221046d))))))))) (q (q (q (q (q (q (q (q (w 0x212a602c3e30b2d 0x562603c4130b46 0x97443c4c09806a 0x302e254889090f3) (w 0x220a528c38514a1 0x303620988838b46 0x186a34cc4130d31 0xe8c47b4c0f8742)) (q (w 0xe2400b48f78852 0x238c4f14c118706 0x73413281b69827 0x241a60ac5d50ba2) (w 0x13ec60549078b46 0x227e219889e9817 0xdc42ac4c178b12 0xd541734c1983de))) (q (q (w 0x484092822e9837 0x16043538836983b 0x49c092839308ae 0x16062098b5c824b) (w 0x22ac3bc4c1f8726 0x273c46f87269843 0x115c41b88450d62 0x4942d187751847)) (q (w 0x22dc3a2412584b6 0x2cd63ac8b3507be 0x1d5409280c112ad 0x309612d876b023e) (w 0x193c613c20514e9 0x1d142a08a3b0daa 0x13b427e85090eca 0x48c59a8c250a6e)))) (q (q (q (w 0x1c9a59ac25b0ec2 0xa540db8931016a 0x47c06089b7146e 0x2fa393c25b0ed6) (w 0x1ac43888ad10c5e 0x105c20d88450d4e 0x1c0018b5d078a 0x168c22b87690e9a)) (q (w 0xf941db4003820a 0x115c4ad8405000f 0x256a05fc7750b46 0xe4405f462f8836) (w 0x1d5411587750006 0x2e1c59a4003824a 0x1c9c61140bf84b6 0x96c59a80bf0eaa))) (q (q (w 0x49633b82a6817f 0x26dc14688350e26 0x2fc3ba80030182 0x5a449e400388ae) (w 0x87c3b5811f049e 0xc2f140bf84b6 0x24c61f38b4c8e4f 0x47c3b5829b1279)) (q (w 0x1a2a49ec25b043e 0x87c52a8a2f018e 0x2cd612d893d136e 0x180c393c7270eb9) (w 0x2cd45a187790e8a 0x24f405f876b023e 0x1d141f38726970f 0x47c59a8b430ef2))))) (q (q (q (q (w 0x166c49e80bf0ed6 0x2d3a05fc25b170e 0x1804610472787ce 0x27fc3b0493d8246) (w 0x96c05f8775127a 0x24f45058764927b 0xf9c2cd493d84b6 0x1d1249ec25b127a)) (q (w 0x140c28487611276 0x271259ac7690e9a 0x5c434588ad0956 0x8e408f804902d2) (w 0x52c5fb825b043e 0x275c53a468b933a 0x211c49c88930b86 0xab433786710cea))) (q (q (w 0x93c3458745040a 0x104c001877911c6 0x14dc1ef87550eb2 0x24f43ae8b350b3a) (w 0x87c3b5811f1366 0xe05f877504b6 0x1dac08f82750cbd 0x96c10f8a37017e)) (q (w 0x87c11c8003136e 0xf5c591400384b6 0x47e14d8254817f 0x281a001c0030ee1) (w 0x22741e2468b82ee 0x22762c6823a8ed7 0x309a456c1531371 0xf5c5cf493d9392)))) (q (q (q (w 0x162448e49d7873a 0x2b3e2548ace940f 0xf4a52bca5709ad 0x2d3a591c5fb0b0a) (w 0x113c4e14b3587ba 0x1d4e3a98646970f 0x30862d184571385 0x17944e18b950ec9)) (q (w 0x1d2446b8c1c9847 0x30743a44c258006 0xb3c1dd4c1d8006 0x1d1461289c6984f) (w 0xc82612c77104ba 0xd242614c298692 0x309661285369857 0x1d12616c7710eaa))) (q (q (w 0x140c28487610c96 0xc3a48123185a 0x9742ce464b8ee2 0xc05d8748985b) (w 0x14ea325c64b185f 0x2a32618c34f039e 0x14242cc44118822 0x180c6024c3384ba)) (q (w 0x1dd46178755180b 0x25dc3aa4c358c96 0x188c60e4c37985e 0xf943aa4c398d7a) (w 0x8140c14c3b985e 0x30b41e2874501aa 0x21144318c230af2 0x48c35e86b10c9e)))))) (q (q (q (q (q (w 0x17f43bc84570242 0x1d743258775186e 0x2f3a61ecc3b186a 0x1d5461e8487080a) (w 0x17f43bc8457185e 0x1d743258775186e 0x1d1261fcc3b186a 0x30fc3b084f5185a)) (q (w 0x27b425a4c3f9876 0x10144d886470d82 0x4840918c39090e 0xe0018749024e) (w 0x16a42ef86d70add 0x308c15583770676 0x19cc374848b090e 0x27243278c3d10c6))) (q (q (w 0xc53a87610c8a 0x30fc6168745040a 0x1da43a681a11876 0x1de422b8c2f0eaa) (w 0x192c3ba8c370bfa 0x140c090cc350eba 0x13b41f280028247 0x484091876108ae)) (q (w 0x2eb2093cc2f0eaa 0xf94001844f053e 0x192c3ba81270ef2 0x4842768c2f0eaa) (w 0x1ee2001c1230ec2 0xc3ae860307c6 0x1d5432587750246 0x14240904003985e)))) (q (q (q (w 0x48400187448243 0x486238849e8007 0x128a091c20b1325 0xcec212412786c6) (w 0xe00187708343 0x2b441aa85791295 0x192e11289b48bbf 0x198660e893d0cc1)) (q (w 0x2b74177824913e9 0x13cc2e287610eca 0x1d6433084ed09ea 0x142461240038006) (w 0x1d52001c0030e8a 0x239a001c003185e 0x27c44e145c58886 0xe00187708cc3))) (q (q (w 0x295236bc34f17a5 0xe745d5474584b6 0x1d361eb8b848e93 0x2ec23aac3e1182d) (w 0xd1c1a24759873a 0x1c6e1f0871a868b 0x16d23aec4ef152d 0x107429545b58b5a)) (q (w 0x1d862d688a08a57 0x294a3b2c33b15f5 0x804593476984b6 0x1dd64d98b768ee3) (w 0x84e10981a70429 0x2aea10ac5fd0ec1 0x107419e47618676 0x1e440328720867b))))) (q (q (q (q (w 0x1e4402f87ca8ef3 0x24f625389529143 0x254e00180b11529 0x176456585850981) (w 0x130613f84430baa 0x16140e58bbf0775 0x9fc4638acb0bb2 0x30c407c49938886)) (q (w 0x61a52ac5d914a7 0x19ea0c3c16300aa 0x17fc496467b8006 0x2a5612e859894eb) (w 0x231e2d78431118d 0x2a5e1cd80c3078d 0x2b5a55dc29f0bed 0x16b42c74ad19012))) (q (q (w 0x35c0518aae95af 0x30c1e240a38006 0xeec17f83b695f7 0x2dde1d183d2964f) (w 0x19ec192840d075d 0xeba5c2c0030c32 0x211c446841d12f2 0x2eae2a984e892f3)) (q (w 0x1b2a5d8c5ed0b1d 0x2db45c84947928e 0x2d2e2908b4a96db 0x24b2093c127093d) (w 0x10f42eb4bd38bfa 0x2fe610f8bf8982f 0x30024fbc2ef13ed 0x116c2f24c0185a2)))) (q (q (q (w 0x1a241734c1d8b52 0x116c22e88bc9847 0x19dc1524c258006 0x17fc5594c2f8e0a) (w 0x30d62c483ba9863 0x30de245833b090d 0x19922a6c0030a99 0xc30646658006)) (q (w 0x2600180088c1b 0x18621cac0030729 0xc30846198006 0x185e00186168c23) (w 0x196232bc0030cad 0xc4d046598006 0x185600186149343 0x22f20d2c0030349))) (q (q (w 0xc57748bd8006 0x2b260018ac895df 0x2aba316c0030c59 0x141461640038006) (w 0x197632e86aa955f 0x13ec27241a18342 0x13a2355c4a902e2 0x30e656e82ef0492)) (q (w 0x30ee3f481390f09 0x30e627e8c391411 0x129c2a084ef14ad 0x16c306862694af) (w 0x50c30b863e80b7 0x268432081648287 0x14241ef8c2c8c1b 0x18fe1ee8b4c8c4f))))))) (q (q (q (q (q (q (w 0x1bba61ec4570bd5 0x1ff400d8011002e 0x310630c8324987f 0x310e1d280cb0799) (w 0x31160ce802d032d 0x187a623c5870ba1 0x1404272461f8176 0x73407c4c498b16)) (q (w 0x4ac4cd4c4b839e 0x8bc01281429337 0x6960d286668287 0x199e22a84510d1d) (w 0x9444b1c16912c5 0x1f02626c25d04aa 0x17ea3e0c25512c6 0xd2424e496391c6))) (q (q (w 0x4e40c54c4f869a 0x1a3c33c82e698a3 0x31562d1885298a7 0x2f2262bc21f0b1d) (w 0x18925e4c51b0a2e 0x2bfc26d4c598a82 0x316e29488bc95ff 0xa62ec17d049d)) (q (w 0x2df41284c5f815a 0x87c62e4b7d849e 0x115c1454c5d8e8a 0x318e02c818898c3) (w 0x308a632c5e30f4d 0xb7c4e84c238c32 0x319e27589d184ae 0x30262628c090985)))) (q (q (q (w 0x6b628d8517035a 0x2752634c39b0d19 0x13124eac5190a3a 0x6d40d98809114e) (w 0x16720dac51b0a2e 0x23d41e648a787ce 0x211443188c498d7 0x31b610f824e918b)) (q (w 0x146428e86011305 0x87c47d82529307 0x31c6068825498df 0x316244cc8990549) (w 0x3441e84c5989de 0x31d60bf820e98e7 0x31de2d2840d0b79 0xa7c4fd4ac19582))) (q (q (w 0x31c61468c7093f7 0x28ea63cc5451179 0x1f7a30ec95f0c3a 0x1e9c2cb83e50176) (w 0xf9c3fe495f93c2 0x5f452b81b498f7 0xea44db8013051a 0x31bc2c788fb02be)) (q (w 0xccc0d9851d043e 0x9b440985fd104a 0x14644af86030ffa 0x2ec3d343338a36) (w 0x14dc3ef833311f7 0x17f441283bf08ae 0xcce4af86030ffa 0xcce1998b890fdd))))) (q (q (q (q (w 0x199436085251721 0x2b405b828f0cde 0x4e452082ad0c3a 0x1e3c404820509e6) (w 0x96c12e8bc90f4e 0x15043e1850d08ae 0x146c28c826d1026 0x180c3fe85fd104a)) (q (w 0x19aa520c33312be 0x165446c894f10d2 0x147452087ef073a 0x19ae4af83330a36) (w 0x19ac3ef825b11f5 0x120c30383338666 0x275458b466b92be 0x104c2e187031126))) (q (q (w 0x208429085370fbe 0x257c30087fd0666 0xab434c866e91f7 0xafc1d982050fbe) (w 0x20240da84c30f1e 0x147410f858f11f6 0xccc410851b0a2e 0x257c30087fd0b3a)) (q (w 0x2ec29b87de836b 0x31ec33581b50f4e 0x146e12d81b58b3a 0x1e9c3b7825d0f1d) (w 0x6d419988210a36 0x19ae1028c588667 0x202428d825d0359 0x2cfa0d6c1b50666)))) (q (q (q (w 0x1bfc38088f10d86 0x1b2a0dac4a70df2 0xcce2d186cd108e 0x146e0d685090f1d) (w 0x1a6628e851912e5 0x115c3efcb0b0559 0x17442028699104a 0x146c10285170a3a)) (q (w 0x318441248fb8fde 0x23ec41085210d32 0x204c28d820509da 0x6b4281880909fa) (w 0x143449d46998fde 0x17f4410851b0f86 0x6b428188090d32 0x1e9c09c88548a1b))) (q (q (w 0xa345be8c5d042e 0x8140bf81b30552 0x150428188090a36 0x115c0d684fd1026) (w 0x14363f7850d104a 0x2084404876f18c9 0x6b4281851b0bfa 0x1a662868be1077e)) (q (w 0x31c4635844f0551 0x1e9c30e815f01a2 0x1f0e1df88090bc6 0x1f0a3f7cc5d0f4d) (w 0xf7c34c88250a82 0x146c10284ed0a1a 0x6b427e88130a06 0x149429188bc8a1b)))))) (q (q (q (q (q (w 0x14345a787fc8d33 0x14345a687fc8f87 0x1dbc14687ee90ab 0x204c42a882118b2) (w 0x146c102817f0366 0x6b427e87c3104a 0x14343fe83e71012 0x270a0d9c1ad0a06)) (q (w 0x260c3fe450d9256 0x2c6c227896e8a37 0x209428c85f5051a 0x147428b85d1080a) (w 0x146c0d681b30b26 0x9740d94517904a 0x1dbc12d87a68a33 0x1e3c28b88211012))) (q (q (w 0x6b428181b30a32 0x146e09c822e8a2f 0x1e9c2bf80bb18bd 0x15bc01f852304b6) (w 0x129c2a0875d09ae 0x23c437284fd1026 0xab4336866f0ce6 0x6b40d9851709da)) (q (w 0x6ce28c878f040a 0x6b40d985031011 0x6ce09884c8835b 0x145e22c854b0bc9) (w 0xe8411380c712a1 0x14761478ae68a33 0x2ada2a5c3db13cd 0x8142ba478f889e)))) (q (q (q (w 0x16941f685bc8f4f 0x122c2048a668f87 0x31430c47ef890e 0x169c2df47fd8186) (w 0x204e1bb88bc9013 0xf52410c5a31385 0xa3c32b43d581a2 0x6b440e48258522)) (q (w 0x20765088852835b 0x132a42ac39312f1 0x136a47dc3090602 0x15dc26b492b82be) (w 0x25be2a089c312bf 0x7660ec81db09ad 0x62210bc21715d1 0xb9e173803d007e))) (q (q (w 0xd7e1af83570ae5 0x29824b9c4711861 0xb8c1e349838bfe 0x15d24eac7fd0c32) (w 0x128a4f3c33d0a4e 0x10f44c54a418232 0x1640c5498b84fe 0x7ec41282a695d3)) (q (w 0x2c6e44587ac9617 0x2cfe28785150b7d 0x35a10ec6170439 0xa844f14b4d80aa) (w 0x60451d4b4f8aa6 0x44460c85fa8303 0x2d92618c29f1793 0x139a521c96f1486))))) (q (q (q (q (w 0x2b841284c5d82f6 0x940c54c5f8b42 0x144c37540258042 0xd742b64c618a2a) (w 0x15242f54c6586aa 0x31c603d804e98df 0x17ea63dc1fd0cb1 0x15d263ec11106e2)) (q (w 0xc40e44c7f8682 0xc92640c4c90393 0x93a63fca6718fe 0x29d2641c12d0256) (w 0x6b40db4c858aa6 0x1c560d68714836f 0x1bda4a1c1ad1285 0x6b44ab46f7835a))) (q (q (w 0x1bf60d686fc92af 0x9d213cc1ad04f1 0x6b44994275835a 0x277e0d689de9267) (w 0x238a46ac1ad11a9 0x6b449b48e3835a 0x29760d68a5c926f 0x42524c1ad1491)) (q (w 0x6b400b4011835a 0x6e0d6801a802f 0x2d0a4e0c1ad1381 0x6b43b44b43835a) (w 0x2bae0d68aea8ed3 0x304a60ac1ad1829 0x6b46084c13835a 0x31360d68c4c9823)))) (q (q (q (w 0x266a4b1c1ad12c5 0x6b43e0499b835a 0x153c0fb8574835b 0x44378454f8ada) (w 0x321e06682548f83 0x14ea644ca3312c5 0x3e42eb834f1896 0x1aea645c5ad04fe)) (q (w 0xe0c60880110036 0xe0c36d4c8d8712 0x5c3764c8f8712 0x1ec2648c0110036) (w 0x2ec3d64c938692 0x6c00b87c0992b 0x4b4094823a8f83 0x6b614f81ac992f))) (q (q (w 0x1a4a64cc6e50add 0x174264dc0110036 0x1a401b4c9d8692 0x5342838a22993f) (w 0x32862bd822e9447 0x1e7a5ebc4fb17ad 0x32842e04ca38176 0x329625384b49943)) (q (w 0x3222653c5330ba5 0x2ec3d04c898b5a 0x26cc64489369953 0x322610f8bf9192e) (w 0x12da655c5070995 0x9d446144b78a42 0x222a461c29d11c6 0x82c04a4cad8182)))))))) (q (q (q (q (q (q (q (w 0x3cc07c810304f2 0x36c0db409580d2 0x9e407c80f500da 0xa6c14a81b68207) (w 0x32be422882c852b 0x2160b58085009d 0xf0a0b5c3490635 0x7e41524cb18d4e)) (q (w 0x326e00b8c9a9967 0x32d605a88df0e85 0x224265bc5450ae5 0x32e62808bf50b16) (w 0x30dc3fe83550649 0x115c05c848b1506 0x5c41274cbb8562 0x32fe0b78c86997b))) (q (q (w 0x330605780b90c31 0x1aaa661c5a91385 0x6da662cc0b1406 0xa924cac295132a) (w 0x15242b7486b90d6 0x1e0610f8780998f 0x4a43a5899d0ee5 0x9d414a8abc9993)) (q (w 0x2af610f82391366 0x332e06680c70f95 0x1392453c509114d 0x229c3d44ccd9406) (w 0x33466648abd199f 0x229c669c0b50e7d 0x2d439b4cd599a2 0x33543cf8abd19af)))) (q (q (q (w 0x2fe266ac4571992 0x230c127816904ea 0x230e453821f1052 0x17ec1d4832f0ab1) (w 0x1a6c4ed4cd98b1e 0x51c03886ff006e 0x33642d0897b131e 0xefc1d584ad0956)) (q (w 0x1b5c01b40718726 0x53c66dc4cb13b7 0x18c03887a105a6 0x5a40b886f10a12) (w 0x332458d824f018e 0x2eb43d58413197e 0x1e7c3d487ad053e 0x6fc0db407199a2))) (q (q (w 0x18c622819b03ca 0x1bc4112824b0a12 0x269c2b94cdd844e 0x8241bf8b6899bf) (w 0x3064197893f0e32 0x222447081710ab2 0x161c2fd853f19ba 0x32fc3d5841300e2)) (q (w 0x1eb43cf829f175a 0x33246688abd0f52 0x271466c4071889e 0x1e0451981710956) (w 0x322452488e312c6 0x2fdc4d989ab0b6a 0x113c1df83ab043e 0x332466a80711322))))) (q (q (q (q (w 0x1e066648abc80e3 0x334a470c4131601 0x104c39b493f8f02 0x20024e2ca4f083e) (w 0x93a4e7c741139e 0x2af649b81690536 0x1e0445389c5139e 0x1a8442288470d62)) (q (w 0x8e44ab80c1106e 0x1c4664821f127e 0x24fe06286168f03 0x1bc24e2c781199d) (w 0xe40638115012a 0xddc38c8ac900ca 0x122c4c68a83080a 0x1ac405c8b5d186e))) (q (q (w 0xe4c0608837108a 0x280a04ac7ab0f2e 0x312412a89cf83da 0x32260b88cb917ea) (w 0x224c41b8cbb0785 0x290a65cc3930d4e 0x1e8c65c87110da6 0x1e7c47080951912)) (q (w 0x176c0388cc9138a 0x2563c089910f02 0x20ac46185811005 0x28dc12780c1053a) (w 0x237c11c827502d2 0xaea2c0c21f0726 0x5c4255858f014a 0x29244718745049e)))) (q (q (q (w 0x26cc0a589ab0b6a 0x2fdc2c08cd3133a 0x279c33d4581843e 0x1dc44d081f91542) (w 0x2a9460f80c50c22 0x223442386e5075e 0x104c58b86b30d6e 0x142454a85fd0f56)) (q (w 0x33443cf80af0172 0x1ea43d687970726 0x332403880950b02 0x1c404a85811322) (w 0x24dc32f40719992 0x14240cb40958472 0x20dc440898c8b03 0x1e0660c810e8cf7))) (q (q (w 0x21fa440c50917f9 0x1c444b7487f8bfa 0x230e35286a70da2 0x13fc42889cf1121) (w 0x2386129858b04aa 0x16624d5c44f1575 0x2e543d149c589fe 0x26e24e7c9c30bca)) (q (w 0x9643d449e78292 0x1c60388abb84ba 0x1d3a5cac86d0d95 0x27c451d4bfd8856) (w 0x6dc4bd829893e3 0x307e237874e8533 0x1c8265dc4770e9d 0x15045084ccf8412)))))) (q (q (q (q (q (w 0x335629981b699a3 0x2f9a4dcc9b9036d 0x28844dc4be78a02 0x67c0ef8937046e) (w 0x9d414c42378336 0x13141a5853c8533 0x218c62a49b9898e 0x18443334cd98df2)) (q (w 0xd8416e832099bb 0x1ba2469c8d3064e 0x23b411b4ce18cee 0x6ec2b74237829a) (w 0x2f9e02f8be691db 0x246c19382dd1079 0xbcc27481e514de 0xb7602f817311fa))) (q (q (w 0x6da41ac2911069 0x8e411f8221028a 0xb8434f422184ea 0x316a41ec45506ee) (w 0x1ef415b491b8a4e 0x6a62dcc971446 0x272671c42b0876 0x17ea0c8c1930322)) (q (w 0x10f45e241938aae 0x2ff621d8bfc99cb 0x339e231846d0e9d 0x5a65dc47f1975) (w 0x10e43e04ce985da 0xa444354ceb8852 0x33b605d807090d7 0xf0a663c1f9198d)))) (q (q (q (w 0xd8417d4cef85be 0x229a678c31d0642 0xb4c26548a784ba 0x1d3a679c507029e) (w 0x276c6794cf58712 0x31324edc14f05a6 0x17c44284cf7852a 0x2fd60b88bf504aa)) (q (w 0xae267cc22b1945 0x13fc5fa4a019402 0x31c06686ba97eb 0x131c16986ba99f7) (w 0x222c65f858b044e 0x1ddc0d68149053e 0x33f627d8bec835b 0x33fe20e840d1179))) (q (q (w 0x1232680c5050b39 0xa6c12b4d0386fe 0x341e2828a949a0b 0x2ce25e2c4711789) (w 0x2ce61f3811708e2 0x65a14bc29711a9 0x672684c1290256 0x342e0b88891060e)) (q (w 0x310617182e11881 0x15ca686ca031121 0x8241554d0f86fe 0x83410581b69a23) (w 0x345629f89d29a27 0x270c29f86ab1029 0x1d3a68bc5a9183a 0x295268cc4290872))))) (q (q (q (q (w 0x8245b04a5584f2 0xa8e41282a296c3 0x263268dca890dd1 0x34761bf820919be) (w 0x122a68fc2790ba9 0x290a4d3c56d134e 0x23c443183c50182 0xdbc5304d21908a)) (q (w 0x2772691c5ad0bea 0x7ac12a4d2589fa 0x277628189dc9a4f 0x2a0c02a83771591) (w 0x35c5ae848b0822 0x1aa431d80b90726 0x115c41b88450d62 0x34a64da81b69593))) (q (q (w 0x34ae07c80fb01ed 0x34b61698157098d 0x139216ec2dd0f95 0x53c5eb4d2f8aa6) (w 0x218c4b74bd785a6 0x3334273496f91e2 0x95c0bb8d28999b 0x6dc4cd8d2e9a53)) (q (w 0x34be21885d49337 0x6da694c2951a51 0xa3c2a6464b8c96 0x2aca2a6c5e90bca) (w 0xe1404b45e988fe 0x34ce2a98c129a63 0x278a69ac1170945 0x283c5c849e38ab2)))) (q (q (q (w 0x2ace2278ab2941f 0x2f1a69bc15f0dc5 0x78c1074bc78706 0x1bda0f1c09f012e) (w 0x16c466a46f7852a 0x14cc14a864a99ab 0x11dc64d464b8bae 0xb8c46183c29a73)) (q (w 0x1e1a461c4f302c6 0x34dc12b4d3b93ba 0x299c3fe83c49a6f 0x224c243848b080e) (w 0x2e43368675108a 0x1e5c3d28393055a 0x1eb43be8ab3040a 0x2ce44c844078176))) (q (q (w 0x101c3cf8d250b5a 0xa12203c0bb0f5a 0xa1622b82051972 0x149464c4ab38f4a) (w 0xaa415688250ce6 0x127c50a885a9673 0x2ce250acb4919d6 0x2bc05c87a10c2e)) (q (w 0x8143cb87a513ba 0x1df469287a309e6 0x34943d183931186 0x33944c848c38efa) (w 0x34943e288c3089e 0x101c559879f07ce 0x1e7a203c0bb0efa 0x17f43d686031566))))))) (q (q (q (q (q (q (w 0x101e05d877d080e 0x9e42ea8cd50bb1 0x278e69189e29187 0x3412559cc930ba1) (w 0x22cc5394b3982ee 0x6e460448b3959a 0x324e21e88c29693 0x274a66ac5530d15)) (q (w 0x11143a78cbb0aa2 0x31e2672c5ad0862 0x1bc1a84c798a86 0x14c416584450716) (w 0x34f60ba8bee9a0b 0xdfc44bc8970559 0x113c65d8d050e42 0xa6c28f8d369a7f))) (q (q (w 0x162c252864b182e 0x1ea269bc43d0b06 0x350e2038d418176 0xffe05383ff0751) (w 0x9ce112895904e6 0x2dda4fbc3db13ed 0x13c449e4b7788e6 0xe561598394927b)) (q (w 0x2fd2611c2b11845 0x325c1104bf584ba 0x276e03189da8443 0x19f26a2cc9712ad) (w 0xac4629467d855e 0x342e2808d0a98a7 0x1a6248dc50f1235 0xac462046998a1e)))) (q (q (q (w 0x31e62888c789883 0x317a30ec4f10c39 0x325c04a4c5f8b0e 0x283e2778a0e812b) (w 0x31fa0dac4f30369 0xe545c24c7f855e 0x351e30189f2970b 0x192a260c4c11325)) (q (w 0x29cc63f464b84f2 0x31fe3018d249327 0x29865308c851829 0x17f451a829f16f9) (w 0xc5a51ac21f04b6 0x13f44f04c8585be 0x352e3278a629a93 0x160c2d889e7036d))) (q (q (w 0x89452349e78c96 0x82c2b081b70bd6 0x1c440ce848b041a 0x211435380650d62) (w 0x30433d88370e32 0x1d2c2ed81711912 0x82e3d2807108ae 0x31c378814f1101)) (q (w 0xa6c0b48cf7197e 0x15863a589e7034e 0x1d3a33dc503101d 0x175c32585310aae) (w 0x44408980e901ba 0x16b44e9829f0ee6 0x279e2c382569103 0x333a60fc465183d))))) (q (q (q (q (w 0x322665d8d3f1a0a 0xc7c27483670ab5 0xbcc0b9804f010a 0x151c2a08c22810b) (w 0x6dc2d8827282e7 0x2ce44568937052a 0xd9e27c821f0952 0x16c614a8a291329)) (q (w 0x14cc456830b0991 0x13cc69b85b102a6 0x1dcc1b388150a82 0x341460f849d04fe) (w 0xb72185c43d071a 0xb7613f8833117e 0xd9e23f855114a1 0x1caa419c46d168d))) (q (q (w 0x2d4397873d1592 0x335c46f85bb196a 0x96c4ab88df0182 0x22b6203822b1992) (w 0x255e16985030639 0x185c0af8aef0305 0x30406a80c504ae 0x1e4440d8284932b)) (q (w 0xa1645687ff1052 0x28d2456c0b50e51 0xa146a185fd1a92 0x3ec0e58d289453) (w 0x339464580f70bae 0x87c13f87730b5a 0x334c13f8aab0112 0x2b261428d431452)))) (q (q (q (w 0x4c08a806711a5 0x10c457b83a9001a 0x163c1ff8b1f01ee 0x16b456484ab0a16) (w 0x2241d583bf07d2 0x28a4669827f1556 0x19e1428d43043e 0x332c2fd81ef1101)) (q (w 0x9fc2d68c890532 0x54c0ab877311c6 0x334c13f8aab00ce 0x22651482851a86) (w 0x3de1bf83f91a21 0x64e23f82a10325 0x27820f7c0811a61 0xfa62fe8a3509ee))) (q (q (w 0x12a427b855109b9 0x350c1f4806687f3 0x19e14280890ffe 0x101c033825b1261) (w 0xa1605a872a8113 0x350c03381171315 0x4421f4c08919a6 0xa5460f80871996)) (q (w 0x55c298874f022e 0x9fc4638acb0bb2 0x10f464987a9034e 0x1dcc0338cd30176) (w 0x305a203c3e90112 0xc2c4f380770a62 0x1dcc665829502ea 0x1f2c0db811704fe)))))) (q (q (q (q (q (w 0x3d407c80d901b6 0x8143b983bf022e 0x54c0ab827f087a 0xeac669827f1556) (w 0x1e442ff882907d2 0x350c0448067080e 0x1de175836680cf 0x3252044cc3300cd)) (q (w 0x1e8a044c0890bfa 0x82c3d2807109de 0x224033825d0176 0x19c2848ca91946) (w 0xc2e68380668113 0x33dc30881b91341 0x2d9406080c50522 0x273c3d18b5d0b56))) (q (q (w 0x1584388820b080a 0x1eb422b8cb904ba 0x1e943a5830b0bfa 0x2e405d80af0f2e) (w 0x19c28289910726 0x6741128d128373 0x6e4044420b849e 0x45c50a40899946)) (q (w 0x180c05d899107ce 0x87c55e40898112 0x22412f8c9717f2 0x17c15b408980ce) (w 0x288c3de823705a6 0xc2e05a873a8373 0x19621b3c0891a81 0x19a1f4c20103f2)))) (q (q (q (w 0x312411c440784b2 0x9fc16e816d0aa6 0x334c3b981b90442 0x6e440584ef102a) (w 0x1dcc1d58367080e 0x206c0338ced09da 0x33bc27340678112 0x5b61c18bd88113)) (q (w 0x17aa0dcc58b04a1 0x162c29f8257051a 0xb7c06084e709d2 0x2114431894b078a) (w 0x8944cd422188ae 0x5c4471824f0b16 0xd9e0f68cc485bb 0x25020a1c1a30285))) (q (q (w 0x8141cb41a394ce 0x1a4c1d08950872f 0x101e5b9825702f6 0x1a1c60d83ef0785) (w 0x3141e244dd8d0a 0x137634384dd07de 0xaa433681731189 0x1f5a0b9c4570556)) (q (w 0x1ef63f0856198fe 0x202c3ec8c050fed 0x23162d787b09103 0x130c0e585c916f1) (w 0x1726167891d12ee 0x1ef627b84a90f7a 0x2332463ccdf0915 0x17463848d38742))))) (q (q (q (q (w 0x25060bd82f3019a 0x21824a8c51f14b5 0x299a3ccc5ad0f32 0xd74611498b8c32) (w 0xf841c68a4086bb 0x1bde48086f69337 0x11bc480c0810221 0x12a427c891c942b)) (q (w 0x4441b1809c9447 0xe7c1db4a298102 0x290627f8a94946b 0x5c412e8bf511c1) (w 0x13fc12e853691c3 0x10b421f874e94b7 0x2b260f081b6957b 0x1f02565c6031481))) (q (q (w 0x8044124af788ee 0x72c0e28198963f 0x13a442889d096f3 0x20ec2f2828d0a7e) (w 0x211422b82210af2 0x10f4399422190c6 0x34342724851886a 0x27460b8812f035e)) (q (w 0x311a1b3c3670d55 0x1aae2c3858d0f8e 0xab2083c107012d 0x29823e3c2a7163e) (w 0x29862d685ff08e2 0x2125ecc6170f8d 0x21628080cd00be 0xa34275858b049d)))) (q (q (q (w 0x1dac41d82df0a7e 0x211443183c50792 0x21464288a609077 0x14da530c2c9183d) (w 0x2fe63eb8bf589fa 0x13f44bb4c0580ce 0x305e2218d1e92ef 0x1ee260dc5fd12ed)) (q (w 0xf845e74c3387c2 0x30ce21a8c33179f 0x23341de87b510bd 0x30cc3ff47b58886) (w 0x168457e8c66988f 0x218c57085830b0e 0x222570c5a1108a 0xeec61a85010722))) (q (q (w 0x110c2e887b10696 0x2dc02a8bd88113 0x311c3f045d1815a 0x13ec0444afd80ce) (w 0x115c0b88ae10442 0x48c52a4089908a 0x1a9c3888d17022a 0xddc34384dd0ef2)) (q (w 0x122c3e3872106ea 0x1ac4243898d186e 0x1cfc22180890cda 0x133440d87c90ee6) (w 0x882044c17f08ae 0x2cc044412382e2 0xb4415b408995fa 0x30414086f689bb)))))))))) (q (q (q (q (q (w 0x1756570883b0baa 0x317c1dd82d11995 0x17540bb8c170b0a 0x1dcc221845710c6) (w 0x1f1c49f80d68bab 0x2dc33686310ba2 0x1e442ea883b815a 0x2cc39f881b0f92)) (q (w 0x1f8457e808904c2 0x21438d408980ce 0x3145ec408587c2 0x2122eac0ad016e) (w 0xf0a042c50113a2 0x21249fc2b10566 0x28741dd40858bb6 0xbcc2c4889093a3))) (q (q (w 0xf84280871b119a 0x176c0428608943b 0x33447a40858112 0x1c6c379817b11eb) (w 0x9843b98a5587c2 0x2242ed8609010a 0xd72042c0670fc2 0x35c1e4876b00aa)) (q (w 0x21604287a88113 0x26b21aec0c51699 0x26b622185af073e 0x1e1e28391000d) (w 0x238627f88e11529 0x232a52dca5b0109 0x1c740ce820b03e6 0x1ac406b898d00a2)))) (q (q (q (w 0x30422b866d0c62 0x5c447087d70442 0x296c3ab825d1596 0x82e04284ff00ce) (w 0x180c1f18bb90f71 0x1bbc01c8c2294b7 0xef41c882d1078e 0x11741f288cd11a6)) (q (w 0x2cc39b8443099a 0x1c05b80ad14b6 0x296c05987370886 0x4e43fb4007908a) (w 0x234e27684f70316 0x1ef444084f518a1 0x19c449c87bd91a6 0x21403380d50baa))) (q (q (w 0x1e1c10287fb0f6e 0x19142e887bc9103 0x81444080070cda 0x296c3db87fb0f0e) (w 0x1e105808500ce 0x17443dec2050d69 0x2dc04486390cea 0xac44318acd015a)) (q (w 0x22642284570792 0xe441f288cd0e56 0x115c05984cd078a 0x2e9c20345d1908a) (w 0xacc4a544078e56 0x4cc4ca42b38562 0x19c414788251272 0x185c10285d502e6))))) (q (q (q (q (w 0xacc05680c5016e 0x8841208245080e 0x174427e83e50a6e 0x2cc4228863159a) (w 0xcd415c440788ae 0xb4416483a1073e 0xc841db82eb05e6 0x174627e83e5063e)) (q (w 0x139c50f812b0575 0xbc18085890742 0xf942e883b7077a 0x10141ba830189fa) (w 0x1ac42e8c4870916 0x82c0428457080e 0x19c2b04007800e 0x24e40998182880f))) (q (q (w 0x185c0b98671104a 0x22406280d50baa 0x20ec27e822102be 0x2dc2668205080e) (w 0x1e0c3ee87af015a 0x82c042800700ce 0x2266978c02800f 0xe8417e8c5d0575)) (q (w 0xedc18082d10b12 0x1f7a06ac4fd077a 0x81406a8173880a 0x1d2c43b8a5f0efa) (w 0x1e6c52d879f08ae 0x2c2c156420b80ce 0x1c105808485fb 0x17fc3bd8a54800f)))) (q (q (q (w 0x1cdc2ff8c32810b 0x214619420b8e86 0x1c3bd8a1d04c2 0xf845e787b4810b) (w 0x21604285ff0886 0x110c3cc8d33182d 0x2143ff44078b5a 0x21600380b30416)) (q (w 0x1d5c3f288510fad 0x2cc0038067010a 0x82e0038828810b 0xeea2b0c0b30e7d) (w 0x9542c6817b09ba 0x320c221895504a2 0x2de429d44dd853e 0xb245d58279174a))) (q (q (w 0xeec4668c2705fe 0xc3428084430b5a 0xc3622183bb119a 0x34aa29dc2c90775) (w 0x154c039825704f2 0xbcc15c874f0be2 0xe7c4488b9d09ca 0xc342c685890742)) (w 0x101c22181710a02 0x738ee6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,378344154771636230),(3,1139537711398379607),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,4482939947130961613721524744781852),(18,1333122667527872517),(21,7674638256168252850309),(35,113260906021007),(45,19948751844240868136501252),(51,16979255381),(56,6235476935654773530676),(57,77078356169953622397100189),(59,140203236384913),(66,76473708716116331650015285),(68,5192923331760392104204857597206612),(74,7047484998006234005660),(81,10330555025432120459270),(95,14430150789),(100,8412683654553561759844),(106,9187519001182055604386),(111,9224371956933029240979),(113,119858781192347),(123,53332488470545),(126,7674638251220450508936),(128,1004423673720004748),(129,76472675441733133845897361),(130,563003285842878486),(131,67405289009711401925705864),(143,101166815166614),(144,9445881507354093748384),(145,124830151204885094699114583),(146,3547198),(147,9445746396616225054880),(160,14646949005897947717636),(161,6247229765882024544791083056513030),(172,810742502202318980),(173,1026915284316102788),(174,1026919682362613892),(178,1324083581899038726),(179,1324114368627269638),(181,8744801638765108428936),(182,1013430876934627488),(185,121502545199152),(190,1035923583082487942),(192,886398317425758372751909134373),(195,10920940922624901677063),(199,846776247694729353),(200,70427603671345663134802062),(201,140204511453359),(208,20605184100368234344513846969725632540),(209,129672347174268019105546306),(210,4649056922773817245740),(214,631425590922500337518872019068),(217,1062975421309026341),(218,14056914439506230026281),(219,102266259734690),(220,124807321944214),(222,1711543788650594349),(228,98967322140813),(235,108210667240147478123102255),(236,13208337187768711503919),(241,62870489056614781230874760),(247,932333093527847048),(248,1071953480082833553),(255,21475205137),(261,9372085536505122422871),(265,11879645328),(266,1148557009912176828),(267,104463671386151),(270,19949416080169151068422148),(272,124830151204883445431672919),(283,76473118411300978417803400),(308,1135011022027194523),(310,9187550532977523703905),(311,124258908332187),(312,21475729489),(313,75566202618122521378521275),(314,851279847053607069),(316,1139514621251829917),(322,92369446412328),(323,138551150149788),(325,38388006945228844958466096),(330,12819202210),(331,140200551784613),(332,9408654724793481052317),(337,14906410433264178561068),(340,572017632124321840),(345,1540300898059345987),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(354,1459212463857246212),(355,1459221259950268420),(366,77077581330115491655917730),(370,1468220762757849094),(371,807226369962101599172454383657),(381,1035945575865442438),(382,1819630179841818665),(384,1121523315573956816),(389,126454307012693),(402,15053020595190753755202),(404,923326993851793540),(406,932334193106534532),(408,986377388634980484),(409,197370861035621),(410,119860593524899),(414,14021056788617746849869),(418,9445872495206566863053),(430,153937466695687),(431,1657381843852976176),(435,1144041314314608809),(458,32039670540121858879045636),(459,2301993),(468,981902380739747986),(490,123709958054101),(500,224857241894961),(508,1148554809681158351),(510,9371954918370892693659),(511,117661972979867),(520,193520556744781),(548,1135030266232471708),(550,959375034069352613),(597,15436906723),(603,13134644787616005259300),(606,633901773859715322775500161237),(608,1153060607123431581),(622,77078356093382531180896406),(623,1715922041267961924),(646,38387896242240905932324934),(651,14093884496543895789647),(652,14295474323),(653,1387164214124494889),(654,210015244632123),(661,1878069770868924493),(662,1711436586065633325),(663,13429788191944442740780),(667,136904768659640),(668,138554371768524),(669,120960574963917),(670,138554371571884),(677,1013430876867526816),(678,7748194942240954539450896461873196),(679,7464832944337719897384996607475753),(684,131407076245678),(685,139654017433774),(688,16644276277),(703,15385052987364913618985),(704,9187307307807158878372),(728,67101729398244386383511697),(730,1148555906038276252),(732,1144052860663316666),(738,139102651064477),(739,139648446742581),(740,76473745614135025456554152),(744,12987629351206627582046),(750,67627414970435),(751,945892588104301574292467490895),(753,1026920227353051177),(756,140754603188431),(761,9445881521098660233422),(774,32038674249289998237229062),(775,3407920),(776,1787965337157812228),(777,990895282853224595),(778,1769972931565568044),(779,1823994134176776196),(780,1842008532686258180),(781,945855437886111891),(782,33249260523574189116170278),(783,14228357173),(784,990912327162527901),(785,3547445),(786,38388006954236044078727216),(787,16711868585),(788,3481873),(789,3547409),(790,25389877416327517323706372),(791,563017030140936221),(794,3449113),(796,3514649),(797,3547417),(798,108211847831768195333365839),(799,1139547610023649464),(800,3252519),(804,3375145),(805,76473782494107422701142173),(807,3547433),(808,1801471740275482642),(809,8560320698775009263749),(810,14352044320389790793794),(811,1819512527466643500),(812,1842030525603495980),(813,14499618272979467206722),(814,12876304794493026664514),(815,9298019301845659697308),(816,1616862093402497118),(818,2150190453584585897409895756611588),(819,119687567288493311217205314),(820,3350847),(821,4686036001307274756137),(827,3547457),(828,3252551),(829,1144051210187161700),(830,32040223973969267557703684),(831,3318085),(834,3318087),(835,14942340130748496445506),(837,1071984270167023791),(838,1878068121400131634),(839,14610298737421724516418),(840,80273342496875),(841,756685010740740136),(842,1026900988382969956),(844,32946955232168386186657838),(845,3449173),(847,3579091736498750930966),(849,3449175),(851,3514711),(853,77380587534779240031101107),(854,12950091770787864870978),(855,954843394345042004),(858,3221405704),(860,53332488618032),(861,1134987379439861884),(864,3416421),(865,3449189),(866,3481957),(869,208915598884965),(871,3449191),(872,3481959),(875,16913375373),(877,1144034165945630846),(881,33249445004553216239992870),(882,3481969),(883,963850593599782998),(885,1860053722890649650),(886,1035908187637710950),(887,1008886589873487968),(888,810728206269186100),(889,1139534415280120018),(890,657604719426961424),(891,127005942448278),(893,68727664902185),(894,76171514145718916993065096),(899,1031445275444158597),(900,1134986279256465449),(906,4422080338314117699579800034803847),(909,1139534415078375558),(915,140204444491960),(920,8412544059460740776073),(930,136901949825159),(932,1121518367436087446),(934,125908847091925),(935,136354073264332),(937,10957852425724613115940),(938,124809670992077),(940,9408960992110882447510),(942,1612358492500041798),(944,114861087508177387602452557),(946,37783433336941040001228877),(948,9408979025201559150754),(949,115465033918161135642271766),(951,68726255165481),(952,8389361709),(954,68010194880083211127767208),(956,136348636086288),(960,8818579617206003564698),(967,14430150751),(972,1153061709319733421),(979,1657384043480219689),(984,9445872513899271258316),(988,9445872501804441993429),(990,2751643656),(992,981897982156111924),(993,1711436585126060123),(994,1035926878865449012),(995,222122824687722),(997,136349240836228),(999,1337628469936914480),(1001,3984965147611575386129),(1007,53332622934064),(1015,123323420671528301392281666),(1022,1842020080779714564),(1028,208915598770235),(1033,2150175605558518084890695901233196),(1038,945894393560854487196821405758),(1040,1720444885033345118),(1042,1819524075560099884),(1046,12618036870511105556559),(1047,2892073),(1048,104465954152598),(1049,9445881507353825239200),(1050,1720444885033271343),(1051,1540282755446382614),(1052,13208337187768711651407),(1054,463924093772226582),(1055,3023205),(1056,423386198426435592),(1057,9408812373322977894598),(1058,3383639),(1059,3416445),(1060,563009333559525456),(1061,4612235516962065334364),(1062,4612235513113774637133),(1063,131401304367238),(1065,1720444884832018494),(1066,15385147574503235821645),(1067,1153061708313116883),(1068,2810137),(1069,1013432525396541492),(1070,138003475005653),(1071,9445872506202152960213),(1072,1153061709319864540),(1073,3383679),(1074,3137917),(1075,123709488226454),(1076,118761551708293),(1077,1720550988039798831),(1078,3121521),(1079,37783433363966486458892368),(1080,1148557009912430812),(1081,8707854093673433104436),(1082,13208364209916567396422),(1083,119309091897396),(1084,140754200232105),(1085,3121473),(1086,21475172369),(1087,1148557009912299708),(1089,4686036005155297280092),(1090,1148557009912398040),(1091,272378244514564324466885181462),(1092,140200081932438),(1093,140200082030742),(1094,3416405),(1095,1062975421309026473),(1096,1044962122311188649),(1097,3514721),(1098,2892097),(1099,53332622835760),(1100,20737146928),(1101,1040450275608510614),(1102,116010826244260),(1103,1013428677710069965),(1104,1116972981131706408),(1105,122060287959175),(1106,140202229817479),(1107,16711950505),(1108,3137857),(1109,572025879065829414),(1110,10940022869),(1111,120960776315085),(1112,7464798320405253933122178593194032),(1113,572015983528230960),(1114,3023207),(1115,136903694680233),(1116,959375034605666356),(1117,226505905651792),(1118,262470492037476332793191841836),(1119,103366442524819),(1120,968383332164452484),(1121,77380587539282836839481501),(1122,9445872501804106473676),(1123,4058752123909970722864),(1124,7674638256169058181253),(1125,21476401200),(1126,1139529467276443805),(1127,1035944471051493460),(1128,12617973941),(1130,105015844151461),(1131,3416373),(1132,118761685926023),(1133,118761551708365),(1134,1071984270166769833),(1135,139100570427549),(1136,136904701190294),(1137,140200551743650),(1138,25703202864),(1139,14765711573),(1140,1148557009912398008),(1141,972895730301034646),(1142,13577299093589848334373),(1143,122060287959250),(1144,3383655),(1145,1720444883154198590),(1146,116010826121351),(1147,1139534415481462938),(1148,2891838),(1149,1062975419496824969),(1150,1040432680804884615),(1151,572025879065509936),(1152,8191286718314249896081),(1153,3121509),(1154,136353871487108),(1155,1711437685778554909),(1156,13208364209916567248966),(1157,118761551667357),(1158,2621481),(1159,53198639728292136364343429),(1160,208922041360506),(1161,4686036011753105244222),(1162,9482765988852080984242),(1163,1747442840008957956),(1164,628941247698974383220416757902),(1165,37782953658532082238308398),(1166,1044961022799683748),(1167,9371909852130196578344),(1168,136904768684213),(1169,136904768659637),(1170,8191187626477661372558),(1171,15532901661179784798246),(1172,3137879),(1173,13208620918393929523270),(1174,1153061709319880926),(1175,1468220762757849127),(1176,139104932864184),(1177,9298203974172413624516),(1178,76171071437359852419358856),(1179,1139514621721690274),(1180,3449129),(1181,4612163455519736479785),(1182,13134545706772720951337),(1183,188022797295683),(1184,15503335559),(1185,76170886956420413016080517),(1186,1130533264211607716),(1187,114861087508179586827198500),(1188,12349513892),(1189,12618144956902162448454),(1190,139102919516317),(1191,137454121820307),(1192,77380587539282838315892845),(1193,222655534047238),(1195,9187509991782569017477),(1196,137454121795771),(1197,563017030140936284),(1198,17114521813),(1199,13208422760010325221414),(1200,10920927384338698674214),(1201,9408965508355497230498),(1202,226505905651804),(1203,188572754493532),(1204,3579091739247999860806),(1205,4686035998007800537158),(1206,38387896264764402096791593),(1207,15237582619218283315238),(1208,153934379532305),(1209,17114833121),(1210,1153058409375523029),(1211,140754200355029),(1212,15385147574503101579341),(1213,1148555905367113890),(1214,2891817),(1215,68727664902206),(1216,68727664902192),(1217,1148557008301703358),(1218,124825649627337670324174870),(1219,208915598884909),(1220,120411020517526),(1221,262472608100405034158728986628),(1222,193520556818449),(1223,1711436586065633372),(1224,12080873557),(1225,1010270297069634516180458315824),(1227,126035128849273411945013284),(1228,136901815607460),(1229,1153045214430666897),(1230,16711590052),(1231,98967321485352),(1232,1783483730447679532),(1233,114861087508179586827198532),(1234,68726725247024),(1235,4058770142156972343376),(1236,3984965147614998298672),(1237,140754603163743),(1238,1139532766214004893),(1239,1148538865957093533),(1240,1333121018595975206),(1241,101167217918125),(1242,9224227824150620029085),(1243,136901949825174),(1244,9298203974172413362340),(1245,16711589925),(1246,1135032458745290793),(1247,76171513929517546301522005),(1248,6789217068525882196125),(1249,1720444884832018526),(1250,1153058409308160169),(1251,3407913),(1252,3481897),(1253,19931512840),(1254,138550545711189),(1255,7748497031952146794153034841309236),(1256,103371275103817705248571414),(1257,140204511707358),(1258,1012738319093439253098075930628),(1259,15369691349),(1260,16711647413),(1261,138553834414213),(1262,140754200338657),(1263,8301953676907440742550),(1264,140754200363189),(1265,9445881522747927412910),(1266,4685909894469455069254),(1267,138001461330070),(1268,1044961022799618212),(1269,139652204838965),(1270,120960776314949),(1271,38388006954236043609112624),(1272,14130701413602044977190),(1273,1153058408905744568),(1274,1121523316177813670),(1275,127008694296791),(1276,118761685827731),(1277,140754603163873),(1278,136904567357624),(1279,136904567431352),(1280,7342632901535245418628),(1281,139654017376430),(1282,33249445004553216240173104),(1283,1044961021927252132),(1284,136904701567160),(1285,136904701649080),(1286,69521019982594984262156422),(1287,4058770141607484588068),(1288,13208422760010325221446),(1289,9445746396616225038496),(1290,8301967182756507205777),(1291,77379554476576516559077533),(1292,1121523316177961144),(1293,1040435979876712623),(1295,1044962122310688903),(1296,1022420481855627428),(1297,127008962683044),(1298,1067447680156934276),(1299,9408852906269715513494),(1300,62568921720526574835605640),(1301,9150521906049991196817),(1302,1135011021691650204),(1303,1031425481885761669),(1304,1153061709118161007),(1305,131403989008559),(1306,120960977666261),(1307,101167217893526),(1308,572013783833624624),(1309,13208364209916567396390),(1310,8560329700476370092167),(1311,9408852906269715611798),(1312,140754200354985),(1313,945894395663963468229256208478),(1314,13577375654783514107952),(1315,101167016493119),(1316,9408668239440653861014),(1317,1139540462862303355),(1318,7969930302377627287687),(1319,208915733127260),(1320,1071978770998018193),(1321,8744783632612264771741),(1323,4685936921015491215398),(1324,136354877743145),(1326,9445881505701738938530),(1327,16711876777),(1328,1117016417613029573),(1329,10921224649951651635236),(1330,138001260150965),(1331,15053020599039849799746),(1332,13577299091390624038989),(1333,1130522268155822230),(1334,3547177),(1335,139654017433777),(1336,130568674459802366024081456),(1337,202317321011248),(1338,1148557009174143198),(1339,140754200232117),(1340,118209647976595),(1341,1148536666665402575),(1342,1139529467276443853),(1343,572010485097603134),(1344,136354743525417),(1345,1585336894333083733),(1346,1153061709319692478),(1347,1139531116745236690),(1348,3547184),(1349,10921215660898096906281),(1350,193520556802125),(1351,968383331761438748),(1352,136354408882380),(1353,9335169512766306951378),(1354,140754200363177),(1355,188022327394323),(1356,108208011408953200889102437),(1357,1585335794821406800),(1358,25503432811),(1359,208915733127269),(1360,229256563826780),(1361,972895730905170070),(1362,208915598639163),(1363,136354207555668),(1364,1531292599292960835),(1365,12617949348),(1366,127008492937429),(1367,136904567357609),(1368,122060220833942),(1369,9445872513899271258321),(1370,1603340298196131876),(1371,14899929301),(1372,940942028867007175288410570820),(1373,12416524340),(1374,1139547059999383758),(1375,1837514832556367876),(1376,940932357460450251106844975108),(1377,1135029716073300092),(1378,13134568226422474448964),(1379,13134550210374026240036),(1380,860289795288826018),(1383,1071984270167023831),(1384,1026940575633997924),(1385,21475876923),(1386,108312969494662),(1387,1148557008368713906),(1388,77078319285482020820205758),(1389,10920940921525859852293),(1390,127008023158934),(1391,14094897809208564785231),(1393,118210252128422),(1394,972895727079120967),(1395,1720444884026376251),(1396,10920940892388331913233),(1397,8043748802220791185540),(1398,12064648055249806393410),(1399,1819512527466668073),(1400,981902380337037398),(1401,69827176415294),(1402,1589840494832894014),(1403,9408843893572164288564),(1404,4612154448320549060676),(1405,1540282755446358035),(1407,7261652348774667755357265938145318),(1408,572025878663118940),(1409,122408425186410819356295234),(1410,119688342092277903713206338),(1411,1004420928631717972),(1412,136903963369685),(1414,140202162454706),(1415,140202162454709),(1416,3837138962656239206408),(1417,13577366645385034596400),(1418,9408965499558397796542),(1419,1585335794821480533),(1420,1585335794821480477),(1421,6789212564924643917876),(1422,6087911990265022586897),(1423,1819524075560099889),(1424,1661881595122647120),(1425,77077802650529023699435670),(1426,1044953874564259973),(1427,120960574963911),(1428,3121200),(1429,118761685926095),(1430,8560262142083242008711),(1431,1044953874766020741),(1432,70126110225840185393381574),(1433,27649359920),(1434,1148554809278390456),(1435,8412544059460740776068),(1436,127005539819670),(1437,9445881522747927675086),(1438,972890232742617221),(1439,25502392427),(1440,1720444885033402462),(1441,1148557009911980194),(1442,127005942497455),(1443,9445746397715736682656),(1444,71335183677961894102368301),(1445,38388006927213896558936144),(1447,1153061709319823535),(1448,1035950524204638342),(1449,127008090284179),(1450,1139534415280120004),(1451,633901773896644844117984641221),(1452,14021128846213060010052),(1453,9335047913923944972316),(1454,3579091739247999860758),(1455,7342560826347343609896),(1456,1657384043480358929),(1457,486445940870971409),(1458,1720444883556876350),(1459,202866405638224),(1460,4058752123909836505136),(1461,118761685311583),(1462,4612172463818771496996),(1463,4612122919274464075798),(1464,1121526065091354820),(1465,92369111253032),(1466,972895731307823254),(1467,1148538315932745878),(1469,1121523316177813639),(1470,8486358059002610696360),(1471,1121527164602982497),(1472,1153058409308528824),(1473,9187523510828929777860),(1474,462804790350093481308189430282135533568004),(1475,1720497661725851751),(1476,136904768676024),(1477,136904567349432),(1478,1031445275444158674),(1479,1031448024491663570),(1480,1603340847884836900),(1481,1126026915805282482),(1482,202868284932197),(1483,120960776315013),(1484,8302034753247350751377),(1485,8302034753247350358161),(1487,125908578640082),(1488,70126147096801536703266948),(1489,8560329700476840345736),(1490,9335178530960543547549),(1491,1139529467276009605),(1492,13134550210372281212969),(1494,1148557009912316094),(1495,140754200355032),(1496,9482775003198496850098),(1497,1148554809748234456),(1498,140754200338648),(1499,2924865),(1500,1153058409308528856),(1501,1013428677710028996),(1502,1121518367436087431),(1503,130307430326444),(1504,140754200363223),(1505,33249445004552116728627268),(1506,9445881507354093748381),(1507,1153045214430691535),(1508,77078245408419437501218966),(1509,139102651064525),(1510,8302034753247350726816),(1511,125909182677205),(1512,120960776315027),(1513,1148557009912447198),(1514,125908578640019),(1515,127008962322565),(1517,8302034751047790600349),(1518,138554371571901),(1519,1121523315305283753),(1520,140754200223928),(1521,1657385142991847465),(1522,8560329700476370673800),(1523,1040432680335081607),(1524,1071984270166999175),(1525,999919528296767638),(1526,8560329682881567031432),(1527,140199679279254),(1528,1148557009912266936),(1529,140200082030758),(1530,136904701550776),(1531,15369412777),(1532,9187519003378930417748),(1533,1139510223473770653),(1534,1117016417478754461),(1535,8523224517305122979973),(1536,7969952820925654245509),(1537,981901280825409620),(1538,76473745609628674230583383),(1539,4686036004055785652309),(1540,71335183677961894102401192),(1541,127008962560169),(1542,4686036005155297280085),(1543,959366236768223379),(1544,123709689569415),(1545,9445881522748464136354),(1546,77380587633858430155210914),(1547,77380587633854580723564701),(1548,16040902799),(1549,1148557009912389845),(1550,1720444884026613847),(1551,136354543165644),(1552,14093884498193163231319),(1554,2576128491667288936085707345477676),(1555,125908847075538),(1556,8744801644812892143752),(1557,8560320698774741164228),(1558,136904768684201),(1559,25568985136),(1560,9408965503957450621078),(1561,140754468741333),(1562,124809335447748),(1563,193520556818509),(1564,1121527164602867925),(1565,8412679160296561352741),(1566,14093884489946423287870),(1567,1008926177124515936),(1568,262474421489161483201370275844),(1569,122060287959187),(1570,8560118009301034123397),(1573,1067474069577007261),(1574,9187334327205899813014),(1575,8744770122914773704864),(1577,32040297760945562395926534),(1578,1720444885033345086),(1579,137454121795765),(1580,4686036001307274756144),(1581,8449437547607555620996),(1582,1044962122311188615),(1584,227056332455986),(1585,10920940892388331929617),(1586,1657384043480211527),(1588,15385134050510213890067),(1589,8191327264456402321558),(1590,104465954152614),(1591,1720444882952634415),(1592,7305658333200229924999),(1593,122060287959238),(1594,97318457409577),(1595,1711436585126027349),(1596,33551491928950896100589612),(1597,15089914065744040411177),(1598,77078245372382394145046678),(1599,139104932913377),(1600,71335072983970160288530573),(1601,12752191651),(1602,1044953874766004295),(1603,104465954029703),(1605,77078356079875580388180125),(1606,1135030815786934396),(1607,1144038015041675390),(1608,1035947774888738918),(1612,1914090322020597808),(1613,981897982156013608),(1614,9445872513898734297293),(1615,7231862353554427674757),(1616,14020912673430140526628),(1617,123157382692949),(1618,13134550211474074664996),(1619,9445872513899338105005),(1621,1062975419295539364),(1622,140200082030615),(1623,15237474528977861886031),(1624,1932095923027591238),(1625,21475344431),(1627,13577272069241694453807),(1629,140204377366732),(1630,1040435979876712617),(1631,104465954054279),(1632,224855832674310),(1633,1720444883556876379),(1635,1657394489109315631),(1637,16644235396),(1638,9371990951566763212966),(1640,13208440781555660283974),(1641,16644276309),(1642,1148545463832322223),(1643,123155772080213),(1644,1715941285405974590),(1645,76170886956403917052772485),(1646,2150175607069896720337864199553028),(1648,3023169),(1649,1013431426018943123),(1651,1148554259522642124),(1652,119860459266183),(1653,9335065932723052249140),(1654,761166618121920597),(1656,70126184012817578937352326),(1657,129757741392005),(1658,1117016417277452494),(1660,123151745458229),(1661,138548599619708),(1662,8523427187534893187208),(1663,2535563671855448907461402672087084),(1664,1121522215793655977),(1665,193520556802065),(1666,1139536613564719249),(1668,1044936280432255139),(1669,8523413694878959665321),(1671,13577299091390355341329),(1674,140204511576175),(1676,1139547060267884750),(1677,3022896),(1678,495453140125728785),(1680,1022594087723367805723343511634),(1681,1153061709319626942),(1682,140754200355041),(1683,1076464776895651990),(1686,1044961022799421573),(1690,9445746396616225063069),(1692,9408843893572164190248),(1693,9445854487951862136872),(1694,1148515773259628679),(1698,12349513878),(1699,1139547610023633080),(1701,15975632526148068778020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e408a87d30e41 0x202c540851f14a6 0x2d1413c864b174a 0x332c16883bb0b1a) (w 0x1dcc22185ad09ba 0x1cc13080730f22 0x1ce042820b0ac2 0x1f82042c2090559)) (q (w 0x352039c06700e6 0x2cc3a1844307ca 0x35600380730ef6 0x82e2a8847f17a5) (w 0x3560398c1b01a9 0x82c13c82150111 0x17f42d68757169e 0x19c06a87e50e66))) (q (q (w 0x1ce03980b3000e 0x10fc3e040898f52 0x306c3d640d5885a 0x1c039879b0112) (w 0xbc04b408980ce 0xe641e240338066 0x40a13cc45b0417 0x82438b4103822a)) (q (w 0x1ec04b430d840a 0x13764f6857e880f 0x85e28d821712c1 0xa2eac8990a35) (w 0xe7c1da47738436 0x163412747b5885a 0x4241fe81109077 0x163a1fec07f1452)))) (q (q (q (w 0x4b40978335073e 0x1ec41a583bc90a3 0x13aa430c5ad10c2 0x5e62aa817905ee) (w 0xbde1f083830935 0x13ae1f083890935 0x12f61f184350979 0x123219ac3350575)) (q (w 0x7d415545558832 0x307434341f58522 0x270c2bc8d209103 0x15561bd85549133) (w 0x1092469c4431915 0x1dcc2bf44258cba 0x7f445e451b8a36 0xb8443a41fd83ee))) (q (q (w 0x177c24547738a86 0xf1a2efc863108a 0x25563fe86190736 0x326a4b0c1fb0559) (w 0x13224cac38b070a 0x102c53349ed8b12 0x307250ec48b090e 0xe145f24a298a82)) (q (w 0x2dc056861894a7 0x141c167831a94ab 0x8de283823694b7 0x109244cc8631131) (w 0x141c48e4acb8166 0x2b8600882ba959b 0x162c0dc818d04ad 0x2c2e2c68c2695fb))))) (q (q (q (q (w 0xc5a4d7c39f135d 0x95a5a6c321008a 0xb8c1e44b4f819a 0xe6c57d4b79818a) (w 0x46e08d8b9a95f7 0x26125cdcc411309 0x50a4c2c0c505c6 0x119464841438432)) (q (w 0x2ba61038ae8973b 0x31b25a7c17b169d 0x132212cc17104b2 0x21025d5c15705b6) (w 0x2f66062805505c6 0x1562307c57f0c1d 0x7ac2708c1b86d6 0x17e42c289e707a6))) (q (q (w 0x1bec40f44e18bee 0x1bee28a850f0bfa 0x1e343488a2f0bc5 0x29243a282590196) (w 0x87c3b689b311c6 0x1fb412d8b350ff6 0x5c00d801c9493 0x236c23983cf0022)) (q (w 0x1d641ce83d9076e 0x2ec05987dd0e92 0xe741ec8868803b 0x34c34880bb0fba) (w 0x29243d2801d0196 0x2eca3acc8230fda 0x1d6440d4a4987ba 0x17bc4bb47599022)))) (q (q (q (w 0x178a556caad1872 0x16fa611c25b1716 0x4e455a86c50e02 0x28fa61cc5150a1e) (w 0x211c2df4c4781a2 0x3146313878c9893 0x2fc440f8981040a 0x145628a850f07b2)) (q (w 0x145462fc0bb0fb9 0x2c3c3d245159046 0x208c3f6881b0a2a 0x4400d86908a2b) (w 0x90c00e4c67802e 0x96c3d284ab15ae 0x7461c881e803b 0x25d42768503100e))) (q (q (w 0x1bec05d87dd073a 0x97412d878d0f4a 0x1fb441184cd1036 0x1e3200ec5150eb2) (w 0x13b453982050a12 0xa3422785ea8487 0x219a28ac25518d6 0x1a4237dc7ed01a2)) (q (w 0xe745de83b905a2 0x1d74408475987ba 0x1be447882df05de 0x208e1ee8c73153a) (w 0x27fc12d80bb0f49 0x1d643ee8823100e 0x7440d83dd1886 0x10e463347598fda)))))) (q (q (q (q (q (w 0x327463344398852 0xf2a411c5850746 0x126c2cb88230606 0x10e440d83dd0c06) (w 0x11ac3f686fb0eb2 0x34412844398fda 0x308c62846fb851a 0x1d663fd881b0fda)) (q (w 0x16743ae88b50485 0xb7c1ef8b8b100e 0x2812121c2ef1022 0x9743c6820509e6) (w 0x144c288850f0486 0x90e177881105be 0x1f72287c39d18bd 0x236434880bb10d2))) (q (q (w 0xf7c12189f90a1e 0x10e43ac87a51036 0x138a00ec7ed003a 0x1484603424389fa) (w 0x143e53384888873 0x19ba288c427076d 0x15f41e145139542 0x15ba1abc83906ae)) (q (w 0x2cea348c52109ea 0x2e3c55947598bfe 0x2faa411c4290b5e 0x10a424f88f701f6) (w 0x1f841cf882281f7 0x19c07d87f09047 0x3ee214849b1046 0x2aca411cce10ae1)))) (q (q (q (w 0x3ec2d7842913ba 0x95a07dc4290936 0x19c3ce404d809a 0xba41e544298f36) (w 0x23de3608ac48b5f 0x16be23383db0b5d 0x310c4bacb2f0575 0xe0c17485af1146)) (q (w 0x2d1a451c46707b6 0x300a4fcc3db08ce 0xf2a539caf100ce 0x2a862638a9d8b12) (w 0x17aa559c46101f5 0x26ba578c4590a8e 0xb3c65549af885e 0x34c06582b6968f))) (q (q (w 0x8601080d6977b 0x301e0de8aa51341 0x18224c1c4691305 0x17662ec85d70b5a) (w 0x308e25484f709c5 0x1b0436781810965 0x1504145870b0e1a 0x60629084a71042)) (q (w 0xf2a070c0e10511 0x14ba61cc2b90576 0x29a2297c6590db2 0x1dbc3f146d986f6) (w 0x314627b84c694d3 0x27ea62fc20511fd 0x20941544c678c02 0x97427f8bec98d7))))) (q (q (q (q (w 0xbe017893498db 0x3226095812f09cd 0x278a645c75b05de 0x1ab422f49e38bfa) (w 0x1ab62348a7488bf 0x12bc1de84050b85 0xba455144af857e 0x2f3621d8bcc94eb)) (q (w 0x4441b683711645 0x284e2198a129647 0x27a20c0c4f10301 0x131429e812f0252) (w 0x4ac0968ae293d3 0x6a44f44c93851a 0x1d2a4f4c12f0252 0x4b405d88ad17f6))) (q (q (w 0x2bb417248ad8252 0x1352576c76d0ea2 0x1f2a497c4d7125e 0x2fee00a8019001e) (w 0x84264ac50313d1 0x8460cd8d0900ca 0x1d5c0338bc10dcd 0x248c3574bc1923a)) (q (w 0x5400c800f00ce 0x6a4108492397f6 0x8460d7812b0252 0x325e27e80891915) (w 0x5400780191781 0x2f06281812f0252 0x1424108c25d0421 0x1db43a8893b0e8e)))) (q (q (q (w 0x2fec64a86950eee 0x1d4600a800f0032 0x8240cc80650de9 0x54007801903e6) (w 0x1d1c284812b0252 0x322a0cccbfb040a 0x2fec27e8c971246 0x6bc14f89e29247)) (q (w 0x2bb2645c92317f6 0x135426b837b007e 0x15042bb8c3d0ae6 0x1dec4798af110a6) (w 0x1d4449186ed1916 0x1b94336886311e2 0x640cc82ab0ce6 0x2142576c015001e))) (q (q (w 0x233403780810b0a 0x14408a809f013a 0xf9437a83750e52 0x347446380b30d6a) (w 0x1d6c03384570d5e 0x1bc41078c930a82 0x96c12e80c10ef6 0xa34641825713c6)) (q (w 0x66449186ed15da 0x4b400c81a90ea2 0x6bc0958015001e 0x13b4108409f97f6) (w 0x27a2096cbfb013e 0x13d43b387631246 0x64096869309e6 0x27c2768015001e))))))) (q (q (q (q (q (q (w 0x13945d98a02813f 0x1a42096c4f713ea 0x1a4c10286cb10da 0x1ddc2d18c8909fe) (w 0x1804301877b1406 0x6404f875f035e 0x349429f8015001e 0x27c3af812d0d2a)) (q (w 0x64095812f035e 0x1d7c1f38015001e 0x13f42724199813e 0x4be097812b0332) (w 0x15042d18b950add 0x1d7a0ccc52109de 0x16043a341a98e4e 0x1dec0cc81f3040a))) (q (q (w 0x4ac094825b0352 0x6409786ed013e 0x4a63bb8015001e 0x1834431828d15cd) (w 0xfc37c825d1906 0x21d436581d30402 0x15042d188ab0332 0x1bb4277876d0666)) (q (w 0x643b78747025e 0x1d5a01fc015001e 0x2cd44f9875b19da 0x13bc12e86010eda) (w 0xfc3bd812f0dda 0x1dbc3a3809f0ebe 0x1bc400c8015001e 0x3c00c87770252)))) (q (q (q (w 0x32543b1403f802a 0x2f043dc403f807e 0x1d7c01f860307c6 0x22b401f409f813e) (w 0x2fba01fc09f0eae 0xfc3e5409f81a2 0x3e00a8019001e 0x16f200ac38d0a95)) (q (w 0x87c56b403f8a4e 0x4ae05d86ae8253 0xae406883df079d 0x1f1a097c00f0576) (w 0x1f2a0d4c3770d0e 0x2e430b412f825e 0x246c2de41af815e 0x138c0f5855a83a7))) (q (q (w 0xf641dc420f89ce 0x1a3c33c892e8423 0x1bd603680f08b03 0x1f2a394c5031265) (w 0xadc1dc475187ca 0x4ac3a8800f0576 0x13f45d885988257 0x26ec5c847518486)) (q (w 0x29942dc87510dda 0x16844c786ff0d86 0x148412d821f0b1e 0xaf43a787290d2a) (w 0xcc415d82b9056e 0x1bc40078329065a 0xed2376c5bb0256 0x1c9c2dc475187ca))))) (q (q (q (q (w 0x18045e2475794ca 0x1bc412d87568ecf 0x3c19885bb0256 0x1abc2098c3f18ae) (w 0xaec15b82bd0ea2 0x3c194832d0662 0x1bb4202812b0de2 0x245453b46ed8f96)) (q (w 0x1d3c1f28751043e 0xaf437686bb14e6 0xcc409782bb056e 0x1bc40078329065a) (w 0x15e41e3412b8256 0xc5c61589328653 0x129c0ec81d68663 0x766008812a83af))) (q (q (w 0x1bb61c48c110036 0x4861f386010241 0x132a3abc05d080d 0x203c16783211516) (w 0x24e42e1851f0a42 0x24343378671108e 0x1e541f3820509e6 0x144e289890c8edb)) (q (w 0xbac40c876d0cf6 0x109c2198c8f0db6 0x243233dc795080a 0x1db62e186db90f6) (w 0x1dee27e82eb1661 0x214646b88471941 0x12f61f184bd0f71 0x16141a58b570b2d)))) (q (q (q (w 0x1ee61db83bd10be 0x217e3d683e513d5 0x1f941f2825f116d 0x2fd2436c8290f5a) (w 0xc62455c829046a 0xe343ba844d0cf6 0x62c57480510e4a 0x243410286711272)) (q (w 0xf8c6a3882b09e6 0x181a33dc7950262 0x19ec22683bd0b9a 0xf940e382350466) (w 0x71e41488ab1032 0x8d40e383e50b35 0x272c0c541c79052 0x113620b848c8467))) (q (q (w 0x21b40e389d91051 0x5720e3c7e50f5a 0x5722cdc035097e 0xf8c1de8bcf006a) (w 0x20ac42889c68cf7 0x1e5409885c70886 0x166c1de45c7880a 0x1dd601a83bc8b37)) (q (w 0x166c436c2cf1741 0x166e3ba815d076e 0x20a41f2822b0b8e 0x21b64368b9e8b8f) (w 0x1c04117857b0d95 0x2e4436486c50c46 0xe7410848ab8a42 0x8ac42f8a5e8423)))))) (q (q (q (q (q (w 0x1f9441481c70b8e 0x138c1b783ca838f 0xdac1b783d08b8f 0x1104217801090bf) (w 0x22de1d083b8915b 0xf141e3835f05cd 0x3cc13480f885cf 0x9a62308bea81f3)) (q (w 0xeda48ac4a918a1 0x16242634923885e 0xf941678503173e 0xff40ef8c709377) (w 0x311a1fec07b1232 0x18044fd83dd0b0a 0x2bbc33387de9233 0x211c55287a5035e))) (q (q (w 0x1e5c20980af0c22 0xcf41a088489397 0xe4c1ae83af1396 0x211c44680b90f3a) (w 0x1af431d83df0826 0x112a19ec6b30f52 0x2c02225c327065e 0xba400849cb88ae)) (q (w 0x2944ba49e995d6 0x217c2e383650092 0x2dfc25489f5041e 0x1dea024c2ef07be) (w 0x90c107832706ca 0x171e52f877c8487 0x1d2c02487a109ea 0x25d63d483df09da)))) (q (q (q (w 0x25d43d184f30b8d 0x165c44286030f3e 0x13b421487a907be 0xd8c1a387c092eb) (w 0x81446349f387e6 0xb5616a8bba94cb 0x1d72539c54719fd 0x3544304a8b8666)) (q (w 0x21dc3d585fd1a46 0x352430c29f0756 0x2bda56bc5fd0bd2 0x14c44718bad1a46) (w 0x218456b88730f32 0x1eac2fe85db0e96 0x217c07f84a08f33 0x10a414f8a8481ff))) (q (q (w 0x1e663d585fd0f32 0xf4442982df1421 0x19b422788f110c6 0x330a429c2ab0552) (w 0x1a0c33c865b160a 0x14bc2818b488cb7 0x24bc25284a70f42 0xdec1bb851f0cb6)) (q (w 0x218c3728be30ade 0x1e5c336867311e2 0x5fc4ba80670f4a 0x1eb43d583ab040a) (w 0x23ac12b452f8f32 0x135c26a815f05be 0xa4429782ac8cf3 0x1e8c3e28853051e))))) (q (q (q (q (w 0x8144ba83df0f5a 0xeac214879901a2 0x1624121452f8f56 0x13f4177889b0092) (w 0xf7c3a580d10a5e 0x1eac1d584290f32 0x104431e85808093 0x124313877c8a5f)) (q (w 0x1263d583ab0852 0xf4467583030935 0x165c23580d110ce 0xf7c024879f0c06) (w 0x1263d583ab0852 0x1eac181c6030979 0x19b225ec0490f36 0x95c0af890d12de))) (q (q (w 0xaa414684f30d56 0x113c0b9c173040a 0x115c0b94581840a 0x1eac2c087490f3a) (w 0x1eb402488770f36 0x1c620b9c2050f32 0x347416f83751802 0x4ac22b888714ca)) (q (w 0x34406680c70f3a 0x33c22c0c4f30182 0x189e00582d100c2 0x279c4e1815f13e1) (w 0x28d43e046ab8b42 0xc8417682c901aa 0x189c378805d063e 0x299468e83750e32)))) (q (q (q (w 0x1e8c27987ad0f8a 0x27a41e740d58f3e 0xe745e58ab108ea 0x1aac4a780d4879f) (w 0x1e7422b82a9051a 0x16040b98593079e 0x12ac25384bd0f3e 0x1e6c3d5874b0f42)) (q (w 0x1eb43e2804910ee 0x1df427982050f32 0x16245cf40d58f46 0x1eac06a85030b92) (w 0x35602488770f36 0x1e740b9c0d1079d 0x1eb43a580d5000e 0x1eac024879b10ee))) (q (q (w 0xddc44040078f32 0x14942b9870f104a 0x1b8c36f86d10a46 0x115c4b78a571476) (w 0x95206ac4a70a82 0x28e42a0828d0b02 0x1e8425380d502be 0x814279859d0a06)) (q (w 0x1df443b87a50f2e 0x1eb422b8bf50f46 0x1c6a3879f0f32 0x1e024879b0f56) (w 0x1c3ce874b02e5 0x12443b879b0f56 0x1e024887714be 0x1f02024c41f0ed9)))))))) (q (q (q (q (q (q (q (w 0xf9c1ce889f0b5e 0x12a4451820e81ab 0x1bc21e7c2ef09fa 0x34c0658491165e) (w 0x16242cb889b0796 0xbbc06a83cf0486 0xf9c3a584fd13ee 0x5542c984c481ab)) (q (w 0xbd414a8c39141a 0xf444ef87c10b12 0x2a2438943cf879a 0x8143d180071042) (w 0xfac1e7441f8efa 0x310c0688bdb0942 0x149c1ba87a108be 0x15cc348835f0a3e))) (q (q (w 0x1d2c38786e50ade 0x1c24187a50f2e 0x13cc3e283dd077e 0x107c3be82050f46) (w 0x2f344ef43cf822e 0x45c14680d107a2 0x12f41e78c54897b 0xf3e3d183dd000e)) (q (w 0x149c22f840f149d 0x211c372856f06be 0x1cb4156866f0ce6 0x120c3d28797079e) (w 0x13cc3e283bf000e 0x107c3be82050f46 0x131c1a5802e86bf 0x1e82017c14f098a)))) (q (q (q (w 0x211c431898f139e 0x1c2d186b30d62 0x107e2778ac4879f 0x27743d0445f8a42) (w 0x4ec3a98ada897b 0x16061038c628277 0x218c2c9c65b125d 0x3743e045af91e2)) (q (w 0xfee1fd858e8c4f 0x1f0232dc14f1599 0x1e042fd46ab8706 0x1d2642b88428dc7) (w 0x1aaa3a9c3850f81 0x26443cd46ab868e 0x1aae35584270856 0x1e7a3c0c3290b81))) (q (q (w 0xd843a446ab8d56 0x23e4246474986ca 0xfd42fb828d080a 0x1e66355837513e6) (w 0x2faa421c3df0f51 0x27cc421885381a2 0x115c1e784889087 0x10141ba88430f3a)) (q (w 0x1ea43cc87ad0d56 0x12261a38753079f 0x1d4e1ec839d0795 0x140c3d0852116c1) (w 0x165c27684890e32 0x101424686b70dca 0x1ea400386ab06ea 0xf3c22383ab10ee))))) (q (q (q (q (w 0x1aac24185bb068e 0xb721e7c7a9000e 0x1eb40ce8489837e 0x1d2c091817117da) (w 0x306408a810e8247 0x1eb44e9829f071e 0x275419288550b46 0x2bc09187a3105a)) (q (w 0xfdc1d7877d004e 0xcf419783eb07ea 0x21dc22384490726 0x16542c883e50622) (w 0xd1c4f987a50f2e 0x22341e784830b76 0x123435888450d66 0x1c3558375080a))) (q (q (w 0x24343be41238f52 0x1af433b812314be 0x1aac1ba8405091a 0x225404241238f52) (w 0x1624394433d9a06 0xe3e1f28b9f059e 0xcbc1b08753088d 0xf7c42943cf868e)) (q (w 0x48c3ce83cf0f82 0x1c2dd86ab0906 0x48e1a389f30f52 0x150447888631039) (w 0xfd6013867c879f 0x2f2c16789e9062d 0xfd41d743f787ae 0x111e5eb812a87eb)))) (q (q (q (w 0x92e2c6824b07a5 0x16ec224c0070f51 0x165658187c68b23 0x1d620d4c1a90915) (w 0x2a0c29746ab88d2 0x1d6642f8a508a5f 0xe5605c8395075d 0xfd61c9845107e9)) (q (w 0xeee16783a10775 0x15b23ccc8f70dc1 0x169c45e47c1916a 0x4340408626903b) (w 0x1ec04d410d8222 0x189e2d985f28137 0x17dc60a81ed1259 0x1014473482d8b5a))) (q (q (w 0x1b0442389a29087 0x21860f6855a90ab 0x150427787990add 0xb445de8adc8f33) (w 0xd561aa835690e7 0x2b221abc4570bbd 0x1d5a2efc2650382 0x32041a847578716)) (q (w 0x221e05987349103 0x24ac57148958f3a 0xf341e8858d05be 0x8c162489f81a2) (w 0xb5c03583509147 0xb5e1798c5c80d7 0x914471886109c9 0x218610f82730472)))))) (q (q (q (q (q (w 0x87c11c82490c35 0x1a2c0f682568c37 0x994430468b82ee 0x12a4273825706d6) (w 0x16140d58019043e 0x218605283a50742 0x87c13282450471 0x9dc11a89b884cb)) (q (w 0x6ac25482731062 0x2941d283a10b0a 0x99443084e484e7 0x3332132c4a904e6) (w 0x87c132858f12f6 0x6ac0d880190952 0x163c137826b0c36 0x99610f84a904ca))) (q (q (w 0x54c26281cd0479 0x6dc063868a839b 0x12a400c8265039a 0x12a416b4265843e) (w 0x1abc03386e684d7 0x12a4696826504d6 0x9ce69682b884df 0x24cc26282d715a9)) (q (w 0x163c1d4832b0a7a 0x99410f84a912f6 0x12a40e6426f84de 0xcb4107461b843e) (w 0x994254826b0572 0x12a4696861b04de 0x139c025827284df 0x12a413781770d16)))) (q (q (q (w 0x9be0078265043e 0x9ce2638653056d 0x138c0bd82b902ae 0x3c13284a909ca) (w 0x55c095432d84de 0x734471427384e6 0x12c34582571406 0x12a4139817b09ce)) (q (w 0x9bc0078265043e 0xbe462e41cd865a 0x131413b853c84df 0xadc56a82d9047a) (w 0x55c09742778952 0x186c0db8277098e 0x87c2738c8902ee 0x12a40e6826f04ca))) (q (q (w 0x13220bbc1cd05de 0x5da0e6c15705b2 0x1e40f1417789f2 0x54c13e823c84cb) (w 0x16e4197855a84ef 0x1e0c0338784856f 0xbe6179812a85b3 0xcb63f080670fe1)) (q (w 0x186e50181b10b71 0x982329c60114ed 0x1abe12b8255043e 0x218621384331935) (w 0x202a45ac22511a9 0xd3449948d58ede 0xcac24048e78986 0xd743084481864e))))) (q (q (q (q (w 0x20b247bc0b111d7 0x7e465b48f98bfe 0x10cc3a7492b980e 0x11ac1ea492d884e) (w 0x25d608c8a1487ab 0x52275c43309d5 0x11e43a440158232 0x268e23f8b228e93)) (q (w 0x16c22cdc3e50b35 0x12a409645b1822a 0x1dee193877a825b 0x146a0d0c33b0341) (w 0x312c07c451b91ae 0x89c22340f98dae 0x26e600788e2888f 0x1ff410e8c610649))) (q (q (w 0x28b210ec0c50186 0x11a447c49cf834e 0x1fa403387d891f3 0x6c42ac896293e3) (w 0x168c4c749f38356 0x13e416984c693ef 0x1d5e0378756941b 0x1d9e21b83e30ecd)) (q (w 0x10f40938b9d093d 0x1f6c40a860307c6 0x3242093c7eb00ce 0x124c07d8a158706) (w 0xf8c3018345024e 0x1fac03387db102a 0xf8c21e86031a6a 0x1fac03387db102a)))) (q (q (q (w 0x12721a2c46b024f 0x10f408b894d142a 0x11846484493824e 0x119e093849308ce) (w 0x119c1a281171799 0xd141ed8126868b 0xfe19f803e824f 0x53c16d8c35098d)) (q (w 0x119e4538792868b 0xc041db839f1919 0x96c6a2430187c6 0x28562798a448927) (w 0x1ca4006832b0751 0x3628185891742 0x267439880350631 0x2cbc281825b043e))) (q (q (w 0x1d0421b8b96806b 0x1eac4e680b30fc6 0x5fc01a83a987ce 0x8ca01ac3e708ce) (w 0xea44ce84670262 0xe34391870900b2 0x33ec23384f3006a 0x232c10b40358182)) (q (w 0x1b2433b864f0c46 0x81440682bf127a 0x1d0421b8bcf077a 0x1eac4e680b30fc6) (w 0x124c10bc46707ce 0x96c5054035806a 0x1d0421b83008e13 0x1eac4e680b30fc6))))))) (q (q (q (q (q (q (w 0x2f4435d43018e12 0x1f8c0258741086e 0x27341d482170166 0x205c01a83e70f56) (w 0x352c12742178602 0x203443a82950daa 0x27fc09882050a82 0x87c4ce89b31056)) (q (w 0xb7c10b865304b6 0xc0440b84f3006a 0xd63bb846707ce 0x85e06e842b0805) (w 0xc061cf8427171d 0xd5a1d4c0ad1881 0x100e318863b0d7a 0x19f2233c035104d))) (q (q (w 0x104205ec0bd0672 0x273235dc88d0d66 0x1ca63c989bd02ee 0x1e4c39484f3102d) (w 0x16cc06e86e28e53 0x1c8c08a890e8dc7 0x276402880590512 0x77c0f4815f1622)) (q (w 0x30467d81a70362 0xa7c4458b7d049e 0x87c12d882b0f26 0x1ca42668731800e) (w 0x209c05d8793040a 0x232c27e88169197 0x13f441348cb904e 0x2a0c3438c6a921f)))) (q (q (q (w 0x1494463837b06ee 0x1b7c281856f101a 0x205c2a088990d62 0x207c003825b121e) (w 0x81439488270f9a 0x232c40084570f26 0x2732465c0bb08ce 0x209c2ed860713c2)) (q (w 0x26fa465c4671196 0x96c10f8777168a 0x1ca43988827000e 0x232c3c98205104e) (w 0x1ca411589cc8e53 0x6b606081ac8e53 0x1c12f81710339 0x2ec03884ed104e))) (q (q (w 0x2fb2398c81f0e52 0x13b43988259052e 0x2714303881f00e2 0x2ec394800704be) (w 0x237214bc467104e 0xa5c18382590be2 0x27143038bdf09da 0x1c12f881f00e2)) (q (w 0x119c41387290176 0x27cc193893484b3 0x2d7467d844f19e6 0x1d0420a81ad0372) (w 0x9d42ef81c10512 0x181c37e85831442 0x119c40083930eee 0x97c0cf819b03be))))) (q (q (q (q (w 0x205c277880d029a 0x13b4413800704b2 0x207c39480bb00e2 0x209c4f08006833f) (w 0x1ca405d807109da 0x17c62d41ad903e 0x20340d6819f00c6 0x1c412c881709de)) (q (w 0x2ec003825f103e 0x1a3a0cfc8270e52 0x5ac26141ad86ee 0x199c50e416b8596) (w 0x18b430886190383 0xa2610f825284b3 0x148411d813116d9 0xd0419c8848852f))) (q (q (w 0x67c1c986bb075e 0xd063cd879d0852 0x1adc3728691058d 0x199c155848703b6) (w 0x1844340865715de 0x6f41ae8cc1035e 0x1e5c3d286770c76 0x2e405783af0682)) (q (w 0x1e6c0cf8aa50726 0xfd2163c79d0852 0xaac45e81db0d22 0xd7431c8675037a) (w 0x199c343861115de 0x1ba458b845508a2 0x1e9455282c70d7a 0x2e405783410f2e)))) (q (q (q (w 0x1e6c3ce8429033e 0xd7466e8b16837b 0x1c14381863b1126 0x1e9405780b9037a) (w 0x1e74214819f0f2e 0xc920dec3410f36 0x115422881db9982 0x18ec359835d162e)) (q (w 0xd040de869d111a 0x1e943cd8429033e 0x11320dec79d0f2e 0x1154228832514ce) (w 0xe345cc42c78fde 0x140c5038b8e8683 0x19bc42386cb0f42 0x297c3be867b121a))) (q (q (w 0x16443d585a307c2 0x14841c787a08853 0x10a420284330eda 0x16443d58bb30f5a) (w 0xf843d48a5f0efa 0x14b46128b408853 0xa3c423897910c6 0x189437086df0522)) (q (w 0xe4c2d184f50d22 0xa3c6178808889b 0x13f453184e488cf 0x1a44252853f0f52) (w 0x1b0c37287a30966 0x1bfc38081990c9e 0x13d44c381350e0a 0x245a2c8c5a30a42)))))) (q (q (q (q (q (w 0x20fc25846258caa 0x1d4429f82bf0d22 0x5ec2c484a509d2 0x2f4437882f305ae) (w 0x13d41f28b9709fa 0x1124202879b0a42 0x13a63d487a3040a 0x1db233dc2f31659)) (q (w 0x13a6224852109d2 0x1e744b68a730899 0x12743d680d5089e 0x13d43cb87a50242) (w 0x101410284490a42 0x211c5ac469d87ce 0x1aee27a86c10892 0x6f237ec4fd1705))) (q (q (w 0x1ef2394c3ab0826 0xde61bc83250ffa 0x1644233869d13ed 0x338c09087ad0b46) (w 0xde438c80610de2 0xc841798051022e 0x1e7c1f3877b062e 0xb0c37e879d0e52)) (q (w 0x1e5c3d286bb057e 0x13f41d58205095a 0x1d842908c7706ea 0x13d43608449108e) (w 0x7fc15187ac8587 0x1a5c08b83810242 0x10743cf86870caa 0x1e942028413081a)))) (q (q (q (w 0x1a441ac866f0f2e 0x12439682c30dc2 0x1e8c3d484e90a42 0x6ba0ffc2050892) (w 0xe4c34482e7018a 0x331c3ce86590cae 0x1eb406a859108ce 0x148427a87970f4a)) (q (w 0x1ea427482050892 0x13f41f38bb30f46 0x2a72151c7a30f52 0x9b41ef82ef089e) (w 0xa8c3cf81bd162e 0x1b84348853f03fe 0xb0c32386a10d66 0x112429080490e5a))) (q (q (w 0x13a427e83ab040a 0x1ba20dec7a30f52 0x8140de857514da 0x6f6224852109ea) (w 0x16942d3821d0789 0x24ea0ffc8450af2 0x87622487970f4a 0x195c45e867f1581)) (q (w 0x211c151c8090672 0x135a161c2ad0cde 0x15d2173c54502c2 0x1e5c3d282c31a36) (w 0x1dcc10284490a42 0x6f4253879d05ce 0x2edc48642c389ea 0xb0c09a84b306b3))))) (q (q (q (q (w 0x1eb410e879f1232 0x6f425382050276 0x87627a84490a42 0x1f0c1ad803f0d0d) (w 0x31640c081b5104a 0x168c2c8875d0f8a 0x133429087970f4a 0xfe1028449037a)) (q (w 0x15141514181843a 0x1e9c34881350a86 0x1b0442386df1722 0x148427a86cd11e2) (w 0x81409d8181040a 0x6f427a8521094e 0x4ee3d287970892 0x2b120c0c93b0f3d))) (q (q (w 0x148427a813b06b2 0x1e7a09dc449037a 0xf7c1f388770e52 0x5fc09d8260836b) (w 0x1e64199803e8277 0x8140de84490a42 0x4ec39387a8807f 0x1e6a01fc03f0f5a)) (q (w 0x60209dc4131086 0x11243cb87a5007e 0x140c0c0c7a1007f 0x8760ba81b6837b) (w 0x1e843d184f70851 0x1df401f820511fe 0xa8e1f1800714be 0xb0e3be803f0979)))) (q (q (q (w 0x1eb41acc60110f2 0x1e8a151c3e30546 0x1eb4003820511fe 0x313a1adc3e706b2) (w 0xf0c604853d089e 0x27d409682df034e 0x216c08643798952 0x4c438c89150596)) (q (w 0x9140c4818500b2 0x24e41bc815f0492 0x5fc00385bb0d46 0x45c4ff850307ce) (w 0xa9633882a48703 0xfc3d0838106b5 0x81415283931322 0x308a1adc2a30f36))) (q (q (w 0x44408689df109e 0x43608b83e7179a 0x11bc1e182df041d 0x9141c0c10d089e) (w 0x12a41bc82d70492 0x1a8c1ad84f30f46 0xd644c88117054a 0x1e841f3850313fe)) (q (w 0x16ec0bf803f040a 0xa8c3cd8393000e 0xa8c453877c8547 0x1df40da80068547) (w 0x312437041b5914e 0x117422d891b0ade 0x6bc41242a58b46 0xa2c286852905c6))))))))) (q (q (q (q (q (q (q (q (w 0x10a43cd8393054a 0xa4414787c50a06 0x1c3cb87a50b46 0xfc3d082050546) (w 0x229c3be87a309e6 0xd6630089dc854b 0xfc3d082a50f5a 0x2202152c8a70efa)) (q (w 0x147c248848f0596 0x9242de810d13be 0x151c61184e519fe 0xb5c3cb87a50a7e) (w 0xfc3d084f70952 0x1c2d189870efa 0x117467f81d2821b 0x261c0868c1d1682))) (q (q (w 0x1e5c3d286ff0e1a 0xa3c14885a31772 0x1eb4214879b1322 0x1c0da8a191766) (w 0x1e8415284f7051a 0xa8c453877d007e 0xde41248380821b 0x264408b810d0d46)) (q (w 0x10a416b879b0726 0x12a4003828d0b76 0xa9427b8bb31432 0x229c3be803f0f42) (w 0x21e2086c2a3036a 0x6d6086879d07ba 0xb0a0e9c46b06bd 0x74c3ce41b5836a)))) (q (q (q (w 0x6d430087ad021a 0x74c1ee8a5e83a7 0x1804086879d01aa 0x162419840d5836a) (w 0x4ec003410d8796 0x1e7a09dc0d50f3e 0x113c09d80d512b6 0x11f400387ad0b46)) (q (w 0xb4c62186f0836b 0x1df4178803f0f42 0x6020e9c1b514be 0x74c1e88bbd05a6) (w 0x6d452f877d0e96 0x1d2c42989e88303 0x1df401f87a1021a 0x16ec0da818114be))) (q (q (w 0x20bc57441d3800e 0x1e6c0988a9b0547 0x48c1a4874d0996 0xdfc01f87a1000e) (w 0x2d8a152c0d50f3e 0xc8401688fb0a3e 0x74c5928719054a 0x310c37887a309e6)) (q (w 0x1e8408682f105de 0x1e7c00385bb007e 0x6d43be813b01aa 0x1df40de818114be) (w 0x166c503413b94be 0xb448e41818ea2 0xc841dc85891742 0xfc3d081810246))))) (q (q (q (q (w 0x4ec394879b02fe 0x6f406a879f000e 0x48c45c879a8247 0x1e7c0038729007e) (w 0xfe2e3813b01aa 0x48e0fd8b290a59 0xd5a09dc8a903e9 0x6d633686751126)) (q (w 0x25a20dec41b0d71 0x30320e9c4510732 0xa9622b896b09a2 0x7fc017852b0f41) (w 0x194411386eb0de2 0x2c6c65f81b9154a 0xa7c423800904ba 0x1ac405c80af0182))) (q (q (w 0x1e5c58b8b5d0d66 0x14241c984130b76 0xb8417182a50f5a 0x1ca43be8071099e) (w 0x21dc06a879f000e 0x1e9401f83df0f3a 0xdec29388488013 0x11440ed841303ff)) (q (w 0x1e5c17182e10012 0x21dc1ef879d0f4a 0x1c06a879f007e 0x1ac420883f48013) (w 0x11543508845111a 0x89c01786f08587 0x97458d81b9197e 0xb0c1e380c1053e)))) (q (q (q (w 0x244b484ef0f42 0x104c2dd82a50f5a 0x1df403885090726 0x3543cf80070e52) (w 0xfc1ef879d10ee 0x51c5ff40098f4a 0x32fc06386f1005f 0xa7c0b888e105ba)) (q (w 0x1df4284874b04ba 0x1eb400487a30e52 0x21dc209839313ca 0x1c01f83df0f3a) (w 0x3032038c0d50f3e 0x93c2f887ad08ae 0x23742c5853f152a 0xb7c12e81711122))) (q (q (w 0x142400487a300e2 0x21dc3ce87290efa 0x3543cf803f07be 0x71447d4007800e) (w 0xb740a4819719fa 0x260b88c0b09f6 0x256201fc9e70bf5 0x182a038c1b712f6)) (q (w 0x57c01f40d58b5a 0xfe26a84d90a7e 0x51e1e480211881 0x2892003c0070f51) (w 0xcbc31341c5839e 0xae0f9802a839f 0x2a5a152c0270c49 0x1f8a161c00518a6)))))) (q (q (q (q (q (w 0x99c05442dd882a 0x2b440db8695073e 0x424040807f00f6 0x33434a42678ec6) (w 0x2b421a4c51905e3 0x99a1abc9af08fe 0x45403680690692 0x2b42075c06f01d6)) (q (w 0x322133c46508de 0x11d456840c9819e 0xa54075435b88f6 0xdca075c06d0ec6) (w 0x7b402780938126 0x5c08882f503ce 0x3d434a80dd019e 0x3ac03481150c26))) (q (q (w 0x33e037835b00fe 0x33c07680c90215 0x1a4037811506b6 0xd2408540c980fe) (w 0x1a41a440cf81da 0x116022809281db 0x11402783610139 0x4440f381ed03c2)) (q (w 0x1a5406e801701da 0x454067861301ea 0x1fc075806900de 0x7841a483fc808b) (w 0x1882027c069022a 0x10c0f84093885e 0x13c04e40918122 0xd5c064807f0122)))) (q (q (q (w 0x2b441b1836f04ce 0x1bc08a80eb0126 0x146434a4045808a 0xa52022c069008a) (w 0xd24084404f8ec6 0x1140db80db009e 0x204034806d0ec6 0x454075809315a2)) (q (w 0x26dc405404580de 0x2ec0038b5d0182 0x113c0368763052a 0x19c40684130726) (w 0x99c3fb835b0fd2 0x11602287d900de 0x37c11480ef1369 0x2b440db86950b6e))) (q (q (w 0x1d8c040807f00f6 0x114034806f00da 0x44406c82f0809f 0x1a408a804f021e) (w 0x1d8c0368295008a 0x13e05d8006808b 0xd9a048c1150ead 0x260b8824f0012)) (q (w 0x270a049c8730639 0x16d400340c999a2 0x1fcc0cf87e2819f 0x37e23981ce81b7) (w 0x85a075c5a31225 0x10cc45740ed88ca 0x3d610d8c6881df 0x22f2077c3e101dd))))) (q (q (q (q (w 0x106c399410b9012 0x30dc21241e18826 0x7b641182ac83cf 0x2d4a0f8c3df01b5) (w 0x253c3ea421787be 0x13dc135421b9886 0xb6c1a68b708453 0x13dc25487071286)) (q (w 0xbbc169810c84cf 0x8a409582670faa 0x9b42f685ef0436 0x2ee430384f70952) (w 0x5dc00380bb0906 0x2dc40e58070821b 0x99c1698a0d001a 0x3354557800f0952))) (q (q (w 0x13dc2418bb90c0e 0x86e08683bf02ee 0x4ac05080b70c31 0x224c16b835d058e) (w 0x243433886750c6a 0x12a43d787dd0f06 0x5dc00380bb09ee 0x4ac17c8b7a84d7)) (q (w 0x43410d826b129e 0x12a413685ed155e 0x120c5dc860709ee 0x253c133812a821b) (w 0xb4c198421b8952 0x36c621812f05de 0x17bc08682290436 0x13dc254826d0bda)))) (q (q (q (w 0x4362418bb90c0e 0x4be2d983a71725 0x1c40ac80a51899 0x2dc448a853511c6) (w 0x3354097801b0596 0x5dc27b84a907f2 0x14f4604412f844e 0xdbc1b889248453)) (q (w 0x1a2c17f855b09ce 0x9b405280a7001a 0xf9411384f70952 0x181c5208b81021a) (w 0x8a2052c1770906 0x186c0d5820f064e 0x5dc052858f0b72 0x89c27b84a904da))) (q (q (w 0x29624186071482 0xcac10782ff1265 0x4ac09780a5065e 0x3c27b84a905ae) (w 0x29608683df021a 0x2ec4c085a30fc9 0x29c66a8070814f 0x147c0278783040a)) (q (w 0x3406d8b7102aa 0x2f5c1ef82d3141a 0x3c08680a507ca 0x5dc00384f70952) (w 0x13e1ef8ba2801b 0x13c038c0bb0fa9 0x2241698a0d005a 0x1c254800d09ee))))))) (q (q (q (q (q (q (w 0x22403840a582ee 0x4ac10b8177000e 0x13dc16b800d014a 0x2abc2e440a58952) (w 0x13dc25480a507ca 0xe945c9400d801a 0x12a41378ad5044e 0x17b430340a589ee)) (q (w 0xb5c1f289770436 0x2aca053c4f70952 0x13a086c60307ba 0x24540e58159005a) (w 0x13e27b817716e2 0x2b3a0aac1a70451 0x17b4501421789ee 0x302405281a714d6))) (q (q (w 0x5dc27b84a9098a 0x262461f40a59772 0x83c0d38a0284cf 0x99c3018bb30452) (w 0x2ee442f80a50696 0x13c068821707be 0x340bb84f70952 0x163c1ff8112809f)) (q (w 0x9141b783710436 0x156c15b8b7b0482 0x69c0d58a03025a 0x12a43018229014b) (w 0x2ee40bb84f71432 0x1f9c0448606825b 0x4b61a5812c8357 0x180c09680a51811)))) (q (q (q (w 0x28645dc84a90356 0x1f5a052c17709ee 0x221430080bb014e 0x5dc00384f7014a) (w 0x180c0aa40a59772 0xae409781ab1406 0x27d402582cb05a6 0x5dc25480a50492)) (q (w 0x28645dc84f7001e 0x12a46148932814b 0x72c0ac802d09ee 0x29e48a817716e2) (w 0x4b604486030fcd 0xe9c5c984010151 0xb4c17582b90036 0x924120800f0596))) (q (q (w 0x29427284e302f6 0x2ee450c812d014e 0x2960bb84f70952 0xf9c1f28ca30fad) (w 0x2002052c177014a 0x13c05240a7806a 0x19c3f3400d801a 0x2416b8446809f)) (q (w 0x13dc006825d001e 0x122463640098952 0x342c1b5830714de 0x13fc007889109ca) (w 0xaf2006c17104ba 0x6fc5f380a5818e 0x3c14a8171005e 0x292017c58b197a))))) (q (q (q (q (w 0x5c40178c4511fa 0x13fc616800d11c2 0x259c1e4400d84ba 0x18cc4238808805f) (w 0x81c3e78ae8814b 0x2e5c5e8812a8153 0x1a3c16188f6825b 0x102c20c88450c6a)) (q (w 0x1f7c3368671036a 0x23da097c457055a 0x1144425415595f6 0x48c45e417b8b4a) (w 0x113423385470a92 0x107429082050b46 0x6ae033819f081a 0x19ea0dfc76f000d))) (q (q (w 0x1c5c27e812d071a 0x2a7c3828677010a 0xf8c21b87670f2a 0x83e3b780bb0f06) (w 0x45c076816d002d 0xb5c2c185890eaa 0x10dc1f184fd025a 0x86e05d87d8842f)) (q (w 0x34004820f042e 0x83c3848006841f 0x85e059872a841f 0x1ce2114c0b3000d) (w 0x1c11482418ede 0x83c0068009042e 0x1cd2107c709000e 0xd2114c73300ce)))) (q (q (q (w 0x2762107c20f18fe 0x96c0078b4504ea 0x18bc3164245843e 0x2d7401088370af2) (w 0x211457d86bd0c76 0x286a133c4870d62 0x162416b426b853a 0x9be28c812a84db)) (q (w 0x10bc64d899517c9 0x1c5c02d8039025a 0xb1a15bc0510efe 0x14c33a86191126) (w 0x1cac48582b7010a 0x1e3405b80ad0166 0x14e05d87830efe 0xb1c156880907d1))) (q (q (w 0x188c449866f0e0a 0x35a15bc66311ae 0x2963fe8659014a 0x1acc42388090349) (w 0x7e410080a5058e 0xb1a052c2ad054e 0x18d444980d70ffa 0x14c05286710cea)) (q (w 0xf9430385db016e 0x2ec290878312ee 0x1e243c280730f26 0x34004878d0efe) (w 0x13f412d8007041e 0x186402a823280a7 0x20fc2a740a58ffa 0xc942468523158e)))))) (q (q (q (q (q (w 0x1744228845514ce 0x25f436e84f5099a 0x25dc30385db014a 0x814039881f01b6) (w 0x13d409c80ad016e 0xeda052c0070ede 0x110c1f2812d04da 0x2943f988950faa)) (q (w 0x1c05d84fd0ede 0x186416340a584b6 0x18d4449835d04db 0x203448686710cea) (w 0x29440387e900e6 0x96c00380ad016e 0x1dbc03987cc814b 0x29400387bb0f66))) (q (q (w 0x14c12d820f0012 0x2962218b0880a7 0x13f41ef82ef0485 0xf7c068889a8487) (w 0x2eba121c2430b12 0x14c2fe82b987be 0x90e02980090486 0x5ce1ec800f02e5)) (q (w 0x1e0a121c0530486 0x14a15ec0bb155a 0x29a43ec42c3955a 0x2415e82c30176) (w 0x14c12d8007001a 0xae402942bd8486 0x90c10782bd0c0e 0x1a121ca0900a7)))) (q (q (q (w 0xa3c2ea42b98bc6 0x1dbc3f942bd8432 0xb5e5fa821a8587 0x8ac3b7808901b5) (w 0x14c12182d717ea 0x2fd403842d78012 0xb5e16b824300a6 0x267a16dc05317e9)) (q (w 0xb5c16d87830456 0x10e43c942d7801a 0x1e545fa82d90f06 0xa1216dc789123e) (w 0xbd610f82f19382 0x9ac17a8bf50f05 0xb6e007821f05b6 0x1f7446f812f0451))) (q (q (w 0x1f9410280670f5e 0x13f44f0860700ce 0xb6c5fa85e3099a 0x1ebc49d412f800e) (w 0x1a4217ac7d90fba 0x11442fd853f03fa 0xf1c41b8c65089e 0x6dc0608263156a)) (q (w 0x351404a85b50262 0xebc160899d1366 0x1a6c36186e51552 0x1be437f8701108a) (w 0x148446882750b86 0x104c1c9821f09ea 0x7f605a8738812b 0x9ac04a823904ea))))) (q (q (q (q (w 0x2560cf800f043e 0xbd2131c41b0ed9 0x3c5a1809517ea 0x2fd406d409585b6) (w 0x178c0078b43012a 0xb5c00382db025e 0x3400480530486 0x211c4a34053841e)) (q (w 0x1cda04ac5210d82 0x2fd43eb8049048a 0x4be3fb85210f0e 0x1f9c0978c051001) (w 0x1e1c3fb81bf1412 0x19c50487e6825f 0x345fc812f1002 0x4be029820f0012))) (q (q (w 0x328c15f82110fad 0x81400384f50c1e 0x1dbc40080890fce 0x1e1c097825b000e) (w 0x3410780530fee 0x111460140098012 0x80c35a400d8862 0x88c11e405380b2)) (q (w 0x4be228820a8113 0x148436088471571 0xe741ec83b4837f 0x82e10488968407) (w 0x1f5a107c9870215 0xe7c491404f809e 0x215425780948423 0x28f2121c8470a42)))) (q (q (q (w 0x17f44164245943e 0x1fc150810e84d7 0xa6413a86f4821f 0xa62150c0d9021e) (w 0x3c608780f100da 0x2b820ecc01703b1 0xb5e1c483831822 0x2972008c0110669)) (q (w 0x1dd444e42db83a2 0x70c03c42f5876e 0x76203cc09d012e 0x70e21d8ce30856) (w 0x263a00dc01b03b1 0x76620e82c109be 0x1e12008c0170021 0xf7c3ea401787be))) (q (q (w 0x2bd424342c187ca 0x7c61f281f085f3 0xcbe21884450035 0xcc6216843f0035) (w 0x180409088330385 0x1d2407f433587ce 0x3fe23486ab0d5a 0x2a7a12fc25f000d)) (q (w 0xd2e410834990ca 0x15bc2ba833b18f1 0xd6e2d1898086af 0x15bc34281bb1049) (w 0x1b944978c551722 0x1c0441c88630d86 0x27dc43786f90dfe 0x14842a08333094e)))))))) (q (q (q (q (q (q (w 0x2be20ddc5a309de 0x3ea1afc4a709de 0x180c2cb40fb8c06 0x13ac17b801a86c3) (w 0x3ee301843501f6 0x21bc37c837b0b5d 0x150429084ef131e 0x164a1b3c5a3094e)) (q (w 0xd9c20b84850f82 0x13bc25388210a2e 0xd9e2a085210b46 0x283a1b7c2bf083d) (w 0xdc61008525027a 0x6c4f4847b0eb1 0x1e1c5d9879486f3 0x48441988608703))) (q (q (w 0xa6c0be41218c02 0x1a4c113825104a6 0x118464d43a796e6 0xf6c251849f0712) (w 0x2c2448f43e993f2 0x168c05d895b0f06 0xcac46243f58f2a 0x2423181ce8657)) (q (w 0xffe5da878887f3 0xd9e1b3886513ed 0x1ec2200c42d0655 0x11fc69c440d971a) (w 0x8e611c8006883b 0x2402214c47f18f9 0x16141dc442b88fe 0x149447684b28863)))) (q (q (q (w 0x15744c2878a8873 0x1e442de80090aca 0x211419483c9090a 0x10ee3198631108e) (w 0xf945cf81bf0f11 0x13643c182a50d9a 0x12141c8857d0726 0x1ff41bd83c913aa)) (q (w 0x6fe3bf878d14ce 0x157415588090525 0x136c2a285410ac6 0x1a9433b88470da2) (w 0x299c33486a90d42 0xa4c0df87908527 0x1e3401e803b000a 0x243c840058efe))) (q (q (w 0x1600281bf8f16 0x211442383290b7d 0x314156866d0cde 0xa4e01e85650ad6) (w 0x41421d800501ad 0x314000837705c6 0xb8c0df4001837e 0x414980d70876)) (q (w 0x5dc0034001818a 0xc843838b5e800b 0xb3c1da83a1062e 0x14341658c8482ef) (w 0xe0423285a31936 0x140c241849d02da 0xca61f387908527 0x1e244958141132d))))) (q (q (q (q (w 0x96c4908b8b09da 0x2ec004878b0f1a 0x19dc05c8771133e 0x1b9435988470d7a) (w 0xf7c209848d0d6e 0x78a0a0c7930f06 0xb34030803702a2 0x29e408a806f0d26)) (q (w 0xdfc38b8285114a 0xf7c3ca814106ea 0xffa0a0c783133e 0x5042ed860706ce) (w 0x243c5878d0efe 0x1e0c20983bf0906 0x1a0a0c79307be 0xe7446d4151852e))) (q (q (w 0x242a0a0c14107b2 0xb3639581e387ca 0x30424943c99632 0x211457d814687b3) (w 0xf2435e86b10c76 0xcdc1ec81050f1a 0x1e14004878b000e 0x15644e788d0828f)) (q (w 0x16d4153828d0bf6 0x247c19381e30012 0x1c3c98147089e 0x51e003825b0282) (w 0x106c0558c410f01 0x41419b878d0e56 0x1e143c980090f16 0xf6401081e30282)))) (q (q (q (w 0x19c442288470c6a 0x1c0a3866d0cde 0x51c05982cc828f 0x1ac40008a9a828f) (w 0x199c30883c7108a 0x2d7405c80af1882 0x1dfc4cf83d9020a 0x243c583370f1a)) (q (w 0x1e0c3c984130726 0x5060a08785028e 0x2a8a0a3c9b7000d 0x1d1c4c48c9b13d2) (w 0x5041ef81e381a2 0x11fc4e58794859b 0x88e1118006878f 0xb343c283c70f25))) (q (q (w 0x5041f98c9b080a 0x167425f8b36878f 0x16341de82f5113a 0xf94003825b076e) (w 0xc9405b87fc8793 0x11fc1fa8409082e 0xfd61a9878d0efe 0x186401c8b970d25)) (q (w 0x2b405b8417064a 0x1dfc1fa810516ba 0xfd61a9844f0f1a 0xffe2d2840912b5) (w 0xe7c1d083f51935 0xf241f283b70722 0x1e140a08793078e 0x30413343c7859a)))))) (q (q (q (q (q (w 0x25ac171825b1a8a 0x1e2c3bf841d0f2a 0x1c209844f0012 0x1e4c1e387830176) (w 0x99e16687850282 0x75c38082010215 0x19bc36686c5055a 0x13bc2908243158a)) (q (w 0x326c3c483530217 0xef410882bf059e 0x5043c6877f07ca 0x102420280090f16) (w 0x1e0c20d872b082e 0x17ea1e3c7930826 0xa6c519891f0b66 0x87c1ec82f116ba))) (q (q (w 0x1d1c1c9899f04b6 0x8443c142f18f0a 0xbc43c143c985e2 0xbc664d83c907ca) (w 0xa5c1d38a2f0f11 0x1e2c12d821f0e8a 0x247c4cf829f0012 0xe4c4cf83d916ba)) (q (w 0x1e4c16683c70f0a 0x5ec1528af8852f 0x1e24253852109de 0x1e2c3c6877f071e) (w 0x7fc3c183530012 0x99c0a082f1052e 0x1e4c1e382cd0f0a 0x96210bc2170283)))) (q (q (q (w 0x1dfc24685550002 0x605580b10f1a 0x149c2b3855f1735 0x19dc42382ad0b86) (w 0x435e86b30d62 0x2d408280b10156 0x1cac10b800707b2 0xb343c283c70282)) (q (w 0x243c587930f1a 0x5064ec80068003 0x3444c482d70799 0x101424e87851886) (w 0x2084527844f184a 0x19b43378863108e 0x260415685290a4e 0x168c3a3878d0efe))) (q (q (w 0x1e2c47f8291051e 0x99e13d8006842f 0x1a0a2c145000d 0x20c4003423b8476) (w 0x96e12d800684f7 0x1a11ec23d000d 0x52c003423f847e 0x63e0c780068297)) (q (w 0xa0a10fc21f000d 0x8c400342838456 0x5360a680068463 0x1a0a9c153000d) (w 0x8ac130415782ae 0x566115815884c3 0xa1a0aec22b02b9 0x8d400342878456))))) (q (q (q (w 0x9fe13f8006846b 0x1a13ec27d000d 0x351400342979332 0x9d613a800685e3) (w 0x1a1d3c99d000d 0x26cc00343c793c2 0xf6632f80068793 0x1a1fac937000d)) (q (w 0x28bc003443b946e 0x11265108006888f 0x1a226caab000d 0x1d1400344619382) (w 0x11be5a1800688c7 0x1a23ac769000d 0x303c003447b961e 0x124e1158ba08913))) (w 0x1a257cbf7000d 0x130400344bd9292 0x13061158990897f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135044006570106920),(1,378344154771636230),(2,15504023604),(3,1474612),(4,2040039),(6,9335047913376740253780),(7,163),(8,981900731069595794),(10,123709823836305),(11,1121515615501860904),(13,14631420108),(14,876630),(16,18790662149),(18,1333122667527872517),(21,7674566190327676313649),(23,3579091739247999762454),(25,7674732831760427630725),(26,138555177050236),(31,7261734054629726982670368962789446),(34,1026907036435193956),(35,113260906021007),(36,563009332753801245),(38,896320791397974151),(39,1139533865390080096),(41,2751643665),(45,19948751844240868136501252),(51,16979255381),(53,71334740884036637108084869),(56,117661971955765),(57,1139537711398051893),(59,140203236384913),(60,515044717463179285298995593348),(66,2621457),(68,103366241058963),(72,112710479126663),(73,574474001664461023261721116808),(74,1878069771070382116),(77,7674638256168252833927),(79,140202162405542),(81,10330555025432120459270),(82,1139547609352544413),(83,138555176222816),(84,3984965138265726550033),(94,262473514794787767779483754525),(95,14430150789),(100,115465624213968196417077318),(103,1148555906038071348),(106,1157565308813115616),(109,138552828133500),(111,1153061707776221399),(112,9298010288047657279635),(113,119858781192347),(117,572025879401316414),(118,1126023616599310493),(119,15101239501),(120,5172564151134810639861969459560593),(122,15385134050510213914643),(123,53332488470545),(124,9298226487219660783773),(125,9335174021314206433493),(126,7674638251220450508936),(127,633902378470203586279122854079),(128,1004423673720004748),(129,9335043388883439165585),(130,563003285842878486),(131,67405289009711401925705864),(133,294039358250642280695825531042155819728962),(134,1139547610023682263),(135,9408839372927153684625),(141,8302034753247350333585),(143,101166815166614),(144,631424683969822678662753026088),(145,563017030408970281),(146,3547198),(147,1139537164662710374),(148,1148557008368713909),(149,9798992004),(150,120960776315014),(151,1540284404982276118),(157,210564999929897),(160,16711647284),(161,762601289780520574314646487046),(162,95119098552372),(163,136901949571124),(165,92919806599220),(166,125905424130100),(168,55617155306169767685750836),(169,125905692565556),(170,983027764680769056539849072669),(171,125905155432500),(172,774711505958502453),(173,1026915284316102788),(174,1026913085091250229),(178,1324083581899038726),(179,1324114368627269638),(181,8560320698774472671368),(182,1013430876934627488),(185,139104932782293),(187,574473397349129672137108684840),(188,1040455772629491847),(189,4612172460519632625751),(190,1035923583082487942),(192,616564265711256720180036141224),(195,10920940922624901677063),(199,846774597823045684),(200,70427603671345663134802062),(201,140204511453359),(204,572025879065829424),(207,138546787311701),(208,2515281262251981731508037960089628),(209,129672347174268019105546306),(210,4649056922773817245740),(212,7140200500497836552014317555908674),(213,314468810239367562986642751529),(214,119687567288490562035482690),(215,222656809418758),(217,1062975421309026341),(218,1445725305884565583),(219,102266259734690),(220,124807321944214),(221,38388006936221095813677142),(222,563003285104361501),(223,11275124776),(224,8276203673190378826876190141726749),(225,123709890871453),(226,130302598029444),(227,139649050722388),(228,98967322140813),(230,8707894651364148945029),(231,1153061707776245979),(233,436899747497435206),(235,13209309965838315200559),(236,4612235513112969232461),(237,32039855016569795229794310),(240,954848891298914397),(241,972895730703597608),(243,479138177808791629520348145696749822427164),(246,60480387940400),(247,932333093527847048),(248,138555176984700),(250,175930383654953),(254,125354795368533),(255,68725987049549),(257,1121517267924459716),(261,53332622835729),(263,63140865403073974915611321311773081646),(264,120411020501149),(265,11879645328),(266,1148557009912176828),(267,4665511347145755704476082001805352),(269,125358553464885),(270,837764099899408519),(271,1466420),(272,124830151204883445431672919),(273,12013690932),(276,1139528367697264668),(280,101716839407668),(281,3837138962656104988680),(282,103916265316404),(283,9335083926778918805640),(284,103366442500148),(285,101167016476724),(286,103366039732276),(287,103366442385460),(288,8412417927876459175964),(289,15385557452099655893093),(290,8560329705974465691783),(293,999917328065257639),(300,479135186863234665203041524270774616113156),(301,16711622708),(303,136901614182452),(304,136351858360373),(305,563009333559107613),(306,4219246329085584953432720050028676),(307,103915459944500),(308,1013430327178879126),(309,9408979025201693687970),(310,7139717697535322614285582689419268),(311,117108525547652),(312,21475729489),(313,574473397570477072627467960454),(314,851275997957562420),(315,1139536611954278573),(316,1540300897656692758),(317,104465953898548),(318,139100905906228),(319,139100905775156),(321,851282595698409525),(322,92369446412328),(323,138551149953077),(324,101167217819798),(325,38388006945228844958466096),(329,186344840991359768994928734849620777411365039845818408),(330,12819202210),(331,136901815468084),(332,9408654724793481052317),(336,631416522096983577911708770449),(337,1589827845818187793),(338,32039855012066195602448450),(340,572017632124321840),(345,1540300898059345987),(347,93394131737695571516514370),(348,1026874047126208553),(349,950348591616016516),(350,4685927890723740713001),(352,136903760986196),(353,9298122839000980299817),(354,1459212463857246212),(355,123323420671528301392224322),(358,9298280527665604337704),(362,1031448024223228109),(363,8302016733900568805522),(364,1139528367697362984),(365,42540468463941039971336535067359199372),(366,9298113844446847803421),(370,1468220762757849094),(371,13208337187768711372841),(376,12349259828),(378,8117540287062052610181),(379,9445746397716005167311),(380,4685968444013859799102),(381,1035945575865442438),(382,1819630179841818665),(384,125909182669013),(385,139104932864213),(389,126454307012693),(390,11275468849),(402,15053020595190753755202),(404,123709622124584),(405,1153060608130384091),(406,139104865665236),(407,139103053660317),(408,139103053717710),(409,197370861035621),(410,1148554809277939869),(414,6510313489),(416,1013431976714764433),(418,8560320695476474421381),(420,210565000568933),(421,572025879065829470),(426,108211478896886720404004943),(427,61146678563865985976694842920517632044),(428,140204444524769),(429,69827377856560),(430,153937466695687),(431,563006585048891460),(432,1139547610493493464),(435,2576175536713918192893777844813890),(439,1603389776487833701),(440,495452590638014509),(444,65894427130823213491339409),(448,75264192533130754302672936),(455,1135044010664698060),(458,841831266642862133021472489478),(459,2301993),(467,16711450676),(468,262474421489161483201370562564),(477,125908847075475),(483,140754200363060),(484,101167016550452),(487,15237582619218283118654),(490,15101255893),(492,9298019301845458190388),(500,77379554481079563276517416),(506,1139514621251829812),(507,626467786025530756280627101858),(508,1153061709051338971),(509,1017936126030790834),(510,42207532655818064186526375102639046791),(511,68725987065947),(512,1153060608130375893),(513,1265581320789745743),(515,7674566190327542120583),(518,633901773896568273578000793804),(520,193520556744781),(526,1148540514217558056),(527,1603340847884836932),(530,2515281262251981731506388558430236),(532,9408965491310919418006),(533,9408771827179080302737),(536,138003206545604),(540,111234309981779505667915821),(541,101166815035444),(547,1031425481684066356),(548,1022420481855488052),(549,1135030266232430748),(550,12617809972),(559,1603350193733673028),(560,6789203555527171481652),(561,136901949448244),(563,572025879401029680),(567,1148557009911824436),(570,9408979025201558994996),(573,140202162454580),(576,1144037465621446861),(580,959351393092788276),(585,70126147096801535897665589),(597,15436906723),(599,15369314356),(603,13134644787616005259300),(606,12349374516),(607,1153060607123234868),(608,10469679157),(622,1032508491654038717615017730089),(624,9445881505704490549398),(646,38387896242240905932324934),(647,1010265461440143036158560649282),(648,1013430327178862802),(649,68726255484969),(650,945851479941218425294440882286),(652,14295474323),(653,1032473428561937776667439472646),(654,210015244632123),(663,3992312529213331984308115368627175835696799810),(667,136904768659640),(668,138554371768524),(669,120960574963917),(670,138554371571884),(677,1013430876867526816),(678,7748194942240954539450896461873196),(682,193520556679197),(684,131407076245678),(688,16644276277),(703,15385052987364913618985),(704,1333122667058085905),(714,96718751519599949393788994),(728,8191129076933927813265),(738,139102651064477),(748,9335169523762027266236),(750,67627414970435),(751,105016045478050),(756,140754603188431),(761,9445881521098660233422),(774,32038674249289998237229062),(775,3837377668280903663657),(776,1787965337157812228),(778,1769972931565568044),(779,1823994134176776196),(780,1842008532686258180),(782,33249260523574189116170278),(783,14228357173),(785,3547445),(786,262470492258846274375257702404),(788,3481873),(789,3547409),(791,563017030140936221),(794,3449113),(796,3514649),(797,3547417),(798,108211847831768195333365839),(799,1139547610023649464),(800,3252519),(804,3375145),(805,76473782494107422701142173),(807,3547433),(809,1148554809278398645),(811,1819512527466643500),(812,1842030525603495980),(813,1031448573777354885),(814,12876304794493026664514),(816,1616862093402497118),(818,2150190453584585897409895756611588),(819,119687567288493311217205314),(821,4686036001307274756137),(827,3547457),(828,7261637493191042538686624377397346),(830,32040223973969267557703684),(835,14942340130748496445506),(838,1878068121400131634),(839,14610298737421724516418),(844,32946955232168386186657838),(847,3579091736498750930966),(849,3449175),(851,3514711),(853,9408979014756534509774),(854,1148557009174143191),(855,1116997172468170902),(864,3416421),(865,3449189),(866,3481957),(869,208915598884965),(871,3449191),(872,3481959),(875,16913375373),(876,13577299091390624178253),(877,3121193),(881,77077507502626042832748701),(882,3481969),(883,963850593599782998),(886,123709689569486),(887,1008886589873487968),(889,1139534415280120018),(891,127005942448278),(893,118209849475135),(906,4422080338314117699579800034803847),(909,1139534415078375558),(915,140204444491960),(934,125908847091925),(935,136354073264332),(936,1121517267790217412),(937,1121518367436087494),(942,1612358492500041798),(946,37783433336941040001228877),(949,115465033918161135642271766),(950,68726725247017),(951,68726255165481),(952,8389361709),(953,13208337187768913027151),(956,136348636086288),(967,14430150751),(979,1657384043480219689),(986,1139531116745236676),(988,9445872513348978540757),(990,2751643656),(995,222122824687722),(997,136349240836228),(1001,3984965147611575386129),(1007,53332622934064),(1022,1842020080779714564),(1028,208915598770235),(1033,2150175605558518084890695901233196),(1038,2535605765745977991584529250631724),(1040,1720444885033345118),(1042,1819524075560099884),(1047,2892073),(1050,1720444885033271343),(1052,13208337187768711651407),(1053,116011228922022),(1054,463924093772226582),(1056,423386198426435592),(1058,3383639),(1059,3416445),(1060,563009333559525456),(1061,4612235516962065334364),(1062,4612235513113774637133),(1064,1878069770264682532),(1066,15385147566807795408964),(1067,1153061708313116883),(1068,2810137),(1070,138003475005653),(1071,1076479072627450006),(1072,8302030245798761267240),(1073,3383679),(1075,123709488226454),(1076,118761551708293),(1077,1720550988039798831),(1078,70126147119328880688955524),(1080,1148557009912430812),(1081,1040449725718372514),(1082,13208364209916567396422),(1085,3121473),(1086,21475172369),(1087,1148557009912299708),(1089,4686036005155297280092),(1090,1148557009912398040),(1091,117658213859381),(1092,140200081932438),(1093,140200082030742),(1094,3416405),(1095,1062975421309026473),(1097,3514721),(1100,124828379849043921597087831),(1102,116010826244260),(1103,886432171481282706970367557735),(1104,1116972981131706408),(1105,1459212463857246217),(1107,16711950505),(1109,563006585048571940),(1110,995412629462950021),(1112,7464798320405253933122178593194032),(1113,572015983528230960),(1114,105015374389413),(1115,118761551593619),(1117,226505905651792),(1118,262470492037476332793191841836),(1119,103366442524819),(1120,968383332164452484),(1121,77380587539282836839481501),(1123,4058752123909970722864),(1124,7674638256169058181253),(1126,1139529467276443805),(1127,1035944471051493460),(1129,77078356079871732097482909),(1130,1117018060302491689),(1132,118761685926023),(1137,140200551743650),(1138,25703202864),(1139,9298203974172413763780),(1140,1148557009912398008),(1141,119996218165282677155053572),(1143,122060287959250),(1144,3383655),(1145,1720444883154198590),(1146,116010826121351),(1147,119996218165282677155143698),(1148,9408979012007419895970),(1151,572025879065509936),(1153,3121509),(1154,136353871487108),(1155,1711437685778554909),(1156,13208364209916567248966),(1157,118761551667357),(1158,2621481),(1160,208922041360506),(1165,37782953658532082238308398),(1166,1044961022799683748),(1167,9371909852130196578344),(1168,136904768684213),(1171,15532901661179784798246),(1172,3137879),(1174,1117016417478811854),(1175,886463599641382996314285588558),(1176,139104932864184),(1177,9298203974172413624516),(1178,76171071437359852419358856),(1180,3449129),(1182,13134545706772720951337),(1183,188022797295683),(1184,15503335559),(1186,1130533264211607716),(1189,12618144956902162448454),(1190,139102919516317),(1191,137454121820307),(1192,77380587539282838315892845),(1193,222655534047238),(1194,123625283020393905364451332),(1195,9187509991782569017477),(1197,563017030140936284),(1198,17114521813),(1199,13208422760010325221414),(1200,21475205161),(1201,9408965508355497230498),(1202,226505905651804),(1204,3579091739247999860806),(1206,38387896264764402096791593),(1207,15237582619218283315238),(1208,153934379532305),(1209,17114833121),(1210,1013423728363749521),(1213,1148555905367113890),(1214,2891817),(1215,68727664902206),(1216,68727664902192),(1217,1148557008301646014),(1218,15237506058024617959431),(1219,208915598884909),(1220,120411020517526),(1221,262472608100405034158728986628),(1222,193520556818449),(1225,1010270297069634516180458315824),(1226,981899629007347752),(1229,1153045214430666897),(1232,1783483730447679532),(1233,9408807865323961450646),(1234,68726725247024),(1235,4058770142156972343376),(1236,3984965147614998298672),(1237,140754603163743),(1238,1139532766214004893),(1239,140202431127709),(1240,1333121018595975206),(1242,9224227824150620029085),(1244,17114325164),(1245,136904567333028),(1249,1720444884832018526),(1251,3407913),(1252,3481897),(1253,572025878663102551),(1255,138551150108828),(1256,103371275103817705248571414),(1257,140204511707358),(1258,1012738319093439253098075930628),(1259,15369691349),(1261,138553834414213),(1262,140754200338657),(1265,9408979025202230313134),(1267,138001461330070),(1268,981902929958592674),(1269,139652204838965),(1270,1062975420302393508),(1271,38388006954236043609112624),(1272,1139536064413335652),(1275,1711437685778587740),(1276,1153045214095073440),(1277,140754603163873),(1278,136904567357624),(1280,7342632901535245418628),(1282,33249445004553216240173104),(1287,4058770141607484588068),(1288,13208422760010325221446),(1289,9445746394417000456352),(1290,13577375654783446548521),(1291,77379554476576516559077533),(1294,123323420585954960468361245),(1297,127008962683044),(1299,9408852906269715513494),(1300,1720444883556851799),(1301,9150521906049991196817),(1304,1153061709118161007),(1306,120960977666261),(1309,13208364209916567396390),(1311,9408852906269715611798),(1313,945894395663963468229256208478),(1315,101167016493119),(1316,1148554809748234455),(1317,1139540462862303355),(1318,7969930302377627287687),(1319,208915733127260),(1320,1071978770998018193),(1321,8560329700476303057032),(1322,224854557499398),(1324,136354877743145),(1325,8449568166842102784136),(1326,9445881505701738938530),(1327,16711876777),(1328,1117016417613029573),(1331,15053020599039849799746),(1334,3547177),(1336,130568674459802366024081456),(1338,118761685901462),(1339,140754200232117),(1341,1148536666665402575),(1342,1139529467276443853),(1343,572010485097603134),(1344,136354743525417),(1345,1585336894333083733),(1347,1139531116745236690),(1348,3547184),(1349,572025879065829446),(1350,193520556802125),(1351,968383331761438748),(1352,136354408882380),(1353,9335169512766306951378),(1356,108208011408953200889102437),(1357,1585335794821406800),(1359,208915733127269),(1360,574473397422916649530787659940),(1362,208915598639163),(1363,136354207555668),(1371,14899929301),(1373,12416524340),(1374,1139547059999383758),(1375,1837514832556367876),(1377,1135029716073300092),(1378,13134568226422474448964),(1381,2515281262251981731506388558430261),(1382,1031448573777354916),(1385,21475876923),(1388,77078319285482020820205758),(1389,10920940921525859852293),(1390,127008023158934),(1391,14094897809208564785231),(1393,118210252128422),(1394,972895727079120967),(1396,1333122667058069521),(1401,69827176415294),(1405,188022797295635),(1406,1022421580360491158),(1407,7261652348774667755357265938145318),(1408,572025878663118940),(1409,122408425186410819356295234),(1411,1004420928631717972),(1412,136903963369685),(1413,125908847075507),(1414,140202162454706),(1417,13577366645385034596400),(1418,9408965499558397796542),(1419,1585335794821480533),(1422,6087911990265022586897),(1423,1819524075560099889),(1424,1661881595122647120),(1427,120960574963911),(1428,3121200),(1429,118761685926095),(1431,1044953874766020741),(1433,27649359920),(1436,127005539819670),(1437,9445881522747927675086),(1438,972890232742617221),(1439,25502392427),(1440,1720444885033402462),(1442,127005942497455),(1443,1062975420436390052),(1445,38388006927213896558936144),(1446,1044953874766004359),(1447,127006345150599),(1448,1035950524204638342),(1450,1139534415280120004),(1453,9335047913923944972316),(1454,3579091739247999860758),(1456,1657384043480358929),(1458,1720444883556876350),(1459,202866405638224),(1460,4058752123909836505136),(1461,118761685311583),(1463,4612122919274464075798),(1465,92369111253032),(1466,972895731307823254),(1467,1148538315932745878),(1468,1540287703718486023),(1474,462804790350093481308189430282135533568004),(1475,1720497661725851751),(1476,136904768676024),(1477,136904567349432),(1479,1031448024491663570),(1480,1603340847884836900),(1483,120960776315013),(1484,8302034753247350751377),(1487,125908578640082),(1490,9335178530960543547549),(1491,1139529467276009605),(1492,13134550210372281212969),(1493,8707894651364685815941),(1494,1148557009912316094),(1497,1148554809748234456),(1498,140754200338648),(1502,968382232652865668),(1503,130307430326444),(1505,33249445004552116728627268),(1507,1153045214430691535),(1508,77078245408419437501218966),(1509,139102651064525),(1510,8302034751047588905117),(1511,125909182677205),(1512,120960776315027),(1513,1148557009912447198),(1514,125908578640019),(1516,463922444504473607),(1518,138554371571901),(1520,140754200223928),(1521,1657385142991847465),(1524,1071984270166999175),(1527,140199679279254),(1528,1148557009912266936),(1529,140200082030758),(1534,1117016417478754461),(1536,7969952820925654245509),(1545,9445881522748464136354),(1547,77380587633854580723564701),(1548,16040902799),(1549,131407076188334),(1550,1720444884026613847),(1551,136354543165644),(1552,14093884498193163231319),(1554,2576128491667288936085707345477676),(1555,125908847075538),(1556,8744801644812892143752),(1560,9408965503957450621078),(1561,140754468741333),(1562,124809335447748),(1563,193520556818509),(1565,8412679160296561352741),(1568,262474421489161483201370275844),(1569,122060287959187),(1577,32040297760945562395926534),(1578,1720444885033345086),(1579,137454121795765),(1583,572025879065509929),(1587,140204511797473),(1591,1720444882952634415),(1593,122060287959238),(1594,97318457409577),(1595,1711436585126027349),(1596,33551491928950896100589612),(1597,15089914065744040411177),(1603,104465954029703),(1612,1914090322020597808),(1613,981897982156013608),(1615,7231862353554427674757),(1618,13134550211474074664996),(1619,9445872513899338105005),(1622,140200082030615),(1623,15237474528977861886031),(1624,1932095923027591238),(1625,21475344431),(1627,13577272069241694453807),(1629,140204377366732),(1637,16644235396),(1638,9371990951566763212966),(1641,16644276309),(1643,123155772080213),(1644,1715941285405974590),(1645,76170886956403917052772485),(1646,2150175607069896720337864199553028),(1651,1148554259522642124),(1652,119860459266183),(1656,70126184012817578937352326),(1657,129757741392005),(1658,1117016417277452494),(1660,123151745458229),(1663,2535563671855448907461402672087084),(1664,1121522215793655977),(1665,193520556802065),(1666,1139536613564719249),(1671,13577299091390355341329),(1674,140204511576175),(1676,1139547060267884750),(1677,3022896),(1678,495453140125728785),(1683,1076464776895651990),(1686,1044961022799421573),(1690,9445746396616225063069),(1693,9445854487951862136872),(1694,1148515773259628679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a14cc299000d 0x34b400344cf917e 0x1ce115807289a3 0x1a11bc237000d) (w 0x2eac00344d991a6 0x138e53b800689bf 0x722272cc57000d 0x4a400341c98456)) (q (w 0x13a632980068253 0x1a0e6c1cd000d 0x9dc003427384e6 0x3e611580f884ef) (w 0x602144c289000d 0x227400341818456 0x13de490800689d7 0x21b2044c089000d))) (q (q (w 0xa84003422b8456 0x3c607880068543 0x1f6a003c2f5000d 0x24ba17ac7e10012) (w 0xd4227dc4a70a82 0x1b9a165c06f0596 0x6a1a8c0cd018e 0x1322217c42f0882)) (q (w 0x19dc2ca44fd986a 0x1942808a5289ff 0x17ec06a85f88a2f 0x14461d0851081ab) (w 0x260c355824710cd 0x14ae2d68c668a4b 0x14b617a80670fd5 0x23e2295c52b0069)))) (q (q (q (w 0x3fc35685511a32 0x3c196898307b6 0x209c2ff8c330bfe 0x30043e540ff8a56) (w 0x16144fd452b80ba 0x1c8229ac3e1173e 0x54c26f805104ca 0x4c4428818b15d2)) (q (w 0x19bc33884c91272 0x1db4102890d0a3e 0x141c3c88535092a 0x162416b893309da) (w 0x2f541c78405086e 0xc041678bcf173e 0xf8407f85bb001e 0x13ac434426581de))) (q (q (w 0xc84059850b0322 0x3004019803105d6 0x1e42018c09700f2 0xdbc18c4033921a) (w 0xc428b836d102a 0x1c82018c73f1016 0xcc0188079810a 0x1c1437f86770d86)) (q (w 0x1274202892d0b86 0x202c29080ef07c2 0x64633780848063 0x14443a7436f8486) (w 0xb4417582f30256 0x13bc190831f102a 0xf84390836f09da 0x103c085449581de))))) (q (q (q (q (w 0x1b1438085c30842 0x1252085c521083e 0x3bc67380310232 0xc607f82651016) (w 0xcc54082430cdd 0xf8404580650ef2 0x10145e840659016 0x21433788470b86)) (q (w 0x1e44031805f0f96 0x194390836f1502 0x196405852107c2 0xe0c4968a350e9d) (w 0x3bc1f080650062 0x2052018c0ff04ca 0x90c20f84ed048a 0xb5c0c885210d82))) (q (q (w 0xedc09682110b12 0x1c841de82bf17a2 0x339c1f084370236 0x202c007803101de) (w 0x4aa018c0ff04ca 0xdac600831900ba 0x57416d406590ae 0x17e4168855700ea)) (q (w 0x84c633829f0862 0xbdc21b88a7001e 0x3bc1fc801b08da 0x1d630083e109c6) (w 0x1e2c3c4810b0e55 0x902045c78d0efe 0x22e15f808b0166 0x22c1dc83a100c9)))) (q (q (q (w 0x10dc271828700ea 0xd4c236838305ee 0x180445383f90036 0x99429c80310012) (w 0x3fc2dd83e101de 0x1961c186ec8063 0x18041f3861f09c5 0x45c19a40758062)) (q (w 0x19bc019407580ea 0xeb442a408b80ea 0x1f8404580ef8eda 0x3fc40585210062) (w 0x22e03a87911502 0x128a07fcccb0b61 0xf6c5fe8a1719ea 0x1b5c4f6410b93f2))) (q (q (w 0x1f2c0ab80370772 0x43c13a4037916e 0x4f445540f181e2 0x4f620b81fe821f) (w 0x5761f983470e9d 0x6461ce83d714f5 0x19c4422863502a9 0x1a3c17e81558cda)) (q (w 0x106420584570d0e 0x20941ae89528427 0x6d420182a712c2 0x55448642138426) (w 0x102c0d641558f92 0x1af4243848b186e 0x5543e4881b14da 0x90e2bc862e835b)))))) (q (q (q (q (q (w 0x33c20cfc067033d 0x8ac4dd800b005a 0xb3c28182c10012 0x110c443422b8faa) (w 0x141c0a684ca848b 0xa3466c85be84cb 0xccc51d815f04aa 0xa1e29085410b46)) (q (w 0xd9a16dc34918a9 0x214433742f78826 0x7dc65b433590fa 0x115c590857283ef) (w 0xe1452643478a82 0xe841cf80108693 0x10c02082568023 0x12c02643678636))) (q (q (w 0xa54026c3670097 0xdbe47185f486cf 0xe0e2d184571095 0x1daa1d6c05d0691) (w 0x94a1dcc84510c6 0x10402f804304c2 0x1ef41308cac87e7 0xcf43bc440382fe)) (q (w 0x209c4e588290806 0x30d402884050886 0xf5c1f087f10ffe 0x16245cf858b059e) (w 0x147c0d98334867b 0x1e44295876d0e42 0x24cc18985070612 0x10142208443104e)))) (q (q (q (w 0x6ce5ea833d059e 0xed4096858d07e5 0x24ca0d9c2cf0366 0x22841dd84410886) (w 0xb40e5815902fe 0x6cc18a891d0986 0x63a0d9c2cf067a 0x63e167826517ba)) (q (w 0xcd625d8bdd0899 0x8cc06080d90911 0x13cc19a84cb0262 0x20540c78791040a) (w 0x110422189330952 0x14416783bb0446 0x1f2a111c3150366 0x132c0a9802d06ce))) (q (q (w 0x110c499858b066a 0x6cc167800f0882 0xc461118311062a 0x1c8440a84f30fa5) (w 0x4c428f88a109ce 0x130c268805d0086 0xc4461a8273123a 0xc5418387ff0446)) (q (w 0x6cc167800f07c2 0xa3451888288447 0xdfc07b834716d2 0x205429582050e42) (w 0x13e418983090f22 0x24cc305818f09da 0x110c2c685890ffe 0x10c44858405086e))))) (q (q (q (q (w 0x88c5ea83bd173e 0xb3c0d989d70fe2 0x1e420c7c56101ef 0x39c68141b3895e) (w 0x19d43148893011e 0x2141bf82050ce6 0x39e2aa8258811f 0x2c432680c51126)) (q (w 0x2054279818b0466 0xeac0448131000a 0x284102881b0f92 0x2c41ae80e68113) (w 0x19c433a86351126 0x1743e580a1121a 0x6cc047872100c2 0x14440d87c90756))) (q (q (w 0x1460c780f70e7e 0x1fc2047cc211051 0x14602880e793ae 0x10c12b828d11fd) (w 0x2cc11e418f8082 0x4aa0d9c4c917ba 0x81c0d9802d031e 0x20543c8852b0e42)) (q (w 0x24cc27c85070612 0x209c414858d0b12 0xb545aa8031173e 0xf8407b873f059e) (w 0x1443ff830100ca 0x1ffc1f082cf116e 0x2ac12c405180a2 0x12a427c88e681ef)))) (q (q (q (w 0xbb401b418f902a 0x19418c8435125a 0xf8402882cf0602 0x1c2c68a00806f) (w 0xdc45b8319171e 0x3c1f0830100ca 0x28020d9c051059e 0x3c009800b043e)) (q (w 0xe8418282728017 0x2c59383bd186a 0x2962005c2cf001e 0x147c3d383f502f2) (w 0x130c1ba89330036 0xb3c007831b02d6 0x243433986e500a2 0x6140af88f48027))) (q (q (w 0x19c449c801309da 0x1f2c3c88205121a 0x111c11c8131029a 0x16241d0839f09d6) (w 0x2e613800b0b1a 0x115c4148ccb1115 0x101410f84470fbe 0x6cc3ff82050016)) (q (w 0xd3449a401381ce 0x1e442838265046e 0x144167800b0026 0xd345ee823c8017) (w 0x5e62e7823c8027 0x2b342c580138026 0x6ce167814d04ca 0x10140bc876d104d))))))) (q (q (q (q (q (q (w 0x5e628f81b30f22 0x15c40ee864302cd 0x23427989530306 0x2a4327862b0dca) (w 0x1af435b8059040e 0xdd41c2848d0e42 0x1f2401c82ed0636 0x1c8402c8088811b)) (q (w 0x1ffc0d98791070a 0x15c4c540a9806e 0x7cc04489a900aa 0x13cc3e987210132) (w 0xbac1b681d3102a 0x284054831b05be 0x1cfc0e2808d04e6 0x275c55e84430fe2))) (q (q (w 0x54c11a84bb0a7a 0x3c0bc813102ae 0x14440d87c9059e 0xdc3ff84050016) (w 0xd3428f81b30f22 0x162c118891c8113 0xdac4b18608811b 0xa8c390409986d2)) (q (w 0xc6c1ba8385091a 0x101455e85d30132 0x23a050c7ff09e6 0xe140ae860b0be6) (w 0x193c4318ae90e42 0xdd424686bd0d62 0x1ffc40a84f3080a 0xf3c414408f904e)))) (q (q (q (w 0xab414688e30cda 0xb7c40a82fb009a 0x112c176826e8153 0x23c18d82050152) (w 0x275c27987f10142 0x55c0a98235102a 0x132c2c184a90262 0x3c04680890986)) (q (w 0xdc0058051059e 0x220a044c1b30f22 0x1f2a046c4570a82 0x2861d083b10692) (w 0x193c574872109ca 0x2a620284870d7a 0x21c2fc809906e5 0x113c47182990aae))) (q (q (w 0xdca04cc7ff0152 0xdca043c44f010e 0x2ba4390808308fe 0x21c24386bd0c9e) (w 0x10c44bd83050aae 0x23441484ed0132 0x23a041c4050ffe 0x13e4167830f0862)) (q (w 0x112a047c9d70fe2 0x23da041c8270106 0x19c433386350156 0x98c15685270fbe) (w 0x20c217873f040a 0xb3c0078827011e 0x1014028881b0f92 0x4c440a81b30f22))))) (q (q (q (q (w 0x1ffc25c815302ae 0x13e44eb87f1006e 0x28408e40838112 0x332c2d681290852) (w 0x1ffc22b882911c6 0x8143ef8443157a 0x12e44eb87f10106 0xb3c007815702a6)) (q (w 0xdc3ff840500a2 0x20e04481b30f22 0x112c2f9844f0fbd 0xdba047c7ff080a) (w 0x113413a82670aae 0x234414808f085e 0x205420288270c16 0x23e3c882050ffe))) (q (q (w 0x21c22b85571051 0xfd4182830f0fbe 0x814202844d173e 0x13240478abd0b12) (w 0x1e4410f8013128a 0x13e404182cf0ffe 0x3c01b81b30112 0x155407b401381ce)) (q (w 0x25f41cb80b106ba 0x1fc440d87c90756 0xde3c880130e9a 0x20e0af8ccb0d5d) (w 0xce31c86750065 0x20a043c44f01fd 0x193c1558185051a 0x21c1e286a90cee)))) (q (q (q (w 0x81427989710e42 0xdc1c8873f0066 0x3c3a687f1102a 0x55c0a981310f22) (w 0x4c613858d047a 0x95c4da821c8107 0x1f2c04180c1052a 0x161411e815702a6)) (q (w 0xdc2c6873f0742 0x20e0078013184e 0x12140128afb04b1 0x224c3d3876d066e) (w 0x2f7442289390dca 0x19c433986750a3e 0x243426488270cda 0x814041823504fe))) (q (q (w 0xdc39f803306ba 0x1f241d5881509e6 0x1d343f8800b1036 0x1e4400982cf186a) (w 0x5ac1b280108017 0x9cc1798be90636 0xe84167800f09f2 0x2c0a68acc804b)) (q (w 0xb3c6138c35004a 0x1ffa005c01300a2 0x4c0058025979e 0x9421b85608017) (w 0x2842009c00b0ffe 0x962e185c10aba 0x2072019c0b30015 0x1f7c4ad83ff03f2)))))) (q (q (q (q (q (w 0x160c30587711356 0x1f2416785071266 0x209c0ff84831036 0x18d447540378026) (w 0x2dc05686710cce 0x7fc102890d0fbe 0xdc3c887c91036 0x11041a981910fe2)) (q (w 0x4c019873f085e 0xce202800b104e 0xc7201bc35d14a9 0x2343f883d705d2) (w 0xb3c49984a9102a 0x1014413801300a2 0x110421780331052 0x1fc45488ab68107))) (q (q (w 0x20c27c8815011a 0x101441380130882 0x1fc2041c0331052 0x63c04688210f1e) (w 0x1cfc48386f910c6 0x101401988290106 0xce4138013059e 0x20e425857912d1)) (q (w 0x182c06a855314b9 0x20a4041844f11c6 0xb7c41384830706 0x40413086f68107) (w 0x21e24188e315b2 0x1ac4044c037058d 0x252c35488450c76 0x16141c880871052)))) (q (q (q (w 0x4ac1a28c270f22 0x20c20d873f0776 0xd3c28f82df05e6 0x24cc26181cb02d6) (w 0x3c25484f91446 0x14440d87c9059e 0x1d343f8800b104e 0x2752041c0130066)) (q (w 0x1ac2043c03710b2 0x21c1638325195e 0x105c2048c270722 0x1fc4413881b0f92) (w 0x205400980330e9a 0x7c00587910106 0xb1c42886b2810f 0x18dc4e48186811f))) (q (q (w 0x21c04780370c32 0x13cc40d87c9003e 0x2b404188150f22 0x1d343f888270026) (w 0x256a043c00b0066 0x26620485a508a2 0x1d343f88013104e 0xdc04740a18066)) (q (w 0x23c4288632811f 0x1fc4413881b0f92 0x2c00980330e9a 0x24241e1408f8f22) (w 0x150c170884511e2 0xc9435880a988aa 0x4ac01c8a55058e 0x28404784170776))))) (q (q (q (q (w 0x209c40d87c9010e 0xcc3a687f10026 0x20543c884f30016 0x149c2e140878106) (w 0x1702047c325082e 0x2a404784090b4a 0x1ac431d8847006e 0x23e27986bd0d66)) (q (w 0x12341bd83a90049 0xb1c3fe8105102a 0x9642387c91036 0x286404851f09f9) (w 0x7dc2be84850789 0x1962073c4f305ce 0x1b9401280e70142 0x18dc423884511e2))) (q (q (w 0xdc3fe86330c62 0x4cc09b808f058e 0x1e4427980870262 0x2c40d87c9059e) (w 0x20c40a8013104e 0x96019874d0fe2 0x940988c351599 0x2bf2041c033059e)) (q (w 0x33cc0a48ccb052a 0xb3c007888f168e 0x276c3e54087804a 0x23e01280330776) (w 0x185c4bf8b1f1301 0x2fbc05b857b1052 0x33415b8b0b045e 0x147c047803902de)))) (q (q (q (w 0x9440d87c9010e 0x209c0418013015a 0x2c019874d0fe2 0x224c010826c804b) (w 0x1a9c5bc80338c72 0x21e05b800a8107 0x1582047cb0b17dd 0x286012800b0886)) (q (w 0x30d441d865b04c1 0xa7c4e981eb184e 0xb3c0078ccb0c96 0x942d680a10016) (w 0x1c4460e842481cf 0x2d7435886a7186e 0x115c2a083b9078a 0x39c41440f7907a))) (q (q (w 0x284613839101ee 0x1fc403988150182 0x206c00985bb13ae 0x2cc39f83ab0f92) (w 0x6a073c0250016 0x45403c40ff870a 0x16b4153828d1792 0x39c4eb87f100e6)) (q (w 0x1e6012800b0cda 0x26340d385b10e41 0x20a430484571186 0x4c241800f00f2) (w 0x1ac407389d70fe2 0x2c2b080250886 0x115c2a083b880f3 0x192c0f5808e8203)))))))) (q (q (q (q (q (q (q (w 0x284073800f13a6 0x1cfc08088290b5a 0x1cc40a80790166 0x4c4eb87f1004a) (w 0x634566408f8016 0x16345f7825104c2 0xa7c1678c27186a 0x296c13082508143)) (q (w 0x110c1b2836b01c6 0x44c0508abd085a 0x16b44e9829f1832 0x94005807300a2) (w 0x38e4eb87f101ce 0x1f1c60e81a30ce9 0x20a422b80e78a82 0x30c3fe861701c6))) (q (q (w 0x1e4431808f018a 0x4c043881b0f92 0x275c3f88073102a 0x28203cc0250016) (w 0x2c0608cbb087e 0x309a047c079004a 0x2cc1c8873f0886 0x113c012808f078a)) (q (w 0x2c4eb87f100f2 0x218c40d80e71052 0x21c57d86170c32 0x20544228b790f92) (w 0x113c012800b00e6 0x4c4eb87f100f2 0x1cfc6828cba810f 0x113c4c68721035a)))) (q (q (q (w 0x10941f5801a811f 0x16ec1d580e51a0a 0x296c1b485610143 0x206c3e4808f0f22) (w 0x121c012800b00a2 0xdd44c68721186e 0x21c358848b06ee 0x1e422789d70fe2)) (q (w 0x44613408f8026 0x2542071c40506d2 0x7cc0e48a150c12 0x4545158081012e) (w 0x287439f83bb0142 0x38c52d8791006e 0xddc04788290902 0x122c202872106ea))) (q (q (w 0x1b7c2438c37131a 0x113c04386310d62 0x1fc4039881500f2 0x4c241802513ae) (w 0x1f2440d80510016 0x184095400b859e 0x14605981468027 0x1ac414681010182)) (q (w 0x1e62a0848705f2 0x10fc10a828308e9 0x278c20e81a70362 0x1d1c16c8791175a) (w 0x21e3c88009053e 0x23e38b83751731 0x8f204bc0650939 0x5cc3c840a182a6))))) (q (q (q (q (w 0xb341ea878681c7 0x1e1a071c79101c6 0x2cc27b40e788d6 0xb5a082c7910e56) (w 0x2f443a383b70422 0x12743c883e3086e 0xf8c0828437022e 0x10dc1db41058f22)) (q (w 0x4de28187888267 0x25d42b7802b16e5 0x246c08c8081070e 0x179c5148717051a) (w 0x1b94042886b0a3a 0x1be4380867710c6 0x21842e083530e0a 0x38c3c2877f080a))) (q (q (w 0x243c585410b46 0x23c2b6402b8f22 0x1c0433b86e5010a 0xa4448d85bf0e0a) (w 0x14742f38a2908ba 0x38c3c2877f1386 0x1e2c2a085a307c6 0x13b401587910012)) (q (w 0x2a7c09b402b820a 0x414015870b108e 0x73c032402b8f22 0xf8c30080090936) (w 0x2063c8802b0f2a 0xc344d28521026d 0x120c1c081190f22 0x1014090879107c6)))) (q (q (q (w 0xf8c01587950102 0x19424d402b8f22 0xac07d80348103 0x21a015c79107c6) (w 0x38c3c8800101ca 0x6a2047c02b0f0e 0x14207dc66d0d62 0xee42f580c1051a)) (q (w 0x106420580fb10c6 0x1dfc3c6854100f2 0x38c3c280090f16 0x38c48f80518f22) (w 0x23c3ca802b0f0e 0x16c4036840680f3 0x1c5c02e8115132a 0x13bc4d68b731a3a))) (q (q (w 0x2e9c2a0891f0f12 0x243c583e5025a 0x110c135879501c6 0x1e1c00080790e56) (w 0x23e3c887470056 0xb3c27b84930ea1 0xf945d3808f0a06 0x403c872b0886)) (q (w 0xae3c8802b0f0e 0x1e1c0c0805116b5 0xac227836109ee 0x140c4428795059e) (w 0x1e5203cc79107ca 0x113c0718051010e 0x110c028c72b0056 0xff2043c7910f72)))))) (q (q (q (q (q (w 0x17408a81030536 0x2e9c096871716e6 0x1d1c0288d1d0886 0x1e43c484ef089e) (w 0x150407184830056 0xf9404385fd0f2a 0x1463c880090f16 0x1e4402883030f0d)) (q (w 0x1e1c238802a80a3 0x1e602887910002 0x1e4043c34b0f29 0x113c004878b0f12) (w 0x1e4402887930056 0x1440008d3a80f3 0x5da03cc0790f22 0x123c24883e30a06))) (q (q (w 0x144000878700f2 0x21a047c02b0f22 0x43c380790c02 0x1443c9802b089e) (w 0xae3c880090f16 0xae015808f0f11 0xe343c283930525 0x21438b8119002a)) (q (w 0x1e1c1f387130cee 0x1c2c4238a4f0826 0x5601587831042 0x1e42028c50309ed) (w 0x5c33c4015802a 0x270c2bb879111e2 0x15042f580d1051a 0xa4465940798f0a)))) (q (q (q (w 0x2ec12d8b8a810f 0x1e0c0cf87850f22 0x13da00ac0150056 0x14c464d408f8176) (w 0xb64438847908e6 0x1d1c3c8800104d6 0x38e00a87950056 0x3ee01582850f05)) (q (w 0x38c3c383590f21 0x3b200ac0150f2a 0x31ba071c5b30746 0x540df40ed8522) (w 0x40e146889e802b 0x23c408181250dd1 0x40e1ee85410dbe 0x23ba082c1f90ae5))) (q (q (w 0x5c00a844f0b12 0x23ba090c791077e 0xefc00b8015089e 0xb455041258f22) (w 0x4de169850312ae 0x131c4f4802d1851 0xaec16984c3026e 0x4941d283a316d6)) (q (w 0x1e4400b85030242 0xefc00a844f0e8e 0x41ac87868243 0xac09082d90f22) (w 0x1c5c1048216824b 0x113c00483e70236 0x45c3c1819f026f 0xb643c880010f0e))))) (q (q (q (q (w 0x1e1409287950056 0x1e0c14280150242 0x2e433e40158056 0x78a090c3af0672) (w 0x19c16c8445002e 0x1e0c07d87910002 0x23a00ac0150056 0x1e0c3c883290a06)) (q (w 0x5600a87870056 0x22a047c5031491 0x91c42f408b802a 0x11f45d68bd31676) (w 0x400b85fd17c2 0x22c3c383bf0012 0x13fc36a40178f22 0x1504208852f090e))) (q (q (w 0x22f2045c4ef094e 0x114c22c86d90872 0x1e437281d70a3a 0x1adc33b88f110c6) (w 0x1dfc3c686bd0d62 0x543c484ef094e 0x41445e40798a82 0x122a082c459090a)) (q (w 0x147408280ed1026 0x1b4436f870f0872 0x1044297808b11e2 0x1e3436080791506) (w 0x129c01587830efe 0x150400a878909de 0x1acc366852e80f3 0x129c277854100f2)))) (q (q (q (w 0x1e343c880090f16 0xefc00a87890efe 0xac3c180170f2a 0x1e2427781be80f3) (w 0x40c1ab408b802a 0x1e443bf80090f16 0x2024073811b061a 0x1e0c4fb898718ee)) (q (w 0x1e43c383db0056 0x543c485210116 0x22e00b87950b46 0x243c581371041) (w 0x1be443181170f22 0x1e4c03c87870116 0x6fa045c0170f2a 0x1e4c04584050376))) (q (q (w 0xefc00a87890f1a 0xfa200bc0170f2a 0x5c21e8603022e 0x152a00bc0790f0e) (w 0x5c3c8407980ca 0x76417181da802f 0x168c545845b08ba 0x1dfc3c680750f2a)) (q (w 0x1e44004878b0726 0x1e140cf80150f12 0x22e0158783002e 0x138a073c34b033d) (w 0x39c3ca86010176 0x1e2c00a87890116 0xac3c187910012 0x5600b87850652))))))) (q (q (q (q (q (q (w 0x543c380010f21 0x3ec015801705b2 0x148c30c8abe8003 0x5625a84b30046) (w 0xbf200bc6610eb9 0x1d02011c0b70c2e 0x1fd2015c1e105ba 0x8a2033c7e500ce)) (q (w 0x1f540a0827f016a 0x39e45380008117 0x19dc32781870045 0x7c05686648047) (w 0xaa4146825506a2 0x58429186571606 0xdc430e8a0f02be 0x1ecc3f68541057a))) (q (q (w 0xf9403840ed840a 0x30ec07687f517e2 0x243f587e90572 0x13fc37440ed8002) (w 0x3ee1028be3118e 0x14dc16080bb0115 0x22e076850313fa 0x58445e84530fbd)) (q (w 0x1fa415e861d06e2 0xdec1bb80bb0456 0x13cc3d987ed16d2 0x1fac2a08001040a) (w 0xb9400b40ed8012 0x185445e868307e2 0x1fa430e837102c6 0xa441bd83770456)))) (q (q (q (w 0x13cc15488c7051e 0x405d8541040a 0x1fb43d980090fd6 0x24f411587e88207) (w 0x3ec370833f0d82 0x2ec081848517c6 0x13cc3d987ed01da 0x243f585410002)) (q (w 0xb0412287b881db 0x3b43fa87d50bfa 0x96c05d808b04b6 0xc0c3ea408b8116) (w 0x3b604587e70176 0x1f9c30183e709c5 0x4aa045c0ed0116 0xd4421d40ed818e))) (q (q (w 0xfd41d3814b04be 0x3ee045875b0282 0x22c52f80bb0581 0x534000408b81f6) (w 0x40e680800081f7 0x2082c00b1015 0x2a1c4f441258336 0x31ea09bc39d1796)) (q (w 0x7d415382ad051e 0x54e00487ea829b 0x57623984790035 0xfe2006c4430019) (w 0x3441a841678c02 0x5de277877282d7 0x67a0bcc3e11425 0x3c1fb4181962e))))) (q (q (q (q (w 0x61e15786248307 0xa820c6c2af0549 0x2406a40198032 0x63e23b86e281ab) (w 0x21aa0bdc40902f5 0xdfc105419b8b46 0x3c608a80f08347 0xa1a0d4c4ef09f5)) (q (w 0x83400041ad89de 0x5160a280008363 0x20d9c5050001 0x141c00041bb8a12) (w 0x7162808000837f 0x20e4c25d0001 0x52c000405f80be 0x73e55d80008297))) (q (q (w 0x20b4c1690001 0x524000417182e2 0x53e0a780008293 0x2031c0630001) (w 0x65c000416f82de 0x6560ca8000832f 0x5f2000c19d0001 0x5fc0ad417d82fe)) (q (w 0x5660bf815882b7 0x3da0bfc17f0a15 0x72c0ac40f7833e 0x4aa0acc4c3098e) (w 0xbfc1e6419d82de 0x2440841d387a6 0x1b4c06441d99036 0xb4c66d41db8e22)))) (q (q (q (w 0x11ac3ea414f829e 0x1ee03d817c83bb 0x2fe05f88b70ddd 0x12ac11383fb13d1) (w 0x21cc0e986ef16ea 0x1d7c16882c9177a 0x2e5a0e9c39d11b2 0x275c3eb41e1915a)) (q (w 0x110c3dc41e38176 0x16720fbc0a70bfa 0x24a0ffc1bb0392 0xd5a049c1c505de) (w 0x1db440485a5026a 0x13cc29086cb012a 0x1b943378847040a 0x2fa09ac90d0ce6))) (q (q (w 0x57c57f40bf83a6 0x218c5218515089e 0xf3a0e9c54111e2 0x81e4318b6515ca) (w 0x51c0e9828d1665 0x13dc276825b01a2 0x23644eb80be828f 0x23942f340bf873a)) (q (w 0x81e103866c83a7 0x562105c4dd0c8d 0x22d400041598b12 0x672000c25504a6) (w 0x6764458889044e 0x118a07dc0fb0979 0x52c0a2812b11c6 0x13c0dd8536841b)))))) (q (q (q (q (q (w 0x40924211877e 0x93c2ef81968003 0x65e1f281fe824b 0x1d420ffc1c90421) (w 0x84628182cf02b2 0x1ea10ac45716f1 0x109c032407b80fe 0x85e1f084a1093e)) (q (w 0x52403681b103a1 0x14cc0a484c48363 0x7460a2823e8293 0xa2210ec47d1861) (w 0x34e0e7816f01a6 0x7460e7827d03a1 0x11f414f80d109c1 0x8ae2c6823c8447))) (q (q (w 0x274037807d0035 0x73c07d407d8136 0x2761048d0e8137 0x27207dc60b0445) (w 0x4544e9871d0a7e 0x6c2117c5db160e 0xb4c64f41b18a66 0x53e0df814e8463)) (q (w 0x65612685df0329 0x3ea0dfc17117e5 0x349c4b140fb8b76 0x92a0d3c1a7053a) (w 0x95412885fb1836 0x113c5e441a7834e 0x69e2c381a6846b 0x11a03fc07f02f9)))) (q (q (q (w 0x268c08889e700f6 0x11e14f80d1043a 0x17ec12b81eb02f9 0x2bc5c2404b8096) (w 0x28613380a0815f 0x28fc51385850095 0x55c0308230843b 0x8c620b8a8c82af)) (q (w 0x3645f7807f0211 0xbec59e812b044e 0x63c215801b0122 0x6c17d8b3c80ff) (w 0x4ac030806903de 0x63c03f80cd018e 0x11dc06e80f080ff 0x299c629895481b3))) (q (q (w 0xf2a06ec37706f6 0xe745e5815d026e 0x17ca078c3d7001e 0x6c16483d70862) (w 0x94206fc19101be 0x50a084c00f034e 0x34408441378d96 0x20ac14f8ac30213)) (q (w 0x7245c441438392 0x2b7c31e415d8376 0x64635e86d50e26 0x1f820d3c55101a9) (w 0x9aa0f7c0bb0b8a 0x89e00787e5160e 0x4120f7c15d03dd 0x2a9a082c81509de))))) (q (q (q (q (w 0x7bc202873f082a 0xd2c40a41ef82ba 0x113c23e8add1052 0x2e5c4058ab7120a) (w 0x104c3f0802507ae 0x8de0f78405104e 0x422122c4051611 0x42600481c9053e)) (q (w 0x4220d9c1b30b31 0x91420987e5160e 0x181c0e4859e8213 0xf7c08482458bb6) (w 0x7bc11b84830376 0x91400481428213 0x120c08481bb07be 0x942084c23703de))) (q (q (w 0x3c14a81b7044a 0x1f8401288d48287 0x161411741b78b76 0x1b940688047079a) (w 0x2448684f30ce6 0x1f620f7c47d07be 0x16ec303876f176a 0x1c343678678844b)) (q (w 0xbd40f78224845f 0x120c1ef8b090056 0x42420981b70b76 0x171441341b7880a) (w 0x896059873f036e 0x89411bc0bb0fc1 0x13cc102860e844b 0x201427a860e848b)))) (q (q (q (w 0x814101874d057e 0x2ec17a42038012 0x89408484050406 0xdc4332861c848f) (w 0x92e2a08205057a 0x3c4a68d0506f1 0x1c7468d809c849b 0x2b412587d9049a)) (q (w 0x89c2a080d1016e 0x8143d787dd07be 0x187c04ecb0909e6 0x4242028b090fc6) (w 0x2ec1238225036e 0x3444c480968213 0xefc0ee8117036f 0x11a4040422587ba))) (q (q (w 0x1f5a0b3c60102ce 0x4242028b09044a 0x6c614081b0844b 0x8960848cf90449) (w 0x6da023c47d008d 0x101408b846b07ba 0xf740b341b7844a 0xefc0ee808082cf)) (q (w 0xf74584810d0c06 0x2060538b090fae 0xa3447881dd113d 0x1f9447f866d119e) (w 0x59c2798205121a 0x4361ee8009077e 0x34408181ad0fb1 0x4340b387e50392))))))))) (q (q (q (q (q (q (q (q (w 0x20417a87d707ba 0x5a40a140819612 0x40e0dc82550292 0x42420284c10101) (w 0x253404b4081836e 0x4243ff846b022e 0x1ffc1ed8081080a 0x42a04bc0810212)) (q (w 0x4243ff8605022e 0x25e04080970bb6 0x1014071811700f1 0x2043ff80971052) (w 0x1e604085610212 0x131c28f84a51409 0xc8416f802d0996 0x20a2016c2d3165e))) (q (q (w 0x24c227859501be 0x19dc4498779090e 0x1c14381837b06fe 0x202c29085c31092) (w 0x2c1eb88270c16 0x1f2440d80790b8a 0x1cfc11b800f0ffe 0x2a4c41340818166)) (q (w 0x2c1eb880b0ede 0x20611b839d0102 0x236459581e10255 0x24e1eb839d0a32) (w 0xf6c43382690035 0x18e031814e812f 0xfd206fc00f04e9 0x3c38d40e3801e)))) (q (q (q (w 0x42e00784608213 0x304a086c00f13d1 0x3c14a4143801e 0x53e00782988293) (w 0x305a0b3c00f0c95 0x3c23741ad801e 0x6e600788c0836f 0x6520eec00f0419)) (q (w 0x3c0924195801e 0x3e00780d8824b 0x20604083d5046d 0x1fe206cc6db149d) (w 0x81c15541e187aa 0x8362778b4a840f 0x60c08683630ea5 0xb3c3a687b50662))) (q (q (w 0x4361ef839d14fa 0x1f6a0c1c15d0101 0x89e00482258176 0x23c44318b87113d) (w 0x53428742478a82 0x1b5436986771126 0xcba0a6c5e10cf2 0x34430f809d14ea)) (q (w 0x53204ec3df0176 0xa342a085770b52 0x53610284f3040e 0x181c086809d044d) (w 0x120c1ef8bb50a06 0x8942218202813b 0x36405988170e76 0x5cc40642038012))))) (q (q (q (q (w 0x24c3a042078fb2 0x8bc2f2409382e6 0x344154814d051a 0x195c04987af1606) (w 0xdc430e852302c2 0x2cc25382bd141e 0x36405d82070272 0x8142a084f307be)) (q (w 0xefc00e809d0406 0x24e040818300f2 0x140c303810d13d5 0x27624183df176a) (w 0x20ac3a180a513d5 0x274407876f0166 0x24e04081830126 0xf7c5da860303c5))) (q (q (w 0x29c5948a4e813b 0x1cea04ec205013a 0x2963fc81270166 0x1b840d4883917c5) (w 0x129c2a084f30d9a 0x24f4013824a81b3 0x36436080ad1752 0x18740b086150d06)) (q (w 0x150410d82bd06e2 0x240b980a509e6 0x27410283bf003a 0x1e404081830126) (w 0x1be41468246804f 0x20145278c5f09e6 0x9c053876f0b46 0xf7c0048079013a)))) (q (q (q (w 0x9e04980810306 0x9c40183d513d5 0x7bc30f40278126 0x244ae80bb0fb6) (w 0x1e404781e280f3 0x24e05d87d6811f 0x240788bf10a4a 0x1fda04ec07907be)) (q (w 0x274053876f00ea 0x60c013808f00f2 0x1ec08840278102 0xcfc5e140798492) (w 0x1ee21281a10686 0x23c44c2816509ad 0x1a3c320820f0df2 0xb8422e850c8103))) (q (q (w 0xcfc19d8bc2811f 0x29632e8422813b 0x29204ec3430139 0x2960cf83ed08ae) (w 0x183203dc0b300f5 0x1b3c10c8a3b03ae 0x1c3417186770d1a 0x28a400b87130e16)) (q (w 0x29403d85a907de 0x129c04e8371033e 0x15e465840a58a82 0xb8422e801703b6) (w 0x3d400a818a81b3 0x1c2c0b1864f0d82 0x16a4514861d0e26 0x29403d82050272)))))) (q (q (q (q (q (w 0x2c40584a701b2 0xcb440a81050a82 0x1f24413819f00e6 0x20a401387f11036) (w 0x28a404e808081eb 0x20540828541094e 0x9c3f8881b0f92 0x1be443185210b46)) (q (w 0x1ffa040c829153e 0x7140b882211336 0x2140cd87210102 0x1c1437c867710c6) (w 0x94405876f153e 0x1fc441485bb080a 0x16ec3028237004e 0x9411b408181ea))) (q (q (w 0x1c2c42386cb1016 0x2042a3845d1682 0x20a407a85bb0b46 0x1b62040c0270fe2) (w 0x295204ec37b1642 0x1504042866d130a 0x10d41f0834081eb 0x43622784570ffe)) (q (w 0x1c343518b7914a9 0x3d4390810d16ca 0x1f243438325104a 0x2c40583711036) (w 0x1fc44148541065a 0x2c40580d9004e 0x9c3f88829065a 0x8241be81ec81eb)))) (q (q (q (w 0x148c0868721024f 0x2e62086c00b1016 0x49c390838d183e 0x2743ff843507c2) (w 0x202c2918337021a 0xcb408280f50016 0x1cc40a88290a82 0x209c04080270fe2)) (q (w 0x146c043860c813b 0x28ec34682e30432 0x202c2538371002e 0x1c3433b86cf0016) (w 0xe6451487130e16 0x27419185a908b6 0xcb440a81050a82 0x206c413819f00e6))) (q (q (w 0x5e01387f11052 0x1d94014c029030d 0x129c106845f1722 0x94082880b0a42) (w 0x168c2dd881b0756 0x208422e8237099a 0x1be437f88630d86 0x85a043c0270fe2)) (q (w 0x1ffc08c8179183e 0x1dbc0e281710442 0x9c3f880251016 0x28a404340258b76) (w 0x2ec3f08025102a 0x19dc43180850e42 0x293c30287050df2 0x20a404080170b76))))) (q (q (q (q (w 0x83a00bc0270fe2 0x151463c87010b4e 0x14845628bc30d8a 0x96087818d094e) (w 0x63404186c71589 0x20641e8521015a 0x15442c2853b0e9d 0xa7c4d780d50bee)) (q (w 0x1aa043c483089e 0x1d3c09580f90716 0x146403b8941022a 0x21c0d18721135e) (w 0x5c202841b0e7e 0x2ec3f084830c16 0x9c3f88073104e 0x1464515406b902a))) (q (q (w 0x2cc156873f03e6 0xdfc38287210cee 0x1ac42485c306ea 0x1f84005880b0a42) (w 0x205403988270176 0x2742035c0270fe2 0x4ac36982d10d4e 0x310401c844310ea)) (q (w 0x2cc0568a550e7e 0x206c3e48325016e 0x133408280270fe2 0x1b62039c00b1016) (w 0x1ec039837b16ce 0x113c22889d30a7e 0x129c082881b0f92 0x209c2d6894f1016)))) (q (q (q (w 0x133400584ab0756 0x1ce01387f1107a 0x8b424582711721 0x19dc360868d0d62) (w 0x4bc35486a1108a 0x129c21283f107de 0x310203dc0b3107a 0x2d741cc839b016e)) (q (w 0x16a017c07b005e 0x35c0108afb16c2 0x193c42286e51362 0x1adc26982e30c76) (w 0x269c34f86bd0d62 0xbc291837b186e 0x1fc440d87c900e6 0x133408283ab004e))) (q (q (w 0x3372010c00b1016 0x23c436f80b70db2 0xf044e9803f0a7e 0x31406084a7089e) (w 0x22ea017c29f0186 0x41a01fc0a906ee 0x1bc09580f300c2 0x10ac5e4874f0122)) (q (w 0x26341ba8721022a 0x8b4652405b8916 0x1acc360868d0006 0xfbc205873f00b6) (w 0x101456583eb07e2 0x129c1d5881b0f92 0x209c2d6800b1016 0xfc06180c50182))))))) (q (q (q (q (q (q (w 0x9c3f884cd020a 0x5942af8a3a80b7 0xb142bf87df0962 0x1ff430b86810c86) (w 0x1b0447881d7016e 0x1af435986b10cee 0xeac3e4805b090e 0x202c25384cd020a)) (q (w 0x1fc406180c50016 0x34544d3405b804e 0xcdc291837b1976 0x8414f802f00b6) (w 0x1f2441385ad129e 0x41401387f11036 0x133400584ab1016 0x261405680328043))) (q (q (w 0x14fc2df86f90e06 0xa7c2fb85f90b42 0x1fc440d87c9089e 0x202017c521004e) (w 0x1f240178b6f082e 0x1fc4290817b1036 0x105c0c6402f804e 0x1ac442488550152)) (q (w 0x1ff41638a670d66 0x182c0bd813f005e 0x842dd85211156 0xeac082800b1016) (w 0x1fc4241881b0f92 0x1ac11b84cd004e 0xc400b4021802e 0x5e11b80210ffe)))) (q (q (q (w 0x24f2010c92904f1 0x1b2410a8c370006 0x13c401186a90d7a 0xe05680bb0272) (w 0x8e20d824312d1 0xfc44c80a512c9 0xce53e840c805f 0x30c3fe86110381)) (q (w 0x1f8a02dc555018a 0x6ec0e4819711d2 0x2e7c016815880d7 0xc39c8503059e) (w 0x115c2a088c706ea 0x8141f2873d0e5e 0x67c399819709e6 0xcc2001c0090e76))) (q (q (w 0x1d0c2fe87b90bd2 0x1d0439983e50006 0x224c0444003833e 0x243433886750c6a) (w 0x2ec399819700df 0x5c39e872f0006 0xe05980270e6a 0xe00180b30e6d)) (q (w 0x322039c45d1235 0x149c4788863184a 0x24344c0866d0a52 0xa4414785a3040a) (w 0xc0c00b407b98be 0x140c5d940818006 0x2f3c219838e810f 0x29c0408228813b))))) (q (q (q (q (w 0xc00b80270906 0x65c00b40818166 0x29405d8732814b 0x16ec04e40a98166) (w 0x2a404080030482 0xe30f80170166 0x6a040c08b0fe5 0xba045c7b5075a)) (q (w 0x271a017c45709de 0x84440284f509ba 0x110c00483e5174e 0x2a60808648813b) (w 0xafc45183370115 0x1c9430c82450d02 0x2b4119805900ae 0x8143e8880f0272))) (q (q (w 0x1ee2059c03909e6 0x4b410880b30bfa 0x67c05483e5174e 0x28a2059c09d0886) (w 0x29545448a670e26 0x115c2a088c7018a 0x76a064c20509e6 0x32415882b30d4e)) (q (w 0x13cc10284571166 0x1ba44c982448193 0x13cc1028a8914aa 0x314228845501ab) (w 0x91431c80a281af 0x62c06a864d0646 0x28e09c84f3040a 0x91404882bf0115)))) (q (q (q (w 0xfc05180590e4a 0x13cc3e8880f01ae 0x34f2045c0c9018a 0x17f401981ad0b1a) (w 0x4b4108808b0b5a 0x2cc06083e5174e 0x67c0018443013a 0x29400b80270102)) (q (w 0x1b8409789928067 0x91435f86c1108a 0x8cc02b80150c32 0x20342538139015a) (w 0x4b45cb80390422 0x13cc3e68205033e 0x2440b883d03e2 0xa7c08a807e802b))) (q (q (w 0xc00b8009004e 0x8cc02c872300ff 0x11041c7880d0272 0xc054882b002a) (w 0x205c0f884f3040a 0x5c01380810012 0x35c01f80a2802b 0x84201fc0c509e6)) (q (w 0x11041c7408b972e 0xfc406809d8116 0x20ac03f872300b2 0x205c0f880150192) (w 0xc00480330f9a 0x9c00b8081033e 0x845144015814a 0x187450781610d32)))))) (q (q (q (q (q (w 0x150409c82bd01b2 0x7dc04588030fee 0x2043db820507ca 0x9c00487f909e6) (w 0x8600b80a70886 0x1fdc125820b15b5 0xf940fb808b1006 0x13cc22180210186)) (q (w 0x1fe43db87fb014e 0x2040018009002a 0x2941028017004e 0x860f38486802b) (w 0x40407b86b10732 0x20f4035806708ae 0x1ebc3ee800301ca 0x67c3f180090a5a))) (q (q (w 0xce01380170102 0x1c7408181b10291 0x115c01781a313e2 0x7240dd806b00ce) (w 0x14b400180330182 0x1ebc3ee87e30012 0x2040cf80150fae 0x3262017c027002e)) (q (w 0x24340a186730a7e 0x21fc43882810a3e 0x32019c5fd040a 0x19c2fe80330bd2) (w 0x13cc00180a9001b 0x2429687d7005e 0x2040cf80150fc6 0x32019c027002e)))) (q (q (q (w 0xbc27980330192 0x1f8c004852d0006 0x2040cf80150fae 0x34d2006c027002e) (w 0xf9c4ee832b00ca 0xd43018003087a 0x4aa006c00d002e 0x169c09b4015819a)) (q (w 0x2bec0ea8201034a 0x211415382ad16f2 0x1ac433b8623108e 0x1fa2017c6bd0d66) (w 0x9c1f282c3013a 0x342dd8003002e 0xc9431a80368067 0x1154486813d0ce2))) (q (q (w 0x2440887bf08a2 0x2014202808a806f 0xdc102876f0fbe 0x244201bc3e50012) (w 0x24fc26a808b0bba 0x22415882b50f76 0x211c31a8893167e 0x19c433a884511e2)) (q (w 0x1dbc486866d0cde 0xcc1f2803709e6 0xce052800d002e 0x16ec3b7809d0fed) (w 0x34052803307ca 0x28a2019c0170006 0x19b4170891b10c6 0x814042807b06b6))))) (q (q (q (q (w 0x317c147829109e6 0x1740228406806f 0x45c01b871f071a 0xfe3b787bb100e) (w 0x201401f8075101d 0x294045876f0fd2 0x4b40068009004e 0xcc21b801707c6)) (q (w 0x3b40ce40338006 0x1f642778024807f 0x184401c803f00c6 0x115c33384850fca) (w 0x2b405b813d08aa 0x8943ee87af0392 0x9c03880090b76 0x102400b80bb0066))) (q (q (w 0x6cc3ec4025801a 0x16ec2ed834b0c0e 0x15ac4af820e808b 0xab40fc85630ad2) (w 0x19d438186d30076 0x29541bb80831082 0xbc163848b0ffa 0x10246208025008a)) (q (w 0x72405680b7027a 0x2411287dd0f5e 0x2ec019802700e2 0xfa012c017001a) (w 0xd7c01c87d900c6 0x1154333818d0c22 0x2b405b813d08a2 0x1f943ee87af0392)))) (q (q (q (w 0x16ec1128025011a 0x9c03880170012 0xe600680bb0066 0x23401c802f090d) (w 0x5c0048225004a 0x1ebc3ee802700e2 0x1bc019800d0176 0x1c405d87dd0f5e)) (q (w 0x24c013800d0066 0x33401f40258066 0x39c00b402f833a 0x9c0384039804a) (w 0xcc11340278066 0x147c165403b802e 0x113c232828b0036 0xe3408b816d0236))) (q (q (w 0x25d40638014807f 0xe34016803f0386 0x1f6401b85030e3a 0xf9c3b787dd0f5e) (w 0x23fc146854109e6 0x9c01d80bb040a 0x3401c80330006 0x1f92001c025002e)) (q (w 0x2ec1f387d9010e 0xe43b780330006 0xe0128017001a 0x208451480731429) (w 0x1be438088630dca 0xc5c5a682fa801b 0x960b4824e802f 0x3fa013c14915c5)))))))) (q (q (q (q (q (w 0x34404b402d8716 0x4ac02e807c8067 0xd5424540379192 0x7843ed403988aa) (w 0x2f3404b403b8fd6 0xb401b403f81a2 0xe601c88bc806f 0x116001827f1749)) (q (w 0xc13f822b1199 0x1461f2805080c7 0x2fa035c0030135 0x4aa037c3d707aa) (w 0xa7c44580c708c6 0x1c6001825b043e 0x2e00180510015 0x1cfa028c15f148d))) (q (q (w 0x1234458841504fe 0x2f41d740738006 0x22340cf84130726 0x6f415683770cde) (w 0x20bc2c0407b8132 0xc0ab407d9a06 0x20e0cf808080ff 0x53a009c05d0025)) (q (w 0x1b41768a5103ca 0x4c04884070036 0x17600181150032 0xdc02e807f0255) (w 0x6600181150032 0x211c1558aa50349 0x1af435985450cee 0x13cc1028a9b16d2)))) (q (q (q (w 0x6201bc4130ee2 0xdd40c0844f001e 0xd74057400f8006 0x1acc05c863b111a) (w 0x62007c00f0d7a 0xc11d4019805a 0x1b6001827a80bb 0x8f203fc0030471)) (q (w 0xc11f40858006 0x226001821e810f 0x9f2045c00304fd 0xc14b408d8006) (w 0x24e00182f08123 0xe9a04bc00301bd 0xc0a040998006 0x27600183c68137))) (q (q (w 0xf62051c0030791 0xc07140a58006 0x2b600184468153 0x33a057c0030891) (w 0xc15c40b38006 0x2ee001810a816f 0x11ea05ec00308c5 0xc24440bf8006)) (q (w 0x33e00184be8193 0x133a06ac003029d 0xc26c40d78006 0x37e00181b681b3) (w 0x4a2071c00309c5 0xc27440e58006 0x3ce00181cc81db 0x1207ac00304ed))))) (q (q (q (q (w 0xc14440058006 0x3e6001815081ef 0x13aa07fc00304b1 0xc12d41018006) (w 0x1e00180068207 0x73a082c0030295 0xc0a241078006 0x43600181d08217)) (q (w 0x51a087c00303b9 0xc069411b8006 0xe00180a081a7 0xcb2050c0a7104d) (w 0x1fc2053c0db0106 0x2f640d740db82a6 0x33fc2de8527184a 0xa3c0068987104a))) (q (q (w 0x23c10288ff0522 0x1e2006c3930b46 0x2c3f040798232 0x23e0818b8a8017) (w 0x3cc0dc41198016 0xf4462185310b12 0x3441ed8033079a 0x1214090403388d6)) (q (w 0x2234372889300e6 0x19d42d0857908b2 0xaa453f866f0ce6 0x7425682ab03a6) (w 0x13cc1028119077e 0x1ac00288150a82 0x19f41ca40738ffe 0x2e42088485007a)))) (q (q (q (w 0x64426d84530312 0x223449c889314e2 0x19d433b88f112de 0x12b4336866f0ce2) (w 0x24342a0806b09e6 0x1cc1468ae302be 0x4641df801d0112 0x1ac10287ff104e)) (q (w 0x209c0198005102a 0xf607481668067 0x47407a8c750e29 0x10c1938365007a) (w 0x2ddc089817d0ab2 0x274c0258c1903d6 0xa7c04f847d008e 0x1ac002808901a2))) (q (q (w 0x209c01988290b5a 0x26e40548ca6807b 0xf42ff8983053a 0xcc41388290b5a) (w 0xf61ed82468067 0x1e2021cb290b81 0x10a025c06b000a 0x10e2d187ff0826)) (q (w 0x1c842c0803d0c89 0x57c021846b0096 0xa340688ae304a2 0x168c10284f311fe) (w 0xcc08c806b0112 0x1ec005102a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560118003802200670248),(1,125906028175517),(2,1892581),(3,990910679573004421),(4,2040039),(5,16644874324),(6,314474552821523209208591826985),(7,1563316824169782199726043628278529343710469932648518664233),(8,117112150016204),(9,9799082121),(10,10134634628),(11,70126184012817579743232196),(12,9408870923966960869521),(13,14631420108),(14,876630),(16,58488547095799759462919609156178034716),(17,4612122919274128392221),(18,855785096216961064),(19,118209446772902),(20,32039855012066195602448421),(21,1135023664799686749),(22,14631444625),(23,140200081653800),(24,17114603733),(25,136354811535484),(26,138555177050236),(27,311998672742952454156351832105),(28,267919560965798187113627404855653998237746651464056876),(29,1035883995831386196),(30,136354811535487),(31,8302034751048259993757),(34,1139548160517644445),(35,1148544363246387241),(36,563009332753801245),(37,69219305207674272847552657),(38,8560226106688616677511),(39,1139533865390080096),(40,101167015649319),(41,2751643665),(45,871541827770187700955177476100),(46,12349489316),(47,9195020328),(49,1139529467276066973),(50,15101280465),(51,1144053407936053374),(53,1876008),(54,12752191638),(55,14430150752),(56,17114800260),(58,17114800353),(59,140203236384913),(61,309517050045350568138136485917),(62,3837359667075728326673),(63,12617973938),(64,136903559970902),(65,136903559970901),(66,12617924772),(67,12617973924),(68,179),(69,16980091037),(70,16980091053),(71,16711983319),(72,16711647396),(73,1507478),(74,1878069771070382116),(75,12685000861),(76,2039972),(77,2039996),(78,17181909224),(79,140202162405542),(80,16912449632),(81,12349489325),(82,1135012121807306908),(83,117661972267093),(84,16980091054),(86,125906430869637),(87,124807187726500),(89,140204578373788),(91,125350835830825),(93,101167016558749),(94,16711663751),(95,17114521784),(100,117108324352147),(103,140754468642973),(105,14429511720),(106,140199410892957),(107,12617973907),(108,9408979013656217125021),(109,14362132566),(110,56826647007792228429851712042479697924),(111,17114833145),(112,9298010288047657279635),(113,17181909208),(114,140204712935634),(115,16711950376),(117,572025879401316414),(118,140204444491992),(119,126035128867289459990372393),(120,140204712845525),(123,12349390998),(124,6789203528585176719452),(125,1148554259455467645),(126,7674638251220450508936),(127,58488181990140950342168154815927992324),(128,14161477796),(129,2039993),(130,11074052136),(131,1515560),(132,139103322153094),(133,11611185192),(134,16979959848),(135,1148554805251293224),(141,9187451444432892387376),(143,101166815166614),(145,563017030408970281),(146,70124671235668553455927336),(149,9798992004),(153,1013428677710069917),(154,563006585048678441),(157,210564999929897),(158,8389402701),(164,1564844),(170,14647831738915857178653),(173,1026915284114505769),(174,16711868456),(180,11745419304),(181,10134519894),(182,1013430876934627488),(183,11208286248),(184,15503515688),(187,1612345298226176079),(189,563009333559517271),(190,1035923583015108649),(191,1117020816129425449),(199,9408875425915441774749),(201,140204511453359),(202,57733181584610906826932264),(204,572025879065829424),(207,8322211925),(209,6510329873),(211,9408879932265996083390),(213,314468810239367562986642751529),(218,1445725305884565583),(221,16712015912),(223,1148544910921973800),(226,15638257704),(227,139649050722388),(228,16711622696),(233,572024230267830320),(236,876646),(248,138555176984700),(250,175930383654953),(254,125354795368533),(255,9335174020755993845800),(265,314468810091793610395691065373),(270,42373807876993154364377911765996060713),(273,17181958359),(280,193522435891277),(282,77078245408401843301826655),(365,572025879065829438),(378,14227914836),(379,2576175536713918192893777442152514),(381,1035945575865442438),(385,139104932864213),(389,126454307012693),(408,139103053717710),(409,197370861035621),(430,153937466695687),(490,15101255893),(512,1153060608130375893),(535,121510330744989),(536,138003206545604),(559,1603350193733673028),(563,572025879401029680),(597,15436906723),(603,13134644787616005259300),(649,68726255484969),(652,14295474323),(678,7748194942240954539450896461873196),(682,193520556679197),(704,1333122667058085905),(748,9335169523762027266236),(791,563017030140936221),(794,3449113),(799,1139547610023649464),(804,3375145),(821,4686036001307274756137),(827,3547457),(839,14610298737421724516418),(849,3449175),(864,3416421),(865,3449189),(871,3449191),(882,3481969),(889,1139534415280120018),(893,118209849475135),(915,140204444491960),(950,68726725247017),(990,2751643656),(1007,53332622934064),(1050,1720444885033271343),(1058,3383639),(1062,4612235513113774637133),(1070,138003475005653),(1073,3383679),(1085,3121473),(1093,140200082030742),(1097,3514721),(1100,124828379849043921597087831),(1118,262470492037476332793191841836),(1144,3383655),(1145,1720444883154198590),(1147,119996218165282677155143698),(1151,572025879065509936),(1153,3121509),(1158,2621481),(1171,15532901661179784798246),(1176,139104932864184),(1180,3449129),(1184,15503335559),(1191,137454121820307),(1206,38387896264764402096791593),(1209,17114833121),(1215,68727664902206),(1232,1783483730447679532),(1244,17114325164),(1251,3407913),(1253,572025878663102551),(1255,138551150108828),(1271,38388006954236043609112624),(1309,13208364209916567396390),(1315,101167016493119),(1317,1139540462862303355),(1328,1117016417613029573),(1344,136354743525417),(1351,968383331761438748),(1356,108208011408953200889102437),(1359,208915733127269),(1385,21475876923),(1389,10920940921525859852293),(1396,1333122667058069521),(1401,69827176415294),(1408,572025878663118940),(1414,140202162454706),(1417,13577366645385034596400),(1418,9408965499558397796542),(1422,6087911990265022586897),(1436,127005539819670),(1442,127005942497455),(1446,1044953874766004359),(1447,127006345150599),(1448,1035950524204638342),(1454,3579091739247999860758),(1480,1603340847884836900),(1491,1139529467276009605),(1503,130307430326444),(1507,1153045214430691535),(1527,140199679279254),(1563,193520556818509),(1578,1720444885033345086),(1593,122060287959238),(1603,104465954029703),(1637,16644235396),(1638,9371990951566763212966),(1641,16644276309),(1643,123155772080213),(1652,119860459266183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xe044800301a9 0xcc01e80fb1051 0x12c2c087208067 0x2fc14f809f02be) (w 0x22415586711272 0x1440a84f3040a 0x20a4019846900d6 0x125c10e4043807a)) (q (w 0xa340688223008e 0x20a401984690086 0x1ac0028089007a 0x40c0494033811e) (w 0x10e20989ca807b 0x1fc2023c9cf02f9 0x340cf40338066 0x2c40a881b0f92))) (q (q (w 0x3603580050066 0x1ec390800f0e7d 0xdc1bb837f06f6 0x1f240cf8205095a) (w 0x20a440d8005102a 0xcc005806b001a 0x4440f48002801f 0xe14f808904ae)) (q (w 0x16400180c10f79 0x45c0c780190e42 0x1ffc238829f000a 0x1ac0068829001e) (w 0x4aa001c00b19a6 0xf406680c7015a 0xe04480030206 0x34405b81070125)))) (q (q (q (w 0x41402e40058006 0x5a4054807e8017 0x224086814904aa 0x32c049400d820e) (w 0x41c069800b0256 0x14037400f8112 0x1bea002c7f10fc2 0xbdc41340198112)) (q (w 0x5240b8810d102a 0x41c068825101ee 0x1f2440587ff016e 0xc0028089003a) (w 0x41404340058fe2 0x24a00ec0d70256 0x5ac04940338182 0x140e480890016))) (q (q (w 0x12e00180b7007b 0x1ae10283df0235 0x2402587f9007a 0x2dc3f34005800a) (w 0x16001803d000a 0xf60838169023d 0x12e083816f190d 0x5a40b780a90039)) (q (w 0x524127406f820e 0x1f62037c06f021a 0x2d72021c0030086 0x115c1c984130066) (w 0x8447b868e8067 0x1f7a010cc37033e 0x1ce22b81fb0426 0x1e6148828f1341))))) (q (q (q (q (w 0x8203dc5ab15e5 0x218c31a889311e6 0x19b43388675036a 0x2ac03d89a103ea) (w 0x1cc03c807308ae 0x206c3e4845702aa 0x1ce09d88348043 0x1a03cc0a302b5)) (q (w 0x28c03f815b0b9a 0x38c08180890132 0x181c07140078006 0x1ee2dd85db07ca) (w 0x1b3c4498ad30071 0x1c3438886770d46 0x2c04204854d0e26 0x1f743d782f509e2))) (q (q (w 0x48c03981030066 0x1422b8043109a 0xc40540338b46 0x41c03788268073) (w 0x8439f40438112 0x18240218827019e 0x67c3f080050bb6 0x291c0754021800a)) (q (w 0x41c39f80bb02d2 0xe4290862f0112 0x842d1800508ae 0x151c1bb89ee8087) (w 0x5ec0918467117a 0x1f2440d8205109a 0x2a0401c852112da 0x168c00284570086)))) (q (q (q (w 0x38a010c0030042 0x1ba01cc60703e2 0x176c01c81c90112 0xf9400340438042) (w 0x176c01c8043000f 0xe6010807b0042 0x10c08188990c91 0x20c3ec82f509de)) (q (w 0x840028457077e 0x1662021c0030072 0x181c01081c90376 0xcc2ed80430b76) (w 0x8601080390086 0x1ffc400800703fd 0x3152003c021000a 0x23c44318a3b00a2))) (q (q (w 0x1fe42778541000e 0x40c04487f70012 0xce00180210ffe 0x1c01986f9153d) (w 0x1e00180210fee 0x93c0dd828d0cd5 0x57c0448103013a 0x176c30383331476)) (q (w 0x15040cf83bf009e 0x1ffc00487f909de 0x1fdc00280070fae 0xf2002c0030042) (w 0x2c05d8519002a 0x41c03f40078112 0x5a405440158112 0x2240868015004e)))))) (q (q (q (q (q (w 0x11ac1ed803e802b 0x332c0064021822e 0x17c000400d8016 0x384064400182de) (w 0x2c00e812b0146 0x1b40828cca803b 0x2c6654027810e 0x2240138097007a)) (q (w 0xc03c805c804f 0x332c000801c8067 0x6044800b000e 0x2f4127804700fd) (w 0xe608180890012 0x120c050890d0029 0x11ac6394015800a 0x23c440583db1532))) (q (q (w 0x540078a810cda 0x25fa007c003000a 0x14842d181070032 0x1cfa00ac0031016) (w 0x1f8400cc0490042 0x148400a800507aa 0x3e00780031016 0xf7401a860301c5)) (q (w 0x46c4024015800a 0x81400283dd0012 0xf6001800f02ba 0xfe007806b02b9) (w 0x840248a8f07a1 0xfc01d846b01a2 0x540ae803d0a42 0x120c007800907ba)))) (q (q (q (w 0x2043f8400f800a 0xa344bf4015801e 0x28ec0af824f0043 0x36c2a084ef0666) (w 0x41c00a85a30a42 0xc044800f0fd2 0x540cc80da8077 0x3c3f4803b040a)) (q (w 0x240c54f400f8006 0x167409884ed096e 0x4cc1de8101057e 0x5600283e3086e) (w 0x28404481070019 0x5a006c0050906 0x2f1c032801b0592 0x10d400783bf0802))) (q (q (w 0x5e001800507c2 0xf841c480110de5 0x29845a6401b800a 0x5fc1f08109093a) (w 0x120c0508435001a 0x3c0cf87e1000a 0xf840b6801b0006 0x1424180a1086a)) (q (w 0x6e007819f0fc2 0x175c054817504ad 0x42421a808910ba 0x21201dc00507c2) (w 0x2242e58bbf0396 0x234525403d8006 0xec146814903a6 0x6c24c8b4d007a))))) (q (q (q (q (w 0x3342a083e1040a 0x10d440a80170212 0x67c3f0800d02fe 0x1424180a1001e) (w 0x4c404240178006 0xaac338893915d2 0x2ce414687210152 0x5c0668b4f1282)) (q (w 0x120c05080890212 0x814007819f0fc2 0xc0068a81000a 0x5e14682da801b) (w 0x71400e88150096 0x202c00080071996 0x224005800d0b76 0x9a000c003020e))) (q (q (w 0x3405a873f002e 0x43f081071016 0x49405740018006 0x2d146658ccd020a) (w 0x20540b881c504a6 0x41c04485db0002 0x243443d8a9e8003 0xc000800d1016)) (q (w 0x1e0d5876c8003 0x1424189310141 0x12006c0010206 0x262002c00101ce) (w 0x57c4868671124e 0x13cc47f828d049e 0x81400081030112 0xe200bc00d000a)))) (q (q (q (w 0x16ec08180150042 0x201429080050b46 0x340008009002e 0x1c3ed40158006) (w 0x1efc4028521002a 0x24007801703b2 0xc002800d0002 0xef416480108003)) (q (w 0xc08a80d8800b 0x11541708022800f 0x4ac059894e801b 0x22414e8024801f) (w 0x71c02e4011820e 0x21a00ac1070112 0x1044dc810b032a 0x3c0b78253049e))) (q (q (w 0x41c044800b0176 0x25c043400b8022 0x20a4083802e801f 0x3c66940178002) (w 0x41c0088017020a 0x12ac414800b0fc2 0x3e0018001099a 0x41c41481bf1029)) (q (w 0x3e000800f0112 0x10c41de8193085d 0x560008014802f 0x25c04880d7021d) (w 0x46008800f0392 0x1b0c22f80290965 0x3409e85c30dfe 0x5ec00887330056))))))) (q (q (q (q (q (q (w 0x13bc290815d0faa 0x1f6c3ee87d9094e 0x5406f800b0fc6 0xc00780090956) (w 0x19c303809c801b 0x4007815d0376 0x7600181fc8037 0xc2c010c08901f1)) (q (w 0x240ae8083003a 0x37c008802b0392 0xeac00784830036 0x1c9c3eb400d801a) (w 0x12ac0e480150016 0xc006800f0012 0x200c073800e8017 0x335a00ac001001a))) (q (q (w 0x4400581c90e4e 0x2e006800f002a 0x117c0bb80291721 0xb4400b400d8a42) (w 0x2c04480bb0066 0x4604a89c6801f 0x13d427980091009 0x56001800b1502)) (q (w 0x40e380991051 0x1f9c0788800802f 0x6e0058003016e 0x40c007829f0071) (w 0x2c00b882707ca 0xb24674812a8047 0xb418f832105a2 0x3944a7839f0026)))) (q (q (q (w 0x37c2d684ab02fe 0x56a012c0030016 0x18c5d380450396 0xeda013c0030016) (w 0x8d2002c331000a 0x47402981a30182 0x133401280298e42 0xa7c2d680270ffe)) (q (w 0x69a012c00b01be 0x9440a800508fe 0x2c72002c0df053e 0x11404287210a3e) (w 0x16b400a808b000e 0xa43ff40078016 0xbea012c00b099a 0x13418d8b51162a))) (q (q (w 0xecc0128013005a 0x5fc072894f073e 0x16b41df84cd0956 0x37c3ff8007053e) (w 0x4e001800b0112 0x1934058889301fd 0x57c03e81890832 0x30406180c517de)) (q (w 0x1640448205002a 0x9600580530016 0x193400f889300b5 0x4c40e5818502b6) (w 0x57c05480850bb2 0x540608bef1672 0x2c06f8089040a 0x1ef4005401f8006))))) (q (q (q (q (w 0x224c2aa80fe804f 0x15c48686750156 0xcc400f802700aa 0x2054012872100ee) (w 0x14003873f0026 0x37c3ff881b0f92 0x5c00d80230112 0x3406e40058016)) (q (w 0x2b6c1ae8b130462 0x24e431a86e51126 0x19d442288f10d82 0x19b433786710ce6) (w 0x148405b817b002a 0x1e48680030016 0x81440d880b0f92 0x36001800b000a))) (q (q (w 0x40c00780a50071 0x16ec00b800d07ca 0x360058089000a 0x1ffc00481350ff1) (w 0x1400687f70f6e 0x20a2002c0030016 0x3600280010062 0x1400683030069)) (q (w 0x4e0008828801f 0x20643e88135101d 0xf84006800901da 0x2c000800f000a) (w 0x37c3f040058006 0x3600080050fca 0x1f5c00680070fc5 0x1ebc3ec87dd040a)))) (q (q (q (w 0x1d4001800b000a 0x400287e10fca 0xc05b87fe800b 0xeac00240078016) (w 0x104c289880a801b 0x2c3ff8007033e 0x62003c003000a 0x2c002880b0a42)) (q (w 0x120c4b980a10006 0x3ba003c013000e 0x144058521002a 0x2c4e380030016) (w 0x1c002800d014e 0xefc05b8802800f 0x3600080030016 0x2c04c81310021))) (q (q (w 0x18fc09a8034801f 0x203c40c800d0206 0x2c00380090fa2 0x2c32006c0010006) (w 0x3400380890206 0x25c0ef80fc801b 0x26c0348061049e 0x1c414f888b0e3e)) (q (w 0xdc00e837506fe 0x203c3fb80890206 0x1c0068083100e 0x400580050006) (w 0x104c08180208023 0x14003800d0106 0x4c3db81348027 0x1c00680830022)))))) (q (q (w 0x3a008c0050016 0x240088805002a 0x14003800d0106 0x3b440740118006) (w 0xc0008011000e 0x3400780828007 0x441f3800309e2 0xe002800b000e)) (w 0x2400180751031 0x8011000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h28 h30 h32 h44 h56 h58 h59 h60 h64 h79 h91 h100 h120 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4139,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2322 101),Z3296⟩,⟨(R u79 Z335 79),Z1546,Z2429,Z3641⟩,⟨(R u79 Z757 79),(R u100 Z1848 100),(R u100 Z2683 100),Z3877⟩,⟨Z990,(R Z2033 u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4021⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4159,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u121 Z1268 121),Z2349,Z3337⟩,⟨Z406,(R u79 Z1599 79),Z2486,Z3718⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1870 100),(R u56 Z2764 56),(R Z3915 u60 60)⟩,⟨(R u21 Z1045 21),(R u121 Z2100 121),Z3105,Z4042⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1369 91),Z2373,Z3501⟩,⟨Z512,Z1729,Z2586,Z3776⟩,⟨Z904,(R u37 Z1911 37),(R u56 Z2811 56),Z3959⟩,⟨(R u85 Z1104 85),Z2188,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4090⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1446 u76 76) u96 96),Z2409,Z3568⟩,⟨(R u79 Z656 79),Z1782,Z2639,Z3827⟩,⟨Z943,(R u101 Z1985 101),(R u56 Z2865 56),Z4001⟩,⟨(R u85 Z1157 85),(R u100 Z2260 100),Z3227,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 (R u32 Z1202 32) 56),Z2332,(R (R Z3315 u96 96) u120 120)⟩,⟨(R Z349 u69 69),(R Z1550 u96 96),(R (R Z2459 u16 16) u64 64),Z3651⟩,⟨(R u79 Z771 79),(R u100 Z1854 100),(R u100 Z2693 100),Z3881⟩,⟨(R Z1014 u28 28),(R u100 Z2048 100),(R u121 Z2942 121),Z4026⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1280 121),Z2358,Z3395⟩,⟨(R Z455 u74 74),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R u121 Z2516 121),Z3724⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u56 Z2768 56),Z3942⟩,⟨(R u85 Z1061 85),Z2112,(R u57 Z3117 57),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1375 91),Z2378,Z3510⟩,⟨(R u79 Z551 79),(R u100 Z1749 100),(R Z2592 u122 122),Z3783⟩,⟨Z922,(R u101 Z1934 101),(R u56 Z2815 56),Z3983⟩,⟨(R u85 Z1108 85),(R (R Z2195 u44 44) u59 59),Z3198,(R Z4097 u60 60)⟩⟩,⟨⟨Z284,(R u85 Z1481 85),Z2414,Z3612⟩,⟨Z701,(R u100 Z1796 100),(R Z2645 u123 123),Z3832⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),(R u56 Z2875 56),Z4005⟩,⟨(R u85 Z1167 85),(R Z2272 u76 76),(R (R Z3234 u59 59) u64 64),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1232 u96 96) u120 120),Z2340,Z3321⟩,⟨Z391,(R u32 Z1562 32),Z2469,Z3666⟩,⟨(R u79 Z775 79),(R u100 Z1862 100),(R u37 (R u21 Z2716 21) 37),Z3885⟩,⟨Z1033,Z2064,Z3095,(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),Z1316,Z2365,Z3432⟩,⟨(R u12 (R u10 Z470 10) 12),(R u37 (R u1 Z1672 1) 37),(R Z2562 u58 58),Z3758⟩,⟨Z883,(R u101 Z1898 101),Z2796,Z3948⟩,⟨(R u85 Z1066 85),Z2144,(R u121 Z3138 121),Z4082⟩⟩,⟨⟨Z141,(R (R u91 Z1390 91) u123 123),Z2383,Z3519⟩,⟨(R u91 (R u79 Z557 79) 91),(R u100 Z1753 100),Z2600,Z3789⟩,⟨Z926,Z1957,Z2849,Z3991⟩,⟨Z1128,(R Z2221 u123 123),(R Z3205 u122 122),Z4101⟩⟩,⟨⟨Z290,(R u85 Z1493 85),(R u79 Z2418 79),Z3616⟩,⟨(R Z718 u74 74),(R u100 Z1800 100),Z2651,Z3854⟩,⟨(R u91 Z971 91),(R u101 Z2000 101),(R (R u56 Z2883 56) u64 64),(R Z4011 u60 60)⟩,⟨Z1180,(R u37 Z2284 37),Z3246,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),Z2344,Z3327⟩,⟨Z402,(R u79 Z1595 79),Z2481,Z3708⟩,⟨(R u79 Z812 79),(R u100 Z1866 100),(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨Z1038,(R u57 Z2076 57),(R (R Z3100 u122 122) u123 123),Z4037⟩⟩,⟨⟨Z88,(R (R Z1337 u74 74) u122 122),Z2369,Z3437⟩,⟨(R u12 (R u10 Z474 10) 12),(R u101 (R u65 Z1698 65) 101),Z2571,Z3762⟩,⟨Z898,(R u37 Z1906 37),(R Z2800 u120 120),Z3953⟩,⟨Z1076,(R (R Z2167 u74 74) u122 122),Z3155,Z4086⟩⟩,⟨⟨(R u12 Z158 12),(R u91 Z1422 91),Z2390,Z3525⟩,⟨(R u79 Z645 79),Z1757,(R Z2618 u59 59),Z3817⟩,⟨Z930,(R u37 Z1961 37),(R Z2855 u120 120),Z3997⟩,⟨(R u21 Z1140 21),Z2252,(R Z3210 u122 122),Z4116⟩⟩,⟨⟨(R Z298 u69 69),Z1536,Z2425,Z3620⟩,⟨(R Z723 u74 74),Z1811,(R u100 Z2676 100),Z3873⟩,⟨Z981,(R u56 Z2021 56),(R u57 Z2924 57),Z4015⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u101 Z2313 101),(R Z3262 u123 123),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4140,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u32 Z1199 32),Z2325,Z3302⟩,⟨Z336,(R Z1547 u96 96),Z2435,Z3644⟩,⟨(R u79 Z761 79),(R u100 Z1850 100),(R u100 Z2687 100),Z3878⟩,⟨(R Z1010 u28 28),(R u100 Z2042 100),(R u121 Z2939 121),Z4023⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),Z2350,Z3339⟩,⟨(R u10 (R u1 Z408 1) 10),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2487,Z3719⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),(R u56 Z2765 56),Z3916⟩,⟨(R u21 Z1046 21),(R u121 Z2102 121),(R u57 Z3106 57),Z4043⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1370 91),Z2374,Z3505⟩,⟨(R u12 Z516 12),Z1732,(R Z2588 u122 122),Z3778⟩,⟨Z906,(R u37 Z1913 37),(R u56 Z2812 56),Z3960⟩,⟨(R u85 Z1105 85),(R (R Z2191 u44 44) u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4092⟩⟩,⟨⟨(R u100 Z183 100),Z1447,Z2411,Z3569⟩,⟨(R Z669 u69 69),Z1785,(R Z2641 u123 123),Z3828⟩,⟨Z946,(R u101 Z1986 101),(R u56 Z2869 56),Z4002⟩,⟨(R u85 Z1158 85),Z2261,Z3231,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4145 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1214,Z2333,(R (R Z3316 u96 96) u120 120)⟩,⟨Z353,(R Z1552 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3661⟩,⟨(R u79 Z772 79),(R u100 Z1858 100),(R Z2695 u120 120),Z3882⟩,⟨(R Z1015 u28 28),(R u100 Z2050 100),(R u121 Z2943 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1288,Z2359,Z3399⟩,⟨(R u12 (R u10 Z460 10) 12),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2537,Z3746⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),Z2770,Z3943⟩,⟨(R u85 Z1062 85),Z2117,(R u57 Z3118 57),Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1381 91),Z2379,Z3512⟩,⟨(R u91 Z554 91),(R u100 Z1750 100),(R Z2593 u122 122),Z3784⟩,⟨Z923,(R u101 Z1937 101),Z2823,Z3984⟩,⟨(R u85 Z1109 85),(R Z2217 u123 123),Z3199,(R Z4098 u60 60)⟩⟩,⟨⟨Z286,(R u85 Z1482 85),(R u79 Z2415 79),Z3613⟩,⟨Z705,(R u100 Z1797 100),(R Z2646 u123 123),Z3833⟩,⟨Z968,(R u101 Z1996 101),(R u56 Z2878 56),Z4006⟩,⟨(R u85 Z1168 85),Z2276,(R (R Z3236 u59 59) u64 64),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1233 u96 96) u120 120),Z2341,Z3322⟩,⟨Z392,(R (R Z1579 u15 15) u27 27),Z2470,Z3668⟩,⟨(R u79 Z776 79),(R u100 Z1863 100),(R u37 (R u21 Z2719 21) 37),Z3886⟩,⟨Z1035,(R u57 Z2067 57),Z3096,Z4032⟩⟩,⟨⟨(R u65 Z68 65),Z1319,Z2366,Z3433⟩,⟨(R u12 (R u10 Z471 10) 12),(R u37 (R u1 Z1677 1) 37),(R Z2563 u58 58),Z3759⟩,⟨Z894,(R u101 Z1901 101),Z2797,Z3950⟩,⟨(R u85 Z1068 85),Z2145,(R u121 Z3143 121),Z4083⟩⟩,⟨⟨(R u12 Z146 12),(R (R u91 Z1391 91) u123 123),Z2385,Z3521⟩,⟨(R u91 Z558 91),(R u100 Z1754 100),Z2613,Z3791⟩,⟨Z927,Z1958,Z2850,Z3992⟩,⟨(R u21 Z1130 21),(R Z2222 u123 123),(R Z3206 u122 122),Z4102⟩⟩,⟨⟨Z291,Z1496,Z2420,Z3617⟩,⟨(R Z719 u74 74),(R u100 Z1801 100),(R u56 Z2654 56),Z3861⟩,⟨Z972,Z2009,(R (R u56 Z2884 56) u64 64),(R Z4012 u60 60)⟩,⟨Z1182,(R u101 Z2304 101),(R Z3258 u123 123),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4156 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1245 57),Z2345,Z3328⟩,⟨Z403,(R u91 (R u79 Z1596 79) 91),Z2482,Z3710⟩,⟨Z818,(R u100 Z1867 100),(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z1039,(R u57 Z2080 57),(R (R Z3101 u122 122) u123 123),Z4039⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1338 u74 74) u122 122),Z2370,Z3439⟩,⟨(R u12 (R u10 Z475 10) 12),(R u101 (R u65 Z1703 65) 101),Z2574,Z3763⟩,⟨Z899,(R u37 Z1907 37),(R Z2802 u120 120),Z3954⟩,⟨(R u21 Z1077 21),(R (R Z2168 u74 74) u122 122),Z3158,Z4087⟩⟩,⟨⟨(R Z164 u36 36),(R u91 Z1424 91),Z2394,Z3559⟩,⟨(R u79 Z647 79),Z1758,(R Z2619 u59 59),Z3823⟩,⟨Z932,(R u37 Z1969 37),(R Z2856 u120 120),Z3998⟩,⟨(R u21 Z1144 21),(R u100 Z2254 100),Z3211,Z4117⟩⟩,⟨⟨(R u79 Z331 79),Z1543,(R u79 Z2426 79),Z3632⟩,⟨(R u79 Z751 79),Z1817,Z2677,Z3874⟩,⟨(R u91 Z982 91),(R u56 Z2025 56),(R u57 Z2925 57),Z4016⟩,⟨(R u32 Z1193 32),(R u101 Z2316 101),(R Z3263 u123 123),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2329,(R (R Z3312 u96 96) u120 120)⟩,⟨(R u79 Z343 79),(R Z1548 u96 96),Z2437,Z3645⟩,⟨(R u79 Z763 79),(R u100 Z1852 100),Z2688,Z3879⟩,⟨(R Z1011 u28 28),(R u100 Z2044 100),(R u121 Z2940 121),Z4024⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4161,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u121 (R u91 Z1274 91) 121),Z2354,Z3341⟩,⟨(R u65 Z447 65),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2488,Z3721⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56),Z3917⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R u57 Z3111 57),Z4044⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1372 91),Z2375,Z3508⟩,⟨(R u12 Z521 12),(R Z1734 u36 36),(R Z2589 u122 122),Z3780⟩,⟨Z920,(R u101 Z1932 101),(R u56 Z2813 56),Z3981⟩,⟨(R u85 Z1106 85),(R (R Z2193 u44 44) u59 59),Z3186,Z4093⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1475 85),(R u79 Z2412 79),Z3570⟩,⟨Z671,(R Z1787 u36 36),(R Z2642 u123 123),Z3829⟩,⟨(R Z957 u27 27),(R u101 Z1987 101),(R u56 Z2871 56),Z4003⟩,⟨(R u85 Z1159 85),(R u100 Z2263 100),(R (R Z3232 u59 59) u64 64),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1220,Z2335,Z3317⟩,⟨(R Z378 u16 16),Z1553,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3663⟩,⟨(R u79 Z773 79),(R u100 Z1859 100),Z2700,Z3883⟩,⟨Z1017,(R u100 Z2055 100),(R u121 Z2944 121),Z4028⟩⟩,⟨⟨(R u65 Z64 65),(R u10 Z1296 10),Z2361,Z3417⟩,⟨(R u12 (R u10 Z462 10) 12),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2541,Z3752⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),Z2771,Z3944⟩,⟨(R u85 Z1064 85),(R u10 Z2135 10),(R u121 Z3132 121),Z4049⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1384 91),Z2381,Z3514⟩,⟨(R u91 (R u79 Z555 79) 91),(R u100 Z1751 100),Z2594,Z3786⟩,⟨Z924,(R u101 Z1939 101),Z2824,Z3989⟩,⟨(R u85 Z1111 85),(R Z2219 u123 123),Z3200,Z4099⟩⟩,⟨⟨Z287,(R u85 Z1488 85),Z2416,Z3614⟩,⟨Z706,(R u100 Z1798 100),Z2647,Z3835⟩,⟨Z969,(R u101 Z1997 101),(R (R u56 Z2880 56) u64 64),Z4007⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3239,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4151 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1234 u96 96) u120 120),Z2342,Z3323⟩,⟨Z400,(R u91 (R u79 Z1591 79) 91),Z2477,Z3670⟩,⟨(R u79 Z805 79),(R u100 Z1864 100),(R u37 (R u21 Z2720 21) 37),Z3899⟩,⟨Z1036,(R u57 Z2070 57),Z3097,Z4033⟩⟩,⟨⟨(R u65 Z71 65),Z1325,Z2367,Z3434⟩,⟨(R u12 (R u10 Z472 10) 12),(R u37 (R u1 Z1678 1) 37),(R Z2565 u58 58),Z3760⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),Z2798,Z3951⟩,⟨(R u85 Z1073 85),(R Z2164 u122 122),(R u121 Z3144 121),Z4084⟩⟩,⟨⟨(R u12 Z149 12),(R (R u91 Z1392 91) u123 123),Z2387,Z3522⟩,⟨(R u12 (R u10 Z567 10) 12),Z1755,(R Z2615 u59 59),Z3792⟩,⟨Z928,(R u37 Z1959 37),Z2851,Z3995⟩,⟨(R u21 Z1131 21),Z2250,(R Z3207 u122 122),Z4114⟩⟩,⟨⟨(R Z295 u69 69),Z1532,(R u79 Z2421 79),Z3618⟩,⟨(R Z720 u74 74),Z1809,(R u56 Z2660 56),Z3866⟩,⟨(R u91 Z979 91),Z2011,(R (R u56 Z2885 56) u64 64),Z4013⟩,⟨(R u32 Z1187 32),(R u101 Z2310 101),(R Z3259 u123 123),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4157 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1256 u27 27),Z2346,Z3331⟩,⟨Z404,(R u91 Z1597 91),Z2483,Z3715⟩,⟨(R (R Z829 u76 76) u96 96),(R u100 Z1868 100),(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨Z1040,(R u121 Z2093 121),(R (R Z3102 u122 122) u123 123),Z4040⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1339 u74 74) u122 122),Z2371,Z3491⟩,⟨(R u10 Z477 10),(R u101 (R u65 Z1704 65) 101),Z2579,Z3764⟩,⟨Z901,(R u37 Z1908 37),(R Z2803 u120 120),Z3955⟩,⟨(R u21 Z1080 21),(R (R Z2169 u74 74) u122 122),(R (R Z3179 u58 58) u64 64),Z4088⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1429 91),Z2399,Z3560⟩,⟨(R u79 Z648 79),Z1763,Z2630,Z3825⟩,⟨Z933,(R u37 Z1970 37),(R u56 Z2862 56),Z3999⟩,⟨(R u21 Z1145 21),Z2255,Z3225,Z4118⟩⟩,⟨⟨Z333,Z1544,(R u79 Z2427 79),Z3635⟩,⟨(R u79 Z755 79),(R u100 Z1845 100),(R u100 Z2681 100),Z3875⟩,⟨Z985,(R u56 Z2027 56),(R u57 Z2926 57),Z4017⟩,⟨(R u56 Z1195 56),(R u101 Z2317 101),Z3291,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u56 Z1201 56),Z2330,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u79 Z346 79),(R Z1549 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3649⟩,⟨(R u79 Z765 79),(R u100 Z1853 100),(R u100 Z2689 100),Z3880⟩,⟨(R Z1013 u28 28),Z2046,(R u121 Z2941 121),Z4025⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4165 u60 60),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u121 (R u91 Z1277 91) 121),Z2356,Z3351⟩,⟨(R u65 Z450 65),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R u57 Z2490 57),Z3722⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R u56 Z2767 56),Z3941⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),(R u57 Z3112 57),Z4045⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1373 91),Z2376,Z3509⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1735 u36 36),(R Z2591 u122 122),Z3782⟩,⟨Z921,(R u101 Z1933 101),(R u56 Z2814 56),Z3982⟩,⟨(R u85 Z1107 85),(R (R Z2194 u44 44) u59 59),Z3187,Z4094⟩⟩,⟨⟨(R Z188 u76 76),(R u85 Z1478 85),Z2413,Z3610⟩,⟨(R u10 Z689 10),(R Z1788 u36 36),(R Z2644 u123 123),Z3830⟩,⟨(R Z962 u27 27),(R u101 Z1988 101),(R u56 Z2872 56),Z4004⟩,⟨(R u85 Z1166 85),(R u100 Z2266 100),(R (R Z3233 u59 59) u64 64),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1230 u96 96) u120 120),Z2339,Z3318⟩,⟨(R Z379 u16 16),(R u32 Z1557 32),Z2464,Z3665⟩,⟨(R u79 Z774 79),(R u100 Z1861 100),(R u37 (R u21 Z2710 21) 37),Z3884⟩,⟨Z1029,(R Z2061 u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4029⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2362,Z3420⟩,⟨(R u12 (R u10 Z463 10) 12),(R u37 (R u1 Z1666 1) 37),Z2560,Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),Z2778,Z3947⟩,⟨(R u85 Z1065 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121),Z4081⟩⟩,⟨⟨Z139,(R (R u91 Z1389 91) u123 123),Z2382,Z3515⟩,⟨(R u79 Z556 79),(R u100 Z1752 100),Z2597,Z3787⟩,⟨Z925,(R u101 Z1941 101),Z2832,Z3990⟩,⟨(R u85 Z1112 85),(R Z2220 u123 123),Z3204,Z4100⟩⟩,⟨⟨Z288,(R u85 Z1490 85),(R u79 Z2417 79),Z3615⟩,⟨Z717,(R u100 Z1799 100),(R u56 Z2648 56),Z3840⟩,⟨(R u91 Z970 91),(R u101 Z1998 101),(R (R u56 Z2881 56) u64 64),Z4008⟩,⟨(R u85 Z1171 85),(R u37 Z2281 37),Z3245,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,Z2343,Z3325⟩,⟨Z401,(R u91 Z1592 91),Z2480,Z3689⟩,⟨(R u79 Z807 79),(R u100 Z1865 100),(R u101 (R u85 Z2736 85) 101),Z3900⟩,⟨Z1037,(R u57 Z2074 57),(R (R Z3099 u122 122) u123 123),Z4036⟩⟩,⟨⟨(R Z87 u74 74),(R Z1336 u122 122),Z2368,Z3436⟩,⟨(R u12 (R u10 Z473 10) 12),(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58),Z3761⟩,⟨Z897,Z1905,Z2799,Z3952⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2166 u74 74) u122 122),(R u121 Z3150 121),Z4085⟩⟩,⟨⟨(R u12 Z155 12),(R (R u91 Z1393 91) u123 123),Z2388,Z3524⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1756,(R Z2616 u59 59),Z3816⟩,⟨Z929,(R u37 Z1960 37),Z2852,Z3996⟩,⟨(R u21 Z1133 21),(R u100 Z2251 100),(R Z3209 u122 122),Z4115⟩⟩,⟨⟨(R Z296 u69 69),Z1533,(R u79 Z2424 79),Z3619⟩,⟨(R Z722 u74 74),Z1810,Z2675,Z3868⟩,⟨(R u91 Z980 91),(R u56 Z2019 56),(R u57 Z2923 57),Z4014⟩,⟨(R u56 Z1189 56),(R u101 Z2311 101),(R Z3260 u123 123),Z4133⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R u121 (R u91 Z1265 91) 121),Z2348,Z3333⟩,⟨Z405,(R u91 (R u79 Z1598 79) 91),Z2484,Z3716⟩,⟨Z830,(R u100 Z1869 100),Z2753,Z3910⟩,⟨Z1041,(R u121 Z2096 121),(R Z3104 u122 122),Z4041⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1340 u74 74) u122 122),Z2372,Z3495⟩,⟨(R u10 Z484 10),Z1712,Z2583,Z3775⟩,⟨Z903,(R u37 Z1910 37),Z2806,(R Z3958 u60 60)⟩,⟨(R u85 Z1103 85),Z2170,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4089⟩⟩,⟨⟨(R u100 Z177 100),Z1435,(R Z2404 u15 15),Z3564⟩,⟨Z651,Z1765,Z2636,Z3826⟩,⟨Z936,(R u37 Z1972 37),(R u56 Z2863 56),Z4000⟩,⟨(R u85 Z1156 85),(R u100 Z2257 100),Z3226,Z4119⟩⟩,⟨⟨(R u79 Z334 79),Z1545,(R u79 Z2428 79),Z3639⟩,⟨(R u79 Z756 79),(R u100 Z1846 100),Z2682,Z3876⟩,⟨Z989,(R u56 Z2031 56),(R u57 Z2927 57),Z4020⟩,⟨(R u32 Z1196 32),(R u101 Z2320 101),Z3293,(R Z4138 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
