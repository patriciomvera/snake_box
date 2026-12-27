import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2598645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889193596) (lf 57349) (lf 57349)) (lf 3959873587) (lf 52232641470535) (lf 69827176546398)) (node (lf 7674638256168252850312) (lf 69823350956091) (lf 17114587355) (lf 3178821)) (node (lf 29139809902597) (lf 56630151028807) (lf 128108608430249) (lf 1335350)) (node (lf 1417261) (lf 7449747535) (lf 2056419) (lf 136352327729216))) (node (node (lf 11074084997) (lf 1098981675319459988) (lf 14832853147) (lf 141304224751841)) (node (lf 116560313360516) (lf 1144019871287689390) (lf 1153045214564941984) (lf 3178833)) (node (lf 56628003282983) (lf 44535120437257) (lf 8389501005) (lf 105564391079976)) (node (lf 15906218125) (lf 1712209) (lf 16443416757) (lf 16644595832))) (node (node (lf 9740061023700435124228) (lf 12550824091) (lf 8389402717) (lf 3326211)) (node (lf 6241624085) (lf 869299194305052832) (lf 1099008067021340836) (lf 3342701)) (node (lf 26940786663433) (lf 1695949) (lf 110621361574202983892762670) (lf 13087703092)) (node (lf 16040452263) (lf 114912724066449) (lf 8523833435) (lf 126458065109076))) (node (node (lf 112161729937549) (lf 4094074925) (lf 1135030266232471756) (lf 3309863)) (node (lf 15100813457) (lf 42336097181701) (lf 1908841) (lf 9664118800)) (node (lf 1044931881915941000) (lf 5167947789) (lf 1007715) (lf 15033172022)) (node (lf 4362477585) (lf 1744981) (lf 141304224768221) (lf 136354475212896)))) (node (node (node (lf 1335429) (lf 102266662445218) (lf 6308945990) (lf 9445881521099734106334)) (node (lf 1220629) (lf 69823216705591) (lf 53332690051105) (lf 3162439)) (node (lf 99517413531813) (lf 56630687948871) (lf 136904835670185) (lf 13423108168)) (node (lf 4094009381) (lf 7449862223) (lf 1859763) (lf 13423370312))) (node (node (lf 13221601413) (lf 3691397158) (lf 1810525) (lf 1157564759124410592)) (node (lf 1270064576834265106) (lf 35738289143856) (lf 1859683) (lf 3277151)) (node (lf 56628540203047) (lf 468418346611146760) (lf 16980484301) (lf 116559507521576)) (node (lf 7449485359) (lf 53331750395977) (lf 2039929) (lf 17047249022))) (node (node (lf 13490004101) (lf 35738222026805) (lf 8389369933) (lf 3178765)) (node (lf 1826959) (lf 1153027620231053472) (lf 495453140528414790) (lf 3309935)) (node (lf 468400752277372936) (lf 1695939) (lf 1076488969238724782) (lf 123157382692916)) (node (lf 8781505959783715618958) (lf 941365585509941392) (lf 17114833147) (lf 138552693194836))) (node (node (lf 11745239183) (lf 106115557187765) (lf 53332690001999) (lf 3244331)) (node (lf 15101075617) (lf 11953868503918561476612) (lf 66527500755017) (lf 116557896908816)) (node (lf 876603) (lf 14832771277) (lf 811059) (lf 16643981366)) (node (lf 106114751783057) (lf 50583239802900) (lf 141304224522429) (lf 15772467302)))) (node (node (node (lf 1409359877) (lf 32988906012692) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 3556941829) (lf 11732696719070832541742) (lf 53332622835744) (lf 3293511)) (node (lf 11342749829) (lf 127007486189767) (lf 909419) (lf 15436374118)) (node (lf 12685025453) (lf 14966989007) (lf 2040053) (lf 1597526))) (node (node (lf 7231862348606289805445) (lf 4094124083) (lf 68725718605909) (lf 1157563659344150720)) (node (lf 4093911067) (lf 35738154827808) (lf 15906709669) (lf 3162467)) (node (lf 88859811120685952352403462) (lf 1044945627757707400) (lf 1957999) (lf 11275165736)) (node (lf 4228243471) (lf 53331750363153) (lf 140754200477940) (lf 126457259802696))) (node (node (lf 110512261177481) (lf 68723570860085) (lf 123709890928845) (lf 3178789)) (node (lf 4362346513) (lf 680003) (lf 135805726957799) (lf 3195259)) (node (lf 128104984289447) (lf 1925339) (lf 7449976881) (lf 136351522422836)) (node (lf 4362477615) (lf 1728595) (lf 17114816699) (lf 876630))) (node (node (lf 1187857) (lf 139101174472885) (lf 69825364418639) (lf 3178801)) (node (lf 417827) (lf 117111478853765) (lf 8121032745) (lf 9664552976)) (node (lf 1532077) (lf 13758931085) (lf 2056437) (lf 13087801408)) (node (lf 106114751733905) (lf 117112149942421) (lf 9445872513900345000124) (lf 16643981419)))) (node (node (node (lf 4630683653) (lf 1098981675319574692) (lf 4501428942933745877018) (lf 141304359002305)) (node (lf 12147925125) (lf 140200686117039) (lf 141302345474209) (lf 3244363)) (node (lf 6641602578041397330052) (lf 1646665) (lf 1958123) (lf 16912769148)) (node (lf 11611185293) (lf 13893165199) (lf 16980549845) (lf 876611))) (node (node (lf 1122313) (lf 8254906427) (lf 68725987057749) (lf 3227907)) (node (lf 4093911061) (lf 106115557105825) (lf 1099008067021586596) (lf 3342691)) (node (lf 126455515504802) (lf 876621) (lf 8523735119) (lf 139649252048936)) (node (lf 12819243183) (lf 123709085573321) (lf 2056315) (lf 138551887888456))) (node (node (lf 95117487743109) (lf 68723839311925) (lf 1008927827197329612) (lf 3309861)) (node (lf 1319057) (lf 1728707) (lf 8781695141208057757862) (lf 3342715)) (node (lf 792726454291169416) (lf 6241787981) (lf 60480388137008) (lf 1597494)) (node (lf 4362477613) (lf 6107619411) (lf 68727664902204) (lf 17046683734))) (node (node (lf 6493974569610265067656) (lf 1135012671898730668) (lf 15101321435) (lf 3211583)) (node (lf 1466531) (lf 14295801989) (lf 15638257865) (lf 139647641436176)) (node (lf 1925295) (lf 8707854109071898083468) (lf 2056439) (lf 123158187999296)) (node (lf 1466419) (lf 1098999269653364884) (lf 2089087) (lf 17046683755))))) (node (node (node (node (lf 155653) (lf 3691405331) (lf 51682885648454) (lf 69827176546366)) (node (lf 7674638256168252833928) (lf 35738356211759) (lf 17114587343) (lf 3227973)) (node (lf 29140078338053) (lf 43435608825863) (lf 16712016073) (lf 12886237248)) (node (lf 3288703013) (lf 6375989319) (lf 2056403) (lf 138551351017536))) (node (node (lf 13221568645) (lf 34638307680295) (lf 14967070875) (lf 141304224751809)) (node (lf 1319061) (lf 1581121) (lf 9445746397716005126304) (lf 3211601)) (node (lf 30239321546759) (lf 468418346611163204) (lf 8389500973) (lf 11274838056)) (node (lf 1433647) (lf 53331750412361) (lf 17114800375) (lf 16912449603))) (node (node (lf 9740205138888510980100) (lf 16845856923) (lf 68725718556749) (lf 3350935)) (node (lf 414364153214615564) (lf 1153027620231151792) (lf 1892455) (lf 3211631)) (node (lf 26940786647049) (lf 1679555) (lf 140203773452495) (lf 109963242962996)) (node (lf 12819226767) (lf 123709085556881) (lf 8523833403) (lf 14227955796))) (node (node (lf 112161729912964) (lf 68723570810925) (lf 1826911) (lf 3326247)) (node (lf 15101075617) (lf 46734143692805) (lf 8121032807) (lf 105562780467216)) (node (lf 385069) (lf 7315628109) (lf 1007699) (lf 15435874358)) (node (lf 91880723694654925561987088) (lf 51132995624981) (lf 141304224719037) (lf 138553498501216)))) (node (node (node (lf 1597573) (lf 1482805) (lf 51682885648454) (lf 9445881521099734106302)) (node (lf 3556941843) (lf 69823216672815) (lf 53332689952801) (lf 3211591)) (node (lf 11611218085) (lf 56630687883271) (lf 1117020816129196200) (lf 14228414548)) (node (lf 7315234853) (lf 7449731087) (lf 1728691) (lf 14227767363))) (node (node (lf 11074183301) (lf 4161200166) (lf 53332555817045) (lf 1157564759124410560)) (node (lf 14698373275) (lf 35738289143840) (lf 13060772241828601151522) (lf 3293535)) (node (lf 56628540137479) (lf 1044949476249747652) (lf 16980484269) (lf 11274993704)) (node (lf 4228243495) (lf 5436448841) (lf 141303956300009) (lf 116561655005256))) (node (node (lf 110512261111941) (lf 4362575931) (lf 123709890978005) (lf 3326221)) (node (lf 1827007) (lf 1153027620096835744) (lf 495453140528414758) (lf 3342703)) (node (lf 468400752277356552) (lf 1794255) (lf 1144045712696787118) (lf 126455917625396)) (node (lf 1450033) (lf 1008921229322190992) (lf 16980599003) (lf 139652204838996))) (node (node (lf 13892722831) (lf 139101174472891) (lf 69825498701911) (lf 3260715)) (node (lf 123708011454609) (lf 117111747322053) (lf 66527500754985) (lf 9664380944)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 679987) (lf 16912449590)) (node (lf 106114751766697) (lf 46734747664404) (lf 139104127525053) (lf 136354877866086)))) (node (node (node (lf 2483101701) (lf 29140413874196) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 5704425477) (lf 12953575611) (lf 53332488618016) (lf 3342663)) (node (lf 12148121765) (lf 113263121064130) (lf 876643) (lf 1335403)) (node (lf 11879686285) (lf 16040730831) (lf 16712114389) (lf 15033172035))) (node (node (lf 2617319431) (lf 8254890043) (lf 6241869909) (lf 3162371)) (node (lf 6241394715) (lf 106115691421873) (lf 15637979301) (lf 3195235)) (node (lf 127005338443943) (lf 1044949476249731208) (lf 8523735143) (lf 15771959336)) (node (lf 7449600047) (lf 5436416017) (lf 136905708437736) (lf 13422649416))) (node (node (lf 13490266249) (lf 8389107771) (lf 139103322218709) (lf 3195173)) (node (lf 6509830161) (lf 811075) (lf 128108608413863) (lf 3219847)) (node (lf 128104984289445) (lf 1053962173398220994) (lf 7449747505) (lf 138550545711156)) (node (lf 3288719377) (lf 5839167571) (lf 2072701) (lf 1925206))) (node (node (lf 26940249612297) (lf 139101174472877) (lf 12913288357932669026382) (lf 3326257)) (node (lf 811043) (lf 13490495621) (lf 7047028777) (lf 15771762704)) (node (lf 1925293) (lf 15906611405) (lf 2007267) (lf 109964048269376)) (node (lf 864788446912544936) (lf 121510330671253) (lf 9445872513899808129212) (lf 16644923512)))) (node (node (node (lf 4630814725) (lf 1098981675319574676) (lf 14967087323) (lf 141304358969569)) (node (lf 14295408773) (lf 17114341567) (lf 141302345375905) (lf 3260747)) (node (lf 1368103) (lf 44535120453701) (lf 1925347) (lf 17046986878)) (node (lf 15906218149) (lf 16040845519) (lf 16980549813) (lf 1925187))) (node (node (lf 40134925950983) (lf 4501284810151336230938) (lf 6510321749) (lf 3252619)) (node (lf 6241394709) (lf 141300197728433) (lf 1062977070576468132) (lf 3178861)) (node (lf 1384489) (lf 876623) (lf 8523735087) (lf 12080037940)) (node (lf 11879702671) (lf 114912858284177) (lf 8523849851) (lf 139651399532616))) (node (node (lf 112709673787525) (lf 4362575917) (lf 1135030266232520916) (lf 3326245)) (node (lf 1581217) (lf 1859779) (lf 9076843046387410583718) (lf 10939924496)) (node (lf 1044931881915957412) (lf 7315529805) (lf 495455339618631728) (lf 13422362678)) (node (lf 35737416572945) (lf 5839151123) (lf 68727664771132) (lf 126458870415456))) (node (node (lf 7674566190327676371080) (lf 1135011022429913260) (lf 140202833862863) (lf 3277119)) (node (lf 1859747) (lf 7822338331541218279556) (lf 15638257833) (lf 11275624488)) (node (lf 1532067) (lf 1695823) (lf 2023651) (lf 126456722931776)) (node (lf 3691421747) (lf 1098995421161226388) (lf 69827243663455) (lf 17047576702))))) (node (node (node (node (lf 155655) (lf 92484965266054652776169490) (lf 6308946002) (lf 69827176415294)) (node (lf 3422724115) (lf 69823350956087) (lf 1843297) (lf 3293509)) (node (lf 10773096719422698307588) (lf 56630687899719) (lf 16712016041) (lf 1335363)) (node (lf 4094042157) (lf 7449731143) (lf 2056371) (lf 139650862661696))) (node (node (lf 10000375941) (lf 34088551858214) (lf 14698569883) (lf 141304224555201)) (node (lf 10738630792) (lf 35738356260913) (lf 1153045214564843680) (lf 3162463)) (node (lf 56628540153895) (lf 468414498119122952) (lf 7315497005) (lf 13087604776)) (node (lf 3288719399) (lf 5436465225) (lf 16712130791) (lf 16913031292))) (node (node (lf 9731907717) (lf 9224227824150620029082) (lf 6241820749) (lf 3178761)) (node (lf 1564833) (lf 1153027620231151776) (lf 56631493189671) (lf 3244399)) (node (lf 468400752277372964) (lf 1794253) (lf 140203773452463) (lf 116560312827956)) (node (lf 16040583343) (lf 123709085524113) (lf 8255135803) (lf 15772319828))) (node (node (lf 1216014781417381894) (lf 8389107765) (lf 53332690034775) (lf 3162411)) (node (lf 12953329809) (lf 46734412128261) (lf 7047274569) (lf 13087408144)) (node (lf 483373) (lf 3984911095072614285324) (lf 1007667) (lf 876598)) (node (lf 106114751783081) (lf 51132995510293) (lf 141304224653533) (lf 139653010145376)))) (node (node (node (lf 13020446852) (lf 33538661720085) (lf 1794139) (lf 9445881521099733975230)) (node (lf 5704425491) (lf 11732417495893935570990) (lf 53332622934096) (lf 3227975)) (node (lf 99517145063557) (lf 98530627489893313900199942) (lf 1925227) (lf 1335382)) (node (lf 7315365933) (lf 4058707078566841466894) (lf 9224480056518695862450) (lf 14228676692))) (node (node (lf 13221666949) (lf 1531963) (lf 68725987057755) (lf 1157564759124213952)) (node (lf 14631256219) (lf 292768064666468384) (lf 1892579) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 936859236700815496) (lf 15906480301) (lf 123156577386536)) (node (lf 3154436111) (lf 6510223437) (lf 1153058410315284712) (lf 13422477384))) (node (node (lf 11342585993) (lf 68723839311931) (lf 139103322218715) (lf 3211535)) (node (lf 999903581619568782) (lf 565315) (lf 468430992672604198) (lf 3252619)) (node (lf 97318121824421) (lf 1925327) (lf 7449976937) (lf 12080472116)) (node (lf 35737416622121) (lf 1008921229322158224) (lf 16980598971) (lf 15033172054))) (node (node (lf 113811198713999) (lf 139100906021045) (lf 69825498701903) (lf 3309867)) (node (lf 303139) (lf 13758963909) (lf 57731273269289) (lf 123154966773776)) (node (lf 1433773) (lf 14832738501) (lf 67076786634802) (lf 17046683702)) (node (lf 97318390276241) (lf 50583239688212) (lf 9445872513900345131228) (lf 138553901154406)))) (node (node (node (lf 4630585349) (lf 32988905898004) (lf 6376087635) (lf 141304359002361)) (node (lf 5704687637) (lf 140200686117051) (lf 141302345474257) (lf 3162443)) (node (lf 11611185285) (lf 126457260597442) (lf 1007723) (lf 1925283)) (node (lf 15906250925) (lf 14966972615) (lf 16712114357) (lf 15033983072))) (node (node (lf 4764803079) (lf 4228341811) (lf 8389369947) (lf 3187075)) (node (lf 6241345557) (lf 141300197744829) (lf 15906414757) (lf 3228003)) (node (lf 95668787273890) (lf 647245) (lf 7449927759) (lf 136350717116456)) (node (lf 4058562945784431820814) (lf 6510223377) (lf 140754200477928) (lf 15772221512))) (node (node (lf 900812294115631236) (lf 35738221977645) (lf 139103322218701) (lf 3227941)) (node (lf 6510092321) (lf 1614019) (lf 9076870068535266394310) (lf 3277179)) (node (lf 128104447385737) (lf 1679437) (lf 7315529777) (lf 139650057355316)) (node (lf 35737416605737) (lf 6107603027) (lf 68727731888189) (lf 16643981398))) (node (node (lf 44532435656713) (lf 139100905971885) (lf 12913288357382577635406) (lf 3277107)) (node (lf 1351843) (lf 14295867589) (lf 66527500509225) (lf 136349106503696)) (node (lf 1433763) (lf 14832738445) (lf 2007251) (lf 116561118134336)) (node (lf 797232803100295312) (lf 1098999269653364932) (lf 9335178535360133824700) (lf 16912449643)))) (node (node (node (lf 9463472261) (lf 1098977826827436180) (lf 14832853203) (lf 141304358969537)) (node (lf 14295670933) (lf 17114325179) (lf 1153045214564942032) (lf 3293515)) (node (lf 30239724216359) (lf 40136939708425) (lf 2056427) (lf 98967321215016)) (node (lf 12684992653) (lf 16040714383) (lf 2007253) (lf 1925315))) (node (node (lf 40134925950981) (lf 12819341499) (lf 68725987057741) (lf 3260675)) (node (lf 4093911053) (lf 141300197728417) (lf 1099005867595432100) (lf 3244397)) (node (lf 26940786663461) (lf 876635) (lf 69826438291535) (lf 105565196386356)) (node (lf 16040468655) (lf 123709085573265) (lf 8389615707) (lf 14227783764))) (node (node (lf 112711552868493) (lf 68723839311917) (lf 1135030266232520908) (lf 3211559)) (node (lf 1843361) (lf 1613893) (lf 9076870068535266164902) (lf 92368640737296)) (node (lf 1044928033423917192) (lf 6241755205) (lf 60480119504944) (lf 14227767350)) (node (lf 4362477609) (lf 14698586323) (lf 563017030879117372) (lf 15033262176))) (node (node (lf 7674638247921714299016) (lf 1564735) (lf 15101321423) (lf 3326271)) (node (lf 1351717) (lf 1630279) (lf 136904835915977) (lf 12080930868)) (node (lf 1925307) (lf 5436465223) (lf 2023635) (lf 12885778496)) (node (lf 3959857203) (lf 9003002017000365523092) (lf 69827243532351) (lf 138555109113976))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550840499) (lf 5839142982) (lf 69826371108926)) (node (lf 369322658980069395) (lf 69823350956079) (lf 53332690051153) (lf 3342661)) (node (lf 10773132750418740527108) (lf 47833655336967) (lf 15638012073) (lf 1597603)) (node (lf 7315267629) (lf 5302181903) (lf 1859795) (lf 13422362691))) (node (node (lf 11074117765) (lf 4161200178) (lf 9224371956933029675162) (lf 141303956119745)) (node (lf 3959644179) (lf 35738356162593) (lf 1153045214430625952) (lf 3211615)) (node (lf 56627600613383) (lf 468418346611163144) (lf 13429788191944845393964) (lf 109962437656616)) (node (lf 4228259887) (lf 6510223439) (lf 17114783975) (lf 17046683715))) (node (node (lf 11342520453) (lf 1548349) (lf 8389369941) (lf 3211529)) (node (lf 1269903) (lf 9445602264933595480224) (lf 61029808136231) (lf 3285391)) (node (lf 468396903785332744) (lf 1925325) (lf 140203773255855) (lf 12080300084)) (node (lf 16040452239) (lf 1008921229322191048) (lf 114248139091603012690067514) (lf 136353669906516))) (node (node (lf 1216014783430647814) (lf 8389107757) (lf 69825498701915) (lf 3195179)) (node (lf 15100813457) (lf 11953832472922519257092) (lf 7047274537) (lf 109960827043856)) (node (lf 876591) (lf 14027432133) (lf 811091) (lf 1925174)) (node (lf 97318524493969) (lf 50583239802948) (lf 141304224653501) (lf 15435915366)))) (node (node (node (lf 1089541) (lf 32988906012708) (lf 6376104027) (lf 9445881521099197104318)) (node (lf 46732801122323) (lf 11732696719620923932718) (lf 53332622934048) (lf 3260743)) (node (lf 12148088997) (lf 98531217785703672605851654) (lf 893035) (lf 15033720928)) (node (lf 11879686309) (lf 14027448519) (lf 16980582645) (lf 704579))) (node (node (lf 13221798021) (lf 4228358203) (lf 6510321755) (lf 1157564758855778496)) (node (lf 2214813717) (lf 35738289045536) (lf 15906709701) (lf 3342687)) (node (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 1135037413930401964) (lf 126455112319016)) (node (lf 7449468967) (lf 6510223433) (lf 1153058410315284712) (lf 123158724870216))) (node (node (lf 13490069641) (lf 4094124085) (lf 139103053766869) (lf 3277083)) (node (lf 1318945) (lf 581699) (lf 495453140528185382) (lf 3187075)) (node (lf 97318121824393) (lf 1794243) (lf 7449976913) (lf 15772057652)) (node (lf 3288719401) (lf 1008921229187940496) (lf 17114816731) (lf 15435874390))) (node (node (lf 13892968591) (lf 106115557138605) (lf 69825364451415) (lf 3326251)) (node (lf 319523) (lf 14295834821) (lf 8121032777) (lf 126453501706256)) (node (lf 1417379) (lf 15906480325) (lf 2023669) (lf 12885450816)) (node (lf 106114751766673) (lf 121510330785941) (lf 9445872513900345131196) (lf 139653412798566)))) (node (node (node (lf 2483200005) (lf 846776247694688404) (lf 8255168603) (lf 141304359002337)) (node (lf 46732801122309) (lf 12953575599) (lf 123709890896033) (lf 3195211)) (node (lf 12148056197) (lf 126457663250626) (lf 1941739) (lf 16644333688)) (node (lf 12684992677) (lf 16040714439) (lf 2072821) (lf 15436636262))) (node (node (lf 4765048839) (lf 4228341787) (lf 53332555767885) (lf 3195139)) (node (lf 6241624091) (lf 106115691323553) (lf 1099008067021586628) (lf 3309923)) (node (lf 1035923583082487970) (lf 745549) (lf 7449927727) (lf 138549740404776)) (node (lf 11879702695) (lf 101553310987325458780586000) (lf 140754200461544) (lf 136352864600136))) (node (node (lf 9887797121270329483268) (lf 4362575925) (lf 139103053717709) (lf 3260709)) (node (lf 53330676293649) (lf 1630403) (lf 9076870068535266394278) (lf 3309947)) (node (lf 128104984289417) (lf 5436448837) (lf 60480388137040) (lf 12885426230)) (node (lf 3288703017) (lf 5704933395) (lf 68727664902236) (lf 16912449622))) (node (node (lf 2951695242168969052172) (lf 864795044787683500) (lf 140202833862875) (lf 3309875)) (node (lf 1368227) (lf 117111747289221) (lf 16712016103) (lf 138548129792016)) (node (lf 1532079) (lf 15906480269) (lf 2007219) (lf 12885606464)) (node (lf 864788446912544912) (lf 990909030104334484) (lf 9445872510601273245884) (lf 16913358972)))) (node (node (node (lf 10000343173) (lf 9002857884217955877012) (lf 16846135515) (lf 141304358772929)) (node (lf 117110136283269) (lf 17114325167) (lf 1013431976714698912) (lf 3342667)) (node (lf 25841275035655) (lf 44535120453641) (lf 1941613) (lf 11274731560)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 2007221) (lf 16643981379))) (node (node (lf 40134926016521) (lf 12685107355) (lf 6510321741) (lf 3293443)) (node (lf 6241624097) (lf 141300197630113) (lf 1099008066618687652) (lf 3309933)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 69826438291503) (lf 12080144436)) (node (lf 12819226791) (lf 123709085556937) (lf 8389615675) (lf 123159530176596))) (node (node (lf 94567664820356) (lf 8389140541) (lf 1135028616763703500) (lf 3227943)) (node (lf 12953329809) (lf 46734412161093) (lf 9076870067985174806694) (lf 98965710602256)) (node (lf 1044931881915957384) (lf 7315497029) (lf 59380607877168) (lf 704566)) (node (lf 3288670225) (lf 119860996235458) (lf 68726725247036) (lf 15772418144))) (node (node (lf 7674638256168252850316) (lf 35738356244535) (lf 17114603743) (lf 3350935)) (node (lf 29140078370853) (lf 47834058006599) (lf 136904835915945) (lf 442403)) (node (lf 1053944579064430754) (lf 6376005711) (lf 2023603) (lf 15772155968)) (node (lf 3557187603) (lf 1098999269653250196) (lf 69826438225983) (lf 139654620758136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x100a2e3c5150b8d 0x11a42014803860a 0x138c3b148058612 0x85c2bb8220900f) (w 0x20262dd8604842f 0xf9a405c3d30809 0x5fa406c5d70ac6 0x181214ac2950532)) (q (w 0x187c253480f8ac6 0x17dc2b885f29023 0x13342b482288be7 0x204e18284088bef) (w 0x12ee25d85730981 0x5ac145811d0449 0x18ec3288669020a 0x1c31986390c6a))) (q (q (w 0x15fc2c484d68983 0x205e2998602902b 0x20662be85830c11 0xd4a40dc565044d) (w 0x101240ec47d08f2 0x15d41fb481f8ad6 0x160c1fc43f787fe 0x20862cc85ed07ff)) (q (w 0x17b2411c1fb044d 0x209e2cc88258b92 0xfea414c3d307d1 0x2092415c09f05e2) (w 0x1ff2412c58f0c2a 0x1de2416c5950b36 0x1e0a417c6230c42 0x20c641787e30c4e)))) (q (q (q (w 0x1e0a419c5790bd9 0x5fa41ac7e301c6 0x17c2149c293052e 0xfe241bc5c90c32) (w 0x163c2db4839813a 0x1d4c41dc6210a12 0x1d443a187490e3a 0x20fe1e98402907b)) (q (w 0x210630e86150f05 0x210440086230f09 0x16dc2b785b49083 0x16de36986968b6b) (w 0x20da421c5c90be1 0x1282422c2710b36 0x38c23f88478c3e 0x212e30a85ac9093))) (q (q (w 0x1e02426c4e30ab9 0x21043fe87ff0c32 0x214628485b4909f 0x214e39085070ee5) (w 0x16c242ac507096d 0x158c30048578b1e 0xfd242dc40310b3 0x17242f7485d85d6)) (q (w 0x20e62d0883890bf 0x210a430c2850c09 0x7ac0bf48638c2e 0x6c40d6822490cb) (w 0x6c60fd8212835b 0x219e214851f0be9 0x1c72434c5a30fb1 0x1d0a435c729013a))))) (q (q (q (q (w 0x1d4a436c7ab013a 0x1f1a437c5950b1e 0x1d4a438c58f0b32 0x1d12439c7c9013a) (w 0x2743e548758b32 0x166c43a48778eaa 0x19b4356869c90eb 0x1d4243cc16b067e)) (q (w 0x216a43dc59b0b1e 0x16ca1c3c3870716 0x9c42f8438b8a12 0x36c14d82c890b7) (w 0x10a412385f090fb 0x5ac321866e90ff 0x220640784028cdf 0x9c408482950585))) (q (q (w 0x220e2e6817e8587 0x5fa442c27d055d 0x1e840064887831e 0x11ac24847a18e2e) (w 0x222e2c583fc9113 0x1cf2425c5a31095 0x1dd2446c74901d2 0x1dda447c7bf01d2)) (q (w 0x572448c7cd01d2 0xfaa449c0f501ee 0x1704302489587a6 0x22662e58426912f) (w 0x5aa44dc56b07d5 0x168c2d8466d8cda 0x227e21484a6913b 0x228606e847f0949)))) (q (q (q (w 0x32451c80f0809 0x323c8c70d0f22 0x1eb23c6c78d0e16 0x9942ed48a58622) (w 0x1dda454c441114f 0x99412b87d70c46 0x22b617783fa9157 0x176a457c0cf0561)) (q (w 0x16ec2ed48b18852 0x22d614282249167 0x1f2a45bc5910b65 0x83a45cc7750c3a) (w 0xdbc29748bb83f6 0x78406b82b0917b 0x230617784bc917f 0x83a461c0890429))) (q (q (w 0x15942ed48c584ca 0x23262b58210918f 0x1242465c46b0805 0x233e23588cd875e) (w 0x2182468c0fd0289 0x235645a88d38aca 0x95c15848d788d6 0x236e0fd822491b3)) (q (w 0x18e246ec5c90c11 0x237e00386690d9a 0xba2470c2dd096d 0xcfc34a86350d02) (w 0x12f40cd852e91c7 0x66c0b048e5896e 0x5fa473c52f032a 0x17a41fe48e984ea)))))) (q (q (q (q (q (w 0x23ae10e82170b16 0x51a474c26d11d1 0x9f411248ed8036 0x23c6220849291df) (w 0x232a479c11b0451 0xb741f348f587a6 0x23e629484b691ef 0x86a47dc5290971)) (q (w 0x43c25c48fd848e 0x240606a849291ff 0x22f2320c6430c81 0x12e40b084bd032a) (w 0x23841f34643821e 0x18d434082e6917b 0x240e19f869511c3 0x241613e85b90c09))) (q (q (w 0x236a483c5bb0bad 0x118c2014909850a 0x83c07e84bc9217 0x243e04a83e8921b) (w 0x159411249118876 0x245607e82129227 0xac248bc3b10925 0x16442d6491983ba)) (q (w 0x24761d784929237 0xac248fc5930b59 0x248e0ee892184b2 0x522492c5d102fd) (w 0xc9a493c4f303ba 0x8a2494c4f3075e 0x148c2ec492b83f6 0x24be2a885d8925b)))) (q (q (q (w 0x16ba498c3b50921 0x18e400349338b2a 0x164425b46398c76 0x84c2b583e88c77) (w 0x147c16e880c926b 0x175a406c4b9097a 0x53425d493786be 0x24ee099817e9273)) (q (w 0x84246fc8df02d5 0x7ec108493d8aca 0xc8a4a0c259127f 0x19a40b54943875e) (w 0x25162b482248cd3 0x5fa34cc699067d 0x158c2ed494784d2 0x124a4a5c3e71293))) (q (q (w 0x14ac2fa494d8876 0x254629584b8929f 0x18124a9c2dd07d5 0x18cc00349558aca) (w 0x10ec1f446358c6a 0x1c470863292af 0x23864a984bc8c67 0x123a4a9c43b1051)) (q (w 0x147449249598876 0x256e21c848e924b 0x25762e784810c25 0xa324afc0df0581) (w 0xf4c20349618cf2 0x25962e4860a92c7 0x232a4b3c3d31221 0x10a41fc496987a2))))) (q (q (q (q (w 0x15ac114496b8112 0xbe425e496d880e 0x25c62b5840692df 0x123a4b9c45d07f9) (w 0x16ec454497588d6 0x25de46382109153 0x8424bcc14d0971 0xbe41fe497b84ca)) (q (w 0x25fe17c83f692fb 0xff24c0c2ef07e9 0x11ac39c49838112 0xa7430949858e56) (w 0x134c2d288b6930f 0x2626022807a89a7 0x16ca4c5c5930b65 0x114031498d8b1e))) (q (q (w 0x3644c7c08100fe 0x99404a82109323 0x1be402687389327 0x2241f44995814a) (w 0x90c120858c932f 0x148c13185d88483 0x26660ed82b08487 0x11d419f85b70d4d)) (q (w 0x16de2e8898688eb 0xab24c3c0530149 0xed424642ad83c2 0x26760f082b09337) (w 0x16ca4cfc0ad0199 0xed424949a18b2a 0x251e13789469347 0x177a4d2c1170439)))) (q (q (q (w 0x3f410a49a78a3e 0xdbc25c49a9897a 0xecc2af49ab897a 0x26be08d892a935b) (w 0x9944d8c4470bb5 0x26d622388289367 0x140c2da49b7812a 0x26ee28185b29373)) (q (w 0x101c4dec5670991 0xb140f48946937f 0x12c410c49c18592 0x16c42bc857f0bde) (w 0xa524e1c5950b6a 0x9c42f782c50a56 0x7bc14a49c58b92 0x8624e3c2c50596))) (q (q (w 0x6542f78585031e 0x272e1d983269393 0x2024e6c44707d1 0x14cc30049cf80d2) (w 0x274e2c985b093a3 0x169427b84ad09b5 0x275e2a2817e93ab 0xb140de819103e9)) (q (w 0x63c10b49d98592 0x16ec3ff49db8596 0x277e30f89dd8bb6 0x278613887f7128d) (w 0x16ba4f1c0890435 0x11fc30649e589ee 0x27a62d289e493cf 0x21e24f5c3970a95))))))) (q (q (q (q (q (q (w 0x13324f6c53d0a7e 0x49426749ef8ace 0x8724f9c53313e3 0x27d604c80a50042) (w 0x129a4fbc5610991 0x27ee22a89f9877e 0x12924fec5030f75 0x16ec30049ff88c6)) (q (w 0x1d043a7881c9403 0x227e1d0889e903b 0xfe2501c4b307f5 0x10a41fb4a058136) (w 0x169427b88b6940f 0x282e1d983289413 0xa4c506c1b70591 0xa4a507c26f128e))) (q (q (w 0x284616282cb03de 0xa4c0f480690391 0x28441378947141e 0x283e4f784068393) (w 0x85a509c4471165 0x12fa50ac01f0042 0x6fc09a4a178a3e 0x286e29987c09433)) (q (w 0x2732443c1b9110d 0x81c4434a1d8112 0x886165821b0442 0x280250fc09d07f5) (w 0x137c2854a218a66 0x15cc2c482189447 0x15cc2c4821c944b 0x28a61b584a6944f)))) (q (q (q (w 0x135a320c641000d 0xca2515c4ad0b4e 0x77c37c4a2d807e 0x26962cf89a4945f) (w 0x133a518c305080d 0xe842524a33860a 0x28de299855c946b 0xbf42014a398766)) (q (w 0x28f629985589477 0x269251fc5310c25 0x12640524a418132 0x29160c781f29487) (w 0x1bda523c5331465 0xa4c1644a4983be 0x114c1fc4a4b81c6 0x293e0de8924949b))) (q (q (w 0x2946139826b02fd 0x1faa529c5970bdd 0xe842af4a5589be 0x2544e64a578a3e) (w 0x296e01183fa94b3 0x15f42b7809b014a 0x297e2dd860294bb 0x1fb2530c25f0ed5)) (q (w 0x97c3dc4a6384be 0x299e290890294cb 0x29a62f68581097d 0x24940bf829d0c19) (w 0x161428b85ee94d7 0x9c4162821b0442 0x183c2bc86108443 0x184607b8a188c1f))))) (q (q (q (q (w 0xc5a104c0f90411 0x14642a4431785ae 0xc4e16b83128a93 0xbea1efc2d907bd) (w 0x3dc09a42fb85aa 0x4e607b8138826b 0xc5209bc0f7026d 0x14642a5431585ae)) (q (w 0x14be28b852e8a97 0x221a08cc0f50231 0x14644f5488781ea 0x149e287852693d7) (w 0x4c2096c0ef0259 0x3bc097413181de 0x8160788204825f 0xb9a174c2cd05d1))) (q (q (w 0xb3c18642e7859a 0xc3e167830e861b 0x12aa2a0c5110a81 0x3b408244ab8a26) (w 0x41e0768106820b 0x230247dc59711f5 0x165c4a848c18b3a 0x25be2ce896e92a3)) (q (w 0x29a250cc5a1143d 0x9d44e44a1f8b2e 0x23ae2cd88ea9393 0x2842473c51711cd) (w 0x11c41c34a1181be 0x277e31389de870f 0x291a533c50f14cd 0x14444f64a6989ca)))) (q (q (q (w 0x72606f81c893db 0x190a161c0f50585 0x165c4e246438b2a 0x28e62728a38938b) (w 0x13024f9c4e713e5 0x18fc00340ed81da 0x18de31b80068983 0x5aa003c63d000d)) (q (w 0x199c0b5463d8cca 0x5ae335816a8c7f 0x812332c6750409 0x1a5419f42058cee) (w 0x19ae34b833e8ccf 0xcfa33ac69b067d 0x1a7c19f46778d3a 0x1a5635a84aa867f))) (q (q (w 0x12aa34bc6b90955 0x1adc255469b8d66 0x12ae35884aa8d3b 0x171a34fc6d50b8d) (w 0x1b442e346b18db2 0x171e36b85c68d67 0x1a92344c6cf0d11 0x1b3c31e46a58d9e)) (q (w 0x199e36786668c7b 0x194a255c6cf0955 0x1b4c31b46538da6 0x18fe369863e8c6f) (w 0x1a6a335c6d30cd5 0x1b4c359469b8da6 0x195636686548d67 0x1a0a32fc6cd0cbd)))))) (q (q (q (q (q (w 0x1b3434646838d9a 0x1a5636686948d1b 0x1a3a32bc6c70cad 0x1b1c003468f8d8e) (w 0x5ae363816a800f 0x1a1233ac6c70ce9 0x1ab434846858d5a 0x1aae35686aa8d23)) (q (w 0x19da260c6ad0981 0x19fc33e46778d5a 0x196e33f865a8cfb 0x192a331c67f0cc5) (w 0x19fc339464b8cfe 0x19fe3ce800c8ce7 0x321a4c3490019 0xb5400642d985b2))) (q (q (w 0xb5e16b800c85ab 0x3216dc2db0019 0xd3c00643438686 0x1ab6392800c869f) (w 0x3235ac7890019 0x1e9400646b78ee2 0x1b1e3d4800c8d73 0x32366c7590019)) (q (w 0x1e5400646cf8f2e 0x1b4e3a0800c8da3 0xd4a006c6e50019 0x2c1a946d58e0e) (w 0xd4e38a86d48017 0xb6a33fc7150cfd 0x3cc34b42db81f6 0x1a76079869c8d2f)))) (q (q (q (w 0x1a6a255c0f30955 0x3cc34a469b81e6 0x1a5637d86ac81e7 0x1ada356c7090d69) (w 0x1c6435c46b58e06 0x1ae638d86c68d6f 0x1b3a363c7010d99 0x1c3c36846cd8e22)) (q (w 0x1b4637e86d28d9f 0x2722006c6db0019 0xb3453346d38b36 0x190e28286428dab) (w 0x177a36bc6191389 0x10a42c386d9942e 0x1b6e2ce83f707f6 0xfe41fb82f105b1))) (q (q (w 0x237a372c59908a6 0x84408081ff03fa 0x2c3d04707842a 0xbcc19947258fe6) (w 0x1d660cf85f08e83 0x1a523b8c09507d5 0xc143a547898136 0xc1c31c47958e86)) (q (w 0x1e5e202840907b6 0xaba3cec5330e95 0x43410e47a583c2 0x271616a83f68f53) (w 0x293a4d6c4ef1359 0x293e30789c98322 0xac2533c2dd07f9 0x70c03c4a6d848e))))) (q (q (q (q (w 0xac10c41c38372 0x29c61d7832894df 0x17cc2f881951105 0x48409388de9107) (w 0x29d62e4860c94e7 0x29de0f781e902fd 0x225a53cc27d0581 0xeb419f489788ce)) (q (w 0x219c2af4a7b874e 0x14442ac48678926 0x1c0453b4a7d8a1e 0x149a53fc6e10ece) (w 0x89a35fc6770d7e 0x119c2474a818406 0x2a1614d876c9507 0x2a0a543c56b044d))) (q (q (w 0xdc40314a83885e 0x2a2e09284cc9513 0x17c41b9844f0e49 0x2172546c5c910be) (w 0x2c35a485d88ae 0x2a460918228951f 0x2a4e3fd800b0d71 0xfa254ac61914e9)) (q (w 0x147c2ab4a978852 0x2a6e14d82c69533 0x155a54ec3ad0925 0x155a54fc50f0a22) (w 0x17643fa4aa18a66 0x19ea551c50f0a2a 0x2a96117828f02d6 0xb1a553c08907f1)))) (q (q (q (w 0x14542eb4aa984fa 0x2ab6100856c9557 0x94c557c5bf0bb5 0x20ae2d0882a84a7) (w 0x2ac60d381a90c05 0x180a559c61910bd 0xb1a55ac5150a22 0x244c5584ab78526)) (q (w 0x1a82489c1a7034a 0x7044744ab98cce 0x8aa55dc0f70a32 0x89255ec1a7034a) (w 0x143c5554abf834e 0x2b060c285de9557 0x2ada561c24d155d 0x1c6c3fd86f901be))) (q (q (w 0x2b1611c828e956f 0x2b1e10f85850be1 0x2b2628a85110c01 0x1fe2565c5c30c09) (w 0x2b363fa877d108a 0x17b2563c59b158d 0xe043004acf8a3e 0xc9a568c46d0922)) (q (w 0xbc16a4ad38746 0x2b5e00b814695ab 0x2782560c1871581 0x2b524f0c2710e32) (w 0x1dfc5474ad581ea 0x2b662e18602951f 0x1172054c0a90185 0x1a6256dc3fb06da)))))))) (q (q (q (q (q (q (q (w 0x97446f4add8d1a 0x2b7e2de85da91bf 0x2b860e681d50cd9 0x2b8e3e9800b0f21) (w 0xf9a148c67b0521 0x234c1134ae587aa 0x2b9e14d860e91a7 0x1172574c0df058d)) (q (w 0x47c0a44aeb8696 0x2bb6220848e823f 0x2bbe220825f0bb5 0x2bc623684670ced) (w 0x184a579c5410ab1 0x7144a34af5872e 0x37c50881c91382 0x3e407a82188393))) (q (q (w 0x2be62c2821c95ef 0xac257dc4390ed5 0xa144694afd84ba 0x13540e0813491a7) (w 0x118c2484aff89b6 0x29be537821a9603 0x1522581c1250289 0xfcc10f4b05838a)) (q (w 0xc3601b830c87e7 0x2c1e14181290449 0x1322584c12b0451 0x1fa585c38106fa) (w 0x135a00ec081003a 0x168c269c4d509a6 0x2c3e12c85d8961b 0x116a588c3950625)))) (q (q (q (w 0x124222dc461068a 0x3544ac44618762 0x13c03180829627 0x2c5e1dc84a4962b) (w 0x188442b4b1988fa 0x2c6e30d889c90af 0x64c012837500c5 0xfea012c07b0102)) (q (w 0x26405243758b26 0x276a58fc049163b 0x276e30f829504de 0x1894110c59b0441) (w 0x2c8e22983f69643 0x2272592c5911635 0x18644b2489d8c3a 0x2ca602280a4964f))) (q (q (w 0x2cae2c786230b61 0x157a596c5911139 0x140c45b4b2f876a 0x2cce02286949663) (w 0x14cc3034b35814a 0x269e12389a6966f 0x12f259cca270979 0x21e259dc56f0af6)) (q (w 0x18141c2853b0b86 0x200a59ec4030c0e 0x14c42db49ef93de 0x2d062d285ae967f) (w 0x17d425ac4b507f9 0x200a5a1c5850b16 0x27c4d24b4587a6 0x2d2617783f6968f))))) (q (q (q (q (w 0x134a5a5c1cb0ab1 0x2d362d284f7095a 0xe325a7c5390c01 0x14e417f8387870e) (w 0x2d462d18a74871b 0x2d4e06f8a770581 0x26ca5aac61d0c19 0x119424749b38b76)) (q (w 0x2b041584b57885a 0x10541f44ac184ba 0x67c13c4415881e 0x2d6e092822896b3) (w 0x85a5aec25f1425 0xa143d24ad595aa 0x2d8628185ac96bf 0x180a5b1c0dd0941))) (q (q (w 0x7ec2b6492f925e 0x181c2988b4c96cb 0x2da612f88b296cf 0xfe25b5c46b1625) (w 0x108c2504b6d8b3a 0x95c10844238842 0x101a5b8c1fb16df 0x13525b9c2d1059e)) (q (w 0x169c2a18b758622 0x2de6087821696ef 0x2dee16882cf1195 0xaaa5bec0d50555) (w 0x2ab25bfc0d504be 0x2dcc3c742338466 0x2e061d0849e96e7 0x183a5c1c14d09ad)))) (q (q (q (w 0x2545b74b8588f6 0x2925c4c1fb170f 0x66c08c4b8b8042 0x2e3e17786da971b) (w 0x2e4606d80490149 0x2e4e16682d10ee1 0x183a5cac4f915fd 0x120c3074b9788fe)) (q (w 0x172413985ee9733 0x4125cdc52b0b2e 0x16645264b9d8caa 0x2e8617c8b22973f) (w 0x168c2e4829f13cd 0x14142da4ba38c42 0x2e9e06d82c4974b 0x2d425d4c5290be5))) (q (q (w 0x13f45a04b518c2a 0x2eae14282aa9683 0xfea526c58f1499 0xfe21b6c3f906da) (w 0x76c1574adb95b6 0x2ebe2dd8860975b 0x246a5d8c6270b69 0x2d8a5d9c5a30c36)) (q (w 0x9f41644bb58852 0xe84214849e976f 0x2eee14288169773 0x12925dec45107ed) (w 0x16444f24bbf81c2 0xb3c20149e58b4a 0x16ec5dd4bc185a2 0x2f0e087821c9777)))))) (q (q (q (q (q (w 0x2c8c2be84af0b59 0x1832410ca4d1042 0x168c526c609160a 0x2f1617784b6960b) (w 0x2eba46bc12511ad 0x22436d4bc788d6 0x2f26107821101fa 0x22b25e5c0890421)) (q (w 0x166442e48ad8b3a 0x2f3614982c090bb 0x2f3e0f080d1055d 0x1282514ca290be5) (w 0x2dc25e8c62501d2 0x7ec4bd4bd38112 0x2f5e2998a5e97ab 0x2d225ecc47f0945))) (q (q (w 0x6fc1644bdb813a 0x3441584bdd82b6 0x2f860d0852e97bf 0x12f25f1c44d084d) (w 0x11f424f4be5895a 0x216e312885a97cf 0x109a5f4c2850551 0x183a213c4770b9e)) (q (w 0x17b25f5c3910726 0xd9c1b583f50b06 0x37424f4bed8b32 0x2fc607484a497df) (w 0x24b25f9c1fb1325 0xa14113492d84ba 0x11fc5df4bf583f6 0x7841d9855c977f)))) (q (q (q (w 0x2fe60cf852e97ef 0x15725fdc4ff0b65 0x9641074bfd83ba 0x30062d188b697ff) (w 0xaaa601c4290925 0x22449f4c05848e 0x302606a88d8980f 0x1e92605c43907cd)) (q (w 0x16741fa47a581ae 0x12f45c684b6981b 0x24525c6c5750b0e 0x95c15549158112) (w 0x304612b82a8981f 0x22143094c1383ba 0x305613e82a8910b 0x118c60bc3a10945))) (q (q (w 0x163c30a85b09833 0x307630e89ea9837 0x307e229859907e9 0x30862298617104d) (w 0x308e04e85a10439 0x462612c59f0439 0x207c1144c278332 0x1f14005878c9853)) (q (w 0x30b604c878c9857 0x30be08782070431 0x2632432c1e510c9 0x169c26a498d8b4a) (w 0x30ce18984d89863 0x30d61b1840f067d 0x30de144828b10f1 0x2f0a61cc02f0231))))) (q (q (q (q (w 0xd741914bc38112 0x30ee29083ab0bae 0x30f604780970c81 0x279a61fc4391295) (w 0x8f40bf4c418c2e 0x310e2f885ed033e 0x176400b86411869 0x311610785db0422)) (q (w 0x12fa623c2630bb5 0x2a44082452d8a5a 0x19b433484c10caa 0x1ac620b86b09893) (w 0x1522625c18b0bbd 0x83a0e3c1c7073a 0x101a1cec2631896 0xc3a625c229006e))) (q (q (w 0x11ac4054c4d86fa 0x3bc11486fe989f 0xbf420440ef81e2 0x1bfe044882881e3) (w 0x2862628c46b13a1 0x22ca629cc230966 0x27c3d44c558852 0x118c2024c578b42)) (q (w 0x21642024c598c26 0x316e2c5821c90b3 0x254262ec46b0809 0x91c2fa4c5f8226) (w 0x157c15884290a3e 0x7841da80d70926 0x318e1af832298c3 0x183a632c0d31261)))) (q (q (q (w 0xbea633c53108c6 0x13842d94c6986de 0x186c2d74c6b8b2a 0x2740524c6d8b46) (w 0x31462dd8c5098df 0x31c64c5857f1845 0x31ce2dd846b0c01 0x23c263ac61d1265)) (q (w 0x169c3064c778762 0x2f3606d8bcc98f3 0x31ee2cf8269185d 0xebc63ec4410919) (w 0x32061cb831298ff 0x14c42ab4c8389ae 0x321e2ce83fc990b 0x10dc54e4c8985de))) (q (q (w 0x37423f84a0953b 0x273e0f389ce9917 0x232a646c391094d 0x2b46568837d0ac6) (w 0x292647c0e50595 0x11545144c91808e 0x1a76169869c9453 0x1a5a079c2d301e5)) (q (w 0xb4c255469785a6 0x1a6e169869a8957 0x2e6a1bbc37717c1 0x2746164b9b8c32) (w 0x306e2d18c1a97c3 0x134a616c5a318e9 0x16744c044d38b4a 0x2fb61b48bec98eb))))))) (q (q (q (q (q (q (w 0x216a5aac5a316a9 0x13f44c6485b8b36 0x30d62878c34931b 0xb0a617c59f185d) (w 0x2744e242c38c32 0x2a362cc8a8c9927 0x2f7235fc50f0d7d 0xd045754bdd83ca)) (q (w 0x2bf60ec8afc95d7 0xf321c6c4710719 0x13721e6c3cf0682 0x200a1e7c4d90af6) (w 0xe941c644d988d6 0x10ac21b833e871b 0x2b1c2c184b489bb 0x15b225ac5f10be6))) (q (q (w 0x3bc3194ac78d2e 0x325630b88dc8c67 0x314a64bca970bd9 0x314e2d8857d0afe) (w 0x326611782310449 0x6a40d389450995 0x326e18284c8928b 0x100c19183d114cd)) (q (w 0x172430c8c78993b 0x19ac353847298f3 0xcfc21883e6993f 0x328607786410c66) (w 0xf9a651c2030451 0x237a49bc443126e 0xfa41f385db0032 0x6bc2a048df81de)))) (q (q (q (w 0x20fc1bf8326994b 0x60c083483f85fe 0x2ca604c8b28994f 0x2332654c0e90149) (w 0x11044594cab81a6 0x32be1bb8030995b 0x289c13882f9097e 0x1684023810d042e)) (q (w 0xb544b94cb1813a 0x3e42c58343069e 0x2742d0810f043a 0x184a4b9c2711962) (w 0x25cc5bc4cb18a8a 0x25242024973813a 0x137c28c89d69967 0x2c00649d78b4e))) (q (q (w 0x32342504cb58de6 0x32de30a88dc991b 0x32e60d281af0ab9 0x279a65dc563169d) (w 0x61c35f4cbd8536 0x180265fc5570aba 0x180a660c5c108de 0x1a4c187481b9036)) (q (w 0x331654b849e9987 0x3bc237847110f1 0x332629585ec998f 0x332e2b9858707f9) (w 0x33362488359091d 0x1c1a4f6c0ef13d9 0x3bc539470781de 0x18d6077863494e7))))) (q (q (q (q (w 0x18da003c0ef000d 0x3bc320463781de 0x18e607786388c83 0x19b2260c0ef0981) (w 0x3bc337466d81de 0x19a607786688cdf 0x18fa31ec0ef0c79 0x3bc0b5463f81de)) (q (w 0x1e5e077879682d7 0x2b8243cc0ef10f1 0x3bc5524ae181de 0x2cf60778b3c954b) (w 0x311261bc0ef186d 0x3bc61e4c4581de 0x3be0778c48987b 0x31262d985a50ec5))) (q (q (w 0x333e2608661025d 0x2602668c4c10cd9 0xec437b4cd38afa 0x18d43224cd58f72) (w 0x414260865899af 0x19a432f812c99b3 0x197e2d18cb6825b 0x1fba66dc3af0ab9)) (q (w 0x1b3a66ec5a30b4a 0xcfa66fc7df0016 0x9fc5704ce18c82 0xc8a671c2ab0562) (w 0x2bb2672c3a305fe 0x8344a44ce781aa 0x240a674c43907da 0x15a42654ceb875e)))) (q (q (q (w 0x15dc50b4ced8452 0x15bc2f64a178b12 0x24ea677c5c912ca 0x1094056493b81ee) (w 0x84400b8cd899e3 0x45425d4cd9841e 0x16ec108875499e7 0x100a67ac5db0aca)) (q (w 0x33e62388cf785fe 0x33ee0b6817704ed 0x1a62148c16b0521 0x25da67ec46908ca) (w 0x338267fc447012a 0x24c0468d0185be 0xbfc1e989b507ce 0xb40524d03860e))) (q (q (w 0xfda682c2fb0046 0xff2683c2f10136 0x137a684c5a1013e 0x14745294d0b826a) (w 0x208c3b34a538a2e 0x10e41f44d0d84fa 0x10e42f987f69a1f 0x2f12688c5170852)) (q (w 0x146c28b859d09f2 0x1fec2358808978b 0x2f52689c27d0536 0x13bc3da4d158112) (w 0x1cca68ccbc51a2f 0x13ec25c4d1b89e2 0x347e2c58a189a3b 0x168404e821b15aa)))))) (q (q (q (q (q (w 0x14640a98b8295ab 0x1a341874b838a36 0xf4c50e4d218d32 0x348e0798698943b) (w 0x2c72692c29b0ff5 0x1d3c33f82b3142a 0x29ba159c2b71a1a 0x17ba15bc56f0afe)) (q (w 0x145c28e8a6f8b36 0x27450e87c4963b 0x349e09282249a1b 0x349a694c1250291) (w 0x167425b4d2783f6 0x34ae28d851705de 0x124a4a6c0d31299 0x2c0c3b34d2d81a6))) (q (q (w 0x34c609287669a5f 0x33a621c8ce907cd 0x16f41f4820d0bb5 0xe9c674890307aa) (w 0x118c24683af075a 0x337c31484390c26 0x1a8c20a866a99d3 0x159c65083b7011e)) (q (w 0x14841bf8035063e 0x157426784cb0c02 0x1fec2998a3d0b76 0x147467484850c3e) (w 0xd441a683470a32 0x4043fb879b0a1a 0x1d3c3e281450292 0x16742c885971a62)))) (q (q (q (w 0xacc0e5856f0b3e 0x7d4038873309ce 0x2b8a674c17902e6 0xd441a68347112a) (w 0x25410b874e9a67 0xbbc3e28d330112 0xb7426185a90a16 0xfc4104858c9a67)) (q (w 0x16ac0528d05013a 0x12fc69987f30a06 0x52407e80390972 0xd1c0be851d028a) (w 0x1ccc273851b0a2e 0xd6c55c83b687e3 0x1574660846b08e2 0x14342998a3d10b2))) (q (q (w 0x34c41f84ab98f36 0xaec39981cb19d2 0x37c16243f1857e 0x1f4a674c8b3048e) (w 0x1fec30784631016 0x1f1428c843919d2 0x165c22c85ec99d3 0x14742428ce90fee)) (q (w 0x33a628b8351068e 0x2b8a682c519172d 0x1d3c21480951052 0x14742cb82710bda) (w 0x145c1a8834d068e 0xd441a3845e9a63 0x157460c86009a67 0x34143fd85330b76))))) (q (q (q (q (w 0xb1469887f71a66 0x139c67487df01d6 0x7d415981cb0f8a 0xfc4399817902e6) (w 0x12fc177850a9833 0x167428d85170972 0x3f42738d2e99d3 0x130c0e58c1919d2)) (q (w 0x148c43c4c198e66 0x34be092892a99d3 0x34c618289f30ecd 0x1ccc3e989b90f6a) (w 0x243a69acc1907e2 0x168c305490f87a6 0x306469a87fb1a6f 0xacc28c851d07e2))) (q (q (w 0x306630e8d3687e3 0x12e269ac09b1951 0x32ac66f4d378ade 0x1f144c384530f6a) (w 0xd341a38089012a 0x114c3e24cab86a2 0xae4655893e9a73 0x118c2f78767048e)) (q (w 0x2c9c677860f0ade 0x7c465a85170c32 0xfc41a38351069a 0x32ae28e85190566) (w 0x1fdc4f086191639 0x141c6954cef82f2 0x202c40987c50f6a 0x183c23187d31a77)))) (q (q (q (w 0x9441074d3d8a32 0x3c15b81050e9e 0x21e432a82010cfe 0x118c2328cfd0c26) (w 0x148c29b85351a76 0x14342af884d0a42 0x30643f9813b0f36 0x337c1da851d0a32)) (q (w 0xd3465a8d3d0c3e 0x1f4c3b3834706a2 0x7c40e58d3d0576 0x30643f984e307e2) (w 0xade28e85190566 0x1fdc6778cab0e9d 0xed442642b7856e 0x1d9a655c62519be))) (q (q (w 0x34fe0448d3d927e 0x21341d987b5130e 0x91c15c89e10e9e 0x14740e585970bde) (w 0x7c465a851702f2 0x14cc1a38351069a 0xadc3fd83f10fee 0x7c465a81cb1956)) (q (w 0x14cc1a38351069a 0x1fdc1f882b70ff6 0x35063118ba49957 0xfc43fb8cab0fe6) (w 0x350e18283229957 0x34ac0718d330945 0xe841da87df0a0e 0x14cc4e8884d08c6))))))))) (q (q (q (q (q (q (q (q (w 0x2e943f985bb0ba6 0x7c465a82b70ff6 0xfc41a38351069a 0x2132695ccab0396) (w 0x1fcc69587b50766 0x7c465a81cb174a 0x14cc1a38351069a 0x34ae15b87fb07e2)) (q (w 0xccc235802d0f21 0x142402989871402 0x28e466f83cb0f6a 0xd441a68cb50c4e) (w 0x19fa699c533068e 0x14c4c38333005a 0xe841d987b50a0e 0x32d469987f3109a))) (q (q (w 0x14cc1a38351069a 0xfc40f881cb0ff6 0x34ac15f8cab056e 0xfc62d3860a856f) (w 0xbea655c6411985 0x167c10b84bf005a 0x330e28d8517068e 0x12ec25b856f1705)) (q (w 0x337a5c1c51b0a2e 0x3a415f82b91a22 0xfac1f38089014a 0x1f140298b8305ba) (w 0xd4415b87e9178a 0x2c7215fc347069a 0x2c763fb817913c2 0x30e625c8c39096d)))) (q (q (q (w 0x15bc28d851702e6 0xf4c3e94d1189ae 0x1ccc15fc7c5057e 0x13bc2788d190f6a) (w 0xadc3f484d30fe6 0xafa68cc5190a36 0xafe15b87e9178a 0xf3c26a814d1a6d)) (q (w 0x1ed41d9832305fa 0x14645c182dd057e 0xadc3f4851b0a2e 0xd441a681f1196a) (w 0x4d20a6cd19068e 0x14640a68d1102f2 0x82c15b87e90a36 0xafe04787c4829b))) (q (q (w 0x6c45c1c0890149 0x3944958039027e 0x1ccc0bc817303ea 0x34662fe856c9a23) (w 0x3cc3e983db080a 0x143411382890cd2 0xadc495811d03f6 0x13840e5814b01fe)) (q (w 0xa241134d2b829a 0x40469580ed1a67 0x48c688814b01fe 0x1e6c28681cb1256) (w 0x53439981fb09c2 0x275c27c8b109a23 0x34443fd85a70c26 0x1c5428c851d02e6))))) (q (q (q (q (w 0x1fa4159851b02fa 0xace3b3814d056e 0x1d9a688c2f90061 0xacc08d8d2b9256) (w 0x34de2d38b268567 0x1fa40a684fb0565 0x26433f414d856e 0xc4c58f82d68567)) (q (w 0x351606d834d0e2a 0x35166a2814d0e9d 0x137c26a81510269 0x146c0bc85191a8f) (w 0x35266a282b70fd2 0x16ec2ed84291071 0x86c3fd824713c2 0x35242be857f0b4e))) (q (q (w 0x5343a785a1013a 0x352615b87e902f2 0x352e1238a1313c1 0x26d421485f50fed) (w 0x352c10d808907d2 0x169c3fd87d307a6 0x5e428e856f0afe 0x11642fa4d4d8a2e)) (q (w 0x1fdc58e86250b36 0x145c1a883470a3a 0x1d3c6a68d46868f 0x146c0bc8519029a) (w 0x1f146a282b70fd2 0x14040f9414d9a92 0xade0a6817902e6 0x7ca1a8c25f0551)))) (q (q (q (w 0x35160a6817902e6 0x16642f64d4789f6 0x23fa6a4c5170a3a 0xaba47fc51b0a2e) (w 0x353e1428d4d81aa 0x1f7c0e587fb0ece 0x8926a8c14d0efe 0x9f46a6495592aa)) (q (w 0x1f7c6a885a70c26 0x1dfc0e585190a3a 0x9f41a84d51829a 0x325430987f71aa7) (w 0x72c28c851d0b4e 0x35466a8814d0efe 0x35443fd82850455 0x35460a6877f0236))) (q (q (w 0x354426b856f11fd 0x35466a2851b0a32 0x5343bf81cb1821 0x1fec2d386129823) (w 0x146428e827d050a 0x3544608874e9aab 0x13ec0a6877f1aaa 0x2202608c7671a8a)) (q (w 0x22062d387fb050a 0x304246ac8d50ff5 0x351c1e74d519622 0x30c446a4d478a32) (w 0x1d9c6a3811b02a2 0x5343bf851b0a32 0x235660884631a8a 0x46c3e984631851)))))) (q (q (q (q (q (w 0x135a618c7671822 0x1f4c3b38c311102 0x235417e8d51056e 0x146c28c8c1108c6) (w 0x2ae215bc14d0efe 0x138c0e589bf060a 0x220615b87e90a66 0x23fa46ac10d0cfd)) (q (w 0xf6420148ff8b3e 0x304612c82a89573 0x1822618c4870abd 0x954337460988fe) (w 0xac33f4d478492 0x57406c80a51aa3 0x5e40b981f7009a 0x9645f44d57829a))) (q (q (w 0x356e13c82189ab3 0x27ba6aec17d02e6 0x335c02149ef860a 0x283e1858a0e8087) (w 0x5e40b98d5703e5 0x4944f74cd7829a 0x5cc09d81f29aaf 0x1dfa6afc14d02f2)) (q (w 0x27410b4d6181aa 0xac43a782471986 0x54c3bf81cb11b2 0x5cc0bc81f31ac2) (w 0x7cc283814d19ae 0x335c0a6817902e6 0x39c594867e82a7 0x9f423f86129987)))) (q (q (q (w 0x33c69f80a49ac3 0x330c3a782590562 0x7dc0f987f702ae 0x72c0bc81730c2e) (w 0x1f7c66b814d0efe 0x96469e4cc382a6 0x294a69ec14d0efe 0x1d3c69e87f704ee)) (q (w 0x5cc05280890566 0x7dc073814d02fa 0x5340bc817302ae 0x54c3ef8cc319ae) (w 0x294e13e8b9682a7 0x54c0f94cc38a32 0x54e0a6817902e6 0x335e66b85051a89))) (q (q (w 0x34f62b7857f0431 0x220269fc1250455 0x5e40b981f700e2 0x1fec0a68cd70fe6) (w 0x4da038c7d302a6 0x5444bc4137829e 0x1674038851b0a2e 0x54e33786ca829f)) (q (w 0x24e20a7c14f1a89 0x33c052488182a2 0x95c1f582b10112 0x5343bf81cb07a6) (w 0x1f1415b8179026e 0x1ccc44082dd029e 0x1f4c28b80711abe 0x1ccc0a888ff0e9e))))) (q (q (q (q (w 0x83a038c0711abe 0x14dc43c413781fa 0x14742d18608829b 0x16ec2ec414f8a32) (w 0x188c63987f682a3 0x1f7c26987e90a66 0x1fec28d85190c4e 0xade3e985b50c3a)) (q (w 0x1dfc3b382850c0d 0x134c3f48533056e 0x1f4c235851b0a32 0x1f7c30a84d38ff6) (w 0x134a304c5b50c42 0x2eec3b344d39802 0xadc3bf85a50fd2 0x134c3ef861b0ff6))) (q (q (w 0x22dc30487f70b6a 0x134e1e983e6856f 0x1ccc3da8125148d 0xadc27085050a06) (w 0x168c3fd87670fa6 0x182650487e91656 0x14743fd8d251831 0x13dc3f48c510a32)) (q (w 0x1f4c30487f7056e 0x53e0a787fa9103 0x53a49cc12514d1 0x22043ef87d31a62) (w 0x13dc3f485050e66 0x53e15b85030f6a 0x1f7c2998c730fa5 0x53c30e87fb0c4e)))) (q (q (q (w 0x18243fb84f70fd2 0x11ac246414f856e 0xfd2440c3af0c13 0x1414399497988ba) (w 0x140c15b4a47856e 0x29a446687b494d3 0x306423188849833 0x291c0ee85190a3a)) (q (w 0x3542d1814f0efe 0x336a442c14f0efe 0xadc27087e90a66 0x53c3bf8a4703ba) (w 0x22143fd8a690f6a 0x1f7a0a7c2b709ee 0xaa20a7c14f164a 0x34c43f44885848e))) (q (q (w 0x53c3fd8a470fa6 0xadc28187b509ee 0xade0ee82a8829f 0x462523c0fd097d) (w 0x91c1084a698056 0x314647f87329833 0x83a656c2471959 0xa0456c4cd783fa)) (q (w 0xdf465d84029a4b 0x35161e2849e9a63 0x18e26afc1ab0291 0x34126b1c6690246) (w 0x1fa2682c61f0536 0x103c2eb4d65824a 0x9442ec4d678b7a 0x185c6614d698b7e))))))) (q (q (q (q (q (q (w 0x35262298d489987 0x17ca6b5c53b0cd1 0xfa41088429048e 0x34ee69d87e89adb) (w 0x15746b7c1870aad 0x35ce16e88949ae3 0xd1a6bac4370925 0x10fc249434793c2)) (q (w 0x327a6bcc3ad1aef 0x157a6bdc79b0a1a 0xe244df4d7d86b2 0x35546bd87e90706) (w 0xd642ab4d7b88c6 0xc8a6bfc5210bae 0x360616e837f0706 0xa0614382810cd9))) (q (q (w 0x2c763fb86251639 0x2fc2fa88291a71 0xabc15482470172 0x1ea269cc5170a3a) (w 0x89c159867f03f2 0x166c69c81dd0e66 0xa1458e877f0fee 0x1f4c58e877f0ece)) (q (w 0x14846be85d68f53 0x1434154824d198e 0x180c29d892d0f36 0x10a42504b1d8b76) (w 0x18ac58e85510bae 0x180c3bf85d30bf2 0x2c76231814f0b76 0x24da69cc0130c71)))) (q (q (q (w 0x37458e493787a6 0x1dfc3b38285175e 0x2d3a58ec7d30f52 0x14842918c37198e) (w 0x91c2ed85d9086a 0x9f4144828b0582 0x16ec038879b0a1a 0x7e44d24b4f81d2)) (q (w 0x2d3c68682270cfe 0x1f4c3d48b1d0ece 0x2c7601180a48f53 0x1d3c3bf8bf50ecd) (w 0x2fa25a7c7df0f52 0x360e0ee8d7d84ae 0xaaa6c2c02307ed 0xf4c6b64d878176))) (q (q (w 0x1f4c6b6c1fb0a2e 0x35243e28767012a 0x36263d4874f0c4a 0x3b434e82891a4d) (w 0x23c2b68c4b0982 0x7ec3cd850d07a6 0x349c0794d8b802e 0x33e42078c370d32)) (q (w 0xf443da856d080a 0x16741fb83f905de 0x1e6c2868d8b0f8a 0x22421481fb0b76) (w 0x294023867e9b17 0xd8c6c587331b1b 0x176410780890316 0x16ec07485db127e))))) (q (q (q (q (w 0x1d3c6c487f703f6 0x1fdc13287670f52 0x1f4c3d4874f1b12 0x1bca3d4c7df169e) (w 0x1ed2379c3c5179e 0x169c3f486f31462 0xf4c23f88a1192a 0x185c6618d490f8a)) (q (w 0x3592379c77f0a32 0x9f4308822b09be 0x146c28c851d0c26 0x10c46bd46118e66) (w 0xa0c2b288df126e 0x328c115822904fe 0x169c3f481250616 0x258c23182fd0c22))) (q (q (w 0x1e6c28683d31016 0x184639987a90ff6 0x146426f8bc50625 0x8aa1a6c51b069a) (w 0xd343f481251ac2 0x231a1a6c5190a3a 0x10a4092822904be 0x15f42d383f90fd2)) (q (w 0x1f142d08135069a 0x34340bc87330c22 0x1d9c3bf86f30fee 0x36343ef87a90ff6) (w 0x1bcc3fb8d0d01ba 0xd363d487fb0fbe 0x1c41a6861f10f9 0xd363d487fb0fbe)))) (q (q (q (w 0x35243e280951ad9 0x2ee42af46118c2e 0x1bce0c5839d0306 0x208c13f828301dd) (w 0x3743cd850d0de6 0x96449f820f002e 0x7ec30887f708fe 0x1fdc12c893f0116)) (q (w 0x1f7c3bf87670c22 0xd343a787a90ff6 0x1ea43fd87df1a0a 0x13c4628434d8fa6) (w 0xd34270814f0fe6 0x53c27887f28c23 0x138c3f946f3869a 0x1d3a3d4c34d029e))) (q (q (w 0x1d9c14286111046 0x261c6a88160918f 0xd34270807100a6 0x1bcc39987df01d2) (w 0xd340a787f31a2e 0x1bcc463877e8de7 0x11fc6aa88da918f 0x1dfc308874f0fbe)) (q (w 0x135c08d87670de6 0x146c46387fb0b4e 0x138428c87a90fd2 0x91c537434d869a) (w 0x14745d78be90fee 0x77431787670a2e 0xd343fd84850546 0x2b746264611829e)))))) (q (q (q (q (q (w 0xeb41d381231196 0x25544078b37112e 0xb04214827d091a 0x14742cd82710bea) (w 0x1c43cd85170a1a 0x1bce1a680db08d6 0x1fdc3148cad0595 0xd34242814f00e2)) (q (w 0x10a444047a98ff6 0x166c13885f50de6 0x1dfc3b380db0f52 0x11ac28b851d0c22) (w 0x29e2308c34d0ff6 0xd340388809195a 0x184630887328de7 0x1fec23588d30ecd))) (q (q (w 0x33c4ad47a9869a 0xd1c1a6846b0de6 0x1ea43bf89730f8a 0x1fec24281790c22) (w 0x3541a64179869a 0x18462b084ca868f 0xafa379c53313a2 0x5c07f80ef178a)) (q (w 0x1e6c286893f041e 0x49465142bf83f6 0x5c07f87e901de 0x143449f820f057e) (w 0x334215fc1fb0f36 0x98409183db001e 0x143411484050cfe 0x7ec1a6846b0f36)))) (q (q (q (w 0xa2c14481790e9e 0x1e5c334467f8ff6 0xafc00b80ff0f6a 0x1e6c286893f041e) (w 0xa240fd834d08d6 0x1d3c3fd867f0516 0x2ec49f42bf82f2 0x10a42fa82470cff)) (q (w 0x145c28e8881119a 0x1ed43efc34d08d6 0xf3c26f856f09f2 0x46c46587e905fa) (w 0x236c4078d270fee 0x14643b382bf1012 0xd343fd846b0a36 0xafe39981790e9e))) (q (q (w 0x231e49f8089130d 0x234e03882c1048e 0x46c3f4850102bd 0x234c13e88db166e) (w 0x36c02987fb00e2 0x18a42f187de91a7 0x36c03882c10592 0xafc3b388d30f6a)) (q (w 0x5e43a787a90efe 0xd3424287fb08d6 0x15bc26f45e3829e 0x1fa43ef82fd11bf) (w 0x2cdc3fb811b1196 0x9f468988db101e 0x1ed428d85190bc6 0x1dfc15f876711a6))))) (q (q (q (q (w 0x11ac0bc874f0f52 0xd320bcc34d0ff6 0xafe39981dd1812 0x21e43f481891605) (w 0x123c23184651aaa 0x17d44338429074e 0xd1c1588d79048e 0x143428e827f0506)) (q (w 0xd343b3879b0a2e 0x35340ee874f0b36 0x338a28bc34d03ba 0x1304021824701ae) (w 0x51407e8013043e 0x283c4f78d291946 0x15bc2bf8463024a 0xfc4305860f0fd2))) (q (q (w 0x1e6c28685190a3a 0x354c1a6876702f2 0x3434242863103ba 0xd340a7877f0fee) (w 0x46c07889d68bc7 0x146c0be871502e6 0x5f6027808082e7 0x123c1d3842f10f1)) (q (w 0x35e43cd850d0922 0x119443c451b869a 0x76413f851b08d2 0x143415882ab034e) (w 0xd343b38d790f36 0xacc46a82168a37 0x1ccc1a3851b048e 0x3572159c74f0a2e)))) (q (q (q (w 0x182c2b7857f11aa 0x146428e82ab04fa 0x2de228bc77f02f2 0x1ccc1a38517048e) (w 0x1fdc2f186311a1a 0x1dfc3a784850566 0x21e2159c34d029e 0x91c659434784fe)) (q (w 0x1c414d82c10882 0x5e41598cef01b6 0x157228bc34d0e9e 0x73c112851b8366) (w 0x11a424588791972 0x1d9c3cd850d0a2e 0x177c291852104a6 0x11042ed85bd0aca))) (q (q (w 0xa6c1608247069a 0xacc67780db00e2 0x1fa228bc74f02f2 0x21e42d3811d0996) (w 0x118c234854f0c26 0x16f428b848f0926 0x176c29085230ac2 0x91c22085df04a6)) (q (w 0x147414d80db0582 0x1c43cd850d0a32 0x5e41598cef0ece 0x1fa228bc34d0e9e) (w 0x1b522f1c12502e6 0x101c2de8d0308d2 0x91c2ed85df080a 0x143414d80db0582)))))))) (q (q (q (q (q (q (q (w 0xf4c1f380710f36 0x12144b987c50872 0xf9c00c834d19de 0x1f141e984391052) (w 0x33bc28b873312e6 0xd34242874f0566 0x1dfc15f82b382f2 0x1d9c2f18c28857f)) (q (w 0x2a94622451782f2 0x169c5ad87e88bc7 0x178a38ac4630c26 0x1c5428b45e38486) (w 0x146428e82bf0536 0x1d9c159873303f6 0x5cc69d42bf82f2 0x1d9c61482bf02f2))) (q (q (w 0x145e5ce866882e7 0x122c2af450d8a1a 0x1c560ec818b0562 0x14323d4c12b141d) (w 0xafc09d827f0506 0x83c38a8211002e 0xacc0b9877f03f6 0x7ec113834d0ece)) (q (w 0x1dfc12b82b30ece 0x196c61a47158566 0x1e6c2ec85db020a 0x6ac0d984ca8eff) (w 0x15842df850d0f37 0x1fdc234813b0efe 0x169c3f4860f0c32 0x146428e84630c26)))) (q (q (q (w 0x91c108820f002e 0x1c40b980db0582 0xafc38a81790536 0xacc3b381fb069a) (w 0x60c618839c8f6b 0x4a428647c58316 0x1dfc3da85bf044a 0x84410780170f8a)) (q (w 0x169c12387f70fd2 0x183c30982c10c32 0x11a438a829b01b6 0xafc09d817308c6) (w 0x5e43b382b303f6 0xd3403885190a3a 0x236c09e820e82e7 0x8c17d41798552))) (q (q (w 0xafe0c6855e8567 0x24421a6c0d71759 0x6c2286cb870ad6 0x5cc3e94519820a) (w 0x53c3f98d1b02e7 0x1fcc27881728a3b 0x138447f4715829e 0x1c5638a873302e6)) (q (w 0x1d3a399c0531a2d 0x57c08d87151a56 0x14740b984e100e2 0x53c3f9851d0e66) (w 0xdc0a4407182e6 0x15720a7c30f006a 0x52a0b9c38906fe 0x2e4154451d8036))))) (q (q (q (q (w 0xe0c2034715855e 0x1d3e18584068e67 0xcfc173840f15c9 0xc2c4b147678d0e) (w 0x104e209856c8eff 0x100c3dac3851401 0x313420147c588e2 0x1f7e2188ade8fa7)) (q (w 0x8123f4c6a908e5 0x6940984235846a 0x51a3f9c1470296 0xa6c63c47f7806e) (w 0x41c0b282048ff7 0x23562df85d891a7 0x41c0a481630261 0xb1a098c7f3194e))) (q (q (w 0xd5c24948ff8396 0x170c263860292b7 0x29e62e3856c94df 0x130432e86590261) (w 0x32143094add8c6e 0x2c0e0c2855e95cb 0x2d3e0a38ca70291 0x18ca5cecc850c1d)) (q (w 0x2e525d6c015063a 0x1cbc39c84ad0b4e 0x18cc481830b08de 0xbf439887230e4e) (w 0x7842af4b958706 0x1454587877c9773 0x131c3f94bc58a1e 0x16ec49b833e9863)))) (q (q (q (w 0x30c2626c46f08e2 0xb3c19f8cbf0cc6 0xa7c4b24c31828e 0x322a628c5a70a8a) (w 0x19b263cc7850c2e 0x198c0984c8b8402 0x32b625586970ca2 0x31e63bc8c790f05)) (q (w 0x52a659c1070289 0x330e00a801b03ba 0xc1409288ed0c65 0xbfc67048ed975a) (w 0x77c1db4cef85c6 0xb2a618c14b1862 0x29f2682c2710c4a 0x17344434d0d83ba))) (q (q (w 0x18946828219058a 0x147242dc27110b6 0x2414162451d802a 0x111467048878be2) (w 0x2b5a689c0930866 0x5c0a54ad78022 0x144c2b64d178022 0xb7c19f4d1b8a2a)) (q (w 0x189457b82209a57 0x9c42cd876101d2 0x35260748d049a77 0x353628789070fe9) (w 0x354607f82550429 0x2b726a9c1870295 0xa245654add8032 0x7ec07f80ec9aab)))))) (q (q (q (q (q (w 0x357629584be81db 0x73c0a481af0ab5 0xbfc1828d229ac3 0x359433b8a789acb) (w 0x1a742b64a7985fe 0x75c0e786689adb 0x210e2cb88429af7 0x2b7266bc25119ad)) (q (w 0x104a56ec305063a 0xfac1ae8cef0d3a 0xf4c0fd8d1b07d2 0xd743194413860a) (w 0x2a4a6c4c3e907d6 0x17ac25f4d8b88f2 0x4040d84d8d8b2e 0x34ac1f34d8f812e))) (q (q (w 0x36460d985589a57 0x1d2c6c9c5a71979 0x21143f14d958e92 0x15b26cbc7e50e92) (w 0x2b343a64d998472 0x364e30f8d92959b 0x2b826cdc5650bad 0xc1c6774d9d83fa)) (q (w 0x172c5494cef85be 0x101c01a87f69b3f 0x2e1c6ce82a88fef 0x11cc33b828104ae) (w 0x19ac2af86a7090e 0x10546a8835d0d7e 0x5cc68683e907d6 0xd7c2af4d9d83ba)))) (q (q (q (w 0x368e4818da186ae 0x309e25f8027184d 0x2dcc1e980951b39 0x29cc2654d9d9016) (w 0x3fc2b481ff03fa 0x85410887630202 0x183c12385a70a62 0x2a143b68843152a)) (q (w 0x1dac2318b730eae 0x18943f241ff8852 0x36963ab86191087 0x20043c1861f0fc5) (w 0xf4c1f481ff1b4a 0x185c3bc41ff8eca 0x210c3c24da58c32 0x2540ff48439b4a))) (q (q (w 0x369e30c875683ff 0x202c1e9891103fd 0xec19341ff9b3a 0x118c5b187789b53) (w 0x36c60b4dab88d6 0x143c28887dd0aae 0x36ac5e88760982f 0x33126d5c46b08c6)) (q (w 0x118c5b98cbf0742 0xfac1ae847108de 0x1de406e83d307d2 0x98410a4cc588d6) (w 0x7f42b64dad81fe 0x17ec2998cc701e6 0x1df434c8cc50a76 0xfa41f5835d1b5a))))) (q (q (q (q (w 0x2dcc237847107a6 0x33143128760998b 0xf4c1f484291b56 0x7fc405846b1b3a) (w 0x305e3128c1683ff 0xb020ffc09503fd 0x7fc3b54cc5832a 0xe24267869c83ff)) (q (w 0x104c19f811d0ada 0x190407680ef0d3e 0x21c00384c11b12 0x346c6c7824f016e) (w 0x7ec10884151896 0xf4c1f483eb06ba 0x2b1a209c1b101fe 0x89c092869f8bfa))) (q (q (w 0x2542094ac78452 0x7fe0ff880b16e6 0x21e401d8ae1023d 0x2ff208fc9030cee) (w 0x47c209c37f0712 0x2b0c3ef85df06be 0x363e01d8928823f 0x3676183803b0649)) (q (w 0x7fe1e98a5903fd 0x101c518831d0261 0x101a6d5c2e70263 0x19ac353847314de) (w 0x2dcc33b86610fe6 0x131c65f4a6f828e 0x1fcc5378487080e 0x541028235028e)))) (q (q (q (w 0x1a046d580030036 0x19dc33386590cc2 0xfac1ae841516e6 0xf4c39983d307d2) (w 0x81632c88d28007 0xb9c1c1837f1b51 0x1fdc10286850cee 0xd7400180050002)) (q (w 0xf4c1f483eb082a 0xe0ff880b16e6 0x1f746868c170ef9 0xf4c1f484290876) (w 0xc40587f508c6 0x17ec2998d6c8007 0x8d60c5814a840b 0x240c2fdc307080d))) (q (q (w 0x101a469c0010e66 0x240c1028cbf0636 0x19ac35384730cee 0xfa45b98d1b06ba) (w 0x29be1e983eb082a 0xb8c00a8c31080d 0x19ac3518a6f0036 0x2dcc68d835d11a6)) (q (w 0xf4c1f5841507d2 0xf4c399880b0006 0xac2001c9531016 0x774537c0c10176) (w 0x19643308130982f 0xf4c56e84068263 0x30c63198add96e6 0x279c2d387630efe))))))) (q (q (q (q (q (q (w 0x185c046871504fa 0x645b985c90ec2 0xf9c0ee876d1b42 0x1dfe3b583d3182e) (w 0x305e39d8d3b0ead 0x1dfe044876b0efe 0xb7c46986770261 0x4c65b983d30032)) (q (w 0x34ee68b8b731b46 0x77469d8a6f07cd 0x2dcc098890294df 0x23468941318032) (w 0xf4c6868a6e9a77 0x1dfe3bf847108de 0x1dac3bf8089182d 0x1dfe00181ff1016))) (q (q (w 0x1d9409883571201 0x29be232846907ca 0x29bc60bc43b07cd 0x18641624a6f87a6) (w 0x1db4542827101b6 0x11ac39d8a6f0eae 0x202c001877f0ed6 0x295c2f6400383fe)) (q (w 0x172430b81dd0946 0x128e2cb87490eaa 0x1dfe5f480bf055d 0x374251828503ba) (w 0xfa43a4842908c6 0x2f4439e44a387a6 0x118c3a484a314af 0x128e1e983e90852)))) (q (q (q (w 0x29be2d385451929 0x343464f4d6d91d2 0x330c3204da18826 0x2ad423888d3067e) (w 0x2ad66d082851502 0x218c3818d6d0ef5 0x330e038859b108a 0x330e6618bd10f09)) (q (w 0x330c3f288450ef1 0x327c1c1838913e2 0x330e2318b73159a 0x34661018d191501) (w 0xb8c6b6c30f080d 0xf4c34e8d190c82 0x540a34da188e2 0x368e65186410036))) (q (q (w 0x1a2c6d181251b41 0x368633b866b067e 0x11c45b983d311a6 0x7e406e885a9b53) (w 0x36a468d87dd0efa 0x128c2cd8ab51986 0xfac1ae8429082a 0x1c45b983d307d2)) (q (w 0x1fd43998c9e8947 0x216c2388da090b7 0xd7425187f511a6 0xf4c1f483eb082a) (w 0x77438a44a396e6 0x646778caa956b 0x1e1407482209987 0x3686421871b0fca))))) (q (q (q (q (w 0x1c407489db0589 0x36ae01a8b4e9b53 0x36ac2034daf8246 0x36ae32986370246) (w 0x2ad26d8c52b0231 0x7742af4db3850a 0x1a24092830e9b6b 0x196c3408daf1b46)) (q (w 0xcdc19e876705ce 0x2d3c1118ab48d13 0x18d434b86510ada 0x23400c8b730c82) (w 0xc741e98a31060e 0x36de28f8a468ecf 0x645b987670d11 0x23bc3074767882e))) (q (q (w 0x27c426685310ad2 0x12b428548ef824a 0x101a6dcc4bf0976 0x7fc40583d30ece) (w 0x327c16f830e8ecf 0x328c2038d1b024a 0x36ac3478005010a 0x1d9c23986a70d52)) (q (w 0x7fc4058b7307a6 0xc25184130032 0x327a3b3c80b03fe 0xf9c2078d0d088a) (w 0x1d9c20983d316e6 0x3046c344139016 0x104c6d984a28183 0x104e40581ff0006)))) (q (q (q (w 0x19a46bd82350ab5 0x2d3c100811d194a 0x18d434b86510ada 0xc6c18e86410c72) (w 0xcf420b8689060e 0x36ac35386c308e6 0x1d5211acb7307a6 0x23411a455b9b42)) (q (w 0x1a243f442358032 0xc2c5188ca3000e 0x2dcc1e98235024a 0x1ccc1e984070032) (w 0x1c414a423587a6 0x5fe038817e852b 0xb0a149c0710525 0x1c432142c380e2))) (q (q (w 0x1d9e03888e48c87 0x1b5a3f4c071128d 0x1c450846d780e2 0x251e0388a4a91cb) (w 0x23a2508c07114a1 0x1c453548e980e2 0x270603889c09497 0x271a005c0710015)) (q (w 0x1c444149c780e2 0x29460388a769107 0x7224edc07113b5 0x1c45a941c980e2) (w 0x29de0388c4294d7 0x2f32432c07110c9 0x1c449d4b5380e2 0x1df406e8b2080e3)))))) (q (q (q (q (q (w 0x35ea49dc7130fba 0x36bc0a782010caa 0x33bc5e6c68b1896 0x641e98dab1986) (w 0x11bc3a6808d1887 0x14942ac4cc388e2 0x3cc3348d7b0cee 0x4742ff82890d3a)) (q (w 0x310c6518a811a32 0x2dcc1e98cc31276 0x8d4238846f0112 0x21146ca4cc38946) (w 0x156c2e4884318f2 0x8d41f384290112 0x202c0ff84a30826 0x21161e985d30006))) (q (q (w 0x328c50783831a25 0x2b34422812511de 0x156c11a83e70852 0x118c5b983d31086) (w 0xc25180890826 0x8d640581ff0ba6 0x2ab2422ca570e91 0x1a44336869b0b86)) (q (w 0xc3c55e81d70d16 0x32aa52bc0011a2e 0x295e52b8dab179a 0x2f365b98d9d1a75) (w 0x8d42388b7314ae 0x24ec4b183d307ce 0xc25180890826 0x23440581ff0ba6)))) (q (q (q (w 0x174c00181ff0946 0xf9c21488451016 0x104c0ff846307a6 0x35ea422c80b0ba6) (w 0x155c2af82050402 0x81619f835706be 0x1d341024a579276 0x21146618406840b)) (q (w 0x104c0ff800307a6 0x295a422c80b0ba6 0x11bc044841307a6 0x18e46d1823508e2) (w 0x328c5b98a0f0982 0x128c00c8845024a 0x174c001880b03fe 0x368c31c84c1040a))) (q (q (w 0x128c5b983d30032 0x8d4238846f03fe 0x4945078ca31016 0x8162e98003108a) (w 0xf9c69d893b0e99 0x21140928a0f040a 0x104c044823508e2 0x7fc40583d30946)) (q (w 0x8162e9800316e6 0x7fc1e98c43080d 0x11a42e9800316e6 0x8d6405820508ca) (w 0x1fe43be80db0dad 0x81423582350e26 0x1fec3a546d79016 0x15b23fdc73d0eaa))))) (q (q (q (q (w 0x1a6c33e8845958a 0x29e2349c68b0d26 0xc3c16f8d651b32 0x101c68d811d0d26) (w 0x140428ca31502 0x7fc1e987fb0dae 0x174c001846316e6 0x814232846b08d2)) (q (w 0x34b402146939016 0x11a419f835705be 0xf94405820508ca 0x18d43288b4f1b46) (w 0x7fc5b98ca3141e 0x174c0018019024a 0x144447689f08daf 0x283c36b833911db))) (q (q (w 0x2dcc34981251946 0x32fa349c5d30006 0x1b5e0928ca50ba6 0x8141e98693182d) (w 0x1b2436b8da28d27 0x2b3433b88d309ba 0xfac2148487086e 0x7fc1e9869307d2)) (q (w 0x11a42e9800316e6 0x202c102846508d6 0x3544ad833e8d27 0x1b5e00c8b730c82) (w 0x1ace34d86b30ad9 0x1a2c18782df14f1 0x2a04203827f0d66 0xf4c11a8005010a)))) (q (q (q (w 0x11a42e9800316e6 0x202c102846508d6 0x88c2b642358d26 0x8cc57085c7055e) (w 0xf4c11a8c168467 0x8d610286931a1a 0x1a7467182331b45 0x10dc26e867711a6)) (q (w 0x8d41f483eb0912 0xc5b983d31a1a 0x119423584690ba6 0x8ce10286931016) (w 0x2d3c1ab83210c65 0x35432883e70926 0x2dcc56b86350876 0x368c476833e846b))) (q (q (w 0x8d41f483eb086e 0x8cc0928ca3141e 0x81423484650d26 0x202c1e985d30006) (w 0x1d9a102cb7303fe 0xd5416f87b909f2 0x8ce256859f05ba 0x47404288451501)) (q (w 0x19f400c8da30c82 0x33f407988d3046b 0x11942358469067e 0x1d4c11987ec8b8f) (w 0x177c05c84928467 0xd5c1af82330cfb 0x8ce1f2820503fe 0x171a349caab0fe9)))))))))) (q (q (q (q (w 0x2dcc40583d30466 0x8ce10283e50d26 0x171e1ab835f0cf9 0x1a4c11980030262) (w 0x1194234820503fe 0x41a119c3e51016 0x8cc60b467d8316 0x8c4332423387a6)) (q (w 0x194432b84ab0ada 0x105c6b387df0cfa 0xf940018aab0262 0x1ccc3fb80050032) (w 0x195e1e9880b03fe 0x101c2b6831d1959 0x7fc1e98add010a 0x12ac2b6431d8032))) (q (q (w 0x328417380850d02 0xf4c0988417063a 0xc5b981ff1016 0x202c39986570032) (w 0x101a042c3d30eca 0xc763fb8ca7029e 0x1aa4329868f1ada 0xd7c48384730d4e)) (q (w 0x21419a833705be 0xc0ff880b07a6 0x216119801907ca 0x155c2a081cf0abd) (w 0x195e22383e68957 0x2161e98003010a 0x234c20383070d11 0x2dcc0ff880b07a6)))) (q (q (w 0x17740c58d528ccb 0x2d3c08e866d04ce 0x15b41008407175a 0x1a5c19f8651082e) (w 0x199432086350982 0xf4c5b981ff1016 0x202c1e9808d0e66 0x2aac00c83e5010a)) (w 0x66587ca 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4575260952475675836457),(3,1805979735667294212),(5,119860593524869),(6,9664757776),(14,7674638256168252850309),(18,66800826099900788803485832),(33,21763099804354644795244548),(56,1040433780048076967),(66,257522358989875580204757622805),(84,698225990771489792647470661644),(96,51131653275669),(118,172881056005563541084963187352185109266436),(119,17613609726801645458228834252303253508),(120,13355434071),(121,26643054691),(130,1315075283132653572),(131,1315079681447600132),(140,810742502202318980),(143,93545788397293176907737415880350317294429552471236612),(150,262460819745340580137078677510),(151,10847144907794660253702),(152,9683608115389810435192077194979611266200002437141),(154,11678318759),(155,90713736257586),(156,15436464295),(166,2251609940426824538008949281472556),(167,807168341448865030987638505513),(168,69827377856572),(169,1652879341253935148),(181,1806001728584532012),(185,57180980633648),(188,19647332235249081842548777),(190,7674750854956036792462),(191,102266259734690),(214,30239925592079),(216,30240126828564),(225,7047444454062500708488),(227,16040902799),(228,1153027619626958993),(255,468422195707027497),(258,1139467886168547369),(260,12483723443),(267,103366241058964),(272,77380587377131808972079252),(281,257522359358819480423746576405),(282,4560673912694392409817726987458969935276056582),(288,9076897086833086128283),(289,68727664451629),(297,8389361723),(320,14905541226988472623148),(328,38085074311363111413989420),(329,106115691282594),(330,1148524020670759074),(342,292768064666337297),(345,954875284611965065),(347,35738289143849),(351,468418345805676589),(353,77078355922228152618000549),(362,13221773444),(363,13355991172),(364,14161297540),(365,1859716),(371,1459208065542299652),(372,1459212463857246212),(381,954875284611965060),(390,12027664488512367419431),(391,12027736546106405347334),(393,13826064583),(394,15436677319),(395,15436726471),(398,3635418934447088194605478811090528626465103876),(415,15053020595190753755202),(417,13758644356),(419,17614096554156082120668585983660638252),(420,13892862084),(422,436884902143926289),(423,14698168452),(424,68723839320112),(425,119860593524899),(438,1098995421161300116),(442,1121513419298078868),(443,16913375373),(451,38387453479846891496267846),(453,1121531563521679529),(454,69824827482185),(462,563000534513369133),(486,123159329702032),(487,1071984270166769830),(495,14631469267),(504,9445881521099197178046),(505,604181540181999570305777287332),(507,120960574849172),(511,1130537661654278292),(521,37480537763214234690789417),(522,52232909922324),(529,1153045214363123867),(531,9408852908469007302810),(557,138553499295956),(560,436900845800652817),(570,311992929939422362203222278210),(593,20605143542978178544858265205858443284),(597,906210193905181372408134221865),(602,633901773675207343042540773524),(605,129757942939812),(608,1823994134176776196),(617,50583374045252),(620,4685936918815998361673),(622,123314344747336099095494722),(646,53332018733109),(651,32038674249289998237212676),(652,88253614212431009995194372),(653,468418345939894319),(654,468412297619251205),(659,1639378441399271468),(662,9003029034199143522468),(663,138554371571884),(672,13503584176538181550126),(676,131407076245678),(677,139654017433774),(685,76776124264632270153318452),(730,17181909224),(731,1148553160883421371),(739,4612122918173945667605),(753,94295812969522609358311713080526875928514342213009414),(761,1153060608667254972),(763,468430990793433126),(765,47834259333127),(772,572010485164728400),(775,1153061708313116862),(776,554003234286264358),(793,22972247214609227875139588),(794,1751936540138848260),(795,1769950938648330244),(796,1787965337157812228),(797,1121526065158439108),(798,1751958533056086060),(799,1769972931565568044),(800,1842008532686258180),(801,9298280533713791295624),(805,3350797),(809,3219749),(810,3252517),(811,68725181661252),(813,3350821),(815,1148557009912447198),(817,3350823),(818,20771297057304155574929074134735724565),(819,14352044320389790793794),(820,1783483730447679532),(821,14499618272979467206722),(822,1819512527466643500),(823,1842030525603495980),(825,3350833),(826,14794766178158820032578),(827,14942340130748496445506),(831,418867754385711137),(833,3252549),(834,3318085),(836,9500820051924705361806223702558384417240512798724),(838,3252551),(839,3285319),(840,3318087),(841,16912310364),(842,11275370536),(843,27381252195),(844,14610298737421724516418),(845,26374619235),(846,27112816739),(847,123315119533106292343693362),(850,3187039),(853,3318111),(854,13422854216),(856,15053110685878018891834),(858,12885983296),(859,16912515196),(860,17046732926),(863,37480722203628425615786028),(867,1081398),(870,15436120166),(871,15033466976),(872,12080676916),(873,1153060604975915181),(874,37782953658532082641051652),(875,17614238565689860465460725778475008006),(876,73752813807609391681863740),(877,7859195771097120219196),(882,9335065928324670046356),(889,572014334193680422),(895,81919790997589),(899,2150098844208105591415721020260358),(906,35738289045525),(914,1117012568181407864),(921,52232641462351),(928,1044949476249239685),(935,56630687973383),(940,77380587633871627382128813),(947,9298258019017209512132),(952,46734747664437),(959,4685891865225860669488),(964,117109263867944),(966,14228160596),(968,1081430),(970,8486403092793753395252),(971,14647138180724012105732),(973,468430992672546863),(974,1035926878865449012),(976,16644079736),(978,53330676531217),(980,468430991934283783),(986,572025878461669447),(994,572025877991931983),(1001,807167736690847856388574085126),(1007,68725584339004),(1012,869298644079460514),(1017,727940178934492589958258294790),(1021,76472749255711231345950772),(1025,463922444504809545),(1026,463924093772251215),(1027,126451958226998),(1028,69827377741886),(1029,6308946005),(1030,73753035303646265017598037),(1031,69825297276990),(1032,9408852908468268966048),(1033,56631157776457),(1034,1071984270166614182),(1035,69827176489022),(1036,1153061708313116883),(1037,69826370846775),(1038,1013432525396541492),(1039,6308945971),(1040,633901773859782876769910694036),(1041,4161200181),(1042,1148557009912430812),(1043,9445881522748330311893),(1044,50583374045204),(1045,959382182841196677),(1046,134702322122872),(1047,1157564209166024768),(1048,1157562001754161216),(1049,9445872512251077689564),(1050,1134995625105686592),(1051,9408979022452780179644),(1052,120960574963893),(1053,1139547610023534761),(1054,54406237215673329505435688),(1055,3837314627233714348040),(1056,1157562001888608320),(1057,1157564200911634496),(1059,9408852909568585900192),(1060,140202833838273),(1061,1148557009912496360),(1062,544996034964226096),(1063,1157494381789249600),(1064,140754200109225),(1065,1049444271125954600),(1066,9003074081740625051817),(1067,139104933036257),(1068,69826371108951),(1069,41873237757873057574675144833206157378),(1070,1139527817807634633),(1071,9445881522748867313852),(1072,572024229194113079),(1073,9408979022453115945148),(1074,869296994543542434),(1075,5132068673494926748087891515539488),(1076,136905774579798),(1077,756686656652083240),(1078,900801844728102964),(1079,136905640345652),(1080,139104663568468),(1081,1134989028035821620),(1082,139104663273524),(1083,1143996227424780340),(1084,262470492037476332793191841836),(1085,139104663568436),(1086,140754602696880),(1087,9445872513900343959613),(1088,572010485164728393),(1089,633901773675207329297907171490),(1090,103908211408944),(1091,5192923329947298464132500059840606),(1092,572010484829126688),(1093,9003002016999425859732),(1094,810736450055700532),(1095,954851638131720256),(1096,88517129191488),(1097,127554691555464),(1098,47834460618772),(1099,69825498669118),(1100,9335052421375286984858),(1101,46733808001044),(1102,140204444647617),(1103,1153045210403151953),(1104,140754602959056),(1105,69825297309758),(1106,1040445326731427912),(1107,68727664771125),(1108,69827377766453),(1109,1157561999203737653),(1110,117112082866324),(1111,88515048603696),(1112,121504424476732),(1113,69827377725500),(1114,571992890495352870),(1115,16712122600),(1116,9482747966750613733440),(1117,32989040255012),(1118,73753182904654535104045138),(1119,53330676514833),(1120,1044959372659728548),(1121,81917643235364),(1122,68723033915428),(1123,7416352313933222567989),(1124,45633759518740),(1125,572010484829143110),(1126,53332622778400),(1127,572010484829069344),(1128,743151116342337574),(1129,2150170653798582331325576880078855),(1130,68726724984891),(1131,38387195238940657437827113),(1132,35737685065760),(1133,34088551882790),(1134,9445881522749001547998),(1135,9039976579837755703462),(1136,73753035303646262333161492),(1137,262470492258846274375257702404),(1138,1153027620096721041),(1139,9298226493818341236872),(1140,1139514621721690274),(1141,77682818922115706425475220),(1143,633902377325937933076073472041),(1144,68725986951200),(1145,11207630898),(1146,572010484829167686),(1147,108308070047826),(1148,9335151507164628623556),(1149,1139538264241840292),(1150,1098977826827305021),(1151,9445602264933595349041),(1152,53332488618049),(1153,262470492037476336092465086468),(1154,138001528119390),(1155,69827377856604),(1156,571992890495377446),(1157,122601385640006),(1158,73753035303663852841246770),(1159,50583374045237),(1160,53332018872373),(1161,69822679752751),(1162,90719708946482),(1163,436899746289025041),(1164,35738154770464),(1165,140754200477928),(1166,53332488560672),(1167,1153058410315186389),(1168,562985691106377760),(1169,562985691106320416),(1170,1148555905367113890),(1171,328798509677723656),(1172,436889300727308296),(1173,3691421734),(1174,68727664549933),(1175,4686036011750017957937),(1176,53332622442513),(1177,1153058410315186357),(1178,414377898519330836),(1179,563017029469773901),(1180,4685936913317500477481),(1182,67623992074260),(1183,32989040254996),(1184,562985691240636436),(1185,468427692459999300),(1186,3837386668333064380454),(1187,9445746381770133438626),(1188,68725651431484),(1189,563000536661000252),(1190,53332018855953),(1191,9335178535359059820717),(1192,1139538264241578148),(1193,53332153114644),(1194,572008833883758630),(1195,53332018872340),(1196,53332622876704),(1198,1148553160883396798),(1199,869299194305052817),(1200,14462535618802949210158),(1201,5839167558),(1202,9445881522749001547966),(1203,53332153114677),(1204,950329346873811014),(1205,1098995421160382485),(1206,47833453879334),(1207,1044959372659425413),(1208,5839044659),(1209,1008923427472842921),(1210,572010485164728352),(1211,563000534983155732),(1212,623995532539951397781544468676),(1213,68723033915412),(1214,9003002017000365129861),(1215,120960574455941),(1216,1098999269653364937),(1217,9003002017000365522965),(1218,1144006670839177256),(1219,110512261300372),(1220,7674566190327676371077),(1221,136905708339413),(1222,139104932913353),(1223,62871669684270893737582734),(1224,7674764365755724210318),(1225,68725181423666),(1226,9371666646757148000272),(1227,81919790981202),(1228,292766963879641105),(1229,53332622934033),(1230,35738154696721),(1231,8191336257911895883918),(1232,136905708339381),(1233,53332488224785),(1234,99517748904069),(1235,130304812490844),(1236,73753035303663852841246740),(1237,1099005867595505828),(1238,544994933439070225),(1239,11207630901),(1240,68727664713788),(1241,69827377668149),(1242,68725315903508),(1243,68725315903541),(1244,17181909193),(1245,136905708437705),(1246,495453140528291910),(1247,495453140528324678),(1248,77378373754332164943773841),(1249,1153060609539408053),(1250,990909026882715780),(1251,77380661164111952100982929),(1252,9408970012502665863330),(1253,468414498118705160),(1254,68725181661204),(1255,7674633757517434462344),(1256,69827176489054),(1257,140754200477909),(1258,136904701427878),(1259,631419243840446821342454792354),(1260,77380070868302693309612176),(1261,631417429234200762587020525716),(1262,9372062950879570657340),(1263,77681785814336549386158140),(1264,869298644079460476),(1265,1098981675319574549),(1266,17181909223),(1267,9445881521099733999806),(1268,140754200461543),(1269,139654017376430),(1270,314470321470415540720478142508),(1271,3837386689776091471910),(1272,4058752127206894788649),(1273,572013782222954537),(1274,1098977826827403397),(1275,554003234286264390),(1276,9445746396615486808224),(1277,9445872500153832251552),(1278,1144051210187161672),(1279,1153045213624926303),(1280,69827377872990),(1281,9003060563795521085588),(1282,1098999269653364869),(1283,117111142907997),(1284,2040039),(1285,468414497984487432),(1286,9445602264932722991264),(1287,468430991934144519),(1288,1139516821281816738),(1289,69827377668156),(1290,103366240837765),(1291,107764153352301),(1292,117112082825397),(1293,1035944471051493460),(1294,81922005590101),(1295,9445872506202152796324),(1296,69827377815646),(1297,5030646720144626139966433471561894),(1298,124807187701924),(1299,124806717800596),(1300,9445872500153832145056),(1301,1148548762434330790),(1302,3837283095438514528273),(1303,1143993478645424169),(1304,56630687973449),(1305,4058752127208035786790),(1306,1153045214564450385),(1307,572014334193565744),(1308,572013782424223761),(1309,109407715909714),(1310,572016533284118576),(1311,9408965512753543889007),(1312,12148162693),(1313,1157548814124613768),(1314,864788446912512165),(1315,1099008066618687525),(1316,1134986279256465449),(1317,77380661402821424854696098),(1318,77380661420849021262217422),(1319,633902378396380561943999946914),(1320,869296994543485073),(1321,1153061708313141311),(1322,614092617205123017508534550630),(1324,68725181661237),(1325,9002970490149545255045),(1326,135803981529221),(1327,69827377872958),(1328,138542827675702),(1329,1135033556780195901),(1330,1135017062092513341),(1331,9003002017000365129797),(1332,810742502202318997),(1333,7121298999747663904913),(1334,103908211294240),(1335,9408979015306290380975),(1336,468427692459982856),(1337,2150190453584585897409895756611588),(1338,9445881522749001416894),(1339,633901773896676362166604251298),(1341,15053020599039849799746),(1342,7181500464),(1343,869296994542600208),(1344,4161200147),(1345,69825498669088),(1346,106115690905654),(1347,5570543671),(1348,108313439215748),(1349,3837386691973973729321),(1350,633902378470284644474674446456),(1351,981897982156210240),(1352,30239925542919),(1353,1144034165945630846),(1354,9408979023552426025150),(1355,121501739794452),(1356,130299510718544),(1357,9445881489759759892640),(1358,53332018831392),(1359,7181500496),(1360,572016533284118608),(1361,16912310332),(1362,38085074315869460290191404),(1363,1098999269653364757),(1364,9445602263833278414911),(1365,8389484636),(1366,549493036112371767),(1367,68725651243067),(1368,69827176046639),(1369,9408979022453853921468),(1370,35738288988181),(1371,633902074024950215651345022992),(1372,51683154124870),(1373,1139542110049312935),(1374,3691388975),(1375,247725470584791078),(1376,563000535318634528),(1377,68725651284027),(1379,123315119501573946314473513),(1380,8523702366),(1381,69825297104955),(1382,8117134914162153488436),(1383,9445872513900345000045),(1384,4685909891720273322016),(1385,3837359659931050491912),(1386,14295728309),(1387,468396903785209861),(1388,69826370846779),(1389,76171329655755785862004884),(1391,68725651497020),(1392,14905446628855839596585),(1393,119860593524822),(1394,631424986976067842365201383504),(1395,1153061708313116865),(1396,9445602264933595480209),(1397,138553499295951),(1398,68725987065888),(1399,68727664812097),(1400,122408425186410819356295234),(1401,906210193905181372407999758382),(1402,77078245480477032680317118),(1403,134153036538019),(1404,1130537659036631188),(1405,1134960438653132854),(1406,68723839180832),(1407,9076843046387410583720),(1408,122602056712224),(1409,486445939729866797),(1410,77380661420850670529659086),(1411,463906499438460975),(1412,56628540227591),(1413,468430992672694351),(1414,9408961004756541432034),(1415,563017030878896181),(1416,14966915271),(1417,53332622876737),(1418,515044718975902386180341244036),(1419,9445746397715132653728),(1420,1153045213558153376),(1421,140204444647649),(1422,108312633966725),(1423,110513066606725),(1424,76472859994752709356159124),(1425,1139534415078654100),(1426,17114800353),(1427,9408979023553499766974),(1428,99516540919941),(1429,139104933036225),(1430,17114800321),(1431,486445940870610961),(1432,16712122569),(1433,92368708640808),(1434,756692708261765160),(1435,69825901346878),(1436,9003056050848098713748),(1437,135805256892580),(1438,21103644601263457986108502108830941228),(1439,1148553159809392751),(1440,1153058410180960457),(1441,626471412470925673997553410196),(1442,463922444504834121),(1443,117110136520837),(1444,120960574890132),(1445,97314161918056),(1446,16712057063),(1447,88255421988844984502124548),(1448,1148557009912316094),(1449,869298093988085922),(1450,9408965514402811355326),(1451,563003285842878496),(1452,1135037411111706810),(1453,56628540227625),(1454,69827377668161),(1455,571992890495205393),(1456,1153058410315284681),(1457,140752589668572),(1458,549493036112338997),(1459,1121523309331857470),(1460,69827377725505),(1461,572010484829167681),(1462,120960574963860),(1463,35737685082132),(1464,35737819324436),(1465,67),(1466,74357719601440902302261449),(1467,9408884439714182586569),(1468,103366241099924),(1469,69825498636355),(1470,53330676531260),(1471,68725986828350),(1472,1013431976714305617),(1473,10738532373),(1474,9445881514501254799550),(1475,46733606690866),(1476,46733606707253),(1477,90720447922309),(1478,8560239617486827618436),(1479,7859218289095257071676),(1480,110513871814789),(1481,5704802357),(1482,27915714955820119322550009165080838148),(1483,1153061708313141438),(1484,1153061708312993982),(1485,140204712665261),(1486,77380661294717437182017616),(1487,1139534415078768788),(1488,1139534415078260869),(1489,1148557009912340655),(1490,17181909161),(1491,140750441922748),(1492,1153060607593390268),(1493,571992890830938144),(1495,572025878461554743),(1496,136904768757953),(1497,140204444549345),(1498,140752589668445),(1499,1153027619291398207),(1500,486445939729899537),(1501,572025879065534519),(1502,1013427027905642644),(1503,1153061707440586897),(1504,6308945987),(1505,1098977826827477013),(1506,105561505751093),(1507,4686035998007800373303),(1508,7859195749650737307698),(1509,81917643235378),(1510,17614380545032059669654696816932102165),(1511,4362584081),(1512,1139534415682830529),(1513,81917978796085),(1514,68723168157716),(1515,69827377815614),(1516,9445881507354093682848),(1517,120960574890165),(1518,77379812613877415105822880),(1519,35738154827793),(1520,12147925076),(1521,76473782476094126723580058),(1522,1099005867930976420),(1523,1013430876397756576),(1524,571992890830938160),(1525,1153061706366836926),(1526,1153060607123661005),(1527,123709958095056),(1528,1153045214564843713),(1529,68725181440053),(1530,69823350890549),(1531,495453138514878481),(1532,138554371571901),(1533,1121531563521925289),(1534,495453138984640553),(1535,562985691106394148),(1536,17114800360),(1537,121502545084448),(1538,103908211408928),(1539,81917643251765),(1540,53330676457520),(1541,563003285440184388),(1542,120960574963908),(1543,35738289086496),(1544,562985691710398512),(1545,35738289086505),(1546,105007723020336),(1548,103907406004244),(1549,17114833145),(1550,9482747981598920548526),(1551,1139534415078768836),(1552,1148557009039925461),(1553,117110136520868),(1554,99517749035156),(1555,73753182877616450571665549),(1556,51682885427238),(1557,981901280825409620),(1558,1148554809747972277),(1559,103366643851433),(1560,9500730840775638869159329554308792814300404170756),(1561,71939646596776409689555110),(1562,15053034108739421585474),(1563,2576128490155799620174094440783916),(1564,73753182904654541010337960),(1565,4612235514761699729478),(1566,15089819494550180372486),(1567,563003285440069692),(1568,9408979025753060155582),(1570,170161456337575601869779096912309474443270),(1571,563017029805056045),(1572,1121530463203934262),(1573,391858251249369095),(1574,1010197460063806521014512951362),(1575,69825498636373),(1576,1153061709319823535),(1577,9445854496202562379957),(1578,121504558719036),(1579,959366238378991749),(1580,77078245480485827631571026),(1581,1098994319703179412),(1582,69825498636370),(1583,1139538264241643693),(1584,76473782561597640269111313),(1585,4021858626415561875526),(1586,6510329873),(1587,1153061705090981983),(1588,1067469673342738564),(1589,136905707921513),(1590,1148554810553598177),(1591,117110136373384),(1592,1121523864859746468),(1593,572025879535558743),(1594,120960574963913),(1595,563003284634468369),(1597,106115422920873),(1598,68725987065936),(1599,68725987065929),(1600,16040657095),(1601,74357498236005667636306086),(1602,131398888128592),(1603,990909030104334484),(1604,990909030104375444),(1605,14905446623357811671084),(1606,1153045214430617760),(1607,1153027620096835729),(1608,92919471177861),(1609,990909028157898884),(1610,9408979023553500029150),(1611,633901773896676370955582980116),(1612,33539064520742),(1613,4058752127208774099017),(1614,40545916528959928319303275651009159238),(1615,311992929976338370547801489474),(1617,3691298835),(1618,13503584176538181550119),(1620,123708011348104),(1621,252563344724350999821138575364),(1623,76171071275208273185276037),(1624,77078245480481981489201327),(1625,722988416932649641539545645060),(1626,981897982155816976),(1627,9408979025203304448222),(1628,57179973738535),(1629,69825297277007),(1630,9445881521099733999809),(1631,307042379040141845761037533250),(1632,69826371084375),(1634,8744625990132632494240),(1635,2576128491667288936085707345477676),(1636,9445872513900345000109),(1637,1022438075987951764),(1638,53332622811168),(1639,252559716987521837668862312452),(1640,262463237744553761983627837444),(1641,1112523263144796361),(1642,9298059812248247607377),(1643,68723436593188),(1644,163426221028544491710826299398),(1645,495453140125556784),(1646,136905774579814),(1647,1008926177124515936),(1648,262470492037476332790507159556),(1649,122105418783588137889505312),(1650,3837359664329499680836),(1651,68725987065921),(1652,2535571103424878000936832075251758),(1653,2150175605558518093903393452474372),(1654,495453140528062502),(1655,2150158273491421285300415744196626),(1656,14161494171),(1657,1062977068563013765),(1658,9371756706103030153236),(1659,423386199232208969),(1660,572004986935435337),(1661,105565801316527),(1662,119687567288493311217205314),(1663,68725181481013),(1664,17614096571487847391846150224063021060),(1665,2535563671553401960541325487562818),(1666,9335065917328211706016),(1667,120960574890117),(1668,8117526774614708363397),(1669,74357719596934552016502952),(1670,58830851940393),(1671,563003285440184340),(1672,7859051647112414560389),(1673,262471398990104467993778077702),(1674,81922005327925),(1675,468400752277233669),(1676,4685914399718014115859),(1677,7181320242),(1678,9003074084491081621668),(1679,117111143178419),(1680,2150187984958800258232302042628102),(1681,32040297801484556246286402),(1682,69826370871355),(1683,463904850171043881),(1684,3837386668332997222408),(1685,8275485589386824681509549414883394),(1686,53332488618001),(1687,56628540252201),(1688,572008835561693263),(1689,69822948237362),(1690,1013427027099844741),(1691,9408979019154983493822),(1692,14647012052442963582982),(1693,32039965697034236815646726),(1694,135802303979684),(1695,56629010030633),(1696,139104932602025),(1697,3837386685927331012676),(1698,8302034753246343725201),(1699,15089914069593136472110),(1700,1139534413736353968),(1701,7121294492298940244053),(1702,138546988802140),(1703,572010483352526896),(1704,292763115857453076),(1706,69825297080375),(1707,31435871762645741338026025),(1708,4686035980413466746928),(1709,623995531359215644281723519140),(1710,9335151503864080212132),(1711,3837206520499544596488),(1712,3984965138266129244168),(1713,17613609726801645310645872814238875652),(1714,262473212563341868572330221634),(1716,68726724976693),(1717,14610393324560650289196),(1719,495453138984509485),(1720,60480119504941),(1721,108307734503444),(1722,436895898468458528),(1723,53331683287072),(1724,6510190624),(1725,1783483730447704105),(1726,571992890495377456),(1727,563017031013433421),(1728,887266307572621385),(1729,571992890495377449),(1730,990909025943101573),(1732,210474592314445141816838766596),(1733,9371959421969983176830),(1734,9335070436322008604836),(1735,436889300727308295),(1736,486445938588909615),(1737,1148555359436939457),(1739,67707963335075671623598132),(1741,68726725247027),(1742,3837314620635906121735),(1743,9372085538152712339582),(1745,1012666386752698995212672090118),(1746,1157565308946088000),(1747,1157565308945825846),(1748,633902377437019264621860896916),(1749,65300434878959124280299824380154888196),(1750,29140078370836),(1752,9335119953376042066052),(1753,571992890495279125),(1754,486445939729899561),(1755,1099002567046570021),(1756,74962403890174455469899940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598645,get4 s2598645 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598645 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c162854513c1 0x346233ec61f0536 0xcfc34c864101e6 0x2004237847111a6) (w 0x1fb43f188350cfa 0x19943fa87530f06 0x118c5b981ff07a6 0x21411982051016)) (q (w 0xc7411a46658032 0x1abc329869b0d1e 0x6423986a70d52 0x19f658f86b6846b) (w 0x241c3a988350f72 0xcdc16f835f046a 0x202c1e98665066a 0x8cc1028b7303fe))) (q (q (w 0x1fa2042c3e5010a 0x3a46d482c9037a 0x167c47e42358c3e 0x1d3468d85dd03f2) (w 0xc722eec50f0a2a 0x1a340498d3b179a 0x7fc19f86990cb6 0xf4c1f3840f16e6)) (q (w 0x2141f384451016 0x21432b431d87a6 0xcd4238885b07a6 0x8cc1028b73063a) (w 0xf4c04283e7081e 0x16fc55642339016 0x8cc22387f4863b 0x8141e9808507ce)))) (q (q (q (w 0x19041828d8e810b 0x177a119c33f1206 0x171c11946578172 0x11942348b73011a) (w 0x302c00c84391016 0x72c0a2423387a6 0x171e10b82c101fa 0xf4c21c85dd0465)) (q (w 0x8ce042808903fe 0x10c06981df00ed 0xd5c16f836100ce 0xf9c19f81a3169e) (w 0x19044f0864d0ca2 0x171c6d586351a26 0xa6c6518a0f15ae 0x1e0c400812501b6))) (q (q (w 0x8cc00187f50ea6 0xf4c234846b08ca 0x8145b981ff1016 0x1f7a033c0850112) (w 0x36c54285c7048e 0x1dc0938c3080ef 0x2dcc0ff880b193e 0xf9c049808d0112)) (q (w 0x18da03bc3d3088e 0xcdc03b42338e9e 0x8cc353880b08e6 0xf4c5b9808d0126) (w 0x1ccc03380850eae 0x7fc39d83d31016 0x16ec49b813080ef 0xf9c03b846f08e2))))) (q (q (q (q (w 0x7fc40583d3088e 0x4c611a860e80ef 0x14dc147423393b6 0x13342b48253044a) (w 0x11ca1b0c12513e2 0xd841c183050d12 0x36ac353867900ce 0xf9c4058641189a)) (q (w 0x7fc5b98ad7088e 0x2140928ca3141e 0x177203bc3d300ee 0x7fc1e98077088e) (w 0xe405240778112 0x18d43288b4f06c3 0x4946518ad7141e 0x19c03b8003106a))) (q (q (w 0x2dcc0ff8089010a 0x1de4da8067840a 0x1b42042c1cb0581 0x329465f45c78016) (w 0x19dc6d186c9024a 0x121c21b84dd11a6 0x11a423283e907d6 0x1dc00187f50946)) (q (w 0x2dcc0ff880b07a6 0xa26ec067040a 0x137423580770946 0xe0ff880b00ce) (w 0x97c36b8ac1023d 0x11a45b9808d01aa 0x10e4349880b08ca 0x302c00c82050006)))) (q (q (q (w 0x234c618406787a6 0xf9c3ef85df06be 0x24c223825f0eca 0x7fc40583d3011a) (w 0x11ca03bc00316e6 0x36ac3ef86a70e66 0xf4c046809304be 0xc5b981ff1016)) (q (w 0x2aaa033c07700ce 0x36cc03b411f888e 0x19b2033c00300ce 0x19c4da40778506) (w 0x23446986d680cf 0x124c1f483e706ae 0x2dcc1e980d50876 0x202c23284690fea))) (q (q (w 0x81400180670826 0x19e61b8c9e8007 0xfaa0ffcd970ef1 0x2c36342059a76) (w 0x128e00586b68827 0x1b3226ec3bf0772 0x140419545dd8016 0xb1413488648ccb)) (q (w 0x19e614d861f0592 0x1cb44ed861f0261 0x7ec62541318df6 0x3a44cb81308d13) (w 0x4c600183d30e5a 0xb2c347c26f0529 0xa5416246938592 0x1a4c0f281eb0fd2)))))) (q (q (q (q (q (w 0x124c54e8cea8d27 0x1b5432b469b859a 0x285c2ef46578032 0x43c2cf8247043a) (w 0x167c59c46a796f2 0xb2c0f582948d53 0x340c20346af858a 0x11a4232869b0cae)) (q (w 0x645b984630262 0x4c61e983e907ce 0x4c432bc0950e39 0xf4c39c873707d2) (w 0x3d461241318006 0x147c57246b381f2 0x12fc15a857f0b0a 0x167c5bc8a27043a))) (q (q (w 0x33c2458693021e 0xf9c16e80190d36 0x118c1e9846908ca 0x8ca15ac0890d66) (w 0x1b62119c61f01d2 0x289c12383e705ba 0x1f8c087859f16f2 0x1acc11983d3056a)) (q (w 0x2232119c4630112 0x11c36842b5812a 0x2540678089014a 0x11941f380190d36) (w 0x4c411983d308d2 0x21f40e581728dab 0x1d2430f8b73193e 0x252c2ed82df082e)))) (q (q (q (w 0x261c3578743048e 0x1d4c37e87490c3e 0x8cc36a82b5012a 0x1d52119c1310112) (w 0xa5c16442b5812a 0xb7435382b4882f 0x224119880107ce 0x1b1a098c13107a6)) (q (w 0x4c441442338012 0x1b5604a873c8263 0xf4c1f382dd0d4e 0xc39087830112) (w 0xcdc23941318262 0x4c44144335866a 0xb0c10388648263 0x9c457b82170436))) (q (q (w 0x9ac43242c38b36 0x1abe43e86af066f 0x1b5e30c86fd01b6 0xb2236cc00b0d29) (w 0x186435747f790ca 0x195a41ac0e90d5f 0x36c1f480890442 0x186400183d30df6)) (q (w 0x211637f82c28caf 0x195c422890f0dad 0x43435c46578262 0x1ce413886ff042e) (w 0x42c0b046ff8006 0x1bfc15a484596a6 0x31ec43246ff9052 0x195c37f485b9a0a))))) (q (q (q (q (w 0x2aec0ac46578262 0x15fc14f8c59037a 0x43410b821d11d2 0x1c0c2cd86b5008e) (w 0x22436a87850b92 0x20a4001872107a6 0x1bfe14f817e8dab 0x4c632b86d50261)) (q (w 0x12ea32bc52b10bd 0x176c28f8565026e 0x234e12c85de8dab 0xf4c1f380190d35) (w 0x119423480d51052 0x1a9c3b5469b8262 0x43c28386a88d4f 0x83a476c7b90d53))) (q (q (w 0x1a9c38f48fd8aca 0xb7441480890006 0x1cca353c3d307ce 0x19bc34b473387a6) (w 0x327c12f87de9277 0x2dcc34d81310e66 0x12fc1038b5892b7 0x2de42cf8a27043a)) (q (w 0xc4ad8737021e 0xb7404481310546 0x276e41483d307ce 0xf9c1af825f0bbd) (w 0x2244768a0f87a6 0xf4c1f382df05ba 0x23b4507873691db 0x20a4098800313b6)))) (q (q (q (w 0x276e27d8be491db 0x256e0988a0f12b5 0x83c66c81830551 0x285e262812e941f) (w 0x295e12482550cd9 0xfa44ad80950ea5 0x176a476c3d311da 0x3d410e495b91fa)) (q (w 0xa7c53a4a7981f2 0x2ab610e88e90afe 0x43c2cd8a7916f2 0x2b5e5ca8406958b) (w 0x1b7407383c50949 0xd5c1af855f03c2 0x185c231872715ae 0x15740ec852695af))) (q (q (w 0x169c64a85310aae 0xc1431c872f0d7a 0x101c2e9831b060e 0xb7c0018b7307a6) (w 0x2b7614f860e8d7b 0x1cb404686bd15ad 0x118c00183d30e72 0x179c25f46bd8032)) (q (w 0x43c5bc8ac5144e 0x28c43f74ac58b36 0x12f428384fb0f76 0x1af4562810f144e) (w 0x2242cd846307a6 0x1a6c1f483e705ba 0x1af6476813107a6 0x2b162d3829f1961))))))) (q (q (q (q (q (q (w 0x2b5e30985b70dfd 0x1af434d80dd0e91 0x20fc0f0804095cb 0x183a41fc00302e6) (w 0x7442a04b398a62 0x28c418d855f0aae 0x2d6628f831b880e 0x149c2d381811495)) (q (w 0x1bf4203831b0f2a 0x2d6442f8cfb0e86 0x191435d86c9107e 0x174c1e986350982) (w 0xa8c2cb87430c2e 0x1d0c2fd82df08c6 0x1d240468ae5130e 0x2dcc47680030e3a))) (q (q (w 0xfa41f380190112 0x1a6c1e981310d7a 0xad41e983e9012a 0x4c635e83d307d2) (w 0x261c3dc42b58876 0x1ccc64f431b8e6e 0xad4098840f088a 0x43c4ed413196e6)) (q (w 0x165c43142b58b3e 0x1a6e06d86ae8c8b 0x1c9a35dc6510209 0x1daa35ec6dd1a8a) (w 0x1cce38087570d5e 0xcc241fca170ad9 0x4c440548ed8a0e 0x285e00d8d888263)))) (q (q (q (w 0x2b962408483151d 0x17c25acc0d71261 0x325cac59b11d2 0x337a5d6c04d008e) (w 0x12f25e6c4810906 0xc1451387ed09f6 0xb743dc859f021e 0x23b602988ec97cb)) (q (w 0xf4c17f8cef0409 0x285c10942058866 0x27ec36c443387d6 0xa0c0e882ae942f) (w 0x305e0f088d89817 0x3a4612cb1f0d29 0xc38e8c4f0e5a 0x2a040d5812e9863))) (q (q (w 0x24c3204c439946 0x1c7c2fd8a311886 0x4c4626866307a6 0x15b262cc0030e46) (w 0x31644054c799aca 0x1cb40748b210e6e 0x1c9c37d8089189e 0x310a590c1310006)) (q (w 0x1c7c2fd86411462 0x11bc33b833f0cc2 0xd74171880b0e46 0x33e459083eb07d2) (w 0x1c8438e8c310e4e 0x2c86098800307a6 0x8a42fe828b107d 0x111c353483f844e))))) (q (q (q (q (w 0x1a7418e46a78ba6 0x148c61b8cc717ae 0x91c3f485d90346 0x24dc33b83d316f2) (w 0x2dcc238846f0b76 0x85a353c1310d4e 0x1a9c07a81751a96 0x190469546a78262)) (q (w 0x2342fd8c319a76 0x2de4138831b0126 0xc1e980890d4e 0x36c238846f16e6) (w 0x1a9e4da831b8262 0x261c1f58be5080d 0x36c1e98b7904e2 0x58218dc6a70636))) (q (q (w 0x43c63d850710ca 0x4c423586ce97cb 0x1ada62cc31b0132 0x26435380db10b6) (w 0x2bda18dcc590636 0x5d438c89e10b36 0xc6e59086a70636 0x1a9e049808d1861)) (q (w 0x1de406e8c910d69 0x1ad24f0c13108d6 0x2c8418d89e10132 0x19041018c788637) (w 0x2dcc20386d1001e 0x24dc1e9873b0bf6 0x11bc5b985bb189a 0x223459089870e86)))) (q (q (q (w 0x278618d813108d6 0x2e9c16581eb0525 0x313643289469863 0x1894618827304d6) (w 0x1d4c50e89e098b3 0x1d24446873d18b2 0x4c4235831b0dfa 0x309218dc80b1642)) (q (w 0x3c320488d81ba 0x1c8c38f86951886 0x101c51883070cc6 0x1a9c222882893c3) (w 0x101c18389e1067e 0x11c4237872307a6 0x11ac396888d0e4e 0xf9a222c0030262))) (q (q (w 0x1a44172830f040a 0x1974330866b0c6e 0x131c0d78037025e 0xf4c203881b0456) (w 0x8161718d00825f 0x4ba172c4451015 0x2dcc238846f0006 0x4be09882851502)) (q (w 0x180a222c2cd1205 0x261c3ad44c78a76 0x17ec353c76101ba 0x11c423583d31a76) (w 0x206e5b982e50262 0x2dcc2378cef080d 0xf4c098881b07ce 0x4c423586a7011a)))))) (q (q (q (q (q (w 0x28c43b1481b85ca 0x43c51384bd09f6 0x1a9c16e83d30b3e 0x11ac1e9881b07d6) (w 0x205a172c2e50262 0x1b1a353cc9b0ac2 0xc6c09782e50132 0x202a172c73b1016)) (q (w 0x4be18d82e5025e 0xb9609783d30ee1 0x316218dcc590ead 0x62c107477181ba) (w 0x180c2a882a8902f 0xaa42ff85589037 0x854082818b0306 0xf94097800304ae))) (q (q (w 0x11bc1ae833f0cb6 0xb8c166813108e2 0x223655882a88cb7 0x4ba481c90f025d) (w 0x34460b490f936e 0x1d6c6a286e113c3 0x374231812f0cb6 0x11ac17284290ec2)) (q (w 0x1c0418d42e58262 0xb94481431b81ba 0x1d84487876b0636 0x1562172c13108d6) (w 0xb9438f431b8a76 0x2582172c80b0006 0x198c34f465b8c7e 0xf4c182883f044e)))) (q (q (q (w 0xd64191466383f6 0xc33184068d3f 0x4bc17283d30d12 0x131418746638262) (w 0x19842fe86910ada 0x11c441f8229044e 0x7ec0018663080e 0x4bc09883d30d12)) (q (w 0x29f2097c80b05ca 0x216c5518247010a 0xa143ee877d01c6 0x1804301846b04fa) (w 0x1cc428885150e26 0x1d343b28003025e 0x1d940974131825e 0x326c15a87e685cb))) (q (q (w 0x4bc39885130a22 0x4ba262c2dd0006 0x2f0c1f54663823e 0x18ce00c8632907f) (w 0xedc23986a50d41 0x29f42ab81e1090e 0xcf419c833b0a1e 0x18cc414833b8a22)) (q (w 0x1fd42cd883f098a 0x1cc43cc83390cc6 0x7e4098874d0006 0x144c28a856d0406) (w 0xce61e982e5025e 0x29f2319c59f107d 0x145428785d9054a 0x23a44f142a5825e))))) (q (q (q (q (w 0x166c19d8ac507d2 0x8ac15287f50b92 0x101c18580370fce 0x4c43fc87130672) (w 0x18cc262846305ca 0x144c28a856d03f2 0x1d341e980030e62 0x265c16142a5825e)) (q (w 0x47c56687f50852 0x1cc41e982a50efa 0x4c43fc874d0006 0x1d92001c80b025e) (w 0xf4c28a856d03f6 0xe09780030a26 0x29208fc1fb1a35 0x320c26d412f82aa))) (q (q (w 0x5564f584d68263 0x1b7a152ccaf0975 0x118c51f42c39336 0xc2e30d885085cb) (w 0x254219cc1c70199 0xf0c392410b8216 0x35c48b433b877a 0x37458f87a0898b)) (q (w 0x120439246338f6e 0x1a9616e894a8cc7 0x20a23ccc35b0645 0x21946a4483f8852) (w 0x25440bf485b98f6 0x6dc4748c2f144a 0x141c481c15d02c2 0x85a487c10f00a6)))) (q (q (q (w 0x1ea43204917955a 0x1ada402c805067e 0xdbc2974951808e 0x12e24b0c4bd0972) (w 0x18e467e499798d2 0x245e53c891693c7 0x1fbc3ed843b1101 0x289c2f384b8943b)) (q (w 0x224c4814a25842e 0x28fe0298903821e 0x2fea551c0470d59 0x60c2ac4aad8b4a) (w 0x12e40168c68959b 0x15fc10e802d897a 0x4240bf4b218af6 0x42610d8217040e))) (q (q (w 0x2f0e25c82ed17f1 0xe2c2bd8d3d097a 0x2fee08785090b2a 0x305e29b81290995) (w 0x2fea62cc52119d1 0x65c1654bfb9076 0x134e21c84d298d3 0x212a63cc6211749)) (q (w 0xa1459b484b8b1e 0x32860d786029907 0x329e2af83810ab1 0x24ca656c5470c25) (w 0x24ce282810f1642 0x32562a185a71929 0x1162331c4830cc5 0x16544994cb18836)))))))) (q (q (q (q (q (q (q (w 0x113422a85c69267 0xb1429582929987 0x11c45d74ce98bde 0x2236143888c99d7) (w 0x24f612c893d161d 0xc5a677c1d10635 0xcc41998cf9871e 0x340e29883ce9a03)) (q (w 0x141c08882f30975 0x4441798caf1a27 0x14cc18289be995f 0x34ae10283ea9a33) (w 0x239a69dc5b702fd 0x4e26a4c36f008e 0x5840ae8d53836e 0x35b62d185b29acf))) (q (q (w 0x21e2657c04b195d 0x22da218c4430862 0x6ac55244438a0a 0x14c45194d878452) (w 0x1f4e3e9848c9b13 0x108c65e85a70671 0xda45f587250b9e 0x183c07184a1094a)) (q (w 0x1c9219cc29b08fe 0x141448d4d8f88ee 0x3656428875a9237 0x2c126cbc9670fc5) (w 0x4ac6684d998726 0x340e17e8d028257 0x27426d0c9670fc1 0x28c26d5c46f0b82)))) (q (q (q (w 0x79c0bf4daf87a6 0x115439241e783da 0x113439241ed889a 0x1edc4fd84a11632) (w 0x9fc1418cd09b77 0x1f844fd87b699a3 0x2c6423c87249b7b 0x1de13f80769b7f)) (q (w 0x1fda6e0c54311b9 0x30c4139826b0526 0x3746dd47f781b6 0x36f46df4dbb8fc2) (w 0x1f8406e87b71b76 0x13ec07e88e09b77 0x2d32470c1b1095a 0x2dcc69549eb93d6))) (q (q (w 0x2e8c53b89e69a57 0x1204241841293cf 0x36fe42b87e49747 0x1fda43fc87f0421) (w 0xa4c1624dc38e12 0x371e38787f69b8b 0x1c9a076c10101d9 0x21fc4144dc99372)) (q (w 0x372e0dc888290ff 0x1cb46e6c5a510ad 0x27a43ed4dcf8e5e 0x2e6e5cd82949ba3) (w 0x1f926e9c1bd10f9 0x120c46e4dd592ce 0x182c1cd8a749baf 0x2a5c2f84dd98b92))))) (q (q (q (q (w 0x376e3698292952f 0x13663a584d90e91 0x34166828ddb0589 0x2b1a6edc8030e95) (w 0x11342094ddd8cde 0x8126efc4a11632 0x7ec43f4205859a 0x21fe2948c96859b)) (q (w 0xa7c47486571495 0x108c5f1465794ea 0x188c2d7442388f2 0x292e00184e10b1e) (w 0x31ac5f1c9670e79 0x16b2525ca4b0006 0x13842c78a4b105e 0x13842da4a4b8006))) (q (q (w 0x462635c6230006 0x13943b94c97832e 0x243c5f1882e9bc3 0x139c3908de11372) (w 0x16943bd87030006 0x3682417ca4b18d6 0x36c425e4a4b8c4a 0x1fdc39a4be3896e)) (q (w 0x2f8e2cb8be298d7 0x259c3f086251b75 0x13cc6354da1905e 0x20bc525882f0e2e) (w 0x12f2635c0031b42 0x1e846d0c2f3022e 0x13843db87eb095a 0x31ac3a8887b0006)))) (q (q (q (w 0x43c0164db1905e 0x13cc39a84ad16f2 0x9c46d8831909c2 0x1fac635887b0ea2) (w 0x21ee001882f07c2 0x1b642e5844d0be1 0x13c439689fb1632 0x13c43934c6b8b2e)) (q (w 0x313c06d8c6a9b63 0x31ae001887b1b62 0x22544d4c2dd1351 0x31ac1238095112b) (w 0xc2708597095a 0x14c44987f698d7 0xc6358dc309c2 0x224c432815e98d7))) (q (q (w 0x3786278872e9b87 0x31ac6f1c7110fee 0x1ce2635c87b0006 0x13c437d4de589e2) (w 0x2c16a8be29bcf 0x2e6c53a8dd90836 0x20dc42f83731bce 0x165c2568de50b4e)) (q (w 0x151469b4de989c2 0x379c69bcb9b1422 0x224a6f4cde91bca 0x1fdc449c70900a6) (w 0x82c2708de91bd7 0x21ec0018c6b1bc6 0x378e278871c98d7 0x36c2568c5f1b89)))))) (q (q (q (q (q (w 0x165c6f18af709c2 0x3716635887b0006 0xc6e282711bc5 0x56a6e2cc6b10f6) (w 0x43c085886500e2 0x37126f4c4ad18f6 0x371600184e11bd6 0x1d2c278890f0e5d)) (q (w 0xc6e287110f62 0xc2778c6b10f6 0x313c3964c6b90f6 0x379431284f11b8b) (w 0x31ac43d80030c32 0xbcc08889da9bd7 0x84405b80869bdb 0xf4c04a83e90866))) (q (q (w 0xf4c0fd8c4b03f6 0x2dc4b38760816f 0x7c416140b78c4a 0x11ac3a4843b108a) (w 0x2dc3a1874900a6 0x1d5205bc62509c2 0xf4c05b88431222 0x1c46e140b78c32)) (q (w 0x2dcc6f480b68587 0x13846f5889318d6 0x259c3a540b78006 0x1ec43ed805317ca) (w 0x1d0a219c4e11126 0x57c02987af12ce 0xaec135827100e2 0x37ac21980b704e6)))) (q (q (q (w 0x31ac312800309c2 0x2de001887b09de 0x1cc2219c0530585 0x11ac482487b89e2) (w 0x36c6dd82c519d2 0x2e9a482c5970e2e 0x1c5c48287ff1736 0x4943794905905e)) (q (w 0x243c525875098d7 0x241400184e70e6a 0x2dc41787170f6e 0x292e2718002920b) (w 0x1da2482c0b7120a 0x24fa6ddc095127e 0x91c6dd4deb812a 0x20bc48282710ea2))) (q (q (w 0x36ee44986fa920b 0x241605b8a4b1209 0x2de4828daf016d 0x22f621485e51179) (w 0x2742482c52910bd 0x2c3564def8ac2 0x37ce51887ea9be3 0x1ad247cc2ed11f1)) (q (w 0x138c3bd85971bda 0x13c439084ef0ee6 0x20bc05b87810006 0x20be5c48768816f) (w 0x1bfa681c11b1a05 0x35415846ff853a 0x15262a489649beb 0x1db26fbca6d0be1))))) (q (q (q (q (w 0x16b42bc85a3059a 0x279a166c58f0a06 0x17242d188290852 0xb3438487af0f76) (w 0x3752166c58f12a6 0xb344f3c6210c2a 0x37562c78b60859b 0x37e624084831be1)) (q (w 0x1b62166c0950599 0xa146934dfb8902 0x17b42c08c389bfb 0xf4c1238a969873) (w 0x377a54bc5790b1e 0x7745f4876101ba 0x21fc54b880b08c6 0xf4c28185ad0af2))) (q (q (w 0x16b662780b70b1e 0x2dc2d68bf50eb5 0x108c36c45ad859a 0x15f443f80dd1632) (w 0x1c9c3968b610af2 0x163c1e98c4f0b5a 0x3b41074423859a 0x108e04a84228b5b)) (q (w 0x1afa43fcb6b016d 0x2fd43b04a9786b6 0x108c31080b710fe 0x37543a142cd859a) (w 0x108e16687550b46 0x320e3a58c830e75 0x2dc3a1858f1682 0x27ec40e4dd588d6)))) (q (q (q (w 0x37458c8cc30942 0x1d0c2118dd50e92 0x26346414423859a 0x1d2423580b70e86) (w 0x108c30a87550c42 0x14c45fe42cd859a 0xebc2798b4d0847 0x9f469349fb816e)) (q (w 0x108e2118cb69987 0x20a26eac58f13d1 0x1f945a28463176a 0x2546ea87ef12ce) (w 0xd2c22c8a76968b 0x2d4458281c50682 0xc142018463196e 0xf4c1f0870f0fb6))) (q (q (w 0x2ed62d185c90b1e 0x1d8a2a4cdd90a91 0xf4c4018ddf9712 0x8f413b4dff816e) (w 0x17244318cc9047b 0x37fc2318b51107e 0x2dc2c782a3176a 0x22846cc8cb6976b)) (q (w 0x2545da4cb788fe 0x2d164b38dd5168a 0x1f6a5dac4c31ba1 0x21fc5da8cc99b5e) (w 0x2d8a5a2cb450b1e 0x377c4018b6388c6 0x2d146ea88290852 0x2d1604a80b707a6))))))) (q (q (q (q (q (q (w 0x336a5dac2810551 0x37460ee8d9989e6 0x295c6a886771769 0x144429d85390cee) (w 0x20a421b842b1ba2 0x10ae05b81dd1726 0xfac25684f71351 0x2dc12b83d30b1e)) (q (w 0x279c310842b1992 0x1cb2215cb45012a 0x1ce4310843796d6 0x10ac05b8b450c2a) (w 0x376c23184228857 0xebc3aa85a309e6 0x108e05b83d313f6 0x168c30a85c9196d))) (q (q (w 0x108c4f487490eaa 0x1d5430a871d0b1e 0x336a211c2cd0856 0x2dc0ee8b4d0a62) (w 0xf4c279848509b2 0x13646e6874889b3 0x207226cc42b0e3a 0x188425384a508aa)) (q (w 0x27c439d482981ba 0x13643ce874b0f2a 0x10ac38e84f30846 0x532166c2cd0632) (w 0x20bc05b414d8a6a 0x10ae6c784a08847 0xb34211c4230ea1 0x20be07f820e89b3)))) (q (q (q (w 0xf7a4d4cb8117f9 0xec0a44425884a 0x27ee0148a8893cf 0x3432544c61f1979) (w 0x39c6a24b4589e2 0x2d862c88b609727 0x28f25dac59f1b41 0x164c6294a3d89c6)) (q (w 0x32de2758d2898a7 0x32aa021cb730085 0x80c0434cab859e 0x10ce2808432810f) (w 0x3482084caf70211 0x187c6d442cf859e 0xb4e1698d64997b 0x2c82618c0db1861))) (q (q (w 0x143c62c4b218ade 0xce630f833898b3 0x532664c4fb1bd1 0x4a44a2414d8a22) (w 0x160028c42928b 0x33a2621c37f1a61 0x12bc2da4ce98b2e 0x114c2f6857d07ea)) (q (w 0x18842c789d30af2 0x21e1ed8086895f 0xb4a686c26519fd 0x10ec48e42d38a26) (w 0x29bc53b451381aa 0x234469e4a6f94ea 0x34c64a987e49a43 0x323425085291b15))))) (q (q (q (q (w 0x15e406e883f0bda 0x163c698862110ae 0x11fc32b483f9836 0x351606a891c9a63) (w 0x21fc3b086211371 0x37458c4d518eb6 0x362e2358b369acb 0x362a6c7cc4f0fb5)) (q (w 0x22146904da1850a 0x4944d084e703ba 0x140c4dc86211b1e 0x2dc6a88285131a) (w 0x2ff2442c2cd107e 0x118c06e84a50742 0x14cc6c58b370f5e 0xa146ea87b109ce))) (q (q (w 0x221441f8d51016e 0x188462787ae9a43 0x221641f88851a42 0x1c9c4dc86211b89) (w 0x1d82442c83f110a 0x1b1a5b5c0b716d6 0x215c2bf80dd13ea 0x3382690c58f16d6)) (q (w 0xfb26a8c3ab007a 0xc840a54d8b817e 0x12f428f80fd1b6a 0x77427982dd0c76) (w 0xaa46c582ae8c77 0x13dc25681dd0c76 0x2dc69082850b1e 0x17e446b8a1c8c77)))) (q (q (q (w 0x24e43ed4a1d816e 0x18ee690863b143a 0x91c50ec1dd17d1 0x348431d86211386) (w 0x10dc05b463b816e 0x10dc31089e8886f 0x1cba21bc63b0b1e 0x221431d84371462)) (q (w 0x10de1e982cd107e 0x1f9231dc4e10005 0x1d543dd883b1222 0x10dc31d83d31096) (w 0x2dac3108d949077 0x340241fc83b086e 0x1ebc02983eb05ba 0x259c55685b50c42))) (q (q (w 0x10dc31d858f07a6 0x11ac3ce8606910b 0x22143a1883d131a 0x174c41d883f050a) (w 0x20ee21b813b016e 0x240a41ec63b147d 0x20ec31d883d1546 0x24446df483b886e)) (q (w 0x212c3aa84e519ba 0x141441d83d30006 0x1394624483d886e 0x20fe00185050b1e) (w 0x1f6a442cb670e95 0x1394627874911c2 0x20f441f858f07a6 0x20f600184371076)))))) (q (q (q (q (q (w 0x141441e86210b69 0x2c842d9483d886e 0x20f441fc58f021e 0x10dc41d83190a0a) (w 0x2c6450b443787c2 0x2dc405b483b81ba 0x20f621b87690ea2 0x1da2470c18d0ab1)) (q (w 0x2ed43d049c3886e 0x34fc3f584ad09f2 0x1c5c4878735050a 0x1ffc05b89c3107a) (w 0x23ec15949e9886e 0x34aa159c2b51206 0x11bc540822b0246 0xa143f883d31016))) (q (q (w 0x1edc05b838d1386 0x270e21b87ff13d2 0x13cc1918d510649 0x1fac25682b2942f) (w 0xace08784e109ca 0xf844e187350006 0x10dc4f487b7107a 0x81c05582449387)) (q (w 0x23a40bf8725053a 0x2b145bb8c5f11f2 0x166c38b84f9095a 0x169c6e040ab8b92) (w 0x54e0a98540848b 0x1e824f4c0d51199 0x1c5c698857f1482 0x1f8451fc6170b36)))) (q (q (q (w 0x270c41e843712a6 0xace18c82b2886f 0x2c5a215cc8d0855 0x36f421581ed08f6) (w 0x10ae3f086170f6e 0x289241ec0d51755 0x139c4fe89b911a2 0x1db43f781dd024a)) (q (w 0xc642c780890e72 0x2636627898d016e 0x12417985030661 0x263420386cf05fa) (w 0x263621b83d3059a 0x313c05b85130f75 0x1f946d987608a27 0x263405b85130e5a))) (q (q (w 0x21fc3ff4513886e 0x195a289c5130fc2 0x195e30a85a30b36 0x32b243fcc1b0a25) (w 0x123a4c6c483053e 0x270e06a863919fa 0x2ac27c88f90cc5 0x1eda055c4ad0b36)) (q (w 0x2dc06a80ab123a 0x2a744e140ab8876 0x10ec06a808d0126 0x1e7c05587eb0e9e) (w 0x2dc26c887f0fe2 0x2ae289843707a6 0x12b427b85431619 0x2ac60d87e090ff))))) (q (q (q (q (w 0x7740a240ab8a26 0x1ce43f781250a27 0x2ad439349c389c2 0x28c46e749fd850a) (w 0x1b1c4e189fd1b66 0x15fc4d2821d01fa 0x215c2da89b91412 0x121421b808907a6)) (q (w 0x2dc2c780ab0c42 0xb360558b25059a 0x2ae1668a3f0155 0x1ffc3b482850e29) (w 0x2dc0ee84d90156 0x2ae1668735086e 0x4d2166c1b90c1d 0x120c2e3406f80de))) (q (q (w 0x215e23b85c689b3 0x1d524e1c095086d 0x18544e1874918ba 0x27f605583d310a2) (w 0x2212230c0d708c1 0x11ac39d828509ca 0x1d0c270884b0eaa 0x27f44e187490006)) (q (w 0x22160558c79016e 0x1aa635482f305a9 0x20fc2c78a79121d 0x22405583e10c76) (w 0x108c31dc885086e 0x10dc04486a88847 0x18ec3db80ab0e2e 0x74433744378846)))) (q (q (q (w 0x23a408446a983b2 0x10dc15984228213 0x18ec055800307c2 0xace278872c8157) (w 0x108e39c84eb0fdd 0x181a21bc4ef1b61 0x11ac46589551a06 0x25412b88948c77)) (q (w 0x111241fc00309c2 0x641bf835708ca 0xf9c1f4849312b2 0x2dc1e9843b01aa) (w 0x111643d84370632 0x34c243dc4f10e3d 0x1282442c2b30c2e 0x20ea44ac44d08f2))) (q (q (w 0x10dc06e889509e2 0x22f62cb88bc9077 0x1af2465c3b917cd 0x232c36c8479179e) (w 0x37441d88bd09e2 0x165c41f80b68d7b 0xc2718de1095a 0x2ac0018de30156)) (q (w 0x2ac22280029077 0x37942d38885088b 0x165c2718de11bce 0x20ee41d80ab0006) (w 0xacc43d82850d79 0x12b447c883b088a 0x10dc2cb8de10632 0x138405b83d309c6))))))))) (q (q (q (q (q (q (q (q (w 0x422222c0ab0006 0x15cc2f841098b36 0x138c3a546bd8b02 0x1d0c6f686d09077) (w 0xc222859709de 0x165c256883f0156 0x1a44187483f816e 0x1a163428076861f)) (q (w 0x20fc41d8b89100d 0x2de05580b70006 0x111405b8d730569 0x1acc02382d48d23) (w 0xad434880891206 0x2dc222800309c2 0x1ace27187b08d23 0x1a442778893121e))) (q (q (w 0x1114055800309c2 0xa0415740b7816e 0x12845f6881c888b 0x20fe2e585ec8d23) (w 0x23045f1802b1645 0x21ee25684f905de 0x1b62442c3bd093d 0x1fea45ec44f08ae)) (q (w 0x20da3fdc46308d6 0xac1fb49039a6e 0xb1c0f4888292ab 0x17243ac88269107) (w 0x2b4424847598b32 0x1f4c1ec8a7a92b3 0x115461547d3891a 0x13e446049c3889a)))) (q (q (q (w 0xbd425f49fd895a 0x157a512c5990a52 0xb2a51fc18b0306 0x1c92520c2c51b96) (w 0x347254ec44f08ae 0xefc1994aa3895a 0x2b460ec8280956b 0x2c36256811112dd)) (q (w 0x2c5e125825b0cd9 0x2b461558ad10561 0x11bc1ec85c10831 0x93c130866c8b83) (w 0x2a5422b8ba296cf 0x1db454285a71206 0x185c23f8a6e96d7 0x2daa537c5c90b4e))) (q (q (w 0x8425b5c5990e02 0xf141994ba383fa 0x340c42c43c585de 0x2f9e14d8dd8979f) (w 0x262a624c3bd1855 0x203c31d4c5d89fa 0xdc204463b88d6 0xe4c26f4c5f8452)) (q (w 0x32b6277855698f3 0xb5266ec3ab0ab9 0x340e17c82f506a6 0x3ba644c3d11911) (w 0x96c2224d1d81fe 0x3472222cad103ba 0x23e2568cb7303f6 0x8fc13b4d1d8b0e))))) (q (q (q (q (w 0xa4011807a847f 0xc9617483249a43 0x11bc695c3d90809 0x15742928d6a9a63) (w 0x1a646bd83ab0abe 0x34fe1ed84048a4b 0x236a604c1dd1811 0x21e26a8c28b023a)) (q (w 0x69c13f8d6b887e 0x124c0c1846908ca 0x83c46682b10556 0xebc0fd825701aa) (w 0x147c1d08db49ae7 0x1b726bdc5ed094e 0x23646c5c1dd03c2 0x13026c7c0cf01ce))) (q (q (w 0x26c3674d958116 0xf643cb85249b53 0x26c5d04db1880a 0x36ce5b886c69743) (w 0x36ca6dec6251481 0x1ae26d9c0890136 0x37458e86c717ea 0xb126d9cdb31646)) (q (w 0x7ec0658c199832 0x1ad4363862517a2 0x114c044809b0146 0x2c08d8c788147) (w 0x1ad41b381fb0452 0xbf45e8849f0eae 0x374202840708c6 0xf442be8b2308a6)))) (q (q (q (w 0x28c5cf83dd0b0e 0x2e8436840a39b66 0x2fd43f240a38146 0x17fc66e8c368197) (w 0x6ac3374ba188de 0x328c5408d3f158e 0x6240fd80ed07b6 0x7ec54881b1127e)) (q (w 0x3b26d9c1fb1a66 0x34ce0fd8a911a66 0x23865d085ff11c1 0x36c42048307199d) (w 0x2144704ba19a7e 0xe345d0827d048e 0x36c3ee8b7309de 0xa2414582290ef2))) (q (q (w 0x101a042c1fb044e 0x2d9c1bd8689061e 0x115c1fd8cdf07a2 0x1ebc68382f1089e) (w 0xa2c3ee8599010a 0x21600781fb044e 0x19bc1ed8ac71a7d 0x324439680ff15a2)) (q (w 0xa240078085041e 0x130c11386cf0516 0x36a406d81fb0fba 0x1f943b080cb0ef2) (w 0x21605187490fc2 0xd4c16c82d5183d 0x1302065c00b0147 0x1de2187c08b0122)))))) (q (q (q (q (q (w 0x23862d28b2b04ae 0x2384563cbe90ec1 0x1de4556872d03ba 0x1f942cc85a51656) (w 0x2160428dcd0e92 0x1d7405b8bf50f95 0x238605b80850e8a 0x2a445d0c30f16cd)) (q (w 0x1ca46d98d51199f 0x2dcc3ae81fb0fee 0x18943a2870b0f86 0x1c2c3b84da9816e) (w 0xa246ee4db1816e 0x34cc1ed8a811a7e 0x7ec6a8820f01fe 0x1f0c5b98da90eba))) (q (q (w 0x1d143df8db10e52 0x1f2c4708775016e 0xfe2470c0b7010a 0x140c4254da987ba) (w 0x314e62985b49b63 0x113c6dfc3dd07e9 0x319c4f74dc18b32 0x37161308aa493df)) (q (w 0x2a9a59ccb39137d 0x207c202821107a2 0x372e2b38402954f 0x8821f9c3f3097d) (w 0x373e06d8dcd813a 0x3ec1a983dd0b19 0xa741044dd181f2 0x172414f8a769bab)))) (q (q (q (w 0x377647984da9bb7 0x7ec6a88ccf0361 0x377e2c183f4999f 0x37a625f8a6907f9) (w 0x337a6ffc09d0435 0x2e12700c44f08ae 0x299c50b4b858532 0x27c465180890a6a)) (q (w 0x7ec0928a91127e 0x1f743c98761060a 0x91c38789030fb6 0x299e2cc8779106e) (w 0x299c3d782ef1b81 0x14a466f83dd081a 0x174c70081ff104e 0x2e620ffc72d0fca))) (q (q (w 0x9c46ff4a678a62 0x166469787491c07 0x37642d387db0afe 0xacc0ff87610e5a) (w 0x1de43f2870f1736 0x7fc6e3877883ff 0x2f4423b80ca9b8f 0x32e610852908a6)) (q (w 0xf742138839047d 0x8fe2cc845310c6 0x2e12213c0e91919 0x114c2134b858a8e) (w 0x206441c823c97a3 0x11ec24e839317d6 0x1ace27786b2847b 0x206622985991041))))) (q (q (q (q (w 0x1ec2410c35305b1 0x1cba702c4f309ce 0x381e702872709ca 0x38263b984e50ef5) (w 0x30aa64ac47b1929 0x333a705c5ed0a52 0x68c58b4ccf96e6 0x338e58b8ce29c1b)) (q (w 0xaba6bbc3a91aed 0x7366718283039a 0x16b24e2cd071389 0x7ec5488d3f0512) (w 0x2a4456580ec8b5b 0x7ec69f85ad041e 0x6744c745ad9592 0x22b43b9419d80fe))) (q (q (w 0x338e2318adc9597 0x383e14c85471731 0x1b6528806d131d 0x33c06983a10dba) (w 0x383c4c2848f091a 0x22f413582731422 0x115c21486fb0e42 0xa542a3860e9c23)) (q (w 0x2842709c2731422 0x1b6139826b00da 0x38562a38ae515b9 0x220a54dc0cf1535) (w 0x36c163488381ca 0x28ec1964e178536 0x28ee42e804f07a2 0xeb443c827f0e3d)))) (q (q (q (w 0x69c391873103b2 0x1afc6c888789c33 0x111454186769c37 0x260c49f4445999a) (w 0x16644b2871f0afa 0x60c46183fc9307 0x156436c81e307ba 0x19cc4c185310a8e)) (q (w 0xed43938a7b05de 0x123c24888cd085e 0x2e6c39887230b32 0x147c0d187210df6) (w 0x3362339c8270a52 0x14c4107808b159a 0x183c0fd893f0f52 0x147c33984630e3e))) (q (q (w 0x1cbc2718e11104e 0x9c45cd8d370e3a 0x1bec39087391422 0x1902339c2470e46) (w 0x7ec49f8a910122 0x15f41fa48c39a7e 0xa54177898392ca 0x230c3ab87010eb6)) (q (w 0x29f42988b7314f6 0x124412385990ab2 0x209c28f8759119a 0x2b36278848f085e) (w 0x29ec08f8c890f65 0x2dcc49f88c30112 0x3946838b14823f 0x230e3ab86e10eb6))))))) (q (q (q (q (q (q (w 0x21e258ac1cb10f9 0x32263be8277045a 0x73c0eb8759162a 0x12441d38ccd159a) (w 0x2b36247842f1782 0x6724c1c5991305 0x260c0e38b1581be 0xbbc5cd8d3714a2)) (q (w 0x1d0c37e86df04d6 0xe844668acd0e7a 0x209c2948491076a 0x9c45ed87729307) (w 0x1db24c1c8cd1306 0x9c43aa842f023e 0x124446689830f0a 0x32224c1c247091e))) (q (q (w 0x14c40d481d715ce 0x124c2ab855f087e 0x2a2566cb7309e2 0x193c53d805702d2) (w 0x18d400386410c92 0x2a44048808b01fe 0xeb40fd893f041e 0x294458a4007876a)) (q (w 0x9ac30781c70153 0x2a145b587010dc2 0x121c1da80070eae 0x11a41238acd0742) (w 0x5a62318b7308ca 0x494307853119d9 0x1bf43fd873b1736 0x118c27881690e7a)))) (q (q (q (w 0x14c40928cec82d3 0x5fc6288ce30ef6 0x9c413687030eae 0x209c28f852902d2) (w 0xcfa0b4c4f10eb2 0x271432087bb1aee 0x2a4404480910116 0x1c6c3fc81fb127e)) (q (w 0x9c43aa876d0f4e 0x11a412381690f0a 0x5a6339898308ca 0x124c1238b73000d) (w 0x104a003c48f08ca 0x9b63ab87011c26 0x9c437e8e130b8d 0x2a3c70a88e88c93))) (q (q (w 0x1924327c7030e7a 0x123c231826d000e 0x9ac03580a8800f 0x1e1438d8a930df2) (w 0x124c1d083b5000e 0x5a4214844f08ae 0xf1c0ce40078ce6 0x22429489c51c1e)) (q (w 0x1c7c708893f104e 0x34c36e8a5100d2 0x9ac1388a110e3a 0x91c37d87210e72) (w 0x19b2054c007019e 0x15842e28d270f36 0xcf41ec84190fa6 0x2ec24683af023e))))) (q (q (q (q (w 0x130407f893f015e 0x34fc31b868b0c82 0x2a44107810116e6 0x183a057c4f103f6) (w 0x14c40d485411986 0x122c36485570abe 0x2bc260846308d2 0x2a4449f8b730116)) (q (w 0x13c40fd820f0202 0x2be413851f048e 0x47e05d881f0421 0xebc0b4ca7f1185) (w 0x34c08f848d0742 0xcf613582470eb2 0x118c2458a851739 0x1d5c413851f067a))) (q (q (w 0x209c29484f1015e 0x171c1778dbe815f 0x1a44c78beb078e 0x1b7c5cd8a1114a2) (w 0x166413582710dfa 0xcf641385290eb2 0x1dcc30783af1909 0x1cf45ed8ae51bb6)) (q (w 0x2bc069833d0e06 0x1664413851f0a52 0xb22057c4f1019e 0x34c37c8a510526) (w 0x1e1438d826b04e6 0x3632057c0cf015e 0x113c0058d0305b6 0xbbc25f433d88ae)))) (q (q (q (w 0x120c70980fb0e12 0xcf42f58599075e 0xa6c03580cc8833 0x384c00480ad001a) (w 0xcf420c848d08c6 0x7ec10780d301fa 0x113c21480cf048e 0x2c08c433d84d6)) (q (w 0x118c24684190906 0x115c227842904da 0xcf6105833d04e6 0x1dea20cc19103e5) (w 0x9f446e8d270b4e 0x10640ce8beb0726 0x1b8c572806b04da 0xcf467d8a8f01a6))) (q (q (w 0x115c22780cf0416 0x9c426c864884db 0x115c227826d0c9e 0xa5c1c8899e84db) (w 0x34c37c806900da 0x1c6c549826b1422 0x113c22b826d0f0a 0x2a400380cf015e)) (q (w 0x14c45a582c6800f 0x118c36e860f01be 0x1b6249848f076a 0x2a6c0e58a670ab1) (w 0x169c39784e300da 0x147c21488bd1bb2 0x1ce45cd885f106e 0x1b62cc86fb0e42)))))) (q (q (q (q (q (w 0x14c42ac81cb1c2d 0x118c054c29b0c1e 0x2642057c4f1091e 0x1b8c70a806b03e6) (w 0xe841da80af151e 0x13c19640af8926 0x13c16b832c84db 0xd4c0058d03196a)) (q (w 0xe841d784831bf2 0x34c2148463091a 0x217c294851f0152 0x16642e485f1089e) (w 0x263c14e8bea8153 0x1b8c0f9817f00d6 0x1c0c54780d31c2a 0x2bc06784f10152))) (q (q (w 0x14a4295851f00da 0x17c4227842910be 0x2a600385990b92 0x220c5178b2f0df1) (w 0x17cc28f852b0526 0x49c31c40af8e36 0x3c2b383db099a 0xc4416b84070fde)) (q (w 0x1564298839f05fa 0x29442e685ef0a3e 0x1e9c38d8ab70396 0x12fa14bc6f900d6) (w 0x17bc03f85810332 0x1ac14b852b03de 0x1eec37c82ef01be 0xebc1da846319fa)))) (q (q (q (w 0x123c54983a1075a 0x10a422784570926 0x1fe46f28599015e 0x1b63c2806d0f4e) (w 0x1c6c06988e50df1 0x1c054878500da 0x14a408c8a1e800f 0x1a406f819d003a)) (q (w 0x1b74177801d83d2 0x124449887270742 0x1bec508846b119a 0x1c841388e1104e6) (w 0x1fe0f4841680db 0x1b406780d30dba 0x1b637d87211422 0x1b843ad82f51475))) (q (q (w 0x8e414640a982d2 0x2a2057cb3713a2 0x123c2148b7b0b5a 0x24c446684910742) (w 0x91c139826b08d6 0x37e07282c88153 0x10a41d0801d0dbd 0xbbc24784911262)) (q (w 0x1bf44668a110e86 0x9cc036846b0152 0x11ac08f401d84e2 0x1d6c1d0817c8153) (w 0x1a40548881091a 0x11ac06986e114fe 0x28441358247019e 0x11ac5bd85ad0e02))))) (q (q (q (q (w 0x16e45674169848e 0x284403f86de82fb 0x1b40b486fd01a6 0x1c00e80cf04e2) (w 0x1fe68386b4803b 0x123c21481698ee6 0x2a3a0f4c46b119a 0x28ec19680810732)) (q (w 0xe84177804f1b82 0x1b8c440848d0ee6 0x33ec20c80d30152 0x33c123846b0416) (w 0x7a6003801d03d2 0xff408d857d09bd 0xf419482dd1b46 0x14c43bd8639095a))) (q (q (w 0xcfc17e8305060e 0xe3464e8cbf0d32 0x10fc2178bdb0ee6 0x1df43b7848d0852) (w 0x7be2358d3f013a 0xa3656583d10809 0xa341d781ef0ead 0x174c0f4873d013a)) (q (w 0x74278846b0b32 0x200a00ec00700da 0x17c2036c9d10ac6 0x123c21481e99bbe) (w 0x233439382ef0b32 0x347c6ff429788d6 0x36cc1068cce853b 0x11ac5648b7b0b5a)))) (q (q (q (w 0x1c2444186e6867b 0x16642f885831302 0x17c42dc860504fa 0x233424789310852) (w 0x74003846b0b32 0x13660ef855e882f 0x14ac2af829311fd 0x220421485f30a3e)) (q (w 0x7a22d6c4ef075e 0x25a445641e98b32 0xcb401282fd0b8b 0x1b742e6c04f00d6) (w 0x22f424683a1076a 0x1c9c17781e90852 0x33c23586fb0b5a 0x18140e58aa88b5b))) (q (q (w 0x17c428f85b90abe 0xebc44084290be6 0x1734370460588d6 0x123420983a1076a) (w 0x37040f4842908ae 0x33c235875b05de 0x16b4278833d0c0a 0x882209c0cf0b32)) (q (w 0x16b637d871d10d6 0x1732324c599110d 0x1d0c2e386df05de 0x113c0678dcd0b9b) (w 0x12341da83a108ae 0x1bf2327c46b0852 0x192432780f91bfe 0x104c2d684f10c0a)))))))) (q (q (q (q (q (q (w 0x33c2358599016e 0x104e20b801d000e 0x2dd220bcaf70df9 0x2a3c3bd853109f2) (w 0x16e42e589d10c02 0x17c435e85290af2 0x123c3b984290be6 0xebc0f745ad919a)) (q (w 0xcf439e809d1596 0x174c2f885830eae 0xa320f7c4f10b32 0x1b8c027806b004a) (w 0x2a3c1d083b50ee6 0x113c22b848d1102 0x16b406781ef0852 0x104c390859908d6))) (q (q (w 0x2b72003c007003a 0x1a5200ec8e90a8e 0x1c9c21481ef9a0e 0x209a146c8cd091e) (w 0x1cbc21484e31532 0x38642d385310926 0x11a4232860d0c1e 0xaac13e828d08c6)) (q (w 0x1c39c85c90562 0x2464146433d848e 0x246419e824708d6 0x1c06a8247000e) (w 0x7cc0de82cc867b 0x1ac24983a11322 0x22f436e80d50906 0x318429585290852)))) (q (q (q (w 0x1ce42e4885f0be2 0x123a0f9c2a30b32 0x147c214855918ce 0xb362e4885f0be2) (w 0x386a209c5990969 0x124c2348465075a 0x21dc2098429091e 0x174c604825b0eaa)) (q (w 0xb341178b45016e 0x2dcc2cc81dd04fa 0x12d60b5867a859b 0x77415782cd1231) (w 0xcf400381f301aa 0x12b45bb88bc83e7 0x10dc2e48de10be2 0x13842788de509c6))) (q (q (w 0x7ce19e859903e6 0x111214bc0d5052d 0x2b245bd8491074e 0x7cc14b80d508d6) (w 0xff2003c007067a 0xa0c56841f3813a 0x244154820f052f 0x7ec49f822d0116)) (q (w 0x91c3ee874904ee 0x27ec25e422d8546 0x3f425483a100f6 0x5142668db50072) (w 0x142c1828125196e 0x1a462887af0fb6 0x1d8411688e917b6 0x16a42cc80d10dda))))) (q (q (q (q (w 0x77453680cf0e1e 0x1d6415981ff0e5a 0x1c3f288270a3e 0x67460a8bea845b) (w 0xa8c1238cfb0832 0x120c00e872d03ba 0x380406886ed00d6 0x29b4067822d08ae)) (q (w 0x1c3c3f281ff03ba 0x28f200ec0070e5a 0x37a20bec9d102fa 0x16042c1850b05de) (w 0x28f428f85ed1872 0x6762d485990986 0x77c376829301bd 0x1f6c0ce822d8396))) (q (q (w 0x1c3c13885f9010a 0x1c396801d04e6 0x244093864084ef 0x3fc6d681450116) (w 0x15741ad833f0d7e 0x49e2998a3d1982 0x49a166ca330f5d 0xdec04287db045a)) (q (w 0x9c43a482771c02 0x1f743c985d304e6 0x1c159872d0e1e 0x2b1a116c01d0bf2) (w 0x8b43bc872d03ba 0x760038247003a 0x2e62116c0850fb5 0xaa4298827784fa)))) (q (q (q (w 0x7fc0ee82570ab2 0x217c28f82b30e5a 0x1f942e485f11c02 0xcf6003801d0b32) (w 0x41a13bc2770551 0x19a40a286550026 0x41e29b8125196e 0x41c3ed85a71bad)) (q (w 0x1d8413b825b0496 0x7743ee85590a62 0xacc396833d03fe 0x17c4700885f0a3e) (w 0x742cc87e50b92 0x2ba43764107800e 0x180c0e581df04fa 0x2143ed8533033a))) (q (q (w 0x17cc2f8852b0b72 0x74003872d0b32 0x2120ffc1070bf2 0x9de08385f9000e) (w 0x72c0ef8c8f0dd9 0xdec13b87db024e 0x174c10581ff1c02 0xacc39687dd0f26)) (q (w 0x7fe083801d000e 0x27e209809f0d9d 0x1de43a4870f1b9d 0x7fe003877903fe) (w 0x17e428f8a3d0459 0x1cb40ff81dd020e 0x1f6a116c0070416 0x38041bd8277024e)))))) (q (q (q (q (q (w 0x174c105822d0be6 0x7415987dd0f26 0x1cb40ff81dd020e 0xc44136422d800e) (w 0x21e41d587af05de 0x34405886ed0b82 0xaa4157825b0496 0xe841bd87dd0f26)) (q (w 0x33bc6da8a3d0fb6 0x1d8428f828503ba 0x45c387834884db 0x17bc2c0858507e6) (w 0x27c2148e0104da 0xacc2cc822d0e92 0x1cb40ff8107003a 0x940524007800e))) (q (q (w 0xaac0ec8076803b 0x744433409f8562 0x19dc04f8247162e 0x35dc2348465020f) (w 0x271439383af119a 0x35439886fb0e46 0x207c62f41ff8b32 0x8b669f8bc10c82)) (q (w 0x9b61d6843f0919 0xac213bcac90ff1 0x2ba0eac25b03aa 0x2be3798b370356) (w 0x1c8430c89850519 0x2f8a146c485000e 0xcf61778bdb1a0e 0xeb625684b70bca)))) (q (q (q (w 0x1eec209cd070d71 0x19ec63580ae8833 0x10bc24883a70cea 0x53c2044445891e) (w 0x10142b186010aa6 0x1064335868b088a 0xe9c0b4861904ee 0x1244214842f119a)) (q (w 0xba2222cb73091e 0xebc4948323007a 0x15040b186be8a8f 0x151c18285ad8956) (w 0x199c33586810d86 0x18161d78cbf0a22 0x11ac20cc6190831 0x2245b3893e8c93))) (q (q (w 0xbbc5ed83f70e7a 0x192431787731b4e 0x124c65f84290a6e 0x11ac30284850b52) (w 0x119433b85d3016e 0x1926222846916e6 0x193e35c809b0149 0x1eec37c80db009e)) (q (w 0x34e40a246738c32 0x4942a98ca3196e 0xbf43ab89f10f52 0x1b8c177804f065a) (w 0xe841da86730ee6 0x2dc23586050c92 0x11a423286990ba6 0x32fa324cb73088a))))) (q (q (q (q (w 0x13e419945ad8b5a 0x1b8c3bd82ef009e 0xe841da86730ee6 0x19ac36186490b5a) (w 0x11ac23484650c0a 0x174c05b8b73088a 0x1df430c87f88b5b 0x111423585ad0c93)) (q (w 0x16b65b98604888b 0x1a20cc41902d1 0x35e41468485088a 0x378417783ac888b) (w 0xeb62708599086e 0x1c146844509d6 0x81c535428d890a 0x9f438e82711bfe))) (q (q (w 0x16642b5880f0422 0x1b7420287210df6 0xa3406980bf0176 0x18644c287391102) (w 0x111624280070e42 0x32742b5821110ed 0x2ec2d682ff0806 0x10a4136842f017e)) (q (w 0x2dc2e983af091a 0x75c61b46058b32 0x29c400d814b0fe6 0xf6c4078641007a) (w 0x19dc330833f00da 0x2a605f80a88cc3 0x151c18386610809 0x9b421786670d02)))) (w 0x186413b8b73016e 0x19861c683af091a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,1324114369231257619),(3,77380587516760990008942679),(5,119860593524869),(6,9664757776),(14,8154397717272777048200),(18,66800826099900788803485832),(22,73753035303672658330419349),(33,2656412220204165152772),(51,17614218290707897049534109230584750124),(54,572013783833829449),(55,113810729132175),(56,1040433780048076967),(59,14905446628856175190060),(63,990909029500321856),(66,76776124638478873618284631),(67,391843405895991315),(79,14905446628855973863456),(81,76472860107360295179616388),(84,4685909895019210645537),(85,139096274690133),(87,96114288600788734019371062),(91,16979255381),(96,51131653275669),(101,9408979012006950060225),(111,1153027620231053457),(118,21103644531929143198848045331077283846),(119,17613609726801645458228834252303253508),(120,13355434071),(121,26643054691),(130,1315075283132653572),(131,189339914777214346996771514030962754828726266256351264),(132,9334867748498441519252),(133,1139538264241578153),(140,810742502202318980),(143,3468406768455523934241),(147,1416266120267410984152896820152437072143450153),(149,17614360195764928077432756408097587204),(150,262460819745340580137078677510),(151,1049431632984146068),(152,9076843046387410600102),(154,11678318759),(155,90713736257586),(156,15436464295),(166,33551491928950896100589612),(167,807168341448865030987638505513),(168,69827377856572),(169,311994441502579288907440308268),(170,628947897455209185316324098214),(180,990909028895359040),(181,1806001728584532012),(185,57180980633648),(188,19647332235249081842548777),(190,5192923329947298166858087188381744),(191,102266259734690),(206,348491185025065214219087565468147779428400),(214,30239925592079),(216,30240126828564),(225,7047444454062500708488),(227,16040902799),(228,1153027619626958993),(230,14905446628855638204448),(234,35737148137504),(243,837766848812695697),(244,9445872497405590012092),(246,9335169517714511872120),(247,990909029500125224),(249,9003002017000365523125),(255,2821384586539135219191083339325622395081252904),(258,262470492295739760873408970758),(260,12483723443),(267,103366241058964),(272,77380587377131808972079252),(278,1842023930479960068),(281,1335350),(282,631421661655170046654875451540),(286,5192928275965058052566551132348588),(287,77078356066364233898000556),(288,9076897086833086128283),(289,68727664451629),(290,9445881522747994783951),(297,8389361723),(310,6510329933),(315,17046528094),(320,14905541226988472623148),(326,626462041376947895755984076832),(328,38085074311363111413989420),(329,106115691282594),(330,1148524020670759074),(331,17613589456772349078275888311143907332),(334,1098995420221636789),(338,76170886807767536089759877),(342,292768064666337297),(345,1008898683628757088),(346,127006747828393),(347,35738289143849),(351,468418345805676589),(353,70126220802707540153802888),(358,554657587949583221822182842406),(359,262474119257666047147497807878),(361,3652860698394811244615),(362,13221773444),(363,13355991172),(364,14161297540),(365,1859716),(370,9408965512751395758175),(371,1459208065542299652),(372,1459212463857246212),(381,954875284611965060),(389,1148554809278275753),(390,12027664488512367419431),(391,1823994136525709318),(393,13826064583),(394,15436677319),(395,15436726471),(397,572016533283668015),(398,563003834994483255),(402,802216580627631716584931786756),(410,1576329145255452749),(411,9334921799940844101794),(412,1148554259522396280),(413,9150598490336890331256),(414,76473118397809972892737704),(415,15053020595190753755202),(417,13758644356),(419,17614096554156082120668585983660638252),(420,13892862084),(422,436884902143926289),(423,14698168452),(424,68723839320112),(425,119860593524899),(432,10738630665),(438,1098995421161300116),(442,1121513419298078868),(443,16913375373),(451,38387453479846891496267846),(453,1121531563521679529),(454,69824827482185),(462,563000534513369133),(470,77682818922100309235671142),(482,8560302677228868739208),(486,123159329702032),(487,1071984270166769830),(495,14631469267),(504,9445881521099197178046),(505,4949492319302013511410096564224164),(507,120960574849172),(511,1130537661654278292),(521,1144035265926996094),(522,52232909922324),(523,134153036390452),(524,77682818953650245974163520),(529,9371981909726180876393),(530,14228807835),(531,1153045214430617793),(533,77078356169914583492591688),(536,2535563671855448907461402672087084),(537,8523301091694270054569),(539,109962438058089),(545,16712122537),(546,5131977042959957162033022161649704),(557,138553499295956),(560,436900845800923153),(570,311992929939422362203222278210),(593,1135026966690889852),(597,906210193905181372408134221865),(599,139104932864213),(602,1436706559140151340),(605,129757942939812),(608,1823994134176776196),(610,436899746289295377),(611,69827176153135),(617,563003285574426692),(620,486445939729702929),(622,9298172442926567202940),(646,53332018733109),(649,468410098126209060),(651,32038674249289998237212676),(652,88253614212431009995194372),(653,468418345939894319),(654,468412297619251205),(658,65799361919847723191458143597205340201),(659,1639378441399271468),(662,9003029034199143522468),(663,138554371571884),(672,13503584176538181550126),(675,802216581107283092947868368937),(676,77380661434359820144066734),(677,139654017433774),(685,76776124264632270153318452),(726,171522918071698438133006952162126734106665),(730,17181909224),(731,1148553160883421371),(736,572007736318550042),(738,64382716152199205142323270),(739,981897982156111924),(742,20189422436814877078198068749478240256925129670672),(750,1035947774888738918),(753,94295812969522609358311713080526875928514342213009414),(761,1153060608667254972),(763,468430990793433126),(765,47834259333127),(770,345768925947505414746625301895853795254305),(772,572010485164728400),(775,1153061708313116862),(776,554003234286264358),(793,1117016414793695304),(794,1751936540138848260),(795,1769950938648330244),(796,1787965337157812228),(797,70126220505421030774784055),(798,1751958533056086060),(799,1769972931565568044),(800,1842008532686258180),(801,9298280533713791295624),(802,1148557008301686972),(804,1157564200911724608),(805,3350797),(807,1144031414078996606),(809,3219749),(810,3252517),(811,9408979025201693368482),(813,32038895686787773938122796),(815,1148557009912447198),(816,42706581292103388685941279231767552041),(817,1148554259388268664),(818,8523332621290513662121),(819,14352044320389790793794),(820,1783483730447679532),(821,14499618272979467206722),(822,1819512527466643500),(823,1842030525603495980),(825,77682818922114053466292240),(827,14942340130748496445506),(828,77077322904560024413290656),(830,1135017619163971708),(831,418867754385711137),(833,3252549),(834,11990861065210066034732),(836,391858251249393671),(838,3252551),(839,9408708777335999340706),(840,5192923324204900911046550241935412),(841,77380661164108104280064160),(842,11275370536),(843,27381252195),(844,14610298737421724516418),(845,1148557006153785506),(846,27112816739),(847,3837341644433029382212),(850,887277852243435580),(851,38387453524891684332707902),(852,1842030526073356337),(853,3318111),(854,13422854216),(855,9408978994411810865312),(856,15053110685878018891834),(857,126457259958377),(858,12885983296),(859,16912515196),(860,17046732926),(861,1747420847360221188),(863,37480722203628425615786028),(867,1081398),(870,15436120166),(871,15033466976),(872,12080676916),(873,1153060604975915181),(874,70124929224335269256724533),(875,9408978994412549120052),(876,981897982156013608),(877,7859195771097120219196),(882,9335065928324670046356),(889,572014334193680422),(895,140200551743650),(899,2150098844208105591415721020260358),(906,35738289045525),(914,1117012568181407864),(921,9408600673898149183542),(928,1044949476249239685),(935,56630687973383),(940,9445881522747256512685),(947,9298258019017209512132),(952,1139534413736255650),(959,4685891865225860669488),(964,117109263867944),(966,14228160596),(968,1081430),(970,8486403092793753395252),(971,14647138180724012105732),(972,4021858624766025973828),(973,468430992672546863),(974,1035926878865449012),(976,16644079736),(978,53330676531217),(980,468430991934283783),(986,572025878461669447),(994,572025877991931983),(1007,68725584339004),(1012,869298644079460514),(1019,1153060605781156002),(1025,463922444504809545),(1026,1182081070102540199220044141508099173890801668),(1027,126451958226998),(1028,69827377741886),(1029,6308946005),(1030,73753035303646265017598037),(1031,69825297276990),(1032,9408852908468268966048),(1033,56631157776457),(1034,1071984270166614182),(1035,490925348289396781),(1036,9445872513349314060436),(1037,4686022493804511608892),(1038,1013432525396541492),(1040,981900731069595780),(1041,4161200181),(1042,1148557009912430812),(1044,9335174021313266614324),(1045,959382182841196677),(1046,134702322122872),(1047,270245118056177705),(1048,1157562001754161216),(1049,9445872512251077689564),(1050,9408979012005607579810),(1051,9408979022452780179644),(1052,120960574963893),(1053,1035926878462746676),(1054,572010483352567863),(1055,9445872510601273245915),(1056,1157562001888608320),(1057,1157564200911634496),(1058,70124818827634442331504776),(1059,9408852909568585900192),(1060,140202833838273),(1061,140204713124072),(1062,544996034964226096),(1063,1157494381789249600),(1064,140754200109225),(1065,1049444271125954600),(1066,9003074081740625051817),(1067,77077323039681759478710324),(1068,69826371108951),(1069,9335065917328211648674),(1070,1139527817807634633),(1072,572024229194113079),(1073,9408979022453115945148),(1074,869296994543542434),(1076,136905774579798),(1077,756686656652083240),(1078,900801844728102964),(1079,136905640345652),(1080,139104663568468),(1081,1134989028035821620),(1082,139104663273524),(1083,1143996227424780340),(1084,262470492037476332793191841836),(1085,76473081499814376750088360),(1086,140754602696880),(1087,140204444541135),(1088,572010485164728393),(1090,8302034753246746378385),(1092,572010484829126688),(1093,9003002016999425859732),(1094,572024227247915055),(1095,954851638131720256),(1096,88517129191488),(1097,127554691555400),(1098,1153060607929049248),(1099,69825498669118),(1100,9335052421375286984858),(1101,46733808001044),(1102,140204444647617),(1103,1153045210403151953),(1104,140754602959056),(1105,69825297309758),(1106,1040445326731427912),(1107,68727664771125),(1108,69827377766453),(1109,1157561999203737653),(1110,117112082866324),(1111,88515048603696),(1112,121504424476732),(1113,69827377725500),(1114,571992890495352870),(1115,16712122600),(1116,9482747966750613733440),(1117,32989040255012),(1119,53330676514833),(1120,1044959372659728548),(1122,68723033915428),(1123,7416352313933222567989),(1124,45633759518740),(1125,1013430876330598560),(1126,53332622778400),(1127,572010484829069344),(1128,743151116342337574),(1129,563009333223759925),(1130,68726724984891),(1131,38387195238940657437827113),(1132,35737685065760),(1133,34088551882790),(1134,9445881522749001547998),(1135,9039976579837755703462),(1136,9372085527155850346583),(1137,262470492258846274375257702404),(1138,1153027620096721041),(1139,9298226493818341236872),(1140,1139514621721690274),(1141,77682818922115706425475220),(1142,110514207752361),(1143,633902377325937933076073472041),(1144,68725986951200),(1145,11207630898),(1146,572010484829167686),(1147,108308070047826),(1148,9335151507164628623561),(1149,1139538264241840292),(1150,67623992074276),(1151,9445602264933595349041),(1152,53332488618049),(1153,77078356151939224357576866),(1154,9445881522748867059900),(1155,69827377856604),(1156,571992890495377446),(1157,122601385640006),(1158,73753035303663852841246770),(1159,1139521218791415970),(1160,53332018872373),(1161,69822679752751),(1162,90719708946482),(1163,633902378470266635022289371284),(1164,35738154770464),(1165,140754200477865),(1166,53332488560672),(1167,1153058410315186389),(1168,562985691106377760),(1169,562985691106320416),(1170,1148555905367113890),(1171,328798509677723656),(1172,436889300727308296),(1173,3691421734),(1174,68727664549933),(1175,4686036011750017957937),(1176,53332622442513),(1177,9445854478608161480873),(1178,414377898519330836),(1179,563017029469773901),(1180,4685936913317500477481),(1181,3911169165218134999084),(1182,563009331411722260),(1183,32989040254996),(1184,562985691240636436),(1185,468427692459999300),(1186,468430989786751023),(1187,9445746381770133438626),(1188,68725651431484),(1189,563000536661000252),(1190,53332018855953),(1191,9335178535359059820717),(1192,138549807620220),(1193,53332153114644),(1194,990909029164556421),(1195,53332018872340),(1196,4685909895568966672416),(1197,563000534983155748),(1198,1148553160883396798),(1199,869299194305052817),(1200,9298258019017209249956),(1201,5839167558),(1202,9445881522749001547966),(1203,53332153114677),(1205,1098995421160382485),(1206,47833453879334),(1207,1044959372659425413),(1208,5839044659),(1209,1008923427472842921),(1210,572010485164728352),(1211,563000534983155732),(1212,623995532539951397781544468676),(1213,68723033915412),(1214,9003002017000365129861),(1215,120960574455941),(1216,1098999269653364937),(1218,1144006670839177256),(1219,110512261300372),(1220,7674566190327676371077),(1221,136905708339413),(1222,1148555360443424943),(1225,68725181423666),(1226,9371666646757148000272),(1227,604184865207686417045010022532),(1228,292766963879641105),(1229,53332622934033),(1230,35738154696721),(1231,8191336257911895883918),(1232,136905708339381),(1233,53332488224785),(1234,99517748904069),(1235,130304812490844),(1236,557140121178697764476503466025),(1237,1099005867595505828),(1238,544994933439070225),(1239,11207630901),(1240,68727664713788),(1241,69827377668149),(1242,68725315903508),(1243,68725315903541),(1244,17181909193),(1245,136905708437705),(1246,495453140528291910),(1247,495453140528324678),(1248,77378373754332164943773841),(1249,9335065932723455115348),(1250,990909029500076180),(1251,77380661164111952100982929),(1252,9408970012502665863330),(1253,468414498118705160),(1254,68725181661204),(1255,7674633757517434462344),(1256,69827176489054),(1257,140754200477909),(1258,136904701427878),(1259,631419243840446821342454792354),(1260,77380070868302693309612176),(1261,1099005315826131108),(1262,9372062950879570657340),(1263,77681785814336549386158140),(1264,4362510353),(1265,2150175607069896720337864199553028),(1266,17181909223),(1267,3837251556495415623687),(1268,53332622778433),(1269,1144051210053542062),(1270,314470321470415540720478142508),(1271,5192928265382935249780936136007718),(1272,4058752127206894788649),(1273,572013782222954537),(1274,1098977826827403397),(1275,554003234286264390),(1276,9445746396615486808224),(1277,13221855373),(1278,127007888842916),(1279,1153045213624926303),(1280,69827377872990),(1281,9003060563795521085588),(1282,1098999269653364869),(1283,117111142907997),(1284,2040039),(1285,468414497984487432),(1286,9445602264932722991264),(1287,1338799984786681399450123550998534),(1288,1139516821281816738),(1289,69827377668156),(1290,103366240837765),(1291,17614096554155175573891340048665821190),(1292,117112082825397),(1293,1035944471051493460),(1294,571992890830938153),(1296,69827377815646),(1297,5030646720144626139966433471561894),(1298,1139534964834541732),(1299,124806717800596),(1300,9445872500153832145056),(1301,1148548762434330790),(1302,3837283095438514528273),(1304,56630687973449),(1305,4058752127208035786790),(1306,1153045214564450385),(1307,572014334193565744),(1308,572013782424223761),(1310,572023680378134576),(1311,57179973722149),(1312,633901773675207332047424340128),(1313,1157548814124613768),(1314,864788446912512165),(1315,1099008066618687525),(1316,1134986279256465449),(1317,66527366406229),(1318,77380661420849021262217422),(1319,633902378396380561943999946914),(1320,869296994543485073),(1321,1153061708313141311),(1322,614092617205123017508534550630),(1323,14905446628856040955950),(1324,68725181661237),(1325,9002970490149545255045),(1326,135803981529221),(1327,69827377872958),(1328,138542827675702),(1329,1135033556780195901),(1330,1135017062092513341),(1332,810742502202318997),(1333,7121298999747663904913),(1335,77078356151939224693342370),(1336,468427692459982856),(1337,2150190453584585897409895756611588),(1338,9445881522749001416894),(1339,633901773896676362166604251298),(1340,134152566628500),(1341,15053020599039849799746),(1342,7181500464),(1344,4161200147),(1345,69825498669088),(1347,5570543671),(1348,1148555360443572417),(1349,3837386691973973729321),(1350,633902378470284644474674446456),(1351,981897982156210240),(1352,30239925542919),(1353,1144034165945630846),(1354,9408979023552426025150),(1355,37480722203630075017445420),(1358,9335169515514951745656),(1359,7181500496),(1360,572016533284118608),(1361,1099008066954010788),(1362,38085074315869460290191404),(1363,73752592523203215375171637),(1365,8389484636),(1366,136905574113449),(1367,68725651243067),(1368,69827176046639),(1369,9408979022453853921468),(1370,8560302672830822645896),(1372,51683154124870),(1373,1139542110049312935),(1374,3691388975),(1375,247725470584791078),(1376,563000535318634528),(1377,68725651284027),(1378,1148555359436914863),(1380,8523702366),(1381,7859258836885065760832),(1384,2150079035656319750811386629996548),(1385,3837359659931050491912),(1386,14295728309),(1387,77078245480485829779751074),(1388,69826370846779),(1389,76171329655755785862004884),(1391,68725651497020),(1392,14905446628855839596585),(1393,119860593524822),(1395,1153061708313116865),(1397,138553499295951),(1398,68725987065888),(1399,68727664812097),(1400,122408425186410819356295234),(1401,906210193905181372407999758382),(1402,77078245480477032680317118),(1404,1130537659036631188),(1405,1134960438653132854),(1406,68723839180832),(1407,9076843046387410583720),(1408,122602056712224),(1409,486445939729866797),(1410,77380661420850670529659086),(1411,463906499438460975),(1412,56628540227591),(1413,468430992672694351),(1414,1044962121438535813),(1415,563017030878896181),(1416,14966915271),(1417,53332622876737),(1419,1819512527936528430),(1420,1153045213558153376),(1421,140204444647649),(1422,108312633966725),(1423,110513066606725),(1424,9113736524087724253348),(1425,1139534415078654100),(1426,17114800353),(1427,9408979023553499766974),(1428,99516540919941),(1429,139104933036225),(1430,17114800321),(1431,486445940870610961),(1432,16712122569),(1433,92368708640808),(1434,756692708261765160),(1435,69825901346878),(1436,633902377326325243195998003270),(1437,135805256892580),(1438,21103644601263457986108502108830941228),(1439,1148553159809392751),(1440,1153058410180960457),(1441,626471412470925673997553410196),(1442,66527634661417),(1443,117110136520837),(1444,120960574890132),(1446,16712057063),(1447,88255421988844984502124548),(1448,1148557009912316094),(1449,869298093988085922),(1450,9408965514402811355326),(1451,563003285842878496),(1452,53332622712849),(1453,56628540227625),(1454,69827377668161),(1455,571992890495205393),(1456,140754200477897),(1457,140752589652063),(1458,549493036112338997),(1459,1819512527668027438),(1460,69827377725505),(1462,120960574963860),(1463,35737685082132),(1464,35737819324436),(1465,67),(1468,103366241099924),(1470,53330676531260),(1471,68725986828350),(1472,1013431976714305617),(1473,10738532373),(1474,9445881507353221144751),(1475,46733606690866),(1476,46733606707253),(1477,90720447922309),(1478,8560239617486827618436),(1479,7859218289095257071676),(1480,110513871814789),(1481,1013431976714641553),(1482,77380587633858429484122274),(1483,1153061708313141438),(1485,1148557006153965730),(1487,1139534415078768788),(1488,32038969464754120205443078),(1489,32989308690452),(1490,17181909161),(1491,140750441922748),(1492,1153060607593390268),(1493,571992890830938144),(1494,11342520336),(1495,572025878461554743),(1496,136904768757953),(1497,140204444549345),(1498,1044959371854258309),(1499,1153027619291398207),(1500,486445939729899537),(1501,572025879065534519),(1502,1013427027905642644),(1503,1153061707440586897),(1504,6308945987),(1505,623995532835135325159973953700),(1506,105561505751093),(1507,4686035998007800373303),(1508,7859195749650737307698),(1509,81917643235378),(1510,1148541065248735328),(1511,70126220505419381507416103),(1512,9445872500154369171649),(1513,81917978796085),(1514,68723168157716),(1515,69827377815614),(1516,9445881507354093682848),(1517,120960574890165),(1518,77379812613877415105822880),(1519,35738154827793),(1520,12147925076),(1521,76473118397796776538341508),(1522,7416460411876467294344),(1523,9445881522749001294017),(1524,571992890830938160),(1525,1153061706366836926),(1526,1153060607123661005),(1527,123709958095056),(1528,1153045214564843713),(1529,68725181440053),(1530,69823350890549),(1531,495453138514878481),(1532,138554371571901),(1533,1121520015763742889),(1534,495453138984640553),(1535,562985691106394148),(1536,17114800360),(1537,121502545084448),(1538,103908211408928),(1539,81917643251765),(1540,53330676457513),(1541,35737819275296),(1542,120960574963908),(1543,35738289086496),(1544,562985691710398512),(1545,35738289086505),(1546,105007723020336),(1547,468430992672481327),(1548,77378373754320612755914772),(1549,17114833145),(1550,9482747981598920548526),(1551,1139534415078768836),(1552,1148557009039925461),(1553,117110136520868),(1554,905323042179383336),(1555,73753182877616450571665549),(1556,51682885427238),(1557,981901280825409620),(1558,1148554809747972277),(1559,103366643851433),(1560,1153027620096778402),(1561,71939646596776409689555110),(1562,15053034108739421585474),(1563,2576128490155799620174094440783916),(1565,4612235514761699729478),(1566,15089819494550180372486),(1567,563003285440069692),(1568,9408979025753060155582),(1569,69824827498575),(1570,170161456337575601869779096912309474443270),(1571,563017029805056045),(1572,68010121088617062100770900),(1573,391858251249369095),(1574,77379554359466430687420578),(1575,69825498636373),(1577,140754200207541),(1578,121504558719036),(1579,959366238378991749),(1580,37782953658532082238308398),(1581,1098994319703179412),(1582,1121531562649362633),(1583,423386197420032007),(1584,76473782561597640269111313),(1585,4021858626415561875526),(1586,6510329873),(1588,9445602257236007362720),(1589,4685941425714630156329),(1590,1148554810553598177),(1591,117110136373384),(1592,1121523864859746468),(1593,572025879535558743),(1594,120960574963913),(1595,563003284634468369),(1596,74357461319990176701268134),(1597,106115422920873),(1598,68725987065936),(1599,68725987065929),(1600,16040657095),(1601,8486312991664617562164),(1603,990909030104334484),(1605,14905446623357811671084),(1606,1153045214430617760),(1608,92919471177861),(1609,990909028157898884),(1610,1148557008704381135),(1611,851279296895164548),(1612,33539064520742),(1613,4058752127208774099017),(1614,40545916528959928319303275651009159238),(1615,311992929976338370547801489474),(1616,572024227046481959),(1617,3691298835),(1618,13503584176538181550119),(1619,59380607868976),(1620,123708011348104),(1621,30830486416546749686530052),(1622,544996035299770441),(1623,1135017618358567045),(1624,1008928926910283980),(1625,722988416932649641539545645060),(1627,4464575966839121977352),(1628,57179973738535),(1629,69825297277007),(1630,77077322904563873509294228),(1631,307042379040141845761037533250),(1632,69826371084375),(1633,860244157368016937),(1634,8744625990132632494240),(1635,2576128491667288936085707345477676),(1636,9335092938925975871650),(1637,1022438075987951764),(1638,53332622811168),(1640,2150098845719631841347876782391300),(1641,1112523263144796361),(1642,9298059812248247607377),(1643,68723436593188),(1644,163426221028544491710826299398),(1645,495453140125556784),(1646,495453138783379504),(1647,1008926177124515936),(1648,262470492037476332790507159556),(1650,3837359664329499680836),(1651,68725987065921),(1652,77380587633843586546811040),(1653,4686035992509705363511),(1656,14161494171),(1657,1062977068563013765),(1658,9371756706103030153236),(1659,423386199232208969),(1660,15436751047),(1662,119687567288493311217205314),(1663,68725181481013),(1664,1044961570877636744),(1665,119861063303365),(1666,633901772974109457307273543840),(1667,120960574890117),(1668,8117526774614708363397),(1669,74357719596934552016502952),(1670,8389304373),(1671,563003285440184340),(1672,7859051647112414560389),(1673,129755862343813),(1674,81922005327925),(1675,468400752277233669),(1676,572014334193623113),(1677,7181320242),(1678,9335151507163621990601),(1680,7674732831760427630725),(1681,32040297801484556246286402),(1682,69826370871355),(1683,463904850171043881),(1684,3837386668332997222408),(1685,6308978775),(1686,53332488618001),(1687,56628540252201),(1688,8523571287),(1689,314468808947924322346483359762),(1690,1013427027099844741),(1691,9408979015304142626978),(1693,77078097870495643770126498),(1694,135802303979684),(1695,6308945939),(1696,139104932602025),(1697,3837386685927331012676),(1698,53332488560705),(1699,15089914069593136472110),(1700,9298226493817871474821),(1701,7121294492298940244053),(1702,138546988802140),(1703,572010483352526896),(1704,571987392802971689),(1705,15436488871),(1706,69825297080375),(1707,31435871762645741338026025),(1708,4686035980413466746928),(1709,623995531359215644281723519140),(1710,9335151503864080212132),(1711,3837206520499544596488),(1712,3984965138266129244168),(1713,17613609726801645310645872814238875652),(1714,140752589545673),(1715,1044961568729890952),(1716,68726724976693),(1717,2150175606465544500002193808932908),(1718,140204444647656),(1719,495453138984509485),(1720,60480119504941),(1721,262472607989688540922607231029),(1722,436895898468458528),(1723,53331481927712),(1724,6510190624),(1725,42540427933790804225251427467995389993),(1726,571992890495377456),(1727,563017031013433421),(1728,887266307572621385),(1729,571992890495377449),(1730,990909025943101573),(1731,311992928795602618697852010540),(1732,8818012098225100103718),(1733,92368640942129),(1735,1013402285940154421),(1736,486445938588909615),(1737,1148555359436939457),(1738,14942159966418610733060),(1739,9298167887641705095221),(1740,495449290224042025),(1741,68726725247027),(1742,3837314620635906121735),(1743,9372085538152712339582),(1744,4685936918815998222391),(1745,1012666386752698995212672090118),(1746,1157565308946088000),(1747,1157565308945825846),(1748,1098999270056042644),(1749,69825901322327),(1750,29140078370836),(1751,56630687998025),(1752,140204713124041),(1754,486445939729899561),(1755,1099002567046570021),(1756,74962403890174455469899940),(1757,127554288156712),(1758,626471412655424642681423544480),(1760,139102919499972),(1761,8560158547195238596744),(1762,38085074315869460290248750),(1763,5192923323902410809864309283938368),(1764,1153058405079384104),(1765,54432134520902),(1768,75566940622994009411387555),(1769,1153061708379988143),(1770,140200551809203),(1772,9445881522749001294014),(1774,74357498236005667500908594),(1777,810740300024455220),(1779,92369916469353),(1781,46733271162933),(1782,1099005316161675397),(1783,69825901387870),(1784,981897982156275784),(1785,9150620954450769625161),(1786,53330676514864),(1787,633901773896676362158147502112),(1789,9408843893572164190248),(1790,4685936901221664596009),(1791,1098995419684708530),(1792,9335061429123894853728),(1793,9335151496717053370546),(1794,126457259827241),(1795,126457260343401),(1796,1035937878343753792),(1797,5192923331761572758883667984105556),(1798,1819550463839182909),(1803,1153061705292939440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598645 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7428f80fd1b71 0xfc516855f0296 0x181233ac31903be 0x1864222828d0cc2) (w 0x12aa302c485000e 0x157c3618141099a 0xf401d835f0c6e 0xf6c20089290646)) (q (w 0x506234846b0ace 0x137c3aa857f1c05 0x29c043811b0116 0x1b2c31f86371b46) (w 0x35840eb85310d86 0xb842af85570956 0x2dcc2cc8a7106be 0x371410740878fde))) (q (q (w 0x89c114811d027e 0x9f453540a783f6 0x37fc0fc8207044e 0x21c053875504e2) (w 0x12b43b6871b0b32 0x101c3f782fd060e 0x11942d681411462 0x174c05b846b08d2)) (q (w 0x192433a86f916e6 0x1864302846b0916 0x121400385a90b32 0x1a02043c445051a) (w 0xf401d86058c6a 0x100c494854707b6 0x9b421785ad05fe 0x18bc2fc83af091a)))) (q (q (q (w 0x1c2d480b70ba6 0x21c2228b73090a 0x369c08d8da28a8f 0x12ac29886cb09be) (w 0x19262d3835f0aae 0x14ac2ab8b3f02fd 0x172456285a70a3e 0x2a3c2a18d0a8cc3)) (q (w 0x1cf447485f5089e 0x1df43818599014e 0x1e142e48ac50b4e 0xc1c3248a710eae) (w 0x1984256835505fa 0x2dcc0a08a310ef6 0x111423484650b5a 0x174c2358785016e))) (q (q (w 0xa342458485000e 0x21c381854708c6 0x11942d68141080e 0x174c23580b708d2) (w 0x11142a3828d0916 0xeec36c408796e6 0x1e242e240a78782 0x13c053832d05fa)) (q (w 0x370417780d30dba 0x1c9c30c82ef0e72 0x111624280070e42 0x151e1e083bb1525) (w 0x37042a380f10659 0x1eec37c82ef009e 0x31ac3ad40f18c32 0x12340548b4e8a8f))))) (q (q (q (q (w 0x154c0008037006a 0x1024136814f059e 0x19dc33586590d16 0x158c1ec8cbb0c02) (w 0x9b430c827716e6 0x842000c4050a8e 0x12341d085cd16ce 0x19dc0d984290112)) (q (w 0x260442e83fb1432 0xf6465d880f0c02 0x16642b5856307a2 0xbbc6e0826d16e6) (w 0x9dc0788001080a 0x18640438445019e 0xa340698485000e 0x423586728003))) (q (q (w 0x1c043828d01a6 0x26c35a4001890a 0x9c2c384be8153 0x1ec01286b51596) (w 0x179454783bb00d6 0x1b8c027807f08ae 0x1c067859901a6 0x1dcc1778dc1090a)) (q (w 0x6043828d0002 0x121400384e30759 0x7fa000c001004b 0x1cc438f8d7310d6) (w 0x17245b98001016e 0x35dc05b85d30b5a 0x2334232846908d6 0x121400385a90c5e)))) (q (q (q (w 0x2472043c0010546 0x123a043c0870852 0x3642078c465085e 0x92c337814f8d7e) (w 0x29ec1d382af04b6 0x333424881dd1232 0x7fe3d980f10ba6 0x35e433b81cd0eb5)) (q (w 0x1c9c3d981ff08d2 0x40788b73010e 0x13c1da800c810f 0xf4420182fd065a) (w 0x10a41d08d071302 0x736177848f0922 0x6d20ffc2a30c5d 0x1dc0a681d10252))) (q (q (w 0x19412d824b162e 0x1cbc38f87a9013e 0x29c326833309f2 0x1b7433b866b009e) (w 0x2c5a032cb730e62 0x19dc157825b029e 0x1945a281dd1232 0x7fc2e48d7918c2)) (q (w 0xbbc6e081cd08d2 0x16642e980f1010e 0x424280070b52 0x114356406596e6) (w 0x406a8064810f 0x203c59e4001804a 0x7c443e4025912e 0x2438d80d3001a)))))) (q (q (q (q (q (w 0x7c40ac40658fee 0x1c241da8053001a 0x29e00480f501ee 0x12340a7c0bf0cfd) (w 0x29ea0e6c8cd075e 0x7fe248848f085e 0xc6a146c09b0d71 0x40c5b386bf1226)) (q (w 0x8b404881b1127e 0x2b2454181ff0cee 0x47a081cccd12b2 0x26c363411f817e) (w 0xabe067875b130e 0xb3e0848e0d013d 0x1d0c02689cf0211 0xeb64c387090dce))) (q (q (w 0x19dc04f8c0b162d 0xeb404e874d088b 0xe845b983a7076a 0x19dc53c82ce875b) (w 0xed436f86f1013a 0x3c41d680d9074e 0x12445b980010b32 0x261c3b942cf999a)) (q (w 0x2a606780d50152 0xeb612b8091127d 0x21140af81331421 0x1b43a584fb0a8f) (w 0x1b5c0f8804d0eaa 0x25cc0e686fd0dbe 0x23340698001090a 0x315c2c58d088b5b)))) (q (q (q (w 0x1cf435a842905f2 0x16b41d781cd091a 0x16b600088cd01aa 0x47e1d7811f0919) (w 0x424289730e75 0x233406a811f0eae 0x141c199411f8b5a 0x1fdc08184188b5b)) (q (w 0x25cc5b985d30e86 0x10a40b480a7090a 0x408f8491091e 0xbbc02985ac8207) (w 0x12441d0810302d3 0xeb411641038002 0x1ecc08182cf03fe 0x424883a102d2))) (q (q (w 0x1b42081c11f16e6 0x10a40a787431a0e 0x9f40c0802483ff 0x273c50882c116a6) (w 0x9b43dd804d03e2 0x5a435787b30dce 0x7fc24683a1014e 0x33c06980a912e6)) (q (w 0x2dcc00084850206 0x18640324025823e 0xe840b4875a80cb 0x408f8491004a) (w 0x408f8025055e 0x1340f88546804b 0x1b5c3aa40a989f6 0x2c5c04f410392e6))))) (q (q (q (q (w 0x41a0ffc677023f 0x2b9a083c3af1aee 0x54174422d8c32 0x8a2136c3270646) (w 0x32fc1368305194a 0x33f433586830d86 0xebc232846908d6 0x10fc65f8511055f)) (q (w 0x2dc2e983af0926 0x7ec232846916e6 0xbe416a42cf804a 0x27448b88eb0833) (w 0x1cf43818785021e 0x2dcc08345478b32 0x151c2cc8a9f0b92 0x11ac16784850206))) (q (q (w 0x94234846508c6 0x161408345ad8002 0x1d5443b810f043a 0x151c1d785ad0ff2) (w 0x166405b82cf0206 0x118c5b98001090a 0x94232846908d6 0x186411987f6820f)) (q (w 0x9b43418cfc859f 0x1716191835d0b5b 0x14c4249843f197d 0x14c46bb8cbe8b9b) (w 0x12b427d85a709aa 0xebc5b985d30ec6 0x2a7c2e282fd060a 0x11a45b980b70926)))) (q (q (q (w 0x41c01283af08ca 0x11ac3b645c58002 0x41e01281070b8a 0x17163bd87110d35) (w 0x191c31b83db080d 0x157c03986498082 0x5454f82af06be 0xc143d48323064e)) (q (w 0x409d80b70ba6 0x94083848b16e6 0xbf46ee464d83f6 0x12dc07a86608ce7) (w 0x19cc19182dd13b6 0x171425684fb0b4e 0x118c00085990c9a 0x7ec01281070916))) (q (q (w 0x19222e2c10701aa 0x1ea41918327002a 0x151a324cb73060a 0x12142e2810301aa) (w 0x41c23584630002 0x22c49f4547804a 0x1cc1af89ac8b8b 0xc143248323064e)) (q (w 0x2a406986f880e7 0x1e1415780730fde 0x409d80b70ba6 0x1fe4083848b16e6) (w 0x9423585470e36 0x1ce08380d503f6 0x1cc08180d50f09 0x11ac00084850a8e))))))) (q (q (q (q (q (q (w 0x1cca039c107004a 0x41c06780010ba6 0x1db408380d500e6 0x1ce039802508d6) (w 0x173406d80a70d5d 0x29e5b985d3045a 0x10a45478d1d1301 0x37041988493071e)) (q (w 0x14c0b482ef0742 0x1664053877310a6 0x119423484630276 0x29e000802500e6) (w 0x37041e083bb151d 0x34c0b482ef0dc6 0x405380650ee6 0x196039802508d6))) (q (q (w 0xa0c13f81830cdd 0x10fc155820f067e 0x2a7c0fd88d904ae 0x11942348b730926) (w 0x27a053c065004a 0x3ba081c67714ae 0xa0c13f81830f66 0xaac10781690116)) (q (w 0x23641d68257127e 0x2dcc00080a70742 0x3540fd806500e6 0x35e40ff40a780ca) (w 0x1d0c43681090346 0x2dcc05b87b30e12 0x27406c8986820f 0x11120ffc74d0de2)))) (q (q (q (w 0x31840ff822d9af2 0x2dcc0008599020e 0x1cc012846508d2 0x35405380650b92) (w 0xa344c3406580ca 0x35411640a781b6 0x1fe43dd80a70f0a 0x11ac5b9800100ca)) (q (w 0x1cc012846508d2 0x41e167875680cb 0x1d6a0ffc0170209 0x30a157c07300ca) (w 0x5c4e280570852 0x8dc108820f0112 0xcfc43c864b03fa 0x1c046308d7903b2))) (q (q (w 0x95c15581a70eca 0x17245b9859911b2 0x41c2328469055e 0x15e000802500ca) (w 0x1cec50c858b18ad 0x15c3ad86c705e2 0x1cc000810701aa 0x11ac032876d00ca)) (q (w 0x3c41164025804a 0x141c460405796e6 0x1ce271802480cb 0x30e30c87f70001) (w 0x406184ef1125 0xcc2061c02509c2 0xbbc029816919f2 0x1384116c6b3020f))))) (q (q (q (q (w 0xbbc16b8330846f 0x1b9a157cb0d00a6 0x138415780a91262 0x8dc01284ef0002) (w 0x138400084ef1126 0x13bc3dd42cf804a 0x30c167846b014e 0x1dca053c0250002)) (q (w 0x1c0c27084ef055e 0x1cc053877b0187 0x40a053c0250002 0x1774234846506aa) (w 0xcc46e0838f0922 0x5a41778c0b0742 0x1d2c3f386b300a6 0x9427080010ec6))) (q (q (w 0x15a081c0a716e6 0x13bc1d380578f66 0x12441d08169004a 0x1d6a167c001014e) (w 0xe840b482cf09de 0xb3e01280010922 0x15e01284ef00ad 0xabe4fe80f5055d)) (q (w 0xabc27780570eb5 0x138400082cf08d2 0x1d0a02bc0a7004a 0x15c08140a789de) (w 0x3ec487405780e6 0x43c01286b300ca 0x13bc35640658002 0x43c0328b0d13fa)))) (q (q (q (w 0x15c01284e10002 0x1384116800080af 0x2a43734065804a 0x30c06984ef0e12) (w 0x13840008065055e 0x15c06a8057004a 0x1dec27487728003 0x15e00582d8804b)) (q (w 0x1963f784e90f75 0x17da039c0e30e41 0x30e18280a9824a 0x1cb43d780010ec2) (w 0x40e21b80010fb6 0x200c16e83d1183d 0x12841d084630646 0xc1422980e9094e))) (q (q (w 0x32e5e880ca845b 0x155c6f8851f107d 0x109c25383a117da 0x8b43dd853301d2) (w 0x32c22984370b32 0x170c0eb84b4845b 0x27440be80af0242 0x8fc54740af8de6)) (q (w 0x218c3ac8529047a 0x48622985991842 0x1e14167cb6300d9 0x8b43b984530242) (w 0x2fb444a85dc845b 0x114c0748427094e 0x40c116877b096b 0xc144f88756845b)))))) (q (q (q (q (q (w 0x1c843bd87730a66 0x411686251086 0x1b62116c103086e 0x1d64294823d047e) (w 0x114c2cc8c2110c6 0x151c16787388a8f 0x22ba167c2a308a6 0x17244318d7b048e)) (q (w 0x2fb46cf454783ba 0x166464684a71af6 0x17363aa8d8f08a6 0x33042fbc181152d) (w 0xe340ce8a3d17fa 0x7742a385cd0a66 0xb3c22985990ba6 0x11c42fb42cf96e6))) (q (q (w 0x67451e8bfd1982 0x151c3dd853302fa 0x2dcc167872703ba 0x114c21b85990ba6) (w 0x294a0bec22d0206 0x374646419d8a62 0x20e459183dd1a06 0x40c0be8453013a)) (q (w 0xb3e29989be82fb 0x307a2a3c3050e72 0x147c16e84b70b0e 0x17362cc8db50646) (w 0x39c24f84631025 0x17341d083b30df2 0x2e322e6c30508a6 0xb3c2e645f78136)))) (q (q (q (w 0x185c21b83050a8e 0xac403a814a859f 0x1a8c0c6818b076e 0xd6c621866b0d7e) (w 0x7746608a3d17fa 0x1e1c3d987bb0a66 0x5f430b82cf0e4e 0x142c21b80010ba6)) (q (w 0x1d611681030b52 0xac41d080cf17b1 0x218c28f82471b6a 0x114c2cc8c210c2e) (w 0x17fc553417d83ba 0x7745fe82570552 0x5f43f7859908a6 0x12ec013811882fb))) (q (q (w 0x340c294837900ba 0x1bbc23e84790bba 0x5f41d083b3093e 0x16a4285874b01ba) (w 0x8b439787b108a6 0x1760818075086e 0x27459182f91925 0x1d4388845300ba)) (q (w 0x114c0f7405d8206 0x1d602e80010e5a 0x15742388def1615 0x1e6a081c533024e) (w 0x341c36741278ad2 0xe64040417d8002 0x13c07283bb065a 0x40c0e581df0dda))))) (q (q (q (q (w 0x1de4421829d0e92 0x1f743c985990ba6 0xeec00e41038002 0x344376806b009e) (w 0x763a488d9019e 0x162c2c388d107e5 0x743b08a19024a 0x17942f4810303ba)) (q (w 0x1664177817d1c02 0x1c03a84e300ba 0x32c090401d8002 0x1e142138a928197) (w 0x9dc63580ae8207 0x155c1d0849d08c6 0x14a406581030a66 0x138c2cc85ed0a3e))) (q (q (w 0x31d42c182ef1b82 0x189403f40af88a6 0x35ea03fc453015e 0x7a412381dd115e) (w 0x160c17784e30b32 0x7403f845318ea 0x29a2057c05d00ea 0x147c25f85f5032e)) (q (w 0x16641058413147a 0x1b42081c1dd05de 0x114c090cd0717b6 0x160c5a4810302fb) (w 0x1fc2298c750b0e 0x1d400e80af0c2e 0x341c16c401d80ba 0x114c63a871100eb)))) (q (q (q (w 0x7400087db00ba 0x1765438a30803b 0x1fe03b8b090981 0x2be00088431b8d) (w 0x1c6c6de83370591 0x114c065878501d2 0x44218599015e 0x1de45cd87e4815f)) (q (w 0x1c6c3b841038e1e 0x2bc08180cb0f0a 0xc92057c0011086 0x1ebc18281038756) (w 0x3441d0804102d2 0x191c340809f0abe 0x18d426081d90316 0x83c045807f0c6e))) (q (q (w 0x4ec12b83ad127e 0x1ea40fd87dd16e6 0x41a020c001016e 0xbe4367409f8a0e) (w 0x4020876083b3 0x1ea412b8a0e8083 0x1d8409d81fb1502 0x2bc0008b730082)) (q (w 0x340c5914041803a 0x218c30b823d047e 0x308429584530b32 0x2c8c17c86b883d3) (w 0x7be12b893f0112 0x8f411f809b0145 0x1664431861703d2 0x3084295852908a6)))))))) (q (q (q (q (q (q (q (w 0x1db20f4c2a30147 0x2bc02081e903de 0x10600e8237003a 0x1eba057c5330d4d) (w 0x74000809f1a32 0x1c243b841e98082 0x7404f8d190ee6 0x7a60f4804103df)) (q (w 0x27c5fa8d190eb5 0x10600e81e90082 0x263470081d907f9 0xa1435341e98b32) (w 0x162c0f487e50a66 0x874084857f0b0a 0x2743d787790ec2 0x1d2404f810f12e6))) (q (q (w 0x8dc02085990e1e 0x156a084c001003a 0x2dc42180cb10ee 0x10408481ef0002) (w 0x316a0f4c01d046e 0x21dc3aa8b9f021e 0x316c41c41ef8b32 0x34643a1886d021e)) (q (w 0x7a415180a303de 0x1042cc80b7013e 0x740848453046e 0x1dec31284b48083) (w 0x27e02080010fb6 0x28c3f78bf50ec5 0x27c15180010fb6 0x162c611409f8082)))) (q (q (q (w 0x27c3a5810f1072 0x1043ed8453003a 0x7c44af401d8002 0x17242d38c40813f) (w 0x83c13f82968213 0x7ec12b87150116 0x45b887dd1a2e 0x2146d281dd0ec2)) (q (w 0x1cb43a48007003a 0x439684f50002 0x37fc5a1821683d3 0x1b3a0f7c2710b32) (w 0x1de41388217022e 0x27400087af03d2 0x8b600087af03d2 0x28941fe811705b1))) (q (q (w 0x2b142408cdf1a06 0x12b42cc88e9131a 0x43d781e90e1e 0x8de00e85a70b92) (w 0x14c45e68ac51a75 0x147c294852b0ab2 0x17242d382370bea 0x16a42cc862f03ba)) (q (w 0xa8c003870f003a 0x1ebc39684f5045a 0x76425f42378002 0x26342db817f0226) (w 0x18bc2d38543179a 0x115c70085e50bc2 0x12b42d48599046e 0x7a4003870f003a))))) (q (q (q (q (w 0x43d7822d0546 0x43d781e9013a 0x13ec58686ce83d3 0x7a600e800103d2) (w 0x40428da50195 0xbe435a40cb803a 0x114c04e81ef1646 0x12fa065c1e90196)) (q (w 0x28c04241ef85f2 0xb52000c01d0002 0x27459182f914f2 0x222c4d240858b32) (w 0x45c0f740a385f2 0xa8c042800083df 0xb0a000c1e90196 0x2fb41e4826b009a))) (q (q (w 0x1a042c4a71b7a 0x21ec003c33d0bca 0x12b42cc82ef096e 0x400e84f9055e) (w 0x12dc0be80068197 0xabc256859905de 0x82c000801d09f2 0x18f433840018196)) (q (w 0x1ce4142871e800f 0x32e1d78a9e803b 0x340c1fa417d8f66 0x8b646483e883d3) (w 0x176211bc1dd1be9 0x4746b1423d98b2 0x18e421a8698847f 0x2b44107429796e6)))) (q (q (q (w 0x112c24f42c383f6 0x17dc1fa42cf88f2 0x11f4442432587ee 0x2c2c1bf8dca866f) (w 0xb8e17183ea867b 0xf220dfc1bf1419 0x31d41d6c3450696 0x1f1c1ee83eb889a)) (q (w 0x104e05b87d487e7 0x1284070849d07e6 0x2d7c3af43f3889a 0x2d8443487770dd6) (w 0xa1415644b5875a 0x1d743ba86e90f96 0x2c145b0857d07d6 0x12d405583ad1682))) (q (q (w 0xfcc2c785f1048e 0x127406785cb0696 0x113425080e101c6 0x37dc46c8874875b) (w 0x43ba86e903c2 0xfae22685cb016e 0x91c3bb899d0dd5 0xeb41f585cb0be2)) (q (w 0x128407080cf01c6 0x1dda1d6c597089a 0x1eaa1f5c7750002 0x2dc3a343f389de) (w 0x21c2295c745096b 0x1e32055c7d50156 0xeb22a3c001016e 0x1844301455b88f2)))))) (q (q (q (q (q (w 0xbf42988a228b9b 0x2b8c05b8c2a8bbb 0x17960ef884c8bc3 0x2a922fbc56f1065) (w 0x181a308c25f04ce 0x12ea31bc46d0a72 0x350a323c2ef0a0e 0x148c66c464b89ca)) (q (w 0x198603b82a88c9b 0x17cc2fa85c90c5d 0xfec20e845c8be7 0x32317c5a107ee) (w 0x1b9a335c04f0092 0x21e052866b010e 0x5c60b8817703e9 0xdb2335c263105d))) (q (q (w 0x2bb22bbc5770b16 0x10a44d3467181a6 0x28c5138217097e 0x28e2d0811705f2) (w 0x6cc62c84110809 0x28044048d550a72 0x19ce10082268823 0x30dc33b84c70cda)) (q (w 0x16ec2088471081e 0x8ea208c52306c6 0x2ce4048cc70166 0x19fe3af80b70eb9) (w 0xfac345c0030eed 0x1a9e1d986748d47 0x149e33786c10a4d 0x316235ec46b00d9)))) (q (q (q (w 0x94c2ed86c18b7a 0x16fc36046c38882 0xf6423788028d83 0x1c0602386ce8daf) (w 0x1cce05b80010f7d 0x2242c38a470429 0x10a428f8b491302 0xbbc2ce85db0bb2)) (q (w 0x1d1c000852a8eb3 0x12e4176852e8edf 0x212c2c884bd05db 0x1e1e07d80f502de) (w 0x3e40b785951ab5 0x1e1a3cdc17b01ea 0x1340fb47878a06 0x3d40b7815b1ace))) (q (q (w 0x7de282817501ee 0x13dc4b047b38986 0x3d40b785d30b22 0x27ac4ea47d381f6) (w 0x2f823f3c17501ee 0x165410e879b016e 0x1e6e38680f501f2 0x1a523d9c7b30e2d)) (q (w 0x8cc14287b31a4e 0x243cd86d10d6a 0x349c36847b38e2e 0x1e6e00487170f36) (w 0x1fce2d186150a91 0x1fde18289ef099d 0x3164402843d0bad 0x200c4938465007a))))) (q (q (q (q (w 0x14d42b085670e1e 0x328c26784cd0c36 0x1e1c35683050fee 0xa0c13f87f30e32) (w 0x494273879b04fa 0x130c389870502ea 0x1c5c3d986b90e1a 0x1bea3c3c0090d6a)) (q (w 0x1c5c261878703ee 0x5520fbc0090d8e 0x1c6427b89d51096 0x7dc38885a50fa6) (w 0x5d407d80f70e2e 0x1c642a3879082ab 0x3dc09841f78012 0xe644cf413181f6))) (q (q (w 0x37461983cf0696 0x18ec29884630e1e 0x3ec07b8a5f1012 0x1b1c150828502f6) (w 0x1c3409885a70e36 0x1ad40bd817503ee 0x32098c0090e22 0x18ac35384a5077a)) (q (w 0x138400484fb0d2a 0x17e400486ad0ade 0x127c2148b6883ef 0x3740fb84df071e) (w 0x2024231846b0e1e 0x1c642d480fb01ee 0x7de00486b50a8e 0x1b1c11281a518b1)))) (q (q (q (w 0x16f4309827d0552 0x176c2ef85650b72 0x151c38c87051586 0x1c4400486b90b4e) (w 0xf642078402834b 0xe661ae869e8543 0x19dc57084fb0df5 0x9b21e7c7130e0a)) (q (w 0xaa41e788d50aaa 0x1a64341800304be 0xbf415087050732 0x1c4435c85a709be) (w 0x1c6427080f701f6 0x1a7e38980090a8e 0x1e1e004827f0d8d 0x1c142048489193d))) (q (q (w 0xf3c158837b0e26 0xa841cc869f0f0e 0x137c17e8395034a 0x3ec07b86b90b4e) (w 0x151c38c825f0e22 0x6961bd84e10012 0x7dc244c2850d8d 0x4c43568711034a)) (q (w 0x2ca0d2c0090d6a 0x61c1b183cf0402 0x11c423782ab1226 0x21841428be90bb2) (w 0x1c6c36385bb1166 0x69418984df0b4e 0x1c342a3871904be 0x1c4c38280fb01ee))))))) (q (q (q (q (q (q (w 0x4c400487110d6a 0x6962e78dd08167 0x147c25f8d0305ea 0x167434a81dd0ab2) (w 0x3ec07a800909f6 0x1344298854309c2 0x1c6c2448a5e83ef 0xc38c878d03ee)) (q (w 0x2cc298870d0a8e 0x2435a813109c2 0x27f43c640b38e22 0x3d4004870d0006) (w 0x7de4498de68263 0x1c4409884e10632 0x15943ac40b38166 0x27436883cf8422))) (q (q (w 0x97c5c780090112 0x3d427080030f1a 0x2435a85470e32 0x3ec07a88c08913) (w 0x13ac6dd44d18912 0x134438580030d3f 0x122624483190166 0x1a0413683af193d)) (q (w 0x326c20183890cce 0x158c2dd85bd0732 0x1c142ec85df0ac2 0x13a400183050e26) (w 0x134600485470e32 0x121c2318bef0e1d 0x159c2ed84030852 0xc8c1d084c90ac2)))) (q (q (q (w 0x134428f84bf05ba 0x167407d80f504be 0x1c6427480030f1a 0x153c18280090a8e) (w 0x147c25f82dd0646 0x3ec07a859d09a2 0xc3c6825f060a 0x1ab42a3871909d2)) (q (w 0x1ad40aa80b30912 0x3e461140b38012 0x2304384415581ea 0x3d427084e90913) (w 0x243c844d181f6 0x1384274869e8eb3 0x2405987908f0f 0x23c1eb83e88167))) (q (q (w 0x1ece044897a8f37 0x4943e9c5050df5 0x178a3fbc1fb0452 0x10242b183db0bfe) (w 0x1ab41828a31137e 0x49409486fb130e 0x89c11487b30f52 0x1fdc3d080410e32)) (q (w 0xa8c38987050012 0x36c3ac81fb0986 0x32020c4e10166 0xc140f880391396) (w 0x1bec449815b1b86 0x242688229024a 0x2cc0bd80f701ea 0x11ac036848889a3))))) (q (q (q (q (w 0x22745d8871b0e1e 0x10426887170b26 0x2cc0fd80fb01ea 0xbb459d40418eb2) (w 0x1c242c885030b66 0x3d40b78407060a 0x1c2c1e980b701f6 0xa036c7590082)) (q (w 0x1b438b42ed8f0e 0x1d64020870b05da 0x1b61d788f08083 0xd4a244c4e10d3d) (w 0x129422584510772 0x11444fc44d18942 0x134423d847706a6 0x10436344d18c3e))) (q (q (w 0x141c44940418012 0x25241f445e38df6 0x1c2c17687908d3f 0x10437e8c2305db) (w 0x1e1e00480f901ea 0x1bf4138859b082d 0x22746a5871a8f67 0x1e1c38b8595082e)) (q (w 0x10437e8c230e16 0x2cc0ba80f501f2 0x3e650087188083 0x10438683090811) (w 0x105c2348790882f 0x1f4a20bc0090082 0x2cc5d884e113e2 0x105c387853d0602)))) (q (q (q (w 0x2c9435c47878082 0x1c3c11980090f0e 0x26e43844787882e 0x1c3c05986270f0e) (w 0x15843004787882e 0x4944f884cb0706 0x10411985e30a7a 0x1e1c3d084890e12)) (q (w 0x134417642338012 0x3a438482330d72 0x1e8405984170e1e 0x2ce2119c0090f0e) (w 0x187c386829b08fe 0xc0405984170e1e 0x243c387a109d2 0x3e2119c0410466))) (q (q (w 0x1e44004854708e2 0x1e84119871b0a7a 0x10602080090f0e 0x14bc07d80f51355) (w 0xa8c05940f98972 0x275443f83128467 0x3e2176c0f70fce 0x3e607d80f502de)) (q (w 0x242a382ed0e2d 0xbb463e871885db 0xebc18c80410e22 0x78a180c0090f22) (w 0x28243884007800e 0x340c25f41e38082 0x105e2ab85430a3e 0x6961a583450349)))))) (q (q (q (q (q (w 0x3ec07a8531082d 0x5044f140f58b3a 0x101c01e803b07b6 0x3d426f82fd064e) (w 0x1c4427d8695034a 0x3ec07b80090082 0x13841d787130e0a 0x1d64180859d01f2)) (q (w 0x105e02086cc8283 0x50600481410b4e 0x122638d846b0f21 0x50618080090282) (w 0xc0600484890601 0xbb438b829b0fe5 0xbb60ba870d0002 0xc02244c28915b1))) (q (q (w 0x1c0c18c814105da 0xc3c841418466 0x1c2c00487a109de 0x16d20a0c1e30282) (w 0x169426d84d7183a 0x2cc020871109fa 0x5d60ba80fb01ee 0xbb6265830d0991)) (q (w 0x10cc34a84f10261 0x5bc05980410e22 0x1e840a0870902f6 0x50438481750012) (w 0x50631388508263 0x1c0a0b7c009082d 0x5d610582330f66 0x128207cc4e101f1)))) (q (q (q (w 0x167c07c417b8896 0xc0aa878c8467 0x1e4400481750466 0x111c34f41758012) (w 0xa144978be88467 0x104436343018b76 0x1c4c38285db0bb2 0x151c38c871b0b76)) (q (w 0x99400481e30f42 0x151c38c81750da2 0x5d600481e30f42 0x3d62ce81a501e9) (w 0x696228844b06a5 0xc3630f80e317b1 0x129207cc59d01f1 0x187c18681a508f6))) (q (q (w 0xe3c63c41a581c6 0x137a186c0fb01ee 0xe84186831301ea 0x10438885a7034a) (w 0x3dc07c80e309a2 0x151c098870f01f6 0x2cc00481e30f42 0x13bc0fb404182ea)) (q (w 0x104385800309c2 0x1e4400481e30f42 0x13843b340098012 0x2ce29085d68083) (w 0x136c26a81c10a95 0x3de34682ec81eb 0x3d207cc4e718d5 0x167c02040f589ee))))) (q (q (q (q (w 0x3ee15a86948083 0x183c16489c90589 0x22413283ce8263 0x281a0bac78d115a) (w 0xc0ba41a58112 0xd2457182d909e2 0x5d6004834f0686 0x174c28185910ecd)) (q (w 0x2416a834305b6 0x1adc2818be283c7 0x82c16a82db03c6 0x1ada0f1c0090276) (w 0x78c3d0854702ea 0xd3c1a1834915c6 0xd241a78df10012 0xf2a0bac0090686))) (q (q (w 0x78e195833100a2 0x37c416b82d511d9 0xd0c1a481750d2a 0x27a0bac009069e) (w 0x2fec0f1409f8536 0x37c428482d705aa 0x241a18349069e 0x1d9a0f1c1750da2)) (q (w 0x104001878d0b42 0xb6c16a81750da2 0x78c3d08ae30a8e 0x241a18349069e) (w 0xd0c1a48df10a0e 0x2862020c009069e 0x1e340f1c2d905aa 0x2b8c0ba86d10006)))) (q (q (q (w 0x241a783430692 0x1b342d28afe82eb 0x138427884e70e4a 0xb6c020869502ea) (w 0xd0c1a482d7069e 0x3ec36640418012 0x2416a84e509e6 0x14143b340fb8082)) (q (w 0x28643c6417585b6 0xb5416c80fb0006 0xd3c1a1834915c6 0x26dc36840fb8012) (w 0x2b8c05b86b701f6 0x241a783430692 0x169427f898a83ef 0xc3660f8cde85db))) (q (q (w 0x241a182d502e9 0x5d60fb878d0b26 0x1ae42d1861513a5 0x5d417686cd0d7a) (w 0xd2457181f70f1a 0x104004834f0686 0xb541a78175061a 0x2416c83430692)) (q (w 0x1ae20bac1f70f1a 0x1adc1328b251166 0xb541fa8c1f0852 0x3ec368800905b2) (w 0xbb60fb878d0b26 0x1af436685a501e9 0x2b8c16b82db0d72 0xd0c1a482ed19be))))))))) (q (q (q (q (q (q (q (q (w 0x3d60208009069e 0xb542e9859312f1 0x7dc3c682ed05b2 0xbb6004834f0686) (w 0x37543f981770411 0x17245f1858d09ee 0x3d42d182ed0d6e 0x7dc3c6859302ea)) (q (w 0xb6416a82db01f6 0x6ac66340f58012 0x3ee2678bd71afe 0x5d61d784650919) (w 0xc3c682d91819 0x3d43d0804109de 0xd3c1a1834915c6 0x229a0fbc00905aa))) (q (q (w 0x286436881f70852 0xc3c682d905aa 0x2b8c2a386b709de 0x241a783430692) (w 0x7de02080f50f42 0x147c2ce8137097d 0xb5416d82650bbe 0x1adc27780030f1a)) (q (w 0xd0c1a48ae30a8e 0x3d43d08009069e 0x4de0fb85650082 0xb5409b8a190da1) (w 0x13bc001878d05b2 0x2b8c07a87a10082 0x241a783430692 0x7ce2d081f2826f)))) (q (q (q (w 0x1e3409b8429190d 0x1e8402084ef0006 0xd0c1a48ae301ea 0x2416a82d9069e) (w 0x17540f986d11796 0x7dc2b281370852 0x13bc35b80030f1a 0x10407a87a10a8e)) (q (w 0xd241a182d915c6 0x106004834f05aa 0x101a07ac0e9108d 0x185c1d641378ac6) (w 0x464010832e83e7 0x1d9c25b819b06d6 0x316413385d883ef 0x26c1fd42098cde))) (q (q (w 0xbb604c879085b7 0x1e42186c0450f21 0x25444d432b808e 0x35c4cc432f970e) (w 0xf4c52c88008687 0x28c43dd4353816e 0x278a1e5c7ef0c8e 0xebc290848d0bf6)) (q (w 0x1e9c3fc89fd0f76 0xc145c787ba879f 0x1fbc2118a73099a 0x1e9c3fc8739079e) (w 0x3f42ed85630ac2 0xf2a1e7c5df0316 0x147c07e85db0ac6 0x24404583cf0bbe))))) (q (q (q (q (w 0x256c1058cf50112 0x9941298d0d0f96 0x167455143cb8882 0x24404583cf0796) (w 0x33d407e851f0112 0x94c3e5895b0bbe 0x82c2208d0d04ca 0x2dc21c88008797)) (q (w 0x105e08b86b8879f 0x1d52211c4b30b65 0x43c3aa4417882e 0x13462d28c5c8867) (w 0x144a26ac57d1405 0x255227fc12509ce 0x65c2f74513805e 0xfec04d81190962))) (q (q (w 0x15e42be85b50966 0x65e2c98b2b0c46 0x11042a3c26512b5 0x82c0cb880101fa) (w 0x4640c78c68832f 0x189c07489d314ba 0x4640cb87e48233 0x95c48c41198416)) (q (w 0x8405280cf0f0a 0x1ce408c86b90136 0x63e12c88ba8233 0x26c0108a430a25) (w 0x152e0ee8c10832f 0x2e2a08cc1190ffd 0x175606e86b90136 0x1ae22f1c5051315)))) (q (q (q (w 0xbc35c45ef8042 0x262c2be828d07f6 0x4643ff85050b26 0x4662348408805f) (w 0xbe3e5802f082d 0x3f4289842912b5 0x6340c382b0851b 0x144e128823e882f)) (q (w 0x1a3613385230bbd 0x200407e818f0865 0xbc3e587d90002 0x246439c44338eda) (w 0x6660cc89fa8d2b 0x200412f84330d29 0xbc3e587d90002 0x3542ea87e48867))) (q (q (w 0x3242219c7cb0866 0x17543e546958056 0x1b366c382268bab 0x1f944b983cb0ea9) (w 0x1f6400088010baa 0x10cc3c2802f0f96 0x1c0e0698c768bab 0x440083cb10ed)) (q (w 0xf2e01787cb0fb2 0x7ec45d866b0d99 0x10cc07e87f90eda 0x440085d50e72) (w 0x175601787cb0fb2 0x1f6400080a31001 0x1f2c2ea87550d72 0x28e3f283cb005e)))))) (q (q (q (q (q (w 0x28c43b85ef1951 0xa32051c4330f0a 0x440086b904ca 0x1f2c01780a30fb2) (w 0x1a6414b8ade805f 0xa3609f82288147 0x340a1e5c25f17bd 0xb6a219c59d1b52)) (q (w 0xefc47342db85e2 0x17561798d130666 0x2eaa2f7c27117f1 0x2c6c3e5470584be) (w 0x2c6c3f147098f7e 0x12bc40047119836 0x1c2638487110fca 0x2c72388ca090fd9))) (q (q (w 0x126650283fb0932 0x1c4e257809b0d6d 0x126422583491a05 0x262c2be83f907f6) (w 0x1c4c38c85050b6a 0x304c39b471b895e 0xf8438482850e36 0x12bc3b584af090a)) (q (w 0x65c62d84988e13 0x1d4c4398c5303c6 0x12bc38c83e10e12 0x1c4c16a83fa832f) (w 0x3a42d88a5d0afa 0x1c640cb87831062 0x1b420cbc485095e 0xda42e341e3803e)))) (q (q (q (w 0x2ef216ac41b0722 0x1a44414449985ea 0x1a4606e862108a6 0x1c261e183bd0b8d) (w 0x2c94389cbbb0ea9 0x1c6e4f2874b0e76 0x1d543a3879513e5 0x1d2c38d873d113a)) (q (w 0x1c742c8873b13ca 0x14aa38dc503174a 0x14aa392c753032e 0x1c92348c7530d22) (w 0x1d2a38dc5910e36 0x1d5414289e517ae 0x1cf42c8873b18da 0x1a46348871b1762))) (q (q (w 0x1c4a38dc0a1130d 0x1d4c313873d0c36 0x1a4639d86910c42 0x1a463488a090e95) (w 0xf2a389c9d90c15 0x306c3a947259b16 0x1e1e34887488eb3 0x1d4a07bc0f70cd1)) (q (w 0x188c4dc44b5896a 0x320a3cac7430ea6 0x1e5439e874309a2 0x1d243ac875508d6) (w 0x12d43a28753095e 0x13dc4c544b58e8e 0x1d5435e874b0b4a 0x1d4c29584b50eb2))))) (q (q (q (q (w 0x12f225ac7870e8e 0x134608884b91a92 0x1d14295c09b0da1 0x90621282408eb3) (w 0x1d42212c201047d 0x11ec2e347958d22 0x1d2220dc41b08a2 0x2cb43a847958f2a)) (q (w 0x1f4e3ce8c728f4f 0x1d543a38a09096a 0x157a3d3c7510f4e 0x1e1a3f3c4f303ae) (w 0x1cf23c3c7510f4e 0xbcc68047a79202 0x1fde3b7845a8fe7 0x1c6a3fdc1e10795))) (q (q (w 0x29c6f180530baa 0x1fdc24b84e10ede 0x171c1dc80a6892f 0x1c6e24b83690896) (w 0x1dbc3fbc36908b9 0xd2c1e348058e36 0x1c6e38d8369100a 0xbbc2ce84ad0ecd)) (q (w 0x1dbc1b4880589c2 0x125e41d84970e36 0xda42e383b908b9 0x1d64456471b8ede) (w 0x1c6e1f0871b07ba 0x1d1440fc0030e8d 0x1c6e24b871b104f 0x8a2414caeb078d)))) (q (q (q (w 0x20be2b583d7047e 0xda42e3844b104d 0x237c3534833892e 0xfc0a4811b095a) (w 0x20fe2d4871d03be 0xc3a28b0d0691 0x20fc37e84fb0e8e 0xe4c1c783bd0dbe)) (q (w 0x1c6c3a184971066 0x1dbc1b4871b1052 0xb7e16f83ec8e37 0x112c2e3829b17d5) (w 0xc3a28369092a 0x125639e84970e8e 0x184c178856f07f5 0x3340e386d10eb2))) (q (q (w 0x10741e380cf0536 0x2bac249841f0842 0x1cf424a874908ba 0xda416a84290742) (w 0x1d1c00187450e36 0x24020e3c76f092e 0x71c16ac4290742 0x1c243fd86de85e3)) (q (w 0xbc43a4844b083f 0xc3a2876f0ea6 0x71e0e384970e8e 0x14842ae81d3198d) (w 0x1e7412986df13a2 0x18243a4844b0e12 0x16ec4598907031a 0xc3a281c70eaa))))))) (q (q (q (q (q (q (w 0x125c38d874b0e8e 0x1d3439f876f0ea6 0x1e540e3c4290742 0x71c3c3873d05aa) (w 0x74e2208748838f 0x177c24985550561 0x35416ac44104be 0x12d43b7875085e3)) (q (w 0xed44a644218ba6 0x78e0f1832c88bb 0x128224ac04905b1 0x296a24bc4a5038e) (w 0x26c6c245558136 0x28042a7848c8c13 0x1c6e06984908e13 0xc9a3acc4510b8d))) (q (q (w 0x173c52641038206 0x29dc0e288dc8f2b 0x1d620e2c5c90c1a 0x27c31447598896) (w 0xa141a6409f9862 0xa1429985cc869b 0x12b427d810a8b9b 0xa41b882fa8217)) (q (w 0x177c584864c8053 0x9940fd893f0116 0xcf61be833c85f7 0xdc61ec83db142d) (w 0xdf649685650cd5 0x2bd2314cc2706f1 0x1e2a414c313072a 0x17d2419c7a30002)))) (q (q (q (w 0x44c296483f88ae 0x2dc395452d8b3e 0x44c6ae48438e52 0xef403e48458b3e) (w 0x264c3eb407d80d6 0x1eda423c7bd0e8e 0x10de21b873509e6 0x1f1c3a889930ff9)) (q (w 0x104e20987c6909b 0x9642dd881b161d 0x1c9639286dc9037 0x1b621a4c09b0691) (w 0xf2a429c44b08a2 0x374167485d83b6 0x12dc1b9876690bf 0x21e23b3c2ef064a))) (q (q (w 0xaac2ef81a706b6 0x69e5608ac30562 0xce01a803312d9 0x38c13886251a09) (w 0x7d40dd899e806b 0x159445a41bb82e2 0x85c08b804083eb 0x21b62b585fa90cf)) (q (w 0x21ce54084c1044e 0x130448382e10f31 0x14fc4f6866d0732 0xaa40c385d88f33) (w 0xf643cc487584ba 0xa242ff8d3f1006 0x144418287a900ba 0xd6c631479996e6))))) (q (q (q (q (w 0x2aa43bc399120e 0x114c4e140ab8b1e 0x21fe27d8b0c90f7 0x2f32441c61f1709) (w 0x11dc0f9488588fe 0x221e004890e83e7 0x23e2445c0091991 0x188440c48938b2e)) (q (w 0xabe28382ae9033 0x65a0f7c59f03dd 0x166441f41978b26 0xa762d0829c907f) (w 0x3712287c50f0a4d 0xabc083452784ae 0x2be27280ae820f 0x46244ac4eb13e1))) (q (q (w 0x2f043cb411985fe 0x225e2728d188f2f 0xb8a192c59d0649 0x12c2ea42e3812e) (w 0x149627985248bab 0x69a168c2d1105d 0x4ec35341a79556 0x19d627986748d4f)) (q (w 0x20be3dc84e90fd9 0x226e3ad84e90ec5 0x138405b85d50081 0x13c439b45d58006) (w 0x17546f18d0d114f 0x2f922eac003016e 0x2c7c02048bd80a6 0x234a2eac5d51183)))) (q (q (q (w 0x96416e83e50daa 0x175606e85d487cb 0x160449281b709ad 0x8c0b045818b4e) (w 0x230e27787b88dab 0x343405388f70569 0x111c35985a9086e 0x175405b83d31186)) (q (w 0x2c02045d58006 0x346c691856c9193 0xad4087899691a3 0x22ea46fc4ad0b3e) (w 0x239e13181510316 0x82619f85bb0411 0x176a133c26702a1 0x35d2475c5bd081e))) (q (q (w 0x17543bb48ed8752 0x51247bc7810eea 0x26464848f9957e 0x13e417984bc921f) (w 0x8c41178226922f 0x8c604c8216845f 0x176c2dd8b250f75 0x1ec45dd875a924b)) (q (w 0x18843b987b91412 0x165458d87bb0c4e 0x111c49249298e86 0xa143b982c5048e) (w 0x3742dd860304fa 0x1eac05b87b90a66 0x1d6c2d28c530f62 0x1eec49485b10f5a)))))) (q (q (q (q (q (w 0x24963a185951636 0x24a622584511be1 0x24be05b80010f81 0x2ca1c1c3830f69) (w 0x2ec45940b386ba 0xdfc50040b98172 0x13c63747b58702 0x1cdc00087289263)) (q (w 0x6ac0d984ce929b 0x5ee23c817a899f 0x255625083690949 0x1d4a4acc9e50fd9) (w 0x1dac5fd895b97ea 0x50418587831002 0x2e9439b41418e6e 0x2ab444b87ec8617))) (q (q (w 0x186c40085910e6e 0x5043dc87d70616 0x76c51c87108283 0x2ca435b430b8282) (w 0xc2c37b80e70e23 0x16a44168b1b1002 0x200c4ac430b92b6 0x3741b484a108c6)) (q (w 0x1ee40cb87c907a6 0x34a43b548978fae 0x1bdc01f89e50fda 0x138425183bd1492) (w 0x13743dc85b5112e 0x91c6f544dd8282 0x7244728753112f 0x1ee418587830792)))) (q (q (q (w 0xd2c59288010e32 0x13740bd87c9068a 0x13763b589b901ba 0x1f24231880b0fad) (w 0x11e423e84a308a2 0x37426e84a7094a 0x20046be876a88f3 0x121441881dd0c36)) (q (w 0x1ee20a0c4790282 0x1214418867d0616 0x1dac23c861b1002 0x11e424d8141096a) (w 0x1adc02487408283 0x50418587b90a06 0x20c430d88010ed6 0x17320a0c48508f2))) (q (q (w 0x13ac054430b824a 0x31ec432815a88f3 0x8e4358415b821e 0x137641489d68937) (w 0x1d4a2e6c0dd0149 0x364052467d822e 0x85c12383430dee 0x26410587370cfa)) (q (w 0x1bdc12383428cfb 0x1cdc33e8045142a 0x5042ea87fc8cfb 0x1ac44a987e28d63) (w 0x32bc46147418112 0x1ff43a080030d6e 0x1d063fe8003114e 0x13843a085911ada))))) (q (q (q (q (w 0x20c62568afe9053 0x1d4c453c6b11b2d 0x239653d85569187 0x16ca379c46b0de5) (w 0x20c227ec5a509fa 0x230c41684fd1902 0x2d3427b85a50b52 0x26ea27bc7ed0e82)) (q (w 0x168c46185a9105a 0x1f8c405846b1002 0x1c4227ec7410d62 0x249c01f86f701b2) (w 0x13dc09284fd0f72 0x6ea27bc7371186 0x21f416285cf0322 0x36c14d8b550392))) (q (q (w 0x200427b8783109e 0x230c405846308d6 0x16a435887e30e32 0x120430641bb8e82) (w 0x6ec3b544818b9e 0x1fb435e87b88377 0x1ee4272895889ef 0x134446f44fd90a2)) (q (w 0x1ee427287ed095a 0x1c6445e44d189c2 0x12d443783e109a2 0x6ec45380030e82) (w 0x18b42d1838a8b4b 0x21bc26886b10b4a 0xc3a084b507c2 0x1d02268c1bb114e)))) (q (q (q (w 0x13440dd800309fa 0x13462d1862c8377 0x11a4232843f0889 0x3541d788cd0926) (w 0x16964a885cc89fb 0x25cc3c184fd0ed5 0x1fd43dc85a50fc6 0x13f60dd87c90f46)) (q (w 0x1adc62b858b1055 0x13f60dd87c909fa 0x1adc2aa858b13e9 0x6c2358c0a50b4b) (w 0x7da388c8bb1742 0x167425689fd05de 0xf74225883883ef 0x3742d285cc8e33))) (q (q (w 0x16963f185a1013a 0x1ac62d0809d0d61 0x1adc3eb84fd0cf9 0x36c3c185a5013a) (w 0x8462d44fd8d62 0x15562d0809d0aaa 0x316a2d2c57115f1 0xf5c10245758aea)) (q (w 0x8161f683e907aa 0x1f5a33ec43b0f91 0x13f4358c7c90376 0x1d0615e860c89fb) (w 0x15ac1ea8c37044d 0x123c05888b28f47 0x2c6235842d0b82 0xb9624682e50ab9)))))))) (q (q (q (q (q (q (w 0xf042e383dd18e9 0x13c19683bb038e 0x53464d404f85de 0x177c2b085bd0a42) (w 0x305430943c18bb6 0x1d2c0e885a70a86 0x177c1e085b90d82 0x1cfc34682530bb6)) (q (w 0x6cc15443c186f6 0x1a841e583b70aba 0x1484360866703a2 0x1d342ed85df0b7a) (w 0x1d641bd83c10e7e 0x207c3a287470852 0x2e4c36f43b78e92 0x2b4a1e5c7430ff6))) (q (q (w 0x25c411345c185fe 0x199e06a88f08b8f 0x3002350c5691515 0x1e1c3d3480b8a06) (w 0x1d2425a84410b52 0x1a443a483af0d22 0x25d440587548f4f 0x1e1c39e80d50e8e)) (q (w 0x1d2425a84410b52 0x12d63d387430d22 0x253a1d1c3a30921 0x242c30946918b2e) (w 0x1d9a3c3c58307a2 0x1dbc6f188270b3a 0x18c23b3c4b50ea2 0x69c24947a78b92)))) (q (q (q (w 0x177a0d3c44104be 0xd6c2eb481f8892 0x16b21adc43d091a 0x4442854487890e) (w 0x18f22d6c4b7097e 0x80411d482b8506 0x1f9a11dc5c30512 0x378c41345c38a46)) (q (w 0x15023f3c4b50ea2 0x1a0c364826d060a 0x11a42328cfd0cee 0x157c2ab81a918fa) (w 0xebc1f0873f0e9a 0xf469f86048353 0x1704234826d0066 0x6cc115403385fe))) (q (q (w 0x31640e7811d19b6 0x9b420082d3063a 0x31fc2328cfd0d06 0x1cfc3a681a90066) (w 0xebc38e873b07c2 0xd9417088728067 0x73c05e866d0c22 0x175c2ef855f0b7e)) (q (w 0xcc21e85210926 0x1cfc3a683af0b86 0xce3a3871d0e76 0x1d9a05ec4f903ed) (w 0x78a0d4c4f9095a 0x22b454581c705fa 0x1cec2c384a918ea 0x5120f1c2ef0e3a))))) (q (q (q (q (w 0xed40ef855f1b6e 0x13c17e847883ef 0x4940f181f70dbe 0x1d0c17781a90e96) (w 0x1cec3a8859d0066 0x1d243f384b50e3a 0x1d1c0d487d28067 0x14e42e18c36809f)) (q (w 0xd6c0278743075e 0x11ac63980b11012 0x1d3401985bb0e8e 0x1c743a4873b0e7e) (w 0x1d4421087531bc6 0xabc3e94033896a 0x1d1c3a484210ea6 0x313c3a2404f8066))) (q (q (w 0x13e3a38749009e 0x316461b8b0302a1 0xa24145838d06b6 0x29c1d788090162) (w 0x11ac3a1873f0e9a 0x12d43a8873b0b76 0x12d43a8876f0ea6 0x13e3a4804f0e8e)) (q (w 0x2c61d384690919 0x1dbc3a984410e92 0x6a63a484b50ea2 0x1d443b781d30ea5) (w 0x11940d341d3896a 0x1d4c39f80d519ce 0x1d2425a87510ede 0x3540d341e38352)))) (q (q (q (w 0xfa40448cae83ef 0x1dbc019874507a6 0xb4e0e984b50ea2 0x1b44169809b130d) (w 0xcc0f1873d01b6 0xebc0e98d2c85a7 0x32e455f435b8e92 0x15942dc86c105ca)) (q (w 0x91c2d385db0bbe 0x1b7c324809f0e96 0xebc277829b06b6 0x1d5439d873f0dfa) (w 0x1d443b78753009e 0x74c0d48749096a 0xcc09d81e30e7a 0xcc16987428067))) (q (q (w 0xf745b640338e8e 0x3d42138856809f 0x13a04fc0330c3e 0x1d1c2ea8745038e) (w 0x107c01984b50ea2 0xfdc1b3809f0e7a 0xcc3a385d50e8a 0x12d43a8876f0ea6)) (q (w 0x17543a2852b038e 0xcc25a87510e8e 0x27e424873c809f 0x127c21483c10eb1) (w 0x1dbc3a9825f01c2 0xcc3a385d50e8a 0x1d440538743009e 0x6a6019847f096a)))))) (q (q (q (q (w 0x3ac24b841b1021 0xca075c0330c3e 0x1441e241d388fe 0x12d43a884e11bc6) (w 0xedc1e541e38066 0xc640e9825f03c6 0x1214075873d0352 0xcc3a385d50e8a)) (q (w 0x12d43a8876f0ea6 0x1fec3a940eb809e 0x1b7c25a87510ede 0xcc04f80eb81d6) (w 0x1d6423d8bf0813f 0x3ac39e861f013e 0x1d1c2ea8745009e 0x1d5425a87510066))) (q (q (w 0x27e1a58794809f 0x155c2ae8187000d 0x3ae2108752800f 0xefc17586650179) (w 0x61e07585d30066 0x35541aa8d2b0411 0x1cfc3a68463103a 0x1cec01985390a76)) (q (w 0x6a602780eb0e8e 0x15f41cf806f09bd 0xfdc1fd81c70eb2 0x1b4404d8c9105f2) (w 0x16740d480e30a62 0x1d443a385d50e8a 0x1cf42568033096a 0x174c0c3880480df)))) (q (q (w 0x12d43a880a701d6 0x1d142ea8746814f 0xcc25a8751014e 0x331c2918266814f) (w 0xa2c50081878e8e 0x29c52f8d7f0512 0x1cec39f874d00de 0x1be02780eb0b76)) (q (w 0x35fc39f874d030d 0x297c14582890b76 0x1e7441d80a79402 0x12d43a8873b009e) (w 0x37c0eb00de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,6980034645),(2,1324114369231257619),(3,2231327531125035324546893402669072),(4,163),(5,119860593524869),(6,9664757776),(14,1144006668691431464),(18,8486403099393105141824),(20,116561655931021),(22,73753035303672658330419349),(23,139649050722388),(25,15033860148),(26,1139534413736353954),(32,132),(33,2656412220204165152772),(39,12080627764),(43,981900731069595810),(46,463918595274424375),(50,9371981927318366920809),(51,17614218290707897049534109230584750124),(54,68725986893856),(55,108863731269684),(56,1040433780048076967),(57,1013402285940146216),(58,990909030171484322),(59,14905446628856175190060),(62,8301967175058919096456),(63,17614360195767043992805522884022910980),(66,1569464773213250656996954878197147708951665449891825729696),(67,87970862923792),(79,9445881518899636977883),(81,65799321355020657353726916203624054788),(83,54406347918663468628500532),(84,468430990793433129),(85,16980549752),(87,572013783363952702),(88,53332488675407),(89,68727664648261),(91,16979255381),(92,69827377242133),(94,76170849990860926656872616),(96,51131653275669),(97,3837386685926861103145),(101,58830852202569),(111,1153027620231053457),(117,12080611380),(118,21103644531929143198848045331077283846),(119,17613609726801645458228834252303253508),(120,53332421566496),(121,26643054691),(122,1148541614937571521),(123,149741855825782718108923087000120150310956),(124,572013783833567273),(125,11602063208965024169741047754050325102843465777196),(129,97926828689894800309157892),(130,1315075283132653572),(131,127557644656809),(132,1148557008704381118),(133,139103724478633),(140,53332153065545),(143,14905446628855638245408),(144,120960574890036),(147,468430990323638319),(149,17614360195764928077432756408097587204),(150,262460819745340580137078677510),(151,1049431632984146068),(152,633902378396380563593334374560),(154,11678318759),(155,8255103046),(156,15436464295),(160,138555177050236),(166,33551491928950896100589612),(167,51130982113313),(168,69827377856572),(169,311994441502579288907440308268),(170,14295670947),(173,8560158544446459527330),(180,117111948648617),(181,1806001728584532012),(183,1884323),(184,102816216842384),(185,57180980633648),(186,436899747497435209),(188,19647332235249081842548777),(189,1153045214363558048),(190,109958344278113),(191,102266259734690),(199,562985691240636452),(203,136904298897532),(204,13221798029),(206,1153061707439792191),(210,117111142457365),(211,37782510936674313209126944),(214,30239925592079),(216,30240126828564),(221,138546787311701),(223,1153027619224346784),(225,7047444454062500708488),(226,633902378470275654318923940002),(228,1153027619626958993),(230,436900845800841269),(234,35737148137504),(236,123159598112864),(243,837766848812695697),(244,9003002019749346033870),(246,9335169517714511872120),(247,1062973771169046661),(249,140204712927451),(250,572024777003687974),(251,4612122917074501124161),(255,1315075283132653589),(258,32039928803546089866297350),(260,2576175536713438473953523349798958),(267,103366241058964),(272,77380587377131808972079252),(278,414377898989232148),(279,4094124087),(280,103366241058949),(281,68725181480980),(282,631421661655170046654875451540),(283,53330676514857),(285,571990141984759834),(286,309521885379608565241174507566),(287,2150098843603716459575852614696964),(288,9076897086833220346011),(289,68727664451629),(290,9445881522747994783951),(297,8389361723),(310,97926828689898649003040838),(315,17046528094),(320,14905541226988472623148),(326,247725470047838217),(328,38085074311363111413989420),(329,106115691282594),(330,1148524020670759074),(331,309517049787010576661472133124),(334,117111143235765),(336,51133398310982),(338,76170886807767536089759877),(342,292768064666337297),(343,127007888842921),(345,1008898683628757088),(346,127006747828393),(347,35738289143849),(351,468418345805676589),(353,2150083988323245075547699384827908),(358,554657587949583221822182842406),(359,1013430326977495200),(360,262468981064588184402272788484),(362,68725986828320),(363,13355991172),(364,14161297540),(365,1098995421161267333),(367,414377900130246676),(369,382851053202612229),(371,1459208065542299652),(372,1459212463857246212),(374,12147925078),(376,8389402689),(381,37782732306603799170424872),(384,572025876515356727),(389,4685941425712683999273),(390,9731907670),(391,1823994136525709318),(393,13826064583),(394,15436677319),(395,15436726471),(397,572016533283668015),(398,563003834994483255),(402,8560280159230396629160),(405,11342520406),(407,46733808115765),(410,1576329145255452749),(411,1013430876330262673),(412,1148554259522396280),(413,9150598490336890331256),(414,468430991934496847),(415,15053020595190753755202),(417,436884902009708561),(419,17614096554156082120668585983660638252),(420,117111881220245),(422,4685909879623900274705),(423,14698168452),(424,68723839320112),(425,1143983580423823413),(432,10738630665),(438,1098995421161300116),(440,17614035719307276279697861985073176582),(442,1121513419298078868),(443,16913375373),(446,562985691106353193),(449,69827377619015),(451,38387453479846891496267846),(453,1121531563521679529),(454,69824827482185),(460,468425493705203782),(462,563000534513369133),(465,436900846203641888),(470,1153060607929073883),(486,123159329702032),(487,9371513496330056687701),(495,14631469267),(498,70122309606510825361022997),(501,1139516266961862720),(504,9445881521099197178046),(505,954873080286355540),(507,120960574849172),(511,1130537661654278292),(520,314474552932217187748400349239),(521,139104865648760),(522,52232909922324),(523,59927746158624),(524,14295802018),(529,1121531563521646757),(530,2150098842696874520912291057254404),(533,77078356169914583492591688),(536,2535563671855448907461402672087084),(537,990909029835907220),(539,136352864993385),(545,16712122537),(546,262470492037476332793661677600),(557,138553499295956),(558,6510256145),(560,436900845800923153),(570,311992929939422362203222278210),(572,544992184458731561),(576,1153061708849963198),(579,144297005506052080687230254271076388880450),(580,69826370822199),(586,116011966939273),(588,123709353992340),(589,15053110685878018891839),(593,1135026966690889852),(597,906210193905181372408134221865),(599,139104932864213),(602,16711581748),(605,129757942939812),(608,1823994134176776196),(610,436899746289295377),(611,69827176153135),(615,468430990793498671),(616,9482761497898582278336),(617,563003285574426692),(618,9113790578828997075092),(620,486445939729702929),(622,347129557624270270461819475171292065611938),(635,76170813038785297184989271),(638,16912916604),(639,463906499438387236),(646,53332018733109),(647,4575283464424686731308),(649,170158797070203461017491916287379673071620),(651,32038674249289998237212676),(652,88253614212431009995194372),(653,468418345939894319),(654,468412297619251205),(658,8032148671855894959514784274792489),(659,4649056922774018629678),(662,1017926228882399405),(663,138554371571884),(672,13503584176538181550126),(675,68725651185700),(676,77380661434359820144066734),(677,562985691710398505),(682,117110136184965),(685,140754468741339),(698,116010624778388),(699,117111747141780),(704,631425288912419899384035377314),(722,138000857333908),(726,614092012668444263693063585925),(730,17181909224),(731,1148553160883421371),(737,562993938785738793),(738,32989040254995),(739,47833453936695),(742,15100706952),(746,123703179010133),(750,5030646718633210493919930423828551),(752,1139530566720929996),(753,136905708183721),(754,4464607518426940121105),(759,1067465274826399925),(761,626472622282292606750177099964),(763,1153060609405583580),(765,47834259333127),(772,120960574365829),(775,1153061708313116862),(788,4949492319301976595413297863753896),(791,76170591736445543856382100),(793,1117016414793695304),(794,1751936540138848260),(795,69825498570814),(796,1787965337157812228),(797,70126220505421030774784055),(798,1751958533056086060),(799,1769972931565568044),(800,1842008532686258180),(801,9298280533713791295624),(802,1148557008301686972),(803,1062966623538061476),(804,257522661221307970811783872528),(805,463918595744276548),(806,2535571091334512887541831674511366),(807,1144031414078996606),(809,3219749),(810,3252517),(811,9408979025201693368482),(813,32038895686787773938122796),(815,1148557009912447198),(816,122105418783588137889562668),(817,1148554259388268664),(819,68725986951233),(820,1783483730447679532),(821,562979093835259945),(822,1819512527466643500),(823,1842030525603495980),(824,68725987065873),(825,4161232951),(826,74962403583863701855608849),(827,14942340130748496445506),(828,77077322904560024413290656),(830,1135023662652203101),(831,16980279350),(834,11990861065210066034732),(836,391858251249393671),(837,105560096284736),(838,8389361709),(839,9408708777335999340706),(840,1139548159443697837),(841,77380661164108104280064160),(842,92919806820485),(843,27381252195),(844,14610298737421724516418),(845,1148557006153785506),(846,27112816739),(847,563000536660934676),(848,3837386676579804274729),(849,1139516266962026560),(850,887277852243435580),(851,9150683996048519929873),(852,1842030526073356337),(853,3318111),(854,13422854216),(855,9408978994411810865312),(856,16913170556),(857,126457259958377),(858,12885983296),(859,16912515196),(860,17046732926),(861,1747420847360221188),(862,572013784035156041),(863,37480722203628425615786028),(864,4612240021110173220910),(865,37782953690057279629918254),(867,1081398),(870,38085074315868360375943212),(871,15033466976),(872,12080676916),(873,1153060604975915181),(874,8560176556096189923461),(875,572013783632502857),(876,981897982156013608),(877,7859195771097120219196),(882,9335065928324670046356),(889,4685941425714831745062),(895,140200551743650),(896,123156644831328),(897,68725986893841),(898,572025876515315744),(899,2150098844208105591415721020260358),(900,4686036004605541466204),(904,32038969437732522441342982),(905,5192928283521803565768476363849872),(906,35738289045525),(908,123709756711093),(909,53332622835729),(914,756683910624583720),(921,1139533859148005463),(928,631424986976067844019972448417),(935,56630687973383),(940,8302030245798761365556),(951,139100301500468),(952,1139534413736255650),(959,4685891865225860669488),(963,77078097870489597529219142),(964,117109263867944),(966,14228160596),(968,1081430),(971,1787980734951661572),(972,2576175538225112369901912153579564),(973,50583239565331),(974,1035926878865449012),(976,16644079736),(977,2576128488644826822109242082123820),(978,53330676531217),(979,9482775009797043126464),(980,468430991934283783),(985,139101174259764),(986,69827377635407),(994,572025877991931983),(1007,68725584339004),(1012,869298644079460514),(1017,1044961570877145221),(1019,1135030266232520913),(1021,8389140497),(1025,463922444504809545),(1027,126451958226998),(1028,69827377741886),(1029,17114800329),(1030,73753035303646265017598037),(1031,69825297276990),(1033,56631157776457),(1034,1071984270166614182),(1035,490925348289396781),(1036,1139547610023633044),(1037,572025876515373109),(1039,68726725124156),(1040,981900731069595780),(1041,4161200181),(1042,1148557009912430812),(1043,116560312991796),(1044,9408974452874736754773),(1045,117571946960034927953240108),(1047,9298194951023394496617),(1049,558512880086581315),(1050,9408979012005607579810),(1051,9408979022452780179644),(1052,120960574963893),(1053,1035926878462746676),(1054,572010483352567863),(1055,9335178530960543686844),(1056,1157562001888608320),(1057,139102449369128),(1058,1139534963693494445),(1059,1135023666410209330),(1060,140202833838273),(1061,140204713124072),(1062,9298276022417515020338),(1063,1157494381789249600),(1064,140754200109225),(1065,8302030245798761267240),(1066,9003074081740625051817),(1068,69826371108951),(1069,9335065917328211648674),(1070,68723839148049),(1071,123709756711120),(1072,572024229194113079),(1073,9408979022453115945148),(1074,869296994543542434),(1075,12617949332),(1076,136905774579798),(1077,756686656652083240),(1078,47833655173127),(1080,139104663568468),(1082,563017027993190445),(1083,4686036001855420047430),(1084,262470492037476332793191841836),(1085,1139534415615606868),(1086,140754602696880),(1087,127007888580741),(1088,572010485164728393),(1089,1148541613930717359),(1090,140202699489376),(1091,139101711278249),(1092,572010484829126688),(1093,1139537712271237289),(1094,572024227247915055),(1095,954851638131720256),(1096,88517129191488),(1097,1139538264241840329),(1098,4464607518426269147177),(1099,103909553528885),(1100,9335052421375286984858),(1101,1035937873579024438),(1102,140204444647617),(1103,1153045210403151953),(1104,140754602959056),(1105,69825297309758),(1106,1040445326731427912),(1108,69827377766453),(1109,1157561999203737653),(1110,117112082866324),(1111,88515048603696),(1112,121504424476732),(1113,69827377725500),(1114,571992890495352870),(1115,16712122600),(1116,9482747966750613733440),(1117,32989040255012),(1118,905329640121639074),(1119,53330676514833),(1120,13490364576),(1122,68723033915428),(1123,7416352313933222567989),(1124,14631420108),(1125,1013430876330598560),(1126,53332622778400),(1127,572010484829069344),(1128,302088200514816231442559287346),(1129,563009333223759925),(1130,68726724984891),(1131,38387195238940657437827113),(1132,35737685065760),(1133,34088551882790),(1134,9445881522749001547998),(1135,70126220888283630259216516),(1136,9372085527155850346583),(1137,262470492258846274375257702404),(1138,1010192321501883865282869149762),(1139,572025875844210733),(1140,1139514621721690274),(1141,68725852823612),(1142,436895898267099168),(1143,633902377325937933076073472041),(1144,68725986951200),(1145,11207630898),(1146,572010484829167686),(1147,1117016416874659904),(1148,31434100677034289236590628),(1149,1139538264241840292),(1150,67623992074276),(1151,9445602264933595349041),(1152,53332488618049),(1153,77078356151939224357576866),(1154,9445881522748867059900),(1155,69827377856604),(1156,571992890495377446),(1158,73753035303663852841246770),(1159,99517145022597),(1160,53332018872373),(1161,69822679752751),(1162,90719708946482),(1163,9003051563742487937157),(1164,35738154770464),(1165,140754200477865),(1166,53332488560672),(1167,1153058410315186389),(1168,562985691106377760),(1169,562985691106320416),(1170,1121520015695740980),(1172,8302030245798761529416),(1173,3691421734),(1174,68727664549933),(1175,1139537157682937943),(1176,959377233696522385),(1177,9445854478608161480873),(1178,414377898519330836),(1179,563017029469773901),(1180,4685936913317500477481),(1181,3911169165218134999084),(1182,563009331411722260),(1183,32989040254996),(1184,562985691240636436),(1185,468427692459999300),(1186,468430989786751023),(1187,9445746381770133438626),(1188,68725651431484),(1189,563000536661000252),(1190,6198664521646495924264),(1193,53332153114644),(1194,1153045214564819104),(1195,53332018872340),(1198,1148553160883396798),(1201,5839167558),(1202,9445881522749001547966),(1203,53332153114677),(1205,1098995421160382485),(1207,1044959372659425413),(1209,1008923427472842921),(1210,572010485164728352),(1211,563000534983155732),(1214,9003002017000365129861),(1215,120960574455941),(1218,1144006670839177256),(1219,110512261300372),(1220,7674566190327676371077),(1221,136905708339413),(1226,9371666646757148000272),(1229,53332622934033),(1231,8191336257911895883918),(1232,136905708339381),(1233,53332488224785),(1234,99517748904069),(1236,557140121178697764476503466025),(1238,544994933439070225),(1239,11207630901),(1240,68727664713788),(1241,69827377668149),(1242,68725315903508),(1243,68725315903541),(1244,17181909193),(1246,495453140528291910),(1247,495453140528324678),(1248,77378373754332164943773841),(1251,77380661164111952100982929),(1254,68725181661204),(1256,69827176489054),(1257,140754200477909),(1262,9372062950879570657340),(1263,77681785814336549386158140),(1264,4362510353),(1267,3837251556495415623687),(1268,53332622778433),(1270,314470321470415540720478142508),(1272,4058752127206894788649),(1273,572013782222954537),(1275,554003234286264390),(1277,13221855373),(1279,1153045213624926303),(1280,69827377872990),(1284,2040039),(1285,468414497984487432),(1288,1139516821281816738),(1289,69827377668156),(1292,117112082825397),(1293,1035944471051493460),(1294,571992890830938153),(1296,69827377815646),(1298,1139534964834541732),(1299,124806717800596),(1300,9445872500153832145056),(1301,1148548762434330790),(1304,56630687973449),(1305,4058752127208035786790),(1306,1153045214564450385),(1307,572014334193565744),(1308,572013782424223761),(1311,57179973722149),(1312,633901773675207332047424340128),(1314,864788446912512165),(1317,66527366406229),(1319,633902378396380561943999946914),(1320,869296994543485073),(1322,614092617205123017508534550630),(1324,68725181661237),(1326,135803981529221),(1327,69827377872958),(1328,138542827675702),(1329,1135033556780195901),(1330,1135017062092513341),(1335,77078356151939224693342370),(1336,468427692459982856),(1338,9445881522749001416894),(1342,7181500464),(1344,4161200147),(1345,69825498669088),(1348,1148555360443572417),(1349,3837386691973973729321),(1350,633902378470284644474674446456),(1352,30239925542919),(1354,9408979023552426025150),(1358,9335169515514951745656),(1359,7181500496),(1360,572016533284118608),(1365,8389484636),(1367,68725651243067),(1368,69827176046639),(1369,9408979022453853921468),(1370,8560302672830822645896),(1372,51683154124870),(1373,1139542110049312935),(1374,3691388975),(1377,68725651284027),(1380,8523702366),(1384,2150079035656319750811386629996548),(1386,14295728309),(1387,77078245480485829779751074),(1389,76171329655755785862004884),(1393,119860593524822),(1397,138553499295951),(1398,68725987065888),(1399,68727664812097),(1400,122408425186410819356295234),(1401,906210193905181372407999758382),(1405,1134960438653132854),(1406,68723839180832),(1408,122602056712224),(1410,77380661420850670529659086),(1411,463906499438460975),(1415,563017030878896181),(1416,14966915271),(1417,53332622876737),(1419,1819512527936528430),(1420,1153045213558153376),(1421,140204444647649),(1423,110513066606725),(1424,9113736524087724253348),(1425,1139534415078654100),(1426,17114800353),(1427,9408979023553499766974),(1428,99516540919941),(1429,139104933036225),(1430,17114800321),(1431,486445940870610961),(1432,16712122569),(1433,92368708640808),(1434,756692708261765160),(1435,69825901346878),(1437,135805256892580),(1442,66527634661417),(1443,117110136520837),(1444,120960574890132),(1448,1148557009912316094),(1450,9408965514402811355326),(1451,563003285842878496),(1452,53332622712849),(1453,56628540227625),(1454,69827377668161),(1456,140754200477897),(1458,549493036112338997),(1460,69827377725505),(1462,120960574963860),(1463,35737685082132),(1464,35737819324436),(1465,67),(1468,103366241099924),(1470,53330676531260),(1471,68725986828350),(1472,1013431976714305617),(1473,10738532373),(1476,46733606707253),(1478,8560239617486827618436),(1480,110513871814789),(1481,1013431976714641553),(1482,77380587633858429484122274),(1483,1153061708313141438),(1485,1148557006153965730),(1487,1139534415078768788),(1488,32038969464754120205443078),(1489,32989308690452),(1490,17181909161),(1491,140750441922748),(1492,1153060607593390268),(1494,11342520336),(1495,572025878461554743),(1496,136904768757953),(1497,140204444549345),(1498,1044959371854258309),(1499,1153027619291398207),(1500,486445939729899537),(1501,572025879065534519),(1503,1153061707440586897),(1505,623995532835135325159973953700),(1506,105561505751093),(1507,4686035998007800373303),(1508,7859195749650737307698),(1511,70126220505419381507416103),(1512,9445872500154369171649),(1513,81917978796085),(1514,68723168157716),(1515,69827377815614),(1518,77379812613877415105822880),(1519,35738154827793),(1522,7416460411876467294344),(1523,9445881522749001294017),(1525,1153061706366836926),(1526,1153060607123661005),(1528,1153045214564843713),(1529,68725181440053),(1530,69823350890549),(1531,495453138514878481),(1532,138554371571901),(1534,495453138984640553),(1535,562985691106394148),(1536,17114800360),(1537,121502545084448),(1538,103908211408928),(1539,81917643251765),(1540,53330676457513),(1541,35737819275296),(1543,35738289086496),(1544,562985691710398512),(1545,35738289086505),(1547,468430992672481327),(1548,77378373754320612755914772),(1549,17114833145),(1552,1148557009039925461),(1554,905323042179383336),(1556,51682885427238),(1558,1148554809747972277),(1559,103366643851433),(1562,15053034108739421585474),(1563,2576128490155799620174094440783916),(1565,4612235514761699729478),(1566,15089819494550180372486),(1567,563003285440069692),(1570,170161456337575601869779096912309474443270),(1571,563017029805056045),(1572,68010121088617062100770900),(1573,391858251249369095),(1574,77379554359466430687420578),(1575,69825498636373),(1577,140754200207541),(1578,121504558719036),(1580,37782953658532082238308398),(1583,423386197420032007),(1586,6510329873),(1590,1148554810553598177),(1592,1121523864859746468),(1593,572025879535558743),(1594,120960574963913),(1597,106115422920873),(1599,68725987065929),(1605,14905446623357811671084),(1606,1153045214430617760),(1608,92919471177861),(1609,990909028157898884),(1610,1148557008704381135),(1611,851279296895164548),(1612,33539064520742),(1614,40545916528959928319303275651009159238),(1615,311992929976338370547801489474),(1616,572024227046481959),(1617,3691298835),(1619,59380607868976),(1620,123708011348104),(1621,30830486416546749686530052),(1622,544996035299770441),(1624,1008928926910283980),(1625,722988416932649641539545645060),(1627,4464575966839121977352),(1628,57179973738535),(1629,69825297277007),(1630,77077322904563873509294228),(1632,69826371084375),(1633,860244157368016937),(1634,8744625990132632494240),(1635,2576128491667288936085707345477676),(1637,1022438075987951764),(1640,2150098845719631841347876782391300),(1641,1112523263144796361),(1642,9298059812248247607377),(1643,68723436593188),(1644,163426221028544491710826299398),(1645,495453140125556784),(1646,495453138783379504),(1648,262470492037476332790507159556),(1650,3837359664329499680836),(1651,68725987065921),(1652,77380587633843586546811040),(1653,4686035992509705363511),(1656,14161494171),(1657,1062977068563013765),(1659,423386199232208969),(1662,119687567288493311217205314),(1663,68725181481013),(1664,1044961570877636744),(1665,119861063303365),(1668,8117526774614708363397),(1670,8389304373),(1671,563003285440184340),(1672,7859051647112414560389),(1674,81922005327925),(1675,468400752277233669),(1680,7674732831760427630725),(1682,69826370871355),(1683,463904850171043881),(1684,3837386668332997222408),(1685,6308978775),(1687,56628540252201),(1688,8523571287),(1689,314468808947924322346483359762),(1690,1013427027099844741),(1691,9408979015304142626978),(1694,135802303979684),(1695,6308945939),(1696,139104932602025),(1698,53332488560705),(1699,15089914069593136472110),(1702,138546988802140),(1703,572010483352526896),(1704,571987392802971689),(1705,15436488871),(1706,69825297080375),(1707,31435871762645741338026025),(1708,4686035980413466746928),(1711,3837206520499544596488),(1714,140752589545673),(1715,1044961568729890952),(1716,68726724976693),(1717,2150175606465544500002193808932908),(1719,495453138984509485),(1720,60480119504941),(1723,53331481927712),(1724,6510190624),(1727,563017031013433421),(1728,887266307572621385),(1729,571992890495377449),(1732,8818012098225100103718),(1733,92368640942129),(1737,1148555359436939457),(1738,14942159966418610733060),(1740,495449290224042025),(1741,68726725247027),(1742,3837314620635906121735),(1744,4685936918815998222391),(1749,69825901322327),(1750,29140078370836),(1751,56630687998025),(1752,140204713124041),(1754,486445939729899561),(1764,1153058405079384104),(1769,1153061708379988143),(1772,9445881522749001294014),(1777,810740300024455220),(1781,46733271162933),(1782,1099005316161675397),(1785,9150620954450769625161),(1786,53330676514864),(1789,9408843893572164190248),(1790,4685936901221664596009),(1794,126457259827241),(1795,126457260343401),(1796,1035937878343753792),(1797,5192923331761572758883667984105556),(1803,1153061705292939440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598645 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc0c3c25f0601 0x1be027873b01d6 0x1bc17e85c70e8d 0x2ae43a340eb8e76) (w 0x1cfc3a688770412 0x14e429d806f05fa 0xf4463a41a9809e 0x1d1c41387590806)) (q (w 0xcc0d487430622 0x17fc144806f05fa 0x3ae027873b01d6 0x17543a2887f0da1) (w 0x3ac0d4cde30e8e 0x3ae01984b50ea2 0xcc25a81a90ea1 0x3ac027873b014e))) (q (q (w 0xcc3b787528067 0x1d1a019c4b50ea2 0x1d2c3ce883b137e 0x13c03782fd0066) (w 0x30da019c4b50ea2 0x203c30082610702 0x158c1ea8357127e 0x123404a891107da)) (q (w 0x2ca43c8404f8876 0x188c162406f81b6 0x47447c40a784e2 0x6a63f4803281d7) (w 0x2b8a0e3cc7b0065 0xeb20e9c44d08aa 0x9c401941e388ee 0x11dc23d8ae284cf)))) (q (q (q (w 0x169c2e7860c84e3 0xb964368a9085a7 0x8e42fe866f0935 0xe2426388788473) (w 0x30da175c8090c06 0x10921abc80f1976 0x244c0da435b8406 0x6b429f812906cb)) (q (w 0x94455743818516 0x8a40d5812a876f 0x542095c1fb1046 0x34343de43c184ca) (w 0x1f642ea87ca878b 0x106e12382c48797 0x107e3e785d50f81 0xca210c51f0781))) (q (q (w 0x62c10a44259a1a 0x241a213c26302a2 0x1f3a24bc4410e12 0x1ccc3e6449b925e) (w 0x14ae32d8808896b 0x1dd21f2c3e51295 0x1594587453f9a1a 0x171e0a087e28b83)) (q (w 0x1f622fec47705a5 0x23ac0d3435386a6 0x18162328d2a834f 0x184613284410bbd) (w 0x177a32dc3070811 0x10f621e86658a42 0x10e412c83e512ed 0x254455821087cb))))) (q (q (q (q (w 0x89c1ad822a8d07 0xc4405e435b96e6 0xc462ca85b0817b 0x17820bcc1fb02f1) (w 0x5e222ac45508a6 0x98c28945b184b2 0x1a3c4e0451396e6 0x25c289468f938e)) (q (w 0xa142d84513811e 0x1b261d786668b63 0x2dcc0bc8a9119a1 0x2ca4020417983f6) (w 0xa7c06646d181b2 0xee402b46df80d2 0x2c4104057877e 0x1c2612f87368dfb))) (q (q (w 0x1c8238ec1df0295 0x97c3bb47098e12 0x1ec0c980628e77 0x2dc3bb40638102) (w 0x115c464407b8eea 0x21ec2534081889e 0xefe1df88c88327 0x98e13188170bb1)) (q (w 0x1c1445980bb0421 0x1eb2227c25f03f6 0x12bc39ec7ab016e 0x1d0e51a8aa08e7f) (w 0x1cfc3b98bbb0281 0x1eec50487b11762 0x1cfe3ad8505164a 0x1d1601980dd1181)))) (q (q (q (w 0x261c020802b1acd 0x1424504805301ba 0x18841d6402b8e7e 0x179c0298642875b) (w 0x142408784b91a7a 0x2cc42bd88510b22 0x1ef463987be8bcf 0x188c35884251436)) (q (w 0xae0158a09174a 0xac29f807b0f05 0x20aa015c5e70066 0x1254680453f84fe) (w 0xbbc2818a0906ea 0x2dc4da81ba8bcf 0x24c3a786408c87 0x1484321833f011a))) (q (q (w 0x11c423780dd0e86 0x1c8c2dd89d108c6 0x171c39783d30e62 0xc647038485016e) (w 0x296401947439412 0x1ce42d187478622 0x2dc2e383d30e86 0xf4c3a34743890a)) (q (w 0x1d1e24280b70b8e 0x1d0a3a4c19519e5 0x214c0f447438c4e 0x274c52e804083d3) (w 0x189c3a187290e97 0x189c6e4872b01c6 0x168c23b809e8e87 0x2ac42ae409f9412)))))) (q (q (q (q (q (w 0x1d46290826c8e9b 0x34c3a9c6d10db9 0x109621287430e5a 0x10e43aac985091d) (w 0x2cb421287430e5a 0x1ca42c9889c884b 0x314c0194759884a 0x1dbe56a80328ecf)) (q (w 0x34c36e87891669 0x109439487430e5a 0x11043aa4425819e 0x1d0c3ac84250e5a) (w 0x1cb435e8dc8884b 0x282439786230e86 0x1d0e21287370e56 0x163c3a1889d0e71))) (q (q (w 0x1caa212c4250e6e 0x1d0e21287350002 0x158c0458c4b19b1 0x9941ce85db127e) (w 0x1d04052475583f6 0x22b424a829d0afa 0x1c0c3a9429d85de 0x1cdc37d829d0e4e)) (q (w 0x1d54019429d8e86 0x1cdc2208723053a 0x1d523a0c0890e86 0x173c56d47538882) (w 0x2243a087598b06 0x1e563a1829b090a 0xcc43587590539 0xf84242879517aa)))) (q (q (q (w 0xa763a187370536 0x1684019874117a9 0x1cdc14d829d0ae2 0x1b44019429d8e86) (w 0x34c36e87550da3 0x1cac14e8463091e 0x1c8c3a187370882 0x230421b429d8e72)) (q (w 0x20a4686803301b6 0x1cac2128003016e 0xa7639c829d0e52 0x1b7401989310e4d) (w 0x266c3aa80cf075e 0x1104391848f091a 0x146e55e851a891b 0x37ea3a0c4410e6d))) (q (q (w 0x160c1fd47438906 0xa7438f47558ae2 0x1cb423f8738853b 0x1ce430f84a5053a) (w 0x1caa3acc29d0e5a 0x1cb421287350baa 0x214c4244795853a 0x1cb430f829b17d6)) (q (w 0x1e543948759053a 0x1cb415180730e72 0x26142464073853a 0x1c7c03985f90e56) (w 0x1e244298b48853b 0x1cba3acc29d0e5a 0x232c21482fb017a 0x1cb42e987230066))))) (q (q (q (q (w 0x1d64612871f053a 0x2f614e872d01d2 0x35fc238828b0411 0x33045008a5f0912) (w 0x2534395429d8b76 0xf842128735017a 0x1ca4001872a817b 0x1e56001894c8eb3)) (q (w 0xc92239c8eb08e5 0x118c59b432585de 0x1f4e3848a128f3b 0x1f9e21280d50e41) (w 0x15d23f4c25912ed 0xfe42be83f70846 0x11a422244238b26 0x1c7c332848f08ca))) (q (q (w 0x109439087310e46 0x1d043f387090e56 0x1d32332c4250e6e 0x43e147418a76) (w 0xd4470474d8fea 0x33c47f47e7896a 0x14c423188cd1b32 0x34dc30c896514ea)) (q (w 0x2e6a402c5a70e16 0x2ea4464480f8e16 0x201425a85fd10f6 0x34dc2d3880f1bb2) (w 0xc000870b0c32 0x17f438587e68bfb 0xd5a3f3c0030002 0x29c4170851d03ae)))) (q (q (q (w 0xe142928639007a 0x1014204860510b2 0xc2e988330e9a 0x11ac6aa8d3f0cb6) (w 0x42fe87cb0fce 0x216c47041d78006 0x1f2a1abc70b0bf2 0x1c2c25a8357106a)) (q (w 0x1c2c34d43578002 0x174c0eb87950002 0x53c46643858006 0xd5c23580331102) (w 0x1f2c2e981d70f2a 0x222c0018001070a 0x75e2e981d70f2a 0xac4587818311f9))) (q (q (w 0x31221abc255082e 0xeac19443858786 0xdc420340b38166 0x59c3a0831f0642) (w 0xec1c685bb09ea 0x127c3ee416796e6 0x32c07283a108c6 0x1df454f86f104ee)) (q (w 0x32e01f84f5168a 0x10a406584490411 0x17e40b38c59120e 0x32e6988b73071a) (w 0x91c56a82650065 0x86610c803282cf 0xca10ec21d0065 0x9a4019421b8436))))))) (q (q (q (q (q (q (w 0x9be137803284d3 0xca04ec09d0065 0x85c019421f843e 0x9de2cf8032842f) (w 0xca050c20b0141 0x165401940998132 0xc862cd8032863f 0xca194c5a10065)) (q (w 0x82c13d410d821a 0x81e103803284f7 0xca087c10f0065 0x45c01941138226) (w 0x9d613a8032822f 0xca1b8c8390065 0x286401945259342 0x166e36980328b2b))) (q (q (w 0xca2cfc8e90065 0x289c01945a1934a 0x88611080328bfb 0xca302cc930065) (w 0x724019465b9576 0x1a6e58f80328393 0x2e32369cb790065 0x30bc01946f18416)) (q (w 0x1e5663880328e83 0xca3f3c9730065 0x34240194805985a 0x204669e8032901f) (w 0xca40bccbd0065 0x2f940194235846a 0x18ce3198032903b 0xca15ac2b50065)))) (q (q (q (w 0x1a4c01946798cf2 0x208644380328d27 0xca413cb210065 0x195c01948299266) (w 0x20ae44580328caf 0x2382416cbb50065 0x7bc01948318416 0x20ce5ca803283df)) (q (w 0xca0aac1550065 0x17bc019462f8c5e 0x20d61058c968bdf 0xca41cc20b1099) (w 0x14b40194035806a 0x20ee46f80328a5b 0x211a314c20b0c51 0x219c01948478416))) (q (q (w 0x215e5a38032909b 0xca422c8450065 0x243c01947198e32 0x56e0ad803290b7) (w 0xca27ec4fd0065 0x15d401945a58b4a 0x8c611880328aeb 0xca2aac5550065)) (q (w 0x1bc01942ed85da 0x29e053803280df 0xca433c8bd0065 0x1a3c01943118622) (w 0x82e10583248d1f 0x1f02019c4230065 0x2312192c7c71412 0x284c1e5442381fa))))) (q (q (q (q (w 0x1c76278871c90d7 0x88604480950441 0x21b63128b1903a5 0x1c343b88a910e55) (w 0x1eb410283e90ad6 0x10a40e9837b10da 0x8843de87d10cfe 0x88631287bd0e1a)) (q (w 0x279a436c4ad122d 0x99c520486f839e 0x2902439c6250642 0x884312870d0b2e) (w 0x1c341108873112e 0x886071867f0f7a 0xbb4369824710d5 0x884358870d0cf2))) (q (q (w 0xbaa33cc7bd01c6 0x7ec42346d3882a 0x1d7c110867910d7 0x88422386b08cf3) (w 0xbb442648738f7a 0x21cc2ed8887848e 0x222e11086b10b76 0x225e0fd85130451)) (q (w 0xb9c1eb803b01d9 0xfb41f481b1002a 0x225e2dd85db112e 0x1e8c3da8383064d) (w 0x8341f683e905ce 0x144c0a3420d8202 0x222c44b820d0362 0xa2c144863d0d02)))) (q (q (q (w 0x6343af878f0fa2 0x1cac27885bb0bb6 0x21cc48385210cf2 0x51e11086b10f7a) (w 0x236c12885130da5 0x836404818d0b76 0x15b404481f90435 0xbac34b83d5082a)) (q (w 0x16ec3c787d10cde 0x9dc404818d048e 0x131c5eb820d045e 0x176c4838521028e) (w 0x1e3c3e885bb10e6 0x1ef43af82210d62 0x27320a3c6790e56 0x89c1ad856b0126))) (q (q (w 0x1d7c11086b10fa2 0x63433c872b0f7a 0x4946c987ce8127 0x175c6cd85b9044a) (w 0x1d7c11086b10126 0x51c1e586790e56 0x1ef411086b1088e 0x205c04482328127)) (q (w 0x88435887bd0e1a 0x1f3a106c1470796 0xb2409281bd07e2 0x176c2b285b9044a) (w 0x8340d48299088e 0x38c11086b10e1a 0x19e439587bd0ebe 0x24c0a383cb0c3e)))))) (q (q (q (q (q (w 0xc741f185da841b 0x190411f86970b7e 0x25c047866b0246 0x7ec46d8d27127e) (w 0x1e3c3e88093041a 0x1ef43af82210d62 0xfc2049c6790e56 0x49404487cf046a)) (q (w 0x16e42b1822907d2 0x1c3443985db0aca 0x1ef43af82210d62 0xf2c30f86790e56) (w 0x836049827d028e 0x176c34b83e30ad9 0x48c09285bf187a 0x23c3358229047e))) (q (q (w 0x8340fd893f012e 0x884358878f0fa2 0x19e439587bd0ebe 0xf2c30f80e30836) (w 0x24e049827d028e 0x12ea071cd0d0d61 0xc9c2b9811b0bba 0xb7407e851f0aba)) (q (w 0x26b41d986a70292 0x77c01f8a0b0e3a 0x4ec27783190b52 0x83645987d8828f) (w 0x14ba076c28901d9 0x12e41b78bf9198a 0x1f3210dc57b1676 0x1e7425042219152)))) (q (q (q (w 0x8d66a38c348467 0xf7438c8c0707f1 0xfdc17c87908533 0x414091886e85cf) (w 0x19dc19f86590c82 0x22c2de85210d82 0x1f5c1ce85db0bbe 0xdec173842908a6)) (q (w 0x1e3c3e884991192 0x83c00b80890126 0xb9e3af893f03f6 0x27465485550f21) (w 0xa62173c09305ce 0x24c173844b0b3a 0x323446442998ebe 0x183a173c6251452))) (q (q (w 0xbae2d386130f4e 0x1f3a18ecb730ea5 0x16321c1c325016e 0xefa1eac5d1040e) (w 0x279c26043b98772 0x3a434d43bf847e 0x10562a182ea87c7 0x106e3f084291a89)) (q (w 0x161c04d8835097d 0x25fa1fac3f507ee 0x9944bb45138136 0x30a45e784088ad7) (w 0x200c3d545738bfe 0xc1435082248b1b 0x89609284eb0f56 0x9f414281090f95))))) (q (q (q (q (w 0x35941dc81928213 0x13ae06d81938ab6 0x1dd431281d70f56 0x2844c341098212) (w 0x1ca46f6882b111e 0xc9424284f10b2e 0xc941f982a30f82 0x1eac44781928143)) (q (w 0x12143de80a103ae 0x189415183250f82 0x64e34d80408143 0x30dc52f43f381b6) (w 0x1ccc3b883ea8baf 0x6ee05b81ba8bbb 0x18f62b7857f0439 0xd041a5845f1919))) (q (q (w 0xfb41af87a288bf 0x16a435343e987d2 0x1caa1f6c59d09ea 0x1f3c45a8125020e) (w 0x1caa33cc5031412 0x19e4434838b1232 0x1ef40fd859301aa 0x12644418ae28717)) (q (w 0x18ba33cc09d0e32 0x6a433c82670832 0xb6220cc09d0e1a 0x10642bb836d10ae) (w 0x1dbc04e870d0b3a 0x106608b879086db 0xdc22bbc09d042e 0x91c1b6820d0852)))) (q (q (q (w 0x1e421b6c2670fae 0x15dc1b6858b10ae 0x36c3bb436d8eee 0x124c1d886ea8c5f) (w 0x1baa1d8c0cf01ca 0x294395830d07da 0x10a43d683b11922 0x8321f6cb910a26)) (q (w 0x2c8c3eb8a8904ca 0xdb43bb83ed0f9a 0x15f43aa85130852 0x16743c882f907f6) (w 0x147c01084be841b 0x1f341d78557014a 0x189c27085330c5e 0x262c3e787d90f5a))) (q (q (w 0x282444e8b3113a6 0x15f42c3820d0faa 0x1ddc3c882f907f6 0x18f4188420d8b3a) (w 0x76c694875e8623 0x1cac01c8a090f9e 0x1d7c697831087db 0x13b41f687770c4e)) (q (w 0xc3439587ad0dd6 0x7c01080470092 0x7e50487cf0f9a 0x1f3c5d28b5b0e55) (w 0x1d7c31381fb1412 0x1ddc44880a505da 0x24fc3af4049890a 0x1734176808904ae)))))))) (q (q (q (q (q (q (q (w 0x1e44242801f0092 0x2eec3e7401f8faa 0xc42024c7d51412 0x2744e985b509aa) (w 0x1260248776861b 0xfb63ea85050a49 0x13563ea85e30f79 0x1aea292c43911a5)) (q (w 0x208c45d85cd8a7e 0x1fa42928523012e 0xfb412c813b0fa2 0x1f5443484d50872) (w 0x1ddc024801f0f9a 0x7c6a287cc8093 0xfb441087ac87db 0xfb600f87cd0876))) (q (q (w 0x135600f843b0f99 0x1f543d6868310a1 0x13541f68d4503f6 0x1f5c3bb801f0f9a) (w 0x26c3c843ed8092 0x135602680d9014a 0x1baa292c1e119b5 0x7c3e6852509aa)) (q (w 0x139460d87d90a66 0x1f5450487cf0fae 0x1241f687bd0eee 0x1eb428481068093) (w 0x1f541f687bd0092 0x110c3ea40498ebe 0xfb65d287d4820f 0x1e4419586951acd)))) (q (q (q (w 0x1f541f685ab1412 0x12602480db020e 0x22ba083cb610f59 0x1cac06c86eb03b6) (w 0x36c3bb873b0092 0x1f341a6875e83b7 0x1cac06c86eb003e 0x1f6406d87770092)) (q (w 0x1f540ed87d71836 0x366408387d483b7 0x1854434801f0f9a 0x1cac0ee87d50fb2) (w 0x330c4b241078092 0x28243e781070a62 0x21a43af80490e56 0x24243ea87d90c2a))) (q (q (w 0x28243e7875f024a 0x41e024872b0faa 0x16f43d6814d1b31 0x2b0c2ed835f0a06) (w 0x30fc1ce83e511a6 0x96450487cf0f1e 0x41c3eb843903ba 0x124395801f0f9a)) (q (w 0x1eb21a6c1fb0faa 0x1f341a6838b0d92 0x41c3eb8259003e 0x1f32083c75f0faa) (w 0x1d7a1a6c01f0882 0xe2e39581f916b6 0x76c3d6869b0f21 0x1f3436483ed820e))))) (q (q (q (q (w 0x24743e644d5803e 0x35421d83ed003e 0xca1f6c01f0f9a 0x1d9c04e876f0bd2) (w 0x13543eb83ed0f7a 0x5fa019c7d5020e 0xb2c2cd81b902e2 0x188c053826700de)) (q (w 0x1ddc0ed80490e1a 0x268a053c7d50066 0x34c05387d7069a 0x7c3e6806f0dd6) (w 0x152053c0330eee 0x29418880210a06 0x34c4d141078b6a 0x6e61b687bc82e3))) (q (q (w 0x1f64053801f0441 0x1ddc3de8593113a 0x1e42110c7d50066 0x8843eb8b2b14ba) (w 0xcc3bb81db0f7a 0x72c6cc42218faa 0xf8442386230592 0xb2e50487cf0a66)) (q (w 0x188c10d84230fad 0x1eb44dc85031662 0xcc3bb81db0596 0x16440fd801f0f9a) (w 0x884024872b014e 0x187460c421b8faa 0x1ddc0ed821b0fb2 0x29c04a81fb0066)))) (q (q (q (w 0x29c66187d50442 0x28243e780490e56 0x1e42019c75f0faa 0x110417d87cf10fe) (w 0x261c3d682990f9a 0x24fc04480950f7a 0x1e3c38682470352 0x236a024c0330276)) (q (w 0x191a053c1af0366 0x147c4358987122a 0x1d043d681fb165e 0x21943e686eb0e06) (w 0xb0430f81cb03e2 0x1f5c14d8049058a 0x1263ec870d0d5e 0x91c463870d10cd))) (q (q (w 0xe742df8516835f 0x2eb45c141db8bb6 0x11043de87030d3e 0x6bc3d6827b0fce) (w 0xb0430f82470f9a 0x5b40bb81e50592 0x1c3435787d70092 0x21aa024c7d90536)) (q (w 0x1eb43e78867055e 0x1abc02484ef09c6 0x1263ec80330e1a 0x13c40e780a70ab9) (w 0x1ef468a820c835f 0x1f3a106c2a317e6 0x18641628d371a5e 0xa6c386820d0fae)))))) (q (q (q (q (q (w 0x836024872b0fb2 0x86e2d2863d0e25 0x1eb43e784f91455 0x52c0a2803f024a) (w 0x6f4375821b01fa 0xb2434781bf0396 0xcc39584f10536 0x89a01fc70d0352)) (q (w 0x5ae0b5867b051e 0x176c34682530aca 0xfc30f87cd0882 0x6a413381a30fae) (w 0x83415187d1048e 0x22402487d90e1a 0x6fe1068089109a 0x176c2b189570371))) (q (q (w 0x1f5c30f87cd0882 0x21341238267007e 0x8340df82ed0546 0x9e201fc0490fb2) (w 0x7bc407819f0bd6 0x874103879105f2 0x15dc20c85fd0aea 0xdb4151809d04ee)) (q (w 0x6e62f5852e8093 0x72c0dfc8f302b1 0x8740fc875f0656 0x836087827705da) (w 0x1baa0dfc1e7037d 0x221c38681bf17be 0x81c0fc875f0656 0x43c13b82ed043a)))) (q (q (q (w 0x2344e641bf841a 0x9d4168823f0fae 0xa143ec84dd0302 0x1c343e8827d04fe) (w 0x1f3c103872b0f1e 0x7e4114811b0716 0xe2c3e7886d044e 0x85c3de8791001e)) (q (w 0x7e42fe863d0b4a 0x6fc3af82ed043a 0x23620c82770092 0x18e1a083bd00c5) (w 0x1be046806f0eed 0x24c3de845d0f99 0x1bc37580330092 0x1e42037c08d0eee))) (q (q (w 0x2b8a046c59d05b6 0xcc41998369114a 0x34bc3e784f90416 0x1c3404683dd092a) (w 0x23617783190e56 0xc2062c0c50149 0x45608a84bf0342 0x1d7a062c0c50c25)) (q (w 0x2a6000849b0152 0x24ac07581230e21 0x311c07d41a183f6 0x102c29985bb19ae) (w 0x6843af87630ed6 0xbc1e88b731a9a 0xf8429784bf01fa 0x16742c381150852))))) (q (q (q (q (w 0x4046875e81f7 0x68609286f2811b 0x1fac3b487ff0fc2 0x3ec372808d0faa) (w 0x31417e84e1017a 0xb5c5a4857d0b06 0xcb41cb83950692 0xccc28184f90682)) (q (w 0x24177849502d2 0x1cd46fe8780811b 0x1caa05ec7eb0ed2 0xbc05e80010152) (w 0x3640308aeb0062 0xf8404680a501ba 0x2d241a082fd09c2 0x16742c38115018a))) (q (q (w 0xe5c1ca834905ae 0xcb4199850309f2 0x160c24a816905de 0x87a030c0090afa) (w 0x18408b81ef0372 0xd2416b8b49022a 0x161c2c5859d0682 0xbbc0048495065a)) (q (w 0x123c23481a680c3 0x236395872d0e12 0xc5a054c2650ed5 0xccc19684f900c2) (w 0x186004849505de 0x2a05ec4410ad5 0x15c3fb40fb871e 0x5a61ee800900c2)))) (q (q (q (w 0x1d20d3c42f1ad5 0x1bf203ac00902d2 0x2154198836b071e 0x161c177859d0a0e) (w 0x184004849507ba 0x1bc444980fa82d3 0x20fa07dc5870662 0x1bf4040836b07ea)) (q (w 0x2061ee85830b3a 0x6e62ce83f50be9 0x157430c8533005d 0x34c0ef88d90eee) (w 0x126c25a872b0dd6 0x1ffa0dfc3e10002 0x1bd40ef8a37018a 0x15f40df87350fd6))) (q (q (w 0xfbc2c3859d097e 0x28da062c5830372 0x1cd43f586f503be 0x1bac29985e48373) (w 0x6e4000849b0e56 0x12fc06288dd005e 0x161c2be859d07c2 0x1cac26c86ea818b)) (q (w 0x136437a41bf8002 0x31428f81bf0e6a 0x2041c983bb0722 0x3ec270850309f2) (w 0xe8424a82ef00ea 0xf74004806100ae 0x2b5c3ff407582d2 0xe843fb88450372))))))) (q (q (q (q (q (q (w 0x12400087f68103 0xcc427084f90102 0xe4c1dd838f0722 0x2741b485e70dfa) (w 0x15c0b480750242 0x161c1ee849500c2 0xbbc004857d0b06 0x12416d80408093)) (q (w 0x114c25a40498b3a 0x1861ee86fc80af 0x27da03ac8890ffd 0x2062ef85db0a9e) (w 0x14d418489bd0805 0x14cc42c40c588d2 0x23439b40fb88d6 0x1cb439080d50e46))) (q (q (w 0xaac12b8656811b 0x35437d8b5104fa 0x439a84250e42 0x1c9c06c81928243) (w 0xaac46786dd04ae 0x48400e87390f4a 0x1cd4212872101aa 0x1104046401d8002)) (q (w 0x125a090c4850e6e 0x6ec4a6416988d6 0x29437d83488327 0x1c820dccb3301ce) (w 0x104438f41bf8ff6 0x1cc0b388b302a2 0x64c3918731037e 0x59e0dc86dd0e56)))) (q (q (q (w 0x2db20dcca210e5d 0x1e241fb836700c2 0xfda0efc16710a6 0x82e0b388530866) (w 0x161c04e84210c51 0xd142ce82f503d2 0x1cac0c9816710a6 0x7a6105807303be)) (q (w 0x23240ef80e9059d 0x18aa0f4c16703d2 0x39c253849f08fe 0x77c0b388530b52) (w 0x1c843fd86dd0002 0x59e395819303d2 0x64a0efc2a30241 0x1cb4039846b091a))) (q (q (w 0x77c38f872102ce 0x1cac0b3872d0002 0x7dc1bf8ce682cf 0x11042ed85bd0926) (w 0x11c4143823c8327 0x274469286031b56 0x1cac21287210e46 0x282439785330b76)) (q (w 0x109438481670e6a 0x77e2e981670e6a 0x1c8425080e10e49 0x77c39c861b084a) (w 0x6fa0f4c1670e6a 0x1b740b38735084a 0xef439241bf81c2 0x7a442981bf094a))))) (q (q (q (q (w 0x1c840ef87390c36 0x6fe0b38735084a 0x28e41c9865f0e71 0x362c36e86d90e4e) (w 0x12740708bed0772 0x188422983ad0942 0x282439781bf0282 0x59c39a84250e42)) (q (w 0x1cd400e86648283 0x504396872b02ce 0x7422b8742803b 0x1af4257872c8283) (w 0x1cac02487270e72 0x59c39a8a090e5e 0x20942948742837f 0x59c39a81bf0282))) (q (q (w 0x28240dc4141803a 0x50439b801d08c6 0x11fc39c81670e6a 0x504332872d003a) (w 0x4b200ec1670e6a 0x9245d14037806e 0x28840dd872a825b 0x1ca20a0c01d0e52)) (q (w 0x1cc390801d1626 0x1d1c39a41678282 0x6e600e87290baa 0x186c5b088030e4d) (w 0xf4c2ea87350b46 0x1ce40b3872d0e56 0x50600e87290282 0x210a0b3c8ff0abd)))) (q (q (q (w 0x153430041bf803a 0x17543968439120e 0x1cdc2dd872b0eb2 0x282439a8073037e) (w 0x1cb20dfc01d0e52 0x1cac42185d50242 0x743948a090e6a 0x4860a0872f037e)) (q (w 0x155a0a0c3af1959 0x45c11841bf874a 0xdfc6b7817283bf 0x10e4039808c83d3) (w 0x4842ea872d08d6 0x1ca439581bb1086 0x186c0dc4073803a 0x1994396872b0b46))) (q (q (w 0x7442180730e6a 0x2343e98738811b 0x6ec0398735084a 0x74394872b1086) (w 0x1ce4db81ba803b 0x1152046c5650739 0x2dc0494121889a 0x7e05b801f07c2)) (q (w 0x6e600f862509d5 0x17720fbc62517a1 0x1c2c04982a3090a 0x17fc401420b803e) (w 0x2a2c47785670796 0x82c00e8225112a 0x28418284e908fa 0x189400f80930f56)))))) (q (q (q (q (q (w 0x72106c1f70372 0x1f2c2998ba513e2 0x2ec41828b1b09c2 0x2ac20987ab0142) (w 0x1894106801f0066 0x1eb20fbc1f70372 0x1cfc703420d8002 0x1cf410687b71412)) (q (w 0x243b8420d8372 0x88610684f5003a 0x6e450487711c0d 0x3a4042423d8012) (w 0x10dc27287eb0216 0x2411e841303da 0x13840fb81b90c4a 0x21611080ab041a))) (q (q (w 0x2431280ab1481 0x172c173410b81d2 0x3a431285990be2 0x286c32287ca83db) (w 0xc14105801d13e2 0x1ef43d580a103ae 0x2140dc810b03da 0x2160fb801f10f6)) (q (w 0x82c085cb5b0039 0x7b600f80a103f6 0xf241198a51176d 0x2458d87cb0a52) (w 0x2cac2fb80e9094e 0x2ac312801f10f6 0x6e405081ed0826 0x214135801f03ee)))) (q (q (q (w 0x2fb41a788c8810b 0x21ec04284a70a26 0x7dc00480e9003e 0x1ecc01a401f8c4a) (w 0xefc336401f803e 0xf6c518403596e6 0x218a03fcb7300fe 0xfaa042cc9510f6)) (q (w 0x28600f80b703ba 0x89c12381f90431 0x3f424d81090552 0x4050814b196e) (w 0x52e00f80b707d6 0x208c5ad81090935 0x2dc27a800103f6 0x52e27a85970296))) (q (q (w 0x185c23f830511dd 0xa1408483cb0936 0x2dc1f584f50002 0x47465941b9803e) (w 0x20c432c8b1704b6 0xf401d80850982 0x8940a582470936 0x2840dc8a810552)) (q (w 0xc642428b7309ea 0x174c3a680010b2e 0x28600f80b707d6 0x20c408782311075) (w 0xaa412380850297 0x165c24284fb0212 0x7c05b83eb0002 0x6e602e849a810b))))) (q (q (q (q (w 0xc64050801d010a 0x14c430b8b9683db 0x9f414289bf0796 0x126c18281ed03ef) (w 0xfac0008319010a 0x28400e801f016e 0x325443d8e0a83db 0x78e2cb85c903c6)) (q (w 0x8c2ad807d0bc1 0xad441d88fb0052 0x1ba40f18831021e 0x121425684fb03c2) (w 0x7c05b83eb0002 0xc640dc80298396 0x7427781ed054e 0x7c05b83eb0142))) (q (q (w 0x43c36a82b480fb 0x126c27d88311076 0x1f430b87cb015e 0x12140f681cb054e) (w 0x7427780010632 0x7c05b83eb0142 0x185c123814a80fb 0x42404280290556)) (q (w 0xfac000848509f6 0x7da014c01f016e 0x7c05b83eb0002 0xa424d830500ba) (w 0x28400e84ef00fa 0x26c3d040298632 0xb62042c41300fb 0x2e7c22987170a26)))) (q (q (q (w 0x1f82050c413010a 0x3482084c0a101aa 0xff41a58345078e 0x52e0bb8cf1015a) (w 0x27ec013857507f9 0x3343ff81c317ea 0x11406c87690dbe 0x6e6034816d0f42)) (q (w 0x25d421f87970d31 0x29520e1c0f10232 0x204c2be81bd036e 0x16c66583fd00f2) (w 0x70c3ff866305ee 0x52c0dc84631622 0x104c055879f0632 0x3c08480850fe2))) (q (q (w 0x2843f087a1008a 0x28420d806901b2 0x1a6050841a801f 0x16c4fd806107f9) (w 0x10546f9405b80b2 0x303c3ff827d0906 0xff41e8857517ea 0x1644fd802700b6)) (q (w 0x9e3b487a10546 0x16dc02ccbf50ffd 0x1c5c52281e7021a 0x104c2be8d110546) (w 0x1e41c8839312fa 0x104c055806b1312 0x226202dc04501b2 0xf1c4c480c70192))))))))) (q (q (q (q (q (q (q (q (w 0x3641fe82f70016 0x1e7c1aa84448017 0x1f8408c80f10fe2 0x9c02d800b00c2) (w 0xc64050800f00d2 0x42404284130156 0x236a005c7690f42 0x1f52007c28b1942)) (q (w 0x15bc0a3400b8016 0x9e09d85a90cea 0x35fc6928287198d 0x24b42998bd71442) (w 0x11c41c3405b8b76 0x176a034c7b50a7a 0x8ec077407992d6 0x24fc45d8091016a))) (q (q (w 0x16ec45988e7001e 0x56a042c26503f6 0x1c627d81c700e2 0x19f2050cafb0eb9) (w 0x2dc3ec40ab8882 0xf943c240b58f96 0x17543af40c78f96 0x4263b080c98eba)) (q (w 0x1a6414b874f01e5 0x24dc5b288b30fbe 0x25c1e982590b76 0x96449f8ceb011e) (w 0x1ba405b86ea8233 0x52e087801c828f 0x1d7a06fca5101bd 0x16a4019415b803e)))) (q (q (q (w 0x6e61d98bb8836f 0x70e2e486170bd9 0x34dc24d8d2f0ebd 0xec40b341c78e1a) (w 0x2e6c02487ad075e 0x56c3e686190e1a 0x20dc2148ab30a3e 0x59e27881c70b32)) (q (w 0x1d7c24d823f0995 0x116430782d30a62 0x2acc41b83731962 0x40412785971736) (w 0x24d4116856707ae 0x1f4421d89571b5a 0x1f3430c870d0f1e 0x56c0b387bd038e))) (q (q (w 0x59c3de809509e2 0x71e0b0801c82cf 0x78e02980091039 0x3635687030019) (w 0x1020f3c4d30375 0x110c00e41df83be 0x294010804083db 0x7e61f1804083ef)) (q (w 0x189c0b781c9020d 0x152083c0e91412 0x82e65480558aaa 0x251c0de8b9713b9) (w 0x111c38b81a90526 0x83613782470baa 0x1eac3e383b3004d 0x1b44105820d0dd2))))) (q (q (q (q (w 0x7e40ef826709fa 0x9e0378107003a 0x41e0a884111165 0x8363e1875d0f96) (w 0x8342ea844713bd 0x91c0378b730416 0x187c0ef826709fa 0x9e36881f9004e)) (q (w 0x32a4105c5550081 0x316450d8488841b 0xe3421a815100e2 0x1eac3ae87cb1166) (w 0x1c43f542198012 0x1754319800309ca 0x6a40d1820d0432 0x2dcc30f86270012))) (q (q (w 0x13f4137824700de 0x9c0fc81df04ce 0x9bc38b8c4c80e3 0x7e603785d504d2) (w 0x3a45d8812f0621 0x245ee81a8825f 0xa4c0aa878c841b 0x43c10681570592)) (q (w 0x3a413780a510b6 0x9c038812f03f2 0x134006402783be 0x1a4c052885b0e1e) (w 0x36c0ef826709fa 0x10dc001400d804e 0x2322006c06f001a 0x12c402f83790906)))) (q (q (q (w 0x183c08b84b30b9e 0x6f410d8713079a 0x116c13482b914a2 0x20142d1826707c2) (w 0x21f413782950352 0x34504816f004e 0xf84006882903be 0x17e18f889c801b)) (q (w 0x21f42a2858107e1 0x138427884e70fd6 0xc13782950352 0x17c00481e3003a) (w 0x360ef800d00de 0x5c202fc1550e15 0xd8438e40718882 0x2c4361410f8dda))) (q (q (w 0x43c097c4410bbe 0x13f4123806f16e6 0x6a40d1802704ce 0x1bd2087c1df00be) (w 0x1d9c08787e10ce2 0x74013826709fa 0x294415c821b01fa 0x183c231826910ca)) (q (w 0xa540d4887d037a 0x77c137800d00be 0x1efc33886e8821f 0x6f43078463021e) (w 0x6a414a887d14a2 0x9a4137800d00be 0x9c0ef826709fa 0x99c03884fc801b)))))) (q (q (q (q (q (w 0x1c445986f880e3 0x99c27e82470882 0x1f74083876080e3 0x1bc5b980710fca) (w 0x1c613384fd048e 0x1c2083c4f10005 0x7240ef8027001a 0x1243d7400d8012)) (q (w 0x15405240718f7e 0x77c15e83f30da2 0x216c0204055801a 0x43e0ef800d057a) (w 0x1e820aac10d02c1 0x139c3f584ad105a 0x74270843709e2 0x43e0378003021e))) (q (q (w 0x55e0d481a3025d 0x1bc5b9810f00be 0x77c13384fd048e 0x28240b7815680bf) (w 0x91c0378b7300be 0x17e0ef826709fa 0x1efc02ac7e700a9 0x18743f285bb1362)) (q (w 0x3413384fd048e 0x43e01381df00be 0x100c21a8449193d 0x14d42b085670bb6) (w 0x4941828895099a 0x156013805482af 0xaec159870102a9 0x1efc00186cf09c2)))) (q (q (q (w 0x17c08787e100aa 0x77c0378027001a 0x3404c8040801b 0x9e35e87ca801b) (w 0x1563ff80650005 0x2d5202fcd0d0019 0x42a032c61d0262 0x6ec019410b83f6)) (q (w 0x17e02f810f8b52 0x1af4098c0490f71 0x22744008a090fda 0x16a401986b10b26) (w 0x12435841558b8e 0x68e085800c82c3 0xa4c06f871b0ddd 0x36c674827304d6))) (q (q (w 0x1f6c3d8846b075e 0x28240b781a30fde 0x15e40cb85a90066 0x5543118b2b0b46) (w 0x68e6a0815481bf 0x1d840d4c6bd0ec5 0x68c06f875b0eda 0x65c2d480331412)) (q (w 0x1240aa8b2b0b46 0x65e4dc87aa81bf 0xc9431180330d7a 0x1d7400f87bf0b52) (w 0x68e02f80df02aa 0x2e6c5938dd30a91 0x5bc0d187cb0b46 0x17c0aa86231412))))) (q (q (q (q (w 0x13b46ab40df81be 0x1eac2d1802682ab 0xcc19289b91236 0x14145d887bf0b52) (w 0xac3d5402780be 0x1efc01388b90d7a 0xa8c28280331762 0x9e2d4805f064a)) (q (w 0xae00e84e70341 0x189c45c87bf0066 0x16a419280270546 0x355a0d0c05f0eba) (w 0x36c14d806508c6 0x28240b7802b0f96 0xc94013801d09ce 0x17c4dc87ab0eba))) (q (q (w 0xae2d481a10066 0x1efc58d89f30f95 0x1eac01983050056 0x9c00e81a11372) (w 0x1d742d483250b22 0x26c020402780be 0x10202fc0270057 0x17e02f80db1922)) (q (w 0x274c032ca5d0d8d 0x9c06d87610c4e 0x14cc02482cc82df 0x24fa0d0c12509ce) (w 0xb14123857d00f2 0xcc0d0862713a6 0x5bc693827d01b6 0x9c2c9800d0b52)))) (q (q (q (w 0x17c00e80df0b76 0x1e6024875a80bf 0x14cc02f8c730065 0x3202fc0df0b52) (w 0x1d2a06fc0df1152 0x37c3ed80e90c4e 0x17e0138a0900be 0x1db206fc5050039)) (q (w 0x17c0138593113a 0x282408587ee82df 0x164c44e805f001a 0x193a085c16f004e) (w 0x17c0138593113a 0x11c35c416f81b6 0x164c44e810b02de 0x72013c05f004e))) (q (q (w 0x1b04579405f82ba 0x1b2c09e856d0b76 0x19a43378ca301e6 0x3ce08081fb15a2) (w 0x1ba2085c2f90db5 0x57637586f50baa 0x5be3af80010cfd 0x27a0d0c1bb0e99)) (q (w 0x126c1c1409f8c36 0x72628a82388347 0x2c12070c0e1066d 0x24dc0dd41df9412) (w 0x54e288815283c7 0xbaa0fccceb0375 0x15f43c3420d9412 0x86e2dd888c8433))))))) (q (q (q (q (q (q (w 0x2b42034c30900d1 0x13a43cc42218202 0x7ae0f5801c844b 0x720f2c1e50039) (w 0x142400e41f183e2 0x8c627d801c845b 0x72119c5070039 0x13400e42398a02)) (q (w 0x146028801c809b 0x72029c0530039 0x43400e4047808e 0x4ce099801c821b) (w 0x72088c1110039 0x56400e404b8096 0x760af801c82b3 0x142a09ac13b0269))) (q (q (w 0x1243ba413b8276 0x17045ff415f8ee6 0x1a8c0eb849a8477 0x8fe01484b4847b) (w 0x83210fc329043d 0x1dea124c29f0a8a 0xa92133ca09004e 0x6fa134c11105e6)) (q (w 0x78449041bf8a6a 0x22cc21a8c5884d7 0x11c69a426f8782 0x9be132826e84e7) (w 0x84213dc0010f55 0x9440fe8cd703fe 0x5e2143c6530c7e 0x24fc33580910116)))) (q (q (q (w 0xa3e12b8cfe82f3 0x25ba149c0df1801 0xa5611884ad0222 0x16d2153c0990b41) (w 0x52c3ca42af81be 0xad608880408567 0xae66ac81cb038e 0x43604c810d042d)) (q (w 0x16d215dc5e906e1 0x139c0a442bd8c5a 0x2dc43bc42c983ba 0xdd2165c761004e) (w 0x37c4c5857d03b2 0xaca0ecc2cb0112 0x7660ec82b381be 0x37c0a588270b65))) (q (q (w 0xf4c52c81d9063e 0x7660ec87bf0376 0xb2e0e38d5300bd 0x6ea166c0df0b5d) (w 0xd6464f41198232 0x14c50482ca859f 0xae40dd42d1845a 0x52c02487e50f7e)) (q (w 0x14c01387790526 0x1d840ec82d1045a 0x28243f986ce83b3 0x49416442b98a06) (w 0x1f6c15c80390ec2 0x76401387791412 0xb2627680c28573 0x1f6c0ec82b90f5e))))) (q (q (q (q (w 0x16a0ecc7611412 0x12d43f187dd0f26 0x1c202dc1d90fc2 0x8944df42b98006) (w 0x1d8447382b9060a 0x7643f084b50fc6 0x138c02d8779001a 0x311202dc1d90fc2)) (q (w 0x355414482511502 0x9bc15cc1fb0b76 0x1f743c982e5071a 0x1f8c2dd8761001e) (w 0x9be0ec87e1096a 0xa1c32e80050109 0x1e4c473800f04de 0x1f8c3b085bb0fba))) (q (q (w 0x16c0ec87e1096a 0x163df80490f5e 0x1400681870ef1 0x1f8425a87e30ec2) (w 0x97c10d400583b2 0x234419f82010cde 0xa14430887508de 0x1f743c9800d0ef2)) (q (w 0x1f142dd81e300b6 0x1f8c3b0800507a6 0x2160ec87e1096a 0x1a245b282b91275) (w 0x1f1404288e7001e 0x1f743c9800507a6 0x1f8c3b0805b0b76 0x160ec87e1096a)))) (q (q (q (w 0xa0c12f8abd0551 0x1f8425a87e30ec2 0x190c3df400f83b2 0x208a02dc089013a) (w 0x3c3bc40858506 0x344958760801f 0x12da0d5c1ab001e 0x13404184b90332)) (q (w 0x12b42ce80e503e2 0x147c1d083b30dda 0x1ebc27785590aba 0x208c3b040838092) (w 0x3e007800d0356 0x6600d80190361 0x1efa00dc0470d9d 0x14c417e808312c6))) (q (q (w 0x7426b84db0396 0x1f942d38231095a 0x6c0ec87e1000a 0x88200dc00d135e) (w 0x760d8893f04a2 0x3c3ee87930e21 0x40a041c1fb1522 0x148414b87af05fe)) (q (w 0x35a412980490d02 0x404110813f0c6a 0x1f8c3ee87930106 0x2a44278800f096a) (w 0x24ac08387bf03f6 0x20e04581d90fc2 0x34fc1ed817301e5 0x24fc00e813d04a2)))))) (q (q (q (q (q (w 0x19ac49580830362 0x1e4c0fd801b09e2 0x130c006800f0fba 0x7643f084b50fc6) (w 0x761288ba28037 0x20e2e181530aad 0x19a00dc01b0ec1 0xf641c482631876)) (q (w 0x28c44df8409026e 0x1f8c3ee8793044e 0x7643f081fb096a 0x6c3ed8305001a) (w 0x1efc3b080490f5e 0x7643f084e30006 0x10200dc01b0fb6 0x88c03f40f3808e))) (q (q (w 0x54e6c08c9e827f 0xba46ce80bb0e0d 0x1f743c9866f0d0e 0x96448c837d001e) (w 0x1de4278810700e2 0x12d43f185210036 0x1d820ccc1d90fc2 0x1f8c2a5819904fe)) (q (w 0x1de40ec87e1096a 0x24f20d5c1010036 0x96448c81ab0176 0x12d43f1801b0ef2) (w 0x33da0d5c1d90fc2 0x234c2ed86c102e6 0x6620f1c2591292 0x8ec66b82151a2e)))) (q (q (q (w 0x13c403881e30356 0x3c3c981dd020e 0x1de425a87e304b2 0x1c60ec87e10036) (w 0x12d43f1818f0ec1 0x7643f0801b0ef2 0x194429f82268333 0x7ec4a08017020a)) (q (w 0x1f8c3ee81830ec2 0x1f8400d8779096a 0x416038819903b2 0x250400b80bb03b5) (w 0x96400787dd03f6 0x41449080710332 0x7643f084b50fc6 0x3e3b0801b0ef2))) (q (q (w 0x8c4079813902b1 0x5b40c8819f0972 0x52c10b85fd04ee 0x2ee079815880e3) (w 0x5fc30581bd0382 0x17f41ea80710dfe 0x52c2ba863d0b4a 0x18c400287e50e1e)) (q (w 0x16c0ec87e1096a 0x1c600782770036 0x1b3a082c2791099 0x16c0828207054e) (w 0x1f8400d84b5001e 0x340c296410583b2 0x182c240839b110a 0x97c154827d0c1a))))) (q (q (q (q (w 0x7742bf85850b12 0x1c408387bf020a 0x6c3bc8631001e 0x12d43f180050fca) (w 0x1b3a00dc1d90fc2 0x55c3ed84ad03de 0x6c10f8247033e 0x1ebc3b081050226)) (q (w 0x41c27887bf0092 0x1e4c007805b00e2 0x12d43f180050fba 0x552007c1d90fc2) (w 0x6e18288ef08c6 0x1d7202dc0490f75 0x5fa038c775003e 0xb1c2e8854503d6))) (q (q (w 0x2322082c60d0c1e 0xee2089c17b08fa 0x232209cc4a10896 0x4e4252415588f6) (w 0x66c0e3413988fe 0x1a2c3ba4157832a 0x64600787cc82db 0x6563ae80030ebd)) (q (w 0x1aa419f41998d66 0x6160c282be8337 0x67e359850d02d9 0x6e426282350561) (w 0x192406b81e108c2 0x1ef40628b07075e 0x5f40cf87ab0f82 0x1acc0b681fb16e6)))) (q (q (q (w 0x5620cfc1990322 0x9fc60241ab8296 0x155c28f850f0be6 0x10a423a838903d2) (w 0x23346058493081e 0xc5b985a911da 0x5f42fc80d5075e 0x70627e83210d66)) (q (w 0x7060e084391a89 0x70435980030f59 0x63413f814c8383 0x1e941af82b108ca) (w 0x78423081b917ee 0x1ef4324864b01ae 0x7043d587c1075e 0x67c0cc8b730d66))) (q (q (w 0x35e0c886b302da 0x17320a6cbc50fe9 0x32406b418d86ae 0x35c2d488f71712) (w 0x35c2ea806e8193 0x14d41a340c98192 0x2fdc15485230366 0x1d720ccc1e10372)) (q (w 0xa5a0cfc7bd0052 0x192419e8c9f1a7e 0x76c15083990332 0x24fc45d8085002e) (w 0x1f243ae81fb0f52 0x1f0c24285f9033e 0x1f043de83050f16 0x66612b87ab0d66)))))))) (q (q (q (q (q (q (w 0x6e43a885230d09 0x158c2c641b38766 0x153c15085d9193e 0x6cc32483ab0102) (w 0x1e2c3e189bf0a6a 0x28ca040c7ab060a 0x1342a981ab0236 0x72c0f086e90c92)) (q (w 0x17e43ae80810552 0x67c3e487c1090a 0x1ef406b87750332 0x97c35980c90f56) (w 0x1eac3ba819f0f92 0x6c2040c0d70192 0x6453880130022 0x1e2c05582fa8023))) (q (q (w 0x10ec1d840138f92 0x1eb40ca80ab807e 0x17e435980030f9a 0x146c29340c98102) (w 0x294044805d127e 0x1f0c2fc875d01b6 0x1efc1d783270072 0x1f043de84e9060a)) (q (w 0x17604080c90f56 0x112414b864d037d 0x99417d80910116 0x1d743d481fb17aa) (w 0x1f24274878b0f86 0x24c2ea82a300e2 0x107c04985d50f56 0x204006808100ba)))) (q (q (q (w 0xc28687cc80bb 0x68c1f287ec8103 0x20427084e30fb6 0xccc16e832e8103) (w 0x14c07181f30772 0x206040805d0466 0x206040807b01c5 0x35408f830f16dd)) (q (w 0x1d740fd8b070f52 0x1efc3e0878b0f86 0x32604087750f7a 0x35e0f983b91141) (w 0x14d462c411b8c2e 0x10340f0855d0abe 0x2e4c1d083b902ba 0x208c214827f093e))) (q (q (w 0x5c06e847f03b6 0x7ec0c78941160e 0x46c3e482590eba 0x1e2c3e1805d0b52) (w 0x32404087750f82 0x84409382908193 0x138c064411b803a 0x343a040c0810f82)) (q (w 0x126a064c4391292 0x52c165411f89c6 0x20402e80530466 0x3c606a80f08103) (w 0xfc072845d0dd5 0x292c0c8819501cb 0x49e04085f909c6 0x254c04482690081))))) (q (q (q (q (w 0x49c3ed81a30f9e 0x49e02e80530466 0x49c0ccc5d50125 0x201c0ca41278102) (w 0x7c402881c6833f 0x79407e81c680a3 0x2e9c1238a111176 0x4c5cd861900a6)) (q (w 0x2043e080090eba 0x49c3df805d0466 0x3a468a80a48027 0xa8c03887c900a6) (w 0x4c02e8081024e 0x18e2009c1270eba 0x21e434c824f0b8a 0x204009800c80bb))) (q (q (w 0x1dcc277816c8027 0x49e2e688228103 0x1d5a0b6c50d0321 0x1ec3bb8783063a) (w 0x4220d5c16d0ef2 0x23dc0d584851712 0x3920d5c5a90356 0x6ec3e6875f0bf2)) (q (w 0x2a406440e58356 0x3942e98191012a 0x2ae05587ac8193 0x36c04480f30149) (w 0x2ae0c880ab12a6 0x640478cab12c5 0x312c0f389530162 0x2ac18c886b07a6)))) (q (q (q (w 0x7ec2e981910872 0x130c2fc80e50192 0x6ac0cc81ab0026 0xdbc5fc82168033) (w 0x9dc25c84bd005a 0x2ae25682310296 0x12b40a582771019 0x39621c80c98462)) (q (w 0x6400984470191 0x640dd806e81e7 0x64400c801301ca 0xdbc2f7821681cb) (w 0x9dc25c84bd005a 0xb625682310296 0xdbc297805302ad 0x52c13b84b9097a))) (q (q (w 0x9c20abc239095a 0x74c0e181c50a52 0x2430b8321192a 0x175400c80130b4e) (w 0x3cc358401981ca 0x11a424840198032 0x3c46bc8445074e 0x1e2c3e1875d01aa)) (q (w 0x1dd4072c7bf0f7a 0x75a079c01901e3 0x2c0454a41ab89de 0x1ba414d83b501a6) (w 0x169c30c887d03e2 0x3cc00c87bf0026 0x1d7418e87bc81e7 0x643df80f30f92)))))) (q (q (q (q (w 0xa406b87aa8367 0xa630b875d0f7a 0x63206bc0190366 0x5c0ed80c1029e) (w 0x1f0c12c80851282 0x6360fd87c917fe 0x2a2443e8a4f0209 0x187c2d3847f0536)) (q (w 0x240c68775111e 0x1d740d984850026 0x39206bc01901ae 0xb43ba40e58032) (w 0x4c07980e502ae 0x29ba00cc0d70032 0x241908c950242 0xb600c80d70026))) (q (q (w 0xb406b80ab0025 0x6600c80d70e8a 0x2dc016c1670eed 0x35e071801902da) (w 0x185c53a827d1825 0x1ddc5c4819e81cb 0x3ce06b85d50332 0xe9401d8303064d)) (q (w 0x165c29481c2820b 0x41c072827102af 0x41c0cc87770242 0x38c2d38c950032) (w 0x1ba06bc0d701e6 0x35e00c80d7020e 0x6406b82370f7d 0x3ac38840e384ae)))) (q (q (q (w 0x35c3ae40e583f6 0x48600d823c81e7 0x1e34697886d0f81 0x1eac07280fd0b2e) (w 0x38c3ba86190242 0x13c43c587c30f92 0x6407981fb1522 0x10a071c0d70f7a)) (q (w 0x16f467040438202 0x176c00b808b0a42 0x2f430885470162 0x1f0c07182650882) (w 0x7ec54887bf0f16 0x35c3de801901e6 0x38c00680f081c7 0x35c01480e381ae))) (q (q (w 0x19a014c0d70f92 0x34fc19a88eb02e6 0x9fc03b82210d56 0x9642a5818f010a) (w 0xe8445040f189e2 0xa6c5cb85310aba 0x19ac07887750c3e 0x1f0c2fc80f303f6)) (q (w 0xa424284f10f16 0x6406b87bd01c6 0x22ec09e892a81e3 0x72c3ae8e17048e) (w 0x3c40ee87750c3e 0x3c607180d70032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102516093015),(1,6980034645),(2,123153825923159),(3,2231327531125035324546893402669072),(4,163),(5,9335169473727267676225),(6,1581108),(7,15033172055),(8,3837359656631307509765),(9,1148544363044741160),(12,140201960611880),(13,633902372972501819285100224553),(14,68723436593172),(15,139103321989175),(18,8486403099393105141824),(19,2040001),(20,140201960636537),(21,1745045),(22,77078355597916745127862313),(23,139649050722388),(25,983126),(26,144297005019182631150448742424893144055812),(27,262464748901864310168371920935),(31,869282697469149239),(32,132),(33,178279385437004310549113151494),(35,9195003944),(36,1745097),(37,110510113595432),(38,9731907624),(39,314468810091798112895806922805),(40,8560194579840212541480),(41,13490004008),(42,76775940166527386445865045),(43,1139532216054784096),(44,9372062948127100297269),(45,139652271947848),(46,144294678971646624732148076455729546969092),(47,1044926384022028328),(48,117112150016204),(49,68009715026025071334457476),(50,135803981529142),(51,17614218290707897049534109230584750124),(52,572025879065714767),(54,68725986893856),(55,704564),(56,1139534415010627648),(57,5839167541),(58,76775939671074799968976928),(59,14905446628856175190060),(60,14294777910),(61,139102449565760),(62,136353737252984),(63,17614360247762943568253731529174646788),(64,954873085051215936),(65,171523084306344884449166919560154700955689),(66,35737819324463),(67,87970862923792),(70,563017579560869933),(73,1013426477343907926),(76,10000310324),(78,14295408692),(79,140204444491995),(80,1135023660840230966),(81,65799321355020657353726916203624054788),(83,61026586763311),(84,138542559182901),(85,9298199461225191342120),(87,572013783363952702),(88,53332488675407),(89,4612235514761699729416),(90,139654957006974),(91,16979255381),(92,69827377242133),(93,96768164659240),(94,68725986730004),(96,51131653275669),(97,3837386685926861103145),(98,468430992605634639),(99,628943665476795075799815036981),(100,8522958762590473715752),(101,314474553374853466127446908937),(107,140201960611925),(111,16712015912),(112,123709823770769),(113,140202766663801),(114,262474722835028543486132781062),(117,3837170492802037260324),(118,21103644531930654356122563617545666566),(119,17613609726801645458228834252303253508),(120,140201960611893),(122,1148541614937571521),(123,149741855825782718108923087000120150310956),(124,572013783833567273),(125,69825901371479),(129,97926828689894800309157892),(130,468417796855111687),(131,66526292647977),(132,116556353503286),(133,7859051647111944708156),(134,103363018915880),(135,16711123029),(136,11074052136),(137,9445746398265291145376),(138,73752813807614341028053125),(139,11074052148),(140,314468809722822688579541983285),(141,171523084265780065543467763242172378611732),(143,139103656943721),(147,262462935402449919082945093636),(149,2150190453584585946956089062998020),(150,35738087759892),(151,4612122915424428326958),(152,138552760303688),(153,127005338427432),(154,11678310441),(155,8255103046),(156,9445881507353623863456),(157,1117020816129196073),(159,17614360247762943568253731528771952644),(160,544996035299909705),(163,139102449172496),(165,11073388584),(166,138551350878261),(167,51130982113313),(168,69827377856572),(169,32734795242288337422743018450180448322),(170,1148541615004664012),(171,1148557008301686989),(172,792724804889280552),(173,139103321989206),(174,1117016416874266640),(175,105558754000960),(176,16913080444),(180,69827377766487),(181,311992928795580097400844697644),(183,16979533878),(184,6510313489),(185,57180980633648),(186,436899747497435209),(188,309517048753911832197921652777),(189,1153045214363558048),(190,109958344278113),(191,102266259734690),(194,57179973853229),(195,69827377504311),(199,562985691240636452),(200,1835104),(201,4612122903879489126432),(202,14227931190),(203,1153058408032272456),(205,262470492037476332793661702193),(206,1153061707439792191),(208,68177841971287),(209,139103657689190),(210,117111142457365),(211,262472608211071987804788867116),(212,8486074284391222812726),(213,76473081355648603488067639),(214,30239925592079),(215,4464472384048028049449),(216,30240126828564),(219,2039894),(220,486445939260137489),(221,8322211925),(227,1044931881580167208),(228,4575346525265165926444),(230,436900845800841269),(234,35737148137504),(236,136904230830167),(237,20771337597356400662571190830609244164),(239,9445881521099935301838),(242,106114751782952),(246,16712122408),(248,106114751537192),(249,140204712927451),(250,572024777003687974),(251,11074273428),(252,4685864854624353656887),(255,1315075283132653589),(258,32039928803546089866297350),(260,2576175536713438473953523349798958),(261,14295310388),(262,77077802691066369758724286),(267,103365100077108),(268,9408911450314413629510),(270,1098976176620339252),(272,262460819782265594581468094482),(274,2576175541247685173355517024067628),(278,136904835670056),(279,4094124087),(280,15638257704),(281,15638011944),(284,128108608430120),(287,9334597489634342150199),(288,9076897086833220346011),(289,68727664451629),(290,9445881522747994783951),(292,9408879932265995960495),(297,8389361723),(305,563017027187785773),(307,16710942784),(309,562985691106246673),(310,97926828689898649003040838),(312,1148541615004549206),(313,1013427027099820072),(314,139100905906228),(315,2007092),(317,9334953287748799856712),(320,14905541226988472623148),(326,247725470047838217),(327,68725181521973),(329,17114800168),(330,127007888285736),(332,68009198341528078252580924),(334,314474552969110681943133405239),(338,76170886807767536089759877),(342,292768064666337297),(343,17181909032),(345,136903492272168),(346,1351720),(347,35738289143849),(349,9482765981704517034036),(350,9372081033455318335680),(353,2150083988323245075547699384827908),(356,463918595274367017),(357,1044961568394117160),(358,1153058410315284520),(359,2555846082366163945044986089291842),(362,68725986828320),(367,414377900130246676),(369,382851053202612229),(376,8389402689),(384,572025876515356727),(389,4685941425712683999273),(390,1153058410180812852),(393,13826064583),(394,15436677319),(397,572016533283668015),(398,4612122915423690072104),(402,116556286443604),(412,1148554259522396280),(413,9150598490336890331256),(415,15053020595190753755202),(417,436884902009708561),(424,68723839320112),(425,139646433140789),(429,3910988997042844803076),(434,38387453335714109019439118),(440,120960574963764),(443,16913375373),(448,572013781216280623),(450,8302016734450324480084),(454,69824827482185),(462,563000534513369133),(465,436900846203641888),(475,68725651234869),(482,116556621856821),(485,1144038014638342265),(487,9371513496330056687701),(490,77078097897519442973646900),(495,14631469267),(500,21103705478203434273073711671106961428),(501,1139516266961862720),(511,1130537661654278292),(521,139104865648760),(523,59927746158624),(527,1035951623581409382),(531,572025875709927444),(533,77078356169914583492591688),(536,2535563671855448907461402672087084),(542,68725986926652),(551,572025876515315765),(559,9445867996554674692256),(560,436900845800923153),(569,105785658358789363949223996),(572,544992184458731561),(579,144297005506052080687230254271076388880450),(580,69826370822199),(588,123709353992340),(589,139103656943718),(593,1135026966690889852),(597,906210193905181372408134221865),(599,139104932864213),(602,139103254290528),(605,129757942939812),(608,1823994134176776196),(610,436899746289295377),(611,69827176153135),(615,468430990793498671),(616,9482761497898582278336),(635,76170813038785297184989271),(638,16912449588),(639,463906499438387236),(649,14765695109),(652,88253614212431009995194372),(653,468418345939951663),(654,468412297619251205),(659,4649056922774018629678),(661,2576175536713585984845821832970284),(663,138554371571884),(672,13503584176538181550126),(682,117107183362100),(697,70126220505428727356186679),(698,116009483796532),(714,117112082825268),(719,1139514621251829812),(722,137999716352052),(726,614092012668444263693063585925),(728,4686035980413466746921),(730,17181909224),(731,1148553160883421371),(737,562993938785738793),(739,138555176222816),(742,262462935697606831461552660484),(746,123703179010133),(747,21104030006664844438919634463823945772),(761,626472622282292606750177099964),(765,47834259333127),(766,124805576818740),(770,990909026882584628),(772,120960574365829),(776,68726725287989),(795,69825498570814),(796,1787965337157812228),(797,70126220505421030774784055),(798,135800693096500),(800,1842008532686258180),(804,257522661221307970811783872528),(805,463918595744276548),(810,3252517),(813,1139542110049198132),(815,1148557009912447198),(816,122105418783588137889562668),(817,1148554259388268664),(819,68725986951233),(820,1783483730447679532),(821,562979093835259945),(822,1819512527466643500),(823,1842030525603495980),(825,4161232951),(827,14942340130748496445506),(831,16980279350),(836,391858251249393671),(840,1139548159443697837),(846,27112816739),(850,887277852243435580),(851,9150683996048519929873),(853,3318111),(856,16913170556),(857,126457259958377),(858,12885983296),(859,16912515196),(860,17046732926),(862,572013784035156041),(863,37480722203628425615786028),(864,4612240021110173220910),(865,37782953690057279629918254),(867,1081398),(868,68725986893889),(870,38085074315868360375943212),(872,1187892),(875,572013783632502857),(877,7859195771097120219196),(879,9408839372927153684625),(895,140200551743650),(898,572025876515315744),(904,32038969437732522441342982),(906,35738289045525),(908,123709756710964),(925,105561505579069),(930,15101141044),(932,1044942877569163397),(959,4685891865225860669488),(968,1081430),(973,50583239565331),(976,16644079736),(978,53330676531217),(980,468430991934283783),(1021,8389140497),(1028,69827377741886),(1029,17114800329),(1032,135802303840308),(1033,56631157776457),(1034,1071984270166614182),(1036,1139547610023633044),(1037,572025876515373109),(1039,68726725124156),(1041,4161200181),(1043,9113736524087724113972),(1047,9298194951023394496617),(1048,9372085527150213128245),(1049,77380587633858429014261812),(1052,9298276022413487939634),(1054,572010483352567863),(1056,1157562001888608320),(1059,1135023660101705778),(1060,140202833838273),(1061,140204713124072),(1063,1157494381789249600),(1070,68723839148049),(1071,123709756711120),(1072,572024229194113079),(1080,139104663568468),(1083,4686036001855420047430),(1084,262470492037476332793191841836),(1086,140754602696880),(1088,572010485164728393),(1101,1035937873579024438),(1103,1153045210403151953),(1104,140754602959056),(1105,69825297309758),(1108,69827377766453),(1112,121504424476732),(1113,69827377725500),(1114,571992890495352870),(1115,16712122600),(1117,32989040255012),(1119,53330676514833),(1124,14631420108),(1126,53332622778400),(1130,68726724984891),(1131,38387195238940657437827113),(1132,35737685065760),(1133,34088551882790),(1137,262470492258846274375257702404),(1138,1010192321501883865282869149762),(1139,572025875844210733),(1141,68725852823612),(1144,68725986951200),(1146,572010484829167686),(1147,1117016416874659904),(1152,53332488618049),(1153,77078356151939224357576866),(1154,9445881522748867059900),(1158,73753035303663852841246770),(1164,35738154770464),(1167,1153058410315186389),(1169,562985691106320416),(1170,1121520015695740980),(1172,8302030245798761529416),(1174,68727664549933),(1180,4685936913317500477481),(1182,563009331411722260),(1183,32989040254996),(1184,562985691240636436),(1185,468427692459999300),(1186,468430989786751023),(1188,68725651431484),(1193,53332153114644),(1194,1153045214564819104),(1195,53332018872340),(1198,1148553160883396798),(1202,9445881522749001547966),(1203,53332153114677),(1221,136905708339413),(1226,9371666646757148000272),(1231,8191336257911895883918),(1236,557140121178697764476503466025),(1239,11207630901),(1241,69827377668149),(1243,68725315903541),(1244,17181909193),(1247,495453140528324678),(1264,4362510353),(1268,53332622778433),(1270,314470321470415540720478142508),(1272,4058752127206894788649),(1279,1153045213624926303),(1284,2040039),(1288,1139516821281816738),(1293,1035944471051493460),(1294,571992890830938153),(1298,1139534964834541732),(1304,56630687973449),(1311,57179973722149),(1317,66527366406229),(1327,69827377872958),(1328,138542827675702),(1329,1135033556780195901),(1330,1135017062092513341),(1336,468427692459982856),(1342,7181500464),(1344,4161200147),(1345,69825498669088),(1349,3837386691973973729321),(1350,633902378470284644474674446456),(1352,30239925542919),(1354,9408979023552426025150),(1358,9335169515514951745656),(1359,7181500496),(1365,8389484636),(1370,8560302672830822645896),(1377,68725651284027),(1380,8523702366),(1398,68725987065888),(1399,68727664812097),(1400,122408425186410819356295234),(1406,68723839180832),(1411,463906499438460975),(1421,140204444647649),(1426,17114800353),(1432,16712122569),(1437,135805256892580),(1451,563003285842878496),(1452,53332622712849),(1453,56628540227625),(1454,69827377668161),(1460,69827377725505),(1463,35737685082132),(1464,35737819324436),(1465,67),(1470,53330676531260),(1471,68725986828350),(1472,1013431976714305617),(1476,46733606707253),(1481,1013431976714641553),(1483,1153061708313141438),(1488,32038969464754120205443078),(1495,572025878461554743),(1497,140204444549345),(1501,572025879065534519),(1503,1153061707440586897),(1505,623995532835135325159973953700),(1506,105561505751093),(1507,4686035998007800373303),(1508,7859195749650737307698),(1513,81917978796085),(1514,68723168157716),(1519,35738154827793),(1523,9445881522749001294017),(1525,1153061706366836926),(1526,1153060607123661005),(1528,1153045214564843713),(1530,69823350890549),(1534,495453138984640553),(1537,121502545084448),(1540,53330676457513),(1544,562985691710398512),(1547,468430992672481327),(1549,17114833145),(1552,1148557009039925461),(1565,4612235514761699729478),(1571,563017029805056045),(1575,69825498636373),(1578,121504558719036),(1580,37782953658532082238308398),(1583,423386197420032007),(1586,6510329873),(1590,1148554810553598177),(1599,68725987065929),(1605,14905446623357811671084),(1606,1153045214430617760),(1610,1148557008704381135),(1612,33539064520742),(1614,40545916528959928319303275651009159238),(1617,3691298835),(1619,59380607868976),(1621,30830486416546749686530052),(1627,4464575966839121977352),(1628,57179973738535),(1635,2576128491667288936085707345477676),(1641,1112523263144796361),(1642,9298059812248247607377),(1644,163426221028544491710826299398),(1645,495453140125556784),(1646,495453138783379504),(1650,3837359664329499680836),(1651,68725987065921),(1662,119687567288493311217205314),(1670,8389304373),(1674,81922005327925),(1683,463904850171043881),(1687,56628540252201),(1688,8523571287),(1689,314468808947924322346483359762),(1691,9408979015304142626978),(1695,6308945939),(1699,15089914069593136472110),(1703,572010483352526896),(1704,571987392802971689),(1706,69825297080375),(1711,3837206520499544596488),(1720,60480119504941),(1723,53331481927712),(1729,571992890495377449),(1732,8818012098225100103718),(1738,14942159966418610733060),(1740,495449290224042025),(1744,4685936918815998222391),(1751,56630687998025),(1752,140204713124041),(1754,486445939729899561),(1781,46733271162933),(1785,9150620954450769625161),(1786,53330676514864),(1790,4685936901221664596009),(1794,126457259827241),(1796,1035937878343753792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598645 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x329c2ef82cf0809 0x148c2b185bd1b6a 0x3ce0ee825d125a 0x3c4006885d0ee9) (w 0x48606b80190052 0x1eaa0b3c17308e5 0x10a462c8b9305fe 0x158c1ec89490bb2)) (q (w 0x97c0b384050812 0x13c43e180770d56 0xa423f81dd090a 0x17e400c878b0f7a) (w 0x9fc09086e901c6 0x3c400687750506 0x1f0c07980d70eba 0x343ba848509e2))) (q (q (w 0x1ef4071802901e2 0x17e400c80d70f16 0x343ba81dd06a2 0x3c400c80d70052) (w 0xa600687568033 0x64a06bc1fb0cd5 0x4440e340e384be 0x38a025c04b0466)) (q (w 0x41426040e381aa 0x94c361808b0cda 0x99422080bd0c22 0x2dcc071877281e3) (w 0x41611884b881e7 0x2322090c5910599 0xf0c46441678a52 0x10e43c1416d877a)))) (q (q (q (w 0x1da20b9c7750ef2 0x32e41b2401f803e 0x3da0c6c28b035a 0x1d2429740f7982e) (w 0x12e119804b0976 0x28420bfc00902fd 0x242cf41938012 0x67e0048d368333)) (q (w 0x20ca0d9c0091205 0x2437f41bf8012 0x2600486048383 0x1ff20e1cd0d0f8d) (w 0xb7c43c41c59a1a 0x11b41278261012a 0x257405641cb88ce 0x70e02481c2815b))) (q (q (w 0x12920e9c2571079 0x15c41ff41d782da 0x12b42ce810483c7 0xebc03a87d4820b) (w 0x64c16240758f6e 0x21f406d829b03ca 0x1e0403a81938c32 0x169c3f541e58ffa)) (q (w 0xa6c0fd8a9516b6 0x2a720f3c4630ed2 0x1fac0d985a717ce 0x1d430c81e71026) (w 0x21c4209878103ca 0x1edc3ea81bb0ffa 0x1fac14a87a080eb 0x104c0c987ff0d7a))))) (q (q (q (q (w 0x1e043db87d50ffa 0x34fc07688ba8367 0x11ac0fd8307044e 0x10243cf87f10faa) (w 0x3b63ea87b708d6 0x213c14d819f0589 0x2d6c3f580ed0ffe 0x33c3fe878103f6)) (q (w 0x1d63b481b300ea 0x1f606d807d0149 0x1ff4209804900e9 0x1fac697876880eb) (w 0x7ec03e883881db 0x1da403a87810ba6 0x1bd402287a080fb 0x1d403e844102e2))) (q (q (w 0x1f60c987fc80eb 0xebc23580bf0921 0x1f543db87ff00ea 0x1f543ff87b71102) (w 0x198c12280ec817f 0x6ec438890500fa 0x17e44278a8d0faa 0x1ff42098075048e)) (q (w 0x1d413280bf0f02 0x9943fe84130092 0x95c45f407580ea 0x2c37a407d80ea) (w 0x2e3db807500fa 0x1d400586c90ff9 0x2bba005c0490f6e 0x29203ac8790b7e)))) (q (q (q (w 0x1cc3e3407d8056 0x1e82005c7d50016 0x2c3c087e104e6 0x3b630f8138817f) (w 0x1f843c0801f0389 0x2fe05f87c70016 0x32345f6833b0791 0x27fa09cc453094e)) (q (w 0x34437a8baf02da 0x5ec09c87fd0e0a 0x64e00587e101ba 0x18ac41880af0fd5) (w 0x1edc08c87c70326 0xa8c3ea87f10f3e 0x4663ff82850016 0x1663b48059017d))) (q (q (w 0x1ff437a80d104d5 0x5ec45081390676 0x1f5403987c701ba 0x16b209cc00b0fc2) (w 0xc41fd83770b0e 0x1e8414a82f90222 0x11c3d040318b3a 0x4e430b802b0062)) (q (w 0x2fc3ea80730f8e 0xc602c800b0fc2 0x7143e340bf8092 0xc418c842b017e) (w 0x2c3f080dd00b2 0x1664a081ba8063 0xbcc0888ab50095 0xce43f0404b8466)))))) (q (q (q (q (q (w 0x22c428940bf8016 0x7c3fe85bb04ca 0x1e8441c800b0fc2 0x1f8400f876903f6) (w 0x2fc3ff401f8016 0x4643b4401f803e 0x1b6a05fc01f0f02 0x2940fb80238046)) (q (w 0x3743d087fd0136 0x1e0409c82570c2e 0x2c3f080bf003e 0x5940b182c28017) (w 0x16404784c10cc2 0x6ec17182590bf6 0x77400587c707a6 0x1fc43cf801f0f02))) (q (q (w 0x1da43db80310faa 0x129c23b816c8017 0x1841fc401f8942 0x16602484128063) (w 0x2a047c0d10e09 0x70c3fe405980b2 0x84a005c00b00b2 0x1b9a02cc20f1742)) (q (w 0x1bbc37c86ed0d7a 0x22a43ec409b8dd6 0x1dec35e8772817f 0x2fe05f87d68233) (w 0x28242358aed09ed 0x200205fc0bf0016 0x1b605f87bb00da 0x2fe06c88bf0135)))) (q (q (q (w 0x46406c8b590135 0x2824007802708d6 0x3a04dc0330016 0x95c5048033017e) (w 0x26c00580270f0a 0x1af40e987628137 0x464019800b1412 0xcc00580271412)) (q (w 0x7840158994817f 0x9c3c28c0911b2 0x2fe00580bf016a 0x21a08cc1190f09) (w 0x2dc41428089055a 0x1eec3ad80d504ae 0x9c08c80d5017e 0x1b40058a090066))) (q (q (w 0xcc007811901aa 0x2c504809b004e 0x21e0058c1b00db 0x28243f686c904cd) (w 0x9c47887828137 0xa4c00540bf875e 0x2fc12b89190233 0x13403e40bf8016)) (q (w 0x1cc3ba8b5b00fb 0x34c04d80270dc6 0x1b405f80cf01aa 0x7ec00580870066) (w 0x9c48087568137 0x26c3b583af0882 0xa4a04dc0870016 0x9c3b980d51246))))) (q (q (q (q (w 0x36403e40bf8016 0x1ee405f806c819f 0x1b60c8809b010e 0x11ac043c0490f95) (w 0x334c48f409b8376 0x1240d140bf8b1e 0x57a06cc00b1412 0xc6409cc5b50c46)) (q (w 0x58e005822d0376 0x33e3e580cf0df1 0x6ec0b188bf03a6 0x596013878482c7) (w 0x37f404340f981f2 0x95c09c408781f2 0x364043822d02c6 0x3660dd83190016))) (q (q (w 0x21c013822d0579 0x26c50480d90fda 0x1d72043c1bb0016 0x6ec18c808700f2) (w 0x582043c06d0066 0x1b4043800b1b62 0x1afc0e7831a810f 0x36601387748137)) (q (w 0x2c4b380f98092 0x58611685b48273 0xa8c2e9862d1246 0x58c491811882c7) (w 0xcc043806d0272 0x3e400541198016 0x1b408c80d5136e 0x1b60c880870066)))) (q (q (q (w 0x6dc05b84af00e1 0x21e00584850b8e 0x1ad207cc0270015 0x22406e80a5008e) (w 0x27c208cc265127e 0x59430d8d27033a 0x282470481191272 0x99c0198773060a)) (q (w 0x3e43ab806d0016 0xaba043c06d010e 0x5b41e440f98c42 0x282425781a28233) (w 0xe4c0ef41398016 0x172423f88a10cbe 0x12bc33f8dfd016a 0x171c31080f90272))) (q (q (w 0x1fba07cc4850016 0x1f458d86ef011e 0x1cc3e080dd0b26 0x19203eca090ec6) (w 0x2eec06f898b01ba 0x7845ef406580fa 0x19412b8b1b019e 0x1d72032c3e10b26)) (q (w 0xf22047cbbb00e6 0x228422f8955070a 0x37430d809f08fe 0x23e04780730f96) (w 0x1962e9807d00ca 0x22840b6885d0ddd 0x16c43f7861b013e 0x1b1a03eca090ec6))))))) (q (q (q (q (q (q (w 0x1b8401580a5008a 0x2eec06e891901a2 0x7ec0bc40cf84ae 0x55425240d184ae) (w 0x39c00f816d08a2 0x2174370401f8c36 0x3443b6809f003e 0x77453e807d019e)) (q (w 0x7c04787c0803f 0x174c0328e0500e6 0x1b40058a0901f2 0x2fa00fc033010e) (w 0x1c4032c4530a06 0x171c31081b7016e 0x1ce036800b090a 0x1f6005862102c1))) (q (q (w 0x2d2032c62100c9 0x19fc0d18dfd1016 0x171c504807d00ca 0x1cc005806d090a) (w 0x9c0af4065803e 0x1f618c807387c2 0x594043c5031765 0x2c03e80d91366)) (q (w 0x1f6032806d003e 0x1f2a047c049003d 0x1fba04fcbbb1712 0x28243e08b251366) (w 0x14c02586b8817f 0x164463685d31776 0x12c36340cf845a 0x2fc2e980cf00a6)))) (q (q (q (w 0x7c036800b011e 0x1fba05fc07d00ca 0x1d72067c7630b62 0x21c067809f051e) (w 0x7c047800b1412 0x2fc03e806500da 0x7e01387728017 0x9e2b484a91219)) (q (w 0x1960fd80a70319 0x19a432a80110a31 0x14e4236860080db 0x73c6af84c680fb) (w 0x23e24d87ec810f 0x27e00e81a5076d 0x4600881af01e1 0x2c1d785c316e6))) (q (q (w 0x33e2168174817f 0x56193801511c5 0x21e2078c15b0eed 0x1c43e4409b8136) (w 0x132401b84ca81f3 0x3c607887d6806f 0x30440e88551006d 0x84429185690236)) (q (w 0xf2c0008800806f 0x187c14d8b968237 0x21e42678a5e8273 0x1b5c43b842713da) (w 0x7418284e900d2 0x331c29541558016 0x90c06580b3010e 0x1daa043c00b0b76))))) (q (q (q (q (w 0xfac3c1415b82de 0x2bc41d1867682c3 0x6c20b1cd771506 0xc8a0b2c93f0312) (w 0x8942eb416f8802 0x1b5c182887700d2 0x3020bac00b09d2 0x22cc0aa86770502)) (q (w 0xc1403488770dae 0x1a612c800b09d2 0x98a05cc0b902a9 0x55618281fb026e) (w 0x5e645d81ff127d 0x6360fe824f0421 0x1efa078c0f10f99 0x6ec3d5419381f2))) (q (q (w 0x6843e8419d8f5a 0x68600c80b4833f 0x3c42ea800101f1 0x9ec3d641a5896a) (w 0x6ce00c87ca8363 0xda046c08d188d 0x2f1412c893d025a 0xde00584e30546)) (q (w 0x78a049c0930eed 0x4b630985b91162 0x1243de8b890125 0x13bc0c887ad0ebe) (w 0x113c3af41c38016 0x7465fa875e838b 0x1eb40e9c2650531 0x1ddc04980f10092)))) (q (q (q (w 0x60409341df8016 0x3f400b81050a5e 0x24fc04484991176 0x59a082c5d304b2) (w 0x1f5c6108c9503e6 0x1f6400c875f020a 0x1f443e781df03a2 0x4160c881c30016)) (q (w 0x102093c26518a9 0x4240054167852a 0x20c440d86b08303 0x60400c87cb050a) (w 0x3c00585d502ce 0x12c02041c3820a 0x15cc411404b80a6 0x12c3d584ef053a))) (q (q (w 0x6040e180710326 0x59c00c87cb0f86 0x3c2ea8b730462 0x102029c00b020a) (w 0x7ec5e4807185f2 0x107c04782590ec6 0x414007800b00a6 0x70e13980408303)) (q (w 0x14c20f81810ef6 0x14e0058105001e 0x41602681f1038d 0x1340f889af02b1) (w 0x6060fd86cc82b3 0x18ec07e828b0e21 0x7ec62f8b73020a 0x130c029846b1592)))))) (q (q (q (q (q (w 0x2f1c6278774820b 0x2c00c80c7038f 0x1f640e2877683a3 0x130c029801903a2) (w 0x746118800b02ce 0x1ac40efcbf50169 0x59c00c808103a2 0x6406340818016)) (q (w 0x25c65540c78016 0x23d44a9879b0d12 0x1dd40b9877707a6 0x31c2dd844f00fa) (w 0x1ea03ec4850ba6 0x8e403e86b103be 0x130c02980810632 0x1f600581670032))) (q (q (w 0x2c00c83530f95 0xc74029408182ce 0x7ec2e988470986 0x10ec0e5409782ce) (w 0x1945b9804f1bd6 0x6ac3de84ef075e 0x25c358819d033e 0x130c029807d0102)) (q (w 0x51a032c00b02ce 0x204235810518ca 0x1f426180530472 0x25c0b386b100ca) (w 0x3f40288146818f 0x25421d821302e2 0x130c029823903f6 0x25c358806500fa)))) (q (q (q (w 0x1460b380c70f7a 0x130c0298c4f0eb9 0x1d7c040805102ce 0x60c0bc405180a2) (w 0x19546a388bb0562 0x122c1d48cfd067e 0x11a40fd8b0716e6 0xd74243406588ca)) (q (w 0x1943248323098a 0x1922032c30516e6 0x1ee40328461075e 0xc74417808f0f06) (w 0x41f08051029a 0x133c0da40658016 0x4a40d68945014e 0x7ec0b5407d83f6))) (q (q (w 0x23ac1b181528103 0x94446a83b7013e 0x40a68b730102 0xc1403e81550016) (w 0x2c01287731026 0x76c09f80c0804b 0x7ec58381550452 0x63c4a0801704b2)) (q (w 0x2060458cd880fb 0x2dcc24f83a1147e 0x3744a0825903f6 0x3654336409788fe) (w 0x25c214808d1586 0x7ec5838b730f52 0x1acc0c78941002e 0x144012807d0f76))))) (q (q (q (q (w 0x2c000814d00a6 0x1ac17c8062804b 0x217c1fd84a3009a 0xe842ce84990dee) (w 0x1fc0c58a3f0372 0x9f44df85310432 0x84445d80171046 0x2f4c18280dd04ae)) (q (w 0x20bc3c188010f72 0x7ec028814d004a 0x644029800b0002 0xc743f6402580ca) (w 0xa8c0c0404d80a2 0x18c040821080c7 0x18e3d481fb16e6 0xb040f88cd50309))) (q (q (w 0x35dc1364065848e 0x335437b868701a6 0x5c04581590c82 0x59403288bb01fa) (w 0xc1406d829b00c6 0x67c40087b90f52 0x2dcc026831d105e 0x2c00083e100a2)) (q (w 0x70c0c8404d804a 0x96012804d00c7 0x22ec00b85cd16f9 0x1f440fd82570422) (w 0x60c6fa404d804a 0x13602682551176 0x6e425080e70dd5 0x30840ab851f04e2)))) (q (q (q (w 0x2c3eb80570c2e 0xac202bc7cd0fb2 0x4ac1ce8183029e 0x5c045882304fe) (w 0x15c12c89411176 0x7ec5b98777009a 0x1f3c3d684e90fa2 0x5e0058051004a)) (q (w 0x9400b80db007d 0x44408540178092 0xfe00b8756804b 0x1365b980e300a5) (w 0xdc04480250d8d 0x5c01f804d04b2 0x96005801702b6 0x250c00a81371875))) (q (q (w 0x2dcc06783af018a 0x1443b183050eca 0x252421480f4802b 0x2a44098a3108c6) (w 0x1db43ad80150322 0xf8402887631136 0x940058001002e 0x124005801702b6)) (q (w 0x22a400ac0170ebe 0x1dcc0aa8174802f 0x965b9877d0eae 0x105a01bc053089e) (w 0x1d6c0a880690172 0x9412c80370eca 0x545b9801700a6 0x56c5fa8782804b)))))))) (q (q (q (q (q (q (q (w 0x2c0008015004a 0x1d8c409875a804b 0xde028846b063a 0xfe012801500c6) (w 0x1af40c882730d6d 0x9401f808f0f72 0x2c000801500a2 0x71400a40258092)) (q (w 0x9cc3c8403f804a 0xfc3bb80170f9a 0x2fd43bb4017804a 0x58a01fc025002a) (w 0x35c4336800701a6 0x2dcc29983af0912 0x2c27481fb0702 0x1eb401f82a301e2))) (q (q (w 0x1443e787d1002a 0x56c0248025002e 0x1f2a003c00b002e 0x1af411f401580aa) (w 0x1ac4047819d02b6 0x5d43d540178016 0x4242ea88e70f86 0x5c01b80530322)) (q (w 0x4c5b985a9002a 0x560058051000e 0x4c3e58a4b0fdd 0x5e0058051000e) (w 0x113c47b40259152 0x16a401281910212 0xde0058017000e 0x1ac40ad8bf500f5)))) (q (q (q (w 0x5c003800b006e 0x940258190806f 0x64a00ac0150ba6 0x5404781bb01f6) (w 0x2c00b80370546 0xf1200ac00700a2 0x1f6200bc015000e 0x1c009801517ea)) (q (w 0x5c0ad800b00a2 0x35c403640258016 0x14cc1d780950912 0x5c07887d10f7a) (w 0x4c3ec81fb0702 0x943d680510f9e 0xde003800b002a 0x594236856701ed))) (q (q (w 0x122404a804f12ae 0x4c3ec8b730a66 0x1443e787d10f7a 0x54012801701e2) (w 0xdc18c800b000e 0x5c3588051023e 0x5c0ad800b000e 0x17fc47240078016)) (q (w 0x119c411866f07d2 0x10ec0b2818d08da 0x35445b98095009e 0x5840054013800e) (w 0x22c04880ee802b 0x754072808504fe 0x95c06a8b7d16de 0x7ec0cf8b731522))))) (q (q (q (q (w 0x1c0ad83e1002a 0x2f7c37b40178016 0x294020804504ae 0x960c880dd17a6) (w 0x9400080570361 0x12400b8bf503ba 0x56c1f08007002a 0x88402c40158016)) (q (w 0xb43ec40179a7e 0x11ac6aa8016804b 0x2c0cf8b731522 0x5e0038d5103f6) (w 0x29c401d81430e21 0x5046b8809b06be 0x11b423385ff1b32 0xebc41181cd0512))) (q (q (w 0x354400b80490f5a 0x2c0cf800716e6 0x93c5408220805b 0x366201bc0070a4e) (w 0x349c46d8541027a 0x2c00383af035e 0x2a2c16e80268077 0x130c182864b0276)) (q (w 0x9e00580070b52 0x12ac2b6835f02dd 0xec0e480270d3a 0x22c31c84c10d8a) (w 0x119402e8037127e 0xebc0e681af08d2 0x4c407f81010b3a 0x1f5c54880e50092)))) (q (q (q (w 0x7ec0cf800716e6 0x9e005815b005a 0xb401380010049 0xa8c005815b000e) (w 0x17fc66e4025802a 0x34fc698813d00ce 0xe346998ca31502 0x2dcc072813101fe)) (q (w 0x3c454881a5033e 0x2c00381fb0546 0x11445f58118804f 0x212414d88a102f6) (w 0x9c08d861f01da 0x940c880f101d2 0x2c0ad80150546 0xbc405f815e802b))) (q (q (w 0x540038bc507c2 0x940718756804b 0x1a012c01516e6 0x49c304402781a2) (w 0xb606e80a50d6a 0x1ad436680210045 0x345401680dd014a 0x2f140fd80d7004e)) (q (w 0x940c88015000e 0x29402280408043 0x278437080e70056 0x940c880210eae) (w 0x1eb41d780108043 0x35c5b987d10092 0x10a008c00b000e 0x3ac0a483b51946)))))) (q (q (q (q (q (w 0x2a440e781af023a 0x8e005800703f6 0x8c5b98265025d 0x460088007017e) (w 0x46008804902f9 0x2c00881d30321 0x34ca011c0490f5a 0x2dcc5ea80e50116)) (q (w 0x9600381fb1522 0x2a7c21484631701 0x3a40128aab1592 0x2fc2013c0110322) (w 0x187c07689290726 0x16c424847f0272 0x18e4051402b81d2 0x148440f402d96e6))) (q (q (w 0x1a1c08182ff005a 0x22c048828d0c82 0xac5ea826501ca 0x8c54883e116e6) (w 0x644003802703f6 0x8e00a80210022 0x2aac54f861f113d 0x3a401380230ff2)) (q (w 0x8400a80110322 0x14842fd802c8023 0x184404580911292 0x174c05480bd0882) (w 0x1d9403c8c7f08d2 0x443af8191002a 0xbd407080308047 0xedc04f80890852)))) (q (q (q (w 0x5b200ec59d003a 0x1db430f8bbf02f6 0x1a9c370801d010e 0x8c07480790b3a) (w 0xa8c00887650ebe 0x16a45b980150042 0x652008c00b000e 0x1ef43e881910026)) (q (w 0x2c00880190fb2 0x1f2c45480168027 0x1c0c88013020e 0x2c00881950032) (w 0xf2c5fa80928027 0x440ca80190026 0x360c0c940158016 0x641e58485000e))) (q (q (w 0x941e540178016 0x41c00b87c30032 0x440ca8013002a 0x2c278800b000e) (w 0x144c0044007800e 0x13f4000806e8013 0x7b43db4001800e 0x4600382b28017)) (q (w 0x14c411881331029 0x1af414286070fd6 0x6f405d401388d6 0x70433186130cb6) (w 0x1c0cc82750296 0x1c0cc80130ffe 0x1f8422983708027 0x2c00887690026))))) (q (q (q (q (w 0x18f42fe85a5144a 0x52c2ba821d042e 0x1c024809d04ee 0x1244f487b68017) (w 0x1b44377401188d6 0x1c14288d70f4a 0x4c0d480788027 0x4600580111412)) (q (w 0x124c12d824b034d 0x14d429b80d50562 0x7743f88b731b32 0x1243db800b075e) (w 0xf542a180608017 0x14a40e0817f041a 0x9240cc85f30d22 0x121413b88cd08c6))) (q (q (w 0x1c2d384ad0b92 0x2c3f580d51806 0x343db87ff075e 0x1c01980110092) (w 0x15d415d82168017 0x2c1868c1b005e 0x2741f082770022 0x22005c0070066)) (q (w 0x1c005819108a6 0x76435e88408013 0x1dcc40c830d04ce 0x401980090f02) (w 0x27400684fd0092 0x353a000c00704ee 0x1c037400983ba 0x15d403885948017)))) (q (q (q (w 0x46003814b013a 0x1ddc000873b0601 0x560b480008027 0x32342148b690001) (w 0x17e42e9862b01ba 0x126438c88c90002 0x1c00a8005013a 0x1a9c1de86e2802f)) (q (w 0x37423e862b094a 0x5c3c0815f09ea 0x1438c84991192 0x9dc04e8013002a) (w 0x17e400085d307c2 0xa72002c0070022 0x19cc10440138a66 0x32a00ac46f16e6))) (q (q (w 0x14840598151045e 0xe342dd8809002a 0x2dcc278829d0a76 0x1c0068004802b) (w 0x341788776800b 0x200bc0070002 0x1c00687770ff6 0x177c14186c0803b)) (q (w 0x10a4010c2b70bb6 0x1bac0b6849f0e76 0x1f6406e8271003a 0x1c6424c88c906f6) (w 0x2dcc3bb80170f9a 0x1c000800d013a 0x12400680f2802f 0xd6a00ec0070002))))))) (q (q (q (q (q (q (w 0x29c433b803d00ee 0x3272011cb7319ca 0x11a405882ff0852 0x1484011851d11c6) (w 0xebc06785c31b6a 0x2dcc1f0827703ba 0x7427a817d013a 0x1400880170092)) (q (w 0x20a011c0070002 0x8aa012c55f039e 0x9462c811d0a36 0x33c22082530162) (w 0x8c3c2801b075e 0x121400e84f50c62 0x40068b730ba6 0x1c0028011002e))) (q (q (w 0x10417c82a48037 0x32dc09d80fd0072 0x2742e984c309fe 0x124006877303ba) (w 0x267a00ec0070002 0xadc373827d00d6 0x3742db8a6510ba 0x743d885a70a86)) (q (w 0x174c02d877308f6 0x23240008049001a 0x1c38c809d0932 0x8e1828478803b) (w 0x3842148a630041 0x174c13b86a70dde 0x427a837b16e6 0x75c37c4021800e)))) (q (q (q (w 0x18ac35380dd0226 0x3400085d304ee 0x1c04e84990e32 0x9e12f82b6804b) (w 0x97c15b827d0259 0x9423d85a70a86 0x126446480230042 0x427a8719013a)) (q (w 0x5c00d800f003a 0x8600380050022 0xc540928d89073d 0xf442ca40238ef6) (w 0xbf435a840705f2 0x1ac0118543073e 0x11ec35386e302da 0x7427a80210f0a))) (q (q (w 0x3c38c84991192 0x1413b80170036 0x44024800d013a 0x1b4437a4005800e) (w 0x343c080010ff6 0x322a002c005000e 0x3e1158227023a 0x4e5b984e30025)) (q (w 0x2dcc33b8067001d 0x34c4451835b05c2 0x1b1c08b810a801f 0x174c014809d14c2) (w 0x1600380050002 0x82c0524017836e 0x2f1c04e81d901ba 0x1c00b80050002))))) (q (q (q (q (w 0x1b441a186e68037 0x3814061800704be 0x282400b80010092 0x1be200ec011000a) (w 0x459287fb0da2 0x740c88007000a 0x1b240ec401d8036 0x1243f787b1164a)) (q (w 0x145048001003a 0x200dc01b002e 0x600d80790d92 0x37405285550d8d) (w 0x6c04e80010322 0x1cc0024001800e 0x99c00884e70186 0xa40008005002e))) (q (q (w 0xb2a000c0070002 0x662002c041008e 0x11c086805f0266 0x160038041000a) (w 0x119c21f824b0335 0x18dc2498cdb0556 0xebc14280d50c0e 0x1f0c3d5875d1436)) (q (w 0x343c0401196e6 0x6e2358ce6802f 0x138411882330021 0x435881bb000a) (w 0x1600d80070296 0x13f452580c90fdd 0x140d087cb079e 0x1600380010032)))) (q (q (q (w 0x1f2a008c1070eb9 0x140088009020e 0x1600080190016 0x2bf414183a700e9) (w 0x2d5c06a8b7f0cce 0x6ec06a825f087a 0x143e387f10ed2 0x160058b730002)) (q (w 0x1dd43c281c70375 0x1c0008019001a 0x1c00280290016 0x160038005002e) (w 0x212c0db8da10169 0x1ef2004c0010a06 0x16a400083250d7a 0x259414f81be8023))) (q (q (w 0x366424985310852 0x18542e4812103ba 0xebc00887cb0b46 0x419280090f56) (w 0x13f406a80070b52 0x26003800101b2 0x17e4008862d032d 0x4615184850002)) (q (w 0x168c59886c90f55 0x406c80110f96 0x2600280090ba6 0x46004810f0009) (w 0x5e4dc84d11661 0x4606a82d50021 0x34000807b002d 0x36bc019401b800e)))))) (q (q (q (q (q (w 0x16a4242801b003e 0x1400882670012 0x433f80168013 0xa41518005090a) (w 0x124a002c0070012 0x41d7867f0142 0x35400480050eb6 0x1600380090052)) (q (w 0x9da004c0070131 0x1c4084011800e 0x6e0038826802f 0xf5200ec0071249) (w 0x1c006401f800e 0x860038744801b 0xa2011c0070155 0xa143bf4007800e))) (q (q (w 0x5c5e18b3a804b 0x37c45b857b0036 0x5e15a80010022 0x23da011c0010045) (w 0xc2a014c77b1412 0x140c8402b89e6 0x7600e87b6805b 0x13cc1d2853917f9)) (q (w 0x4740fa84c6805f 0x843d54031850a 0x175400540378002 0x7201bc02d006e) (w 0x7601680370042 0xde358810f0825 0x1f0c0098023083d 0x411f85d50d62)))) (q (q (q (w 0x7418c802d000a 0xa1405740398016 0x3401187810fd6 0x400580390826) (w 0x22da01cc01d0632 0xad401c80df0036 0x6e00e83190002 0x48c38a80250409)) (q (w 0x96017828503ba 0xf410181890069 0x52445a81451932 0xc414282b7004a) (w 0x6c00e84f303ba 0x1ef43e8802d0126 0x2182012c7d50002 0xa7400a80290bfe))) (q (q (w 0x1ac4009800d0b76 0x4001823f0f86 0x13cc016800516e6 0xf9a001c01d0036) (w 0x974018800f0862 0xa140fc8a1d049a 0x1ac41e9800d0f02 0xc20987c70fe2)) (q (w 0x145b98001004a 0x68a001c01d0036 0x1ac40dd80f90056 0x6c00181b71412) (w 0x61c000802d003a 0x3c49c8266801f 0x7400d8003036e 0x3e0d987c68007))))) (q (q (q (q (w 0x4e00c85d50fc9 0x4c3f080210f6d 0xc00780050016 0x643ec400b8002) (w 0x563ea80030002 0xf4c18c80231be5 0x54009800b016e 0xc0008005001e)) (q (w 0x31b405a80168033 0x1400080110322 0x5e001801901be 0x2a00cc0270375) (w 0x6e00a80170592 0x5fc00ec6a50229 0x400880cd0482 0xf7c20e89a88047))) (q (q (w 0x4008817f003e 0xc4c26f8531003a 0x4409a802300d6 0x5c27983190376) (w 0x169c256827d08fe 0x151405686de8023 0x11400885a702ee 0x9f412f84470082)) (q (w 0x1fac0dd87fb02ba 0x11fc06e80190036 0x4c47b800b0ffe 0x140c88015001a) (w 0x5c0008003001e 0x2c00480408017 0x8406187ba8013 0x282400187ef09ce)))) (q (w 0x64400485a90066 0x6445928017000a 0x1db2001c009000a 0xdc0038b2516ba) (w 0x408487690eba 0x280030ec2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h15 h28 h44 h56 h58 h59 h64 h75 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4167,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1248 57),Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z404,Z1557,(R u79 Z2424 79),Z3632⟩,⟨Z897,Z1771,Z2683,(R Z3986 u91 91)⟩,⟨Z1076,(R u37 Z1961 37),(R u121 Z2939 121),Z4076⟩⟩,⟨⟨(R u65 Z64 65),(R Z1340 u92 92),(R u101 Z2311 101),Z3302⟩,⟨(R (R Z510 u73 73) u78 78),(R Z1601 u91 91),(R Z2484 u108 108),Z3689⟩,⟨Z943,Z1831,(R u56 Z2767 56),Z4019⟩,⟨(R u85 Z1112 85),Z2011,(R u121 Z2982 121),Z4098⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1490 85),(R u14 Z2345 14),Z3327⟩,⟨(R u14 Z690 14),(R Z1653 u92 92),(R u114 Z2593 114),Z3817⟩,⟨Z995,(R u101 Z1889 101),Z2832,Z4037⟩,⟨(R u85 Z1168 85),Z2050,(R u57 Z3117 57),Z4117⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u14 Z1517 14),(R Z2381 u78 78),Z3505⟩,⟨(R u79 Z812 79),Z1725,Z2647,(R Z3902 u91 91)⟩,⟨(R Z1041 u92 92),(R u37 Z1912 37),(R u57 Z2923 57),(R Z4056 u91 91)⟩,⟨(R u56 Z1202 56),Z2117,Z3187,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1282 u73 73) u91 91),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3258⟩,⟨Z459,Z1566,Z2439,Z3642⟩,⟨Z920,Z1782,Z2693,Z3994⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R u121 Z2943 121),Z4080⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2329,(R Z3311 u120 120)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2488,Z3754⟩,⟨Z954,(R (R Z1844 u44 44) u164 164),(R u114 Z2796 114),Z4023⟩,⟨(R u21 Z1133 21),Z2022,Z3052,Z4102⟩⟩,⟨⟨(R u76 Z182 76),Z1501,(R u14 Z2349 14),Z3372⟩,⟨(R u79 (R u75 Z768 75) 79),(R Z1657 u92 92),(R (R Z2615 u59 59) u179 179),Z3824⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1894 101),(R Z2855 u120 120),Z4041⟩,⟨Z1180,(R Z2060 u120 120),(R u121 Z3132 121),Z4122⟩⟩,⟨⟨(R u79 Z334 79),Z1527,Z2387,Z3521⟩,⟨(R u76 Z822 76),(R Z1737 u50 50),Z2655,Z3907⟩,⟨(R u21 Z1057 21),(R u101 Z1933 101),(R u57 Z2927 57),(R Z4062 u91 91)⟩,⟨Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3200,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3262⟩,⟨(R u14 Z476 14),(R Z1579 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u114 Z925 114),Z1797,(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨(R u85 Z1104 85),(R u101 Z1986 101),(R u121 (R u114 Z2974 114) 121),(R Z4084 u107 107)⟩⟩,⟨⟨Z87,(R u21 Z1452 21),Z2335,(R Z3316 u120 120)⟩,⟨(R u14 Z674 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2580 114),Z3765⟩,⟨Z962,(R Z1868 u108 108),Z2806,Z4028⟩,⟨(R u21 Z1143 21),Z2029,(R (R Z3101 u92 92) u108 108),Z4107⟩⟩,⟨⟨Z186,Z1507,Z2366,Z3488⟩,⟨(R u14 Z791 14),(R u37 (R u1 Z1677 1) 37),Z2625,Z3867⟩,⟨Z1022,(R u101 Z1901 101),(R u56 Z2863 56),Z4047⟩,⟨(R u56 Z1191 56),Z2064,(R u121 Z3144 121),(R Z4127 u107 107)⟩⟩,⟨⟨Z353,Z1539,Z2399,Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),Z1753,(R u56 Z2665 56),Z3912⟩,⟨(R u85 Z1062 85),(R u101 Z1938 101),(R u121 Z2931 121),Z4066⟩,⟨Z1225,Z2152,Z3207,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1336 u92 92),(R Z2299 u173 173),Z3294⟩,⟨(R u76 Z499 76),Z1588,Z2477,Z3665⟩,⟨Z930,Z1818,(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),(R u121 Z2978 121),Z4091⟩⟩,⟨⟨Z141,(R u21 Z1462 21),Z2341,Z3321⟩,⟨(R u14 Z683 14),Z1646,(R u114 Z2589 114),Z3774⟩,⟨(R (R Z988 u67 67) u91 91),(R u37 Z1876 37),(R u56 Z2814 56),Z4033⟩,⟨(R u85 Z1157 85),Z2042,Z3105,Z4112⟩⟩,⟨⟨Z285,Z1513,(R Z2377 u78 78),Z3495⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R u65 Z1703 65) 101),Z2643,Z3872⟩,⟨(R Z1036 u92 92),(R u37 Z1907 37),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4052 u91 91)⟩,⟨(R u56 Z1197 56),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4132 u107 107)⟩⟩,⟨⟨Z400,(R Z1550 u78 78),(R u79 Z2412 79),Z3608⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 Z1758 114),(R u114 Z2676 114),Z3917⟩,⟨(R u85 Z1068 85),Z1957,(R u121 Z2935 121),Z4070⟩,⟨Z1235,(R Z2166 u108 108),Z3211,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z405,Z1558,(R u79 Z2428 79),Z3635⟩,⟨Z900,Z1772,(R u114 Z2687 114),Z3988⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R u121 Z2940 121),Z4077⟩⟩,⟨⟨(R u65 Z65 65),Z1352,(R u101 Z2317 101),Z3303⟩,⟨(R u76 (R u75 Z592 75) 76),Z1606,Z2485,Z3690⟩,⟨Z944,(R (R Z1839 u44 44) u164 164),(R u56 Z2768 56),Z4020⟩,⟨Z1129,Z2016,(R u121 Z3026 121),Z4099⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1493 85),Z2346,Z3328⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1654 u92 92),Z2594,Z3820⟩,⟨Z1001,(R u101 Z1890 101),Z2849,Z4038⟩,⟨(R u85 Z1169 85),Z2052,(R u57 Z3118 57),Z4118⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1518,Z2382,Z3506⟩,⟨(R u79 Z813 79),Z1727,(R u56 Z2652 56),Z3903⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R u57 Z2924 57),(R Z4058 u91 91)⟩,⟨Z1203,Z2124,Z3197,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1288,(R (R (R Z2196 u11 11) u59 59) u171 171),Z3259⟩,⟨(R u14 Z465 14),Z1571,Z2444,Z3644⟩,⟨(R u114 Z922 114),Z1785,(R Z2698 u120 120),Z3996⟩,⟨(R u21 Z1083 21),(R u37 Z1974 37),(R u121 Z2944 121),Z4081⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2330,(R Z3312 u120 120)⟩,⟨(R u79 Z660 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2511 u50 50),Z3755⟩,⟨Z956,(R Z1865 u108 108),(R u114 Z2797 114),(R Z4024 u107 107)⟩,⟨(R u21 Z1140 21),(R u56 Z2023 56),Z3083,Z4103⟩⟩,⟨⟨Z183,(R u14 Z1503 14),Z2356,Z3380⟩,⟨(R u79 (R u75 Z769 75) 79),(R Z1658 u92 92),(R (R Z2616 u59 59) u179 179),Z3825⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),(R Z2856 u120 120),Z4043⟩,⟨Z1182,(R Z2061 u120 120),(R u121 Z3137 121),Z4123⟩⟩,⟨⟨(R u79 Z335 79),Z1530,Z2388,Z3522⟩,⟨Z823,Z1749,Z2656,(R Z3908 u107 107)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u57 Z2928 57),(R Z4063 u91 91)⟩,⟨Z1219,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3204,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3263⟩,⟨(R u14 Z477 14),(R u79 Z1582 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u114 Z927 114),(R (R Z1813 u67 67) u107 107),(R u37 (R u21 Z2719 21) 37),Z4007⟩,⟨(R u85 Z1105 85),(R u101 Z1987 101),(R u121 Z2975 121),Z4085⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1456 21),(R u14 Z2336 14),Z3317⟩,⟨(R u14 Z675 14),Z1634,(R u114 Z2583 114),Z3767⟩,⟨Z969,(R Z1870 u108 108),(R u56 Z2811 56),Z4029⟩,⟨(R u21 Z1144 21),(R u56 Z2030 56),(R (R Z3102 u92 92) u108 108),Z4108⟩⟩,⟨⟨(R u76 Z187 76),(R u14 Z1510 14),Z2367,Z3489⟩,⟨(R u14 Z792 14),(R u37 (R u1 Z1678 1) 37),Z2630,Z3868⟩,⟨Z1028,(R u101 (R Z1904 u69 69) 101),(R u56 Z2869 56),Z4048⟩,⟨(R u56 Z1192 56),(R u57 Z2067 57),Z3158,(R Z4128 u107 107)⟩⟩,⟨⟨Z370,Z1541,(R Z2406 u15 15),Z3551⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1754 114),(R u56 Z2666 56),Z3913⟩,⟨(R u85 Z1064 85),(R u101 Z1939 101),(R u121 Z2932 121),Z4067⟩,⟨(R Z1230 u120 120),Z2161,Z3208,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1337 u92 92),(R u101 Z2304 101),Z3296⟩,⟨(R u76 Z500 76),(R u79 Z1589 79),Z2481,Z3666⟩,⟨Z936,Z1819,(R u101 (R u85 Z2745 85) 101),Z4016⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),(R u121 Z2979 121),Z4092⟩⟩,⟨⟨Z151,(R Z1470 u157 157),(R u14 Z2342 14),Z3322⟩,⟨(R u14 Z684 14),Z1647,(R u114 Z2590 114),Z3810⟩,⟨Z989,(R u37 Z1880 37),(R u56 Z2815 56),(R Z4034 u91 91)⟩,⟨(R u85 Z1158 85),Z2044,(R u57 Z3106 57),Z4113⟩⟩,⟨⟨Z286,(R u14 Z1514 14),(R Z2378 u78 78),Z3496⟩,⟨(R u79 (R u76 Z809 76) 79),(R u101 (R u65 Z1704 65) 101),Z2644,Z3899⟩,⟨(R Z1037 u92 92),(R u37 Z1908 37),(R (R u56 Z2882 56) u184 184),(R Z4053 u91 91)⟩,⟨Z1199,(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4134⟩⟩,⟨⟨Z401,(R Z1551 u78 78),Z2416,Z3610⟩,⟨(R u85 (R u65 Z875 65) 85),Z1760,(R u114 Z2677 114),Z3982⟩,⟨(R u85 Z1069 85),Z1958,(R u121 Z2936 121),Z4072⟩,⟨(R u57 Z1239 57),(R Z2167 u108 108),Z3225,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1256,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),Z1560,Z2435,Z3639⟩,⟨(R Z906 u50 50),Z1773,(R u114 Z2688 114),Z3991⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z2941 121),Z4078⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3306⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1608,(R Z2486 u108 108),Z3750⟩,⟨Z945,(R (R Z1842 u44 44) u164 164),(R u56 Z2769 56),Z4021⟩,⟨(R u21 Z1130 21),(R u56 Z2017 56),(R u121 Z3027 121),Z4100⟩⟩,⟨⟨(R u76 Z178 76),Z1496,(R u14 Z2347 14),Z3351⟩,⟨(R u79 (R u75 Z756 75) 79),(R Z1655 u92 92),Z2610,Z3821⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),Z2850,Z4039⟩,⟨(R u85 Z1170 85),Z2055,(R u57 Z3124 57),Z4119⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u14 Z1519 14),Z2383,Z3517⟩,⟨(R u76 Z820 76),Z1730,(R u56 Z2653 56),Z3905⟩,⟨(R u21 Z1046 21),(R Z1931 u166 166),(R u57 Z2925 57),(R Z4059 u91 91)⟩,⟨Z1213,Z2135,Z3198,Z4140⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1305,Z2276,Z3260⟩,⟨(R u14 Z466 14),(R Z1574 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨Z923,Z1787,Z2700,(R Z3998 u107 107)⟩,⟨(R u21 Z1085 21),(R Z1983 u167 167),(R u121 Z2945 121),Z4082⟩⟩,⟨⟨(R u65 Z70 65),Z1447,Z2332,(R Z3314 u120 120)⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R (R Z1630 u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨Z957,(R Z1866 u108 108),(R u114 Z2798 114),Z4025⟩,⟨(R u21 Z1141 21),(R u56 Z2025 56),(R Z3099 u108 108),(R Z4104 u107 107)⟩⟩,⟨⟨(R u76 Z184 76),Z1504,Z2358,Z3384⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u59 59) u179 179),Z3854⟩,⟨Z1016,(R u101 Z1896 101),(R u56 Z2860 56),Z4044⟩,⟨Z1187,(R Z2062 u120 120),(R u121 Z3138 121),(R Z4124 u107 107)⟩⟩,⟨⟨Z336,Z1533,Z2390,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 Z1750 114),Z2657,Z3909⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4064 u91 91)⟩,⟨Z1220,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3205,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3291⟩,⟨(R u14 Z478 14),Z1583,Z2475,Z3661⟩,⟨(R u114 Z928 114),(R (R Z1815 u67 67) u107 107),(R u37 (R u21 Z2720 21) 37),Z4008⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z2976 121),Z4086⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1458 21),(R u14 Z2339 14),Z3318⟩,⟨(R u14 Z678 14),Z1636,(R u114 Z2586 114),Z3769⟩,⟨(R (R Z983 u67 67) u91 91),(R u37 Z1873 37),(R u56 Z2812 56),Z4031⟩,⟨(R Z1154 u151 151),(R u56 Z2031 56),(R (R Z3103 u92 92) u108 108),Z4109⟩⟩,⟨⟨(R Z190 u67 67),Z1511,Z2369,Z3491⟩,⟨(R u14 Z793 14),(R u101 (R u65 Z1692 65) 101),Z2641,Z3870⟩,⟨Z1031,Z1905,(R u56 Z2875 56),Z4049⟩,⟨Z1193,(R u57 Z2070 57),Z3168,(R Z4130 u107 107)⟩⟩,⟨⟨Z371,Z1544,(R Z2408 u15 15),Z3559⟩,⟨(R u85 (R u65 Z862 65) 85),(R u114 Z1755 114),Z2667,Z3915⟩,⟨(R u85 Z1065 85),(R u101 Z1940 101),(R u121 Z2933 121),Z4068⟩,⟨(R Z1231 u120 120),(R Z2164 u108 108),Z3209,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1338 u92 92),(R u101 Z2307 101),Z3297⟩,⟨(R u76 Z501 76),(R u79 Z1595 79),(R Z2482 u108 108),Z3668⟩,⟨Z941,Z1822,(R u101 (R u85 Z2746 85) 101),Z4017⟩,⟨(R u85 Z1110 85),(R u101 Z2000 101),(R u121 (R u114 Z2980 114) 121),Z4094⟩⟩,⟨⟨Z157,(R u85 Z1475 85),Z2343,Z3323⟩,⟨(R u14 Z685 14),Z1648,(R u114 Z2591 114),Z3813⟩,⟨Z990,(R u37 Z1885 37),Z2823,Z4035⟩,⟨(R u85 Z1159 85),Z2046,(R u57 Z3111 57),(R Z4114 u107 107)⟩⟩,⟨⟨Z289,Z1515,(R Z2379 u78 78),Z3500⟩,⟨(R u79 (R u76 Z810 76) 79),Z1712,Z2645,Z3900⟩,⟨(R Z1039 u92 92),(R u37 Z1910 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4054 u91 91)⟩,⟨(R u56 Z1200 56),(R u121 Z2096 121),(R (R Z3183 u58 58) u190 190),Z4135⟩⟩,⟨⟨Z402,Z1553,(R u79 Z2417 79),Z3612⟩,⟨Z883,Z1765,Z2681,Z3984⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),(R u121 Z2937 121),Z4073⟩,⟨(R u57 Z1242 57),Z2168,Z3227,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1268 121),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z429 u11 11) u137 137),Z1562,Z2437,Z3641⟩,⟨(R Z908 u50 50),Z1774,(R u114 Z2689 114),Z3992⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),(R u121 Z2942 121),Z4079⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2325,Z3309⟩,⟨(R u14 Z624 14),Z1614,(R Z2487 u108 108),Z3752⟩,⟨Z946,(R (R Z1843 u44 44) u164 164),(R Z2778 u50 50),Z4022⟩,⟨(R u21 Z1131 21),(R u56 Z2019 56),(R u121 Z3036 121),Z4101⟩⟩,⟨⟨(R u76 Z181 76),Z1500,(R u14 Z2348 14),Z3352⟩,⟨(R u79 (R u75 Z761 75) 79),Z1656,Z2613,Z3823⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1892 101),Z2852,(R Z4040 u107 107)⟩,⟨(R u85 Z1171 85),(R Z2058 u120 120),Z3129,Z4121⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1520 14),Z2385,Z3519⟩,⟨(R u76 Z821 76),(R Z1735 u50 50),(R u56 Z2654 56),Z3906⟩,⟨(R u21 Z1052 21),(R u101 Z1932 101),(R u57 Z2926 57),(R Z4060 u91 91)⟩,⟨Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3199,Z4148⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3261⟩,⟨Z469,(R Z1577 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3647⟩,⟨(R u114 Z924 114),Z1788,(R u37 (R u21 Z2710 21) 37),Z4000⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z2973 121),(R Z4083 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1449 21),(R u14 Z2333 14),(R Z3315 u120 120)⟩,⟨(R u14 Z672 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2579 114),Z3757⟩,⟨Z959,Z1867,(R Z2803 u120 120),Z4027⟩,⟨(R u21 Z1142 21),(R u56 Z2028 56),(R Z3100 u92 92),Z4105⟩⟩,⟨⟨(R u76 Z185 76),(R u14 Z1506 14),Z2361,Z3446⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u59 59) u179 179),Z3866⟩,⟨Z1021,(R u101 Z1898 101),(R u56 Z2862 56),Z4045⟩,⟨(R u56 Z1189 56),(R Z2063 u120 120),(R u121 Z3143 121),(R Z4126 u107 107)⟩⟩,⟨⟨(R u79 Z346 79),Z1537,Z2394,Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 Z1752 114),(R u56 Z2664 56),Z3911⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),(R u121 Z2930 121),Z4065⟩,⟨Z1222,Z2150,Z3206,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1335 u92 92),(R u37 Z2290 37),Z3293⟩,⟨Z479,(R u79 Z1587 79),Z2476,Z3663⟩,⟨(R u114 Z929 114),(R (R Z1817 u67 67) u107 107),(R u101 (R u85 Z2736 85) 101),Z4012⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u121 (R u114 Z2977 114) 121),Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1461 21),Z2340,Z3319⟩,⟨(R u14 Z681 14),Z1640,(R u114 Z2588 114),Z3773⟩,⟨(R Z985 u67 67),(R u37 Z1875 37),(R u56 Z2813 56),Z4032⟩,⟨(R u85 Z1156 85),Z2033,(R (R Z3104 u92 92) u108 108),Z4111⟩⟩,⟨⟨(R Z270 u5 5),(R u14 Z1512 14),Z2372,Z3493⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),Z2642,Z3871⟩,⟨Z1034,(R u37 Z1906 37),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4050 u91 91)⟩,⟨(R u56 Z1195 56),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4131 u107 107)⟩⟩,⟨⟨(R Z377 u136 136),(R Z1547 u78 78),Z2411,Z3560⟩,⟨(R u85 (R u65 Z868 65) 85),Z1756,(R u114 Z2675 114),Z3916⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),(R u121 Z2934 121),(R Z4069 u107 107)⟩,⟨(R Z1232 u120 120),(R Z2165 u108 108),Z3210,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1339,(R u101 Z2310 101),Z3300⟩,⟨Z505,(R u79 Z1599 79),(R Z2483 u108 108),Z3670⟩,⟨Z942,Z1825,Z2753,(R Z4018 u91 91)⟩,⟨(R u85 Z1111 85),Z2009,(R u121 (R u114 Z2981 114) 121),Z4097⟩⟩,⟨⟨Z160,(R u85 Z1481 85),(R u14 Z2344 14),Z3325⟩,⟨(R u14 Z687 14),Z1652,(R u114 Z2592 114),Z3816⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),Z2824,Z4036⟩,⟨(R u85 Z1166 85),Z2048,(R u57 Z3112 57),Z4115⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u14 Z1516 14),(R Z2380 u78 78),Z3501⟩,⟨(R u79 Z811 79),Z1723,Z2646,Z3901⟩,⟨(R Z1040 u92 92),(R u37 Z1911 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R Z4055 u91 91) u107 107)⟩,⟨(R u56 Z1201 56),(R (R Z2112 u73 73) u107 107),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4136⟩⟩,⟨⟨Z403,Z1554,(R u79 Z2418 79),Z3613⟩,⟨Z894,Z1770,Z2682,(R Z3985 u91 91)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u121 Z2938 121),Z4074⟩,⟨(R u57 Z1245 57),(R Z2169 u108 108),Z3231,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
