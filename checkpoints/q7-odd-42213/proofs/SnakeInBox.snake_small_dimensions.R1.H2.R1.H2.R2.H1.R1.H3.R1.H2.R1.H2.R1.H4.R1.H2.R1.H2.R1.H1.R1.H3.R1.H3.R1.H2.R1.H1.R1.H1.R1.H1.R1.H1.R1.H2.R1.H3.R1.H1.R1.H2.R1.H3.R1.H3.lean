import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (lf 57349) (lf 10920940892388331913224) (lf 7583965201) (lf 3375425)) (node (lf 756688309476966532) (lf 106114751783057) (lf 127558517031076) (lf 3506545)) (node (lf 47832447000599) (lf 12685107355) (lf 13577312605488510992464) (lf 704547)) (node (lf 10805780625) (lf 1153027620231053472) (lf 141304224686273) (lf 138551351017536))) (node (node (lf 4630683653) (lf 1433763) (lf 1531274456545771540) (lf 3244363)) (node (lf 44533509398537) (lf 8855301943827497287824) (lf 7584161895) (lf 3539325)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 1666398938913718322) (lf 100066832859176)) (node (lf 1351717) (lf 13758931077) (lf 3547567) (lf 16913031292))) (node (node (lf 2617434119) (lf 15906349229) (lf 16644776148) (lf 3539287)) (node (lf 29138736029715) (lf 1482805) (lf 876643) (lf 16644177936)) (node (lf 1269907) (lf 1432179870104240174) (lf 8389615675) (lf 13087703092)) (node (lf 30239724216359) (lf 12101532530699875680264) (lf 3309861) (lf 876640))) (node (node (lf 22541666164741) (lf 16040452239) (lf 16980353229) (lf 3408231)) (node (lf 10268876933) (lf 1396146124410372118) (lf 132507057627309) (lf 131951596797976)) (node (lf 1319063) (lf 1564855) (lf 1153060609606910140) (lf 126456051843126)) (node (lf 127004935774343) (lf 14832738501) (lf 3326251) (lf 16644964464)))) (node (node (node (lf 1597573) (lf 1044931881915957412) (lf 16107839632) (lf 3522881)) (node (lf 11611021453) (lf 97318390276241) (lf 61029808136231) (lf 3424627)) (node (lf 10256777027746147745798) (lf 1548349) (lf 141303419363565) (lf 15435874339)) (node (lf 12953329817) (lf 680003) (lf 3187075) (lf 1597526))) (node (node (lf 11074084997) (lf 1053944579064430754) (lf 121510599237829) (lf 3457357)) (node (lf 7674638256168252850316) (lf 3959857203) (lf 16175145191) (lf 10939924496)) (node (lf 84122774184073) (lf 139101174472885) (lf 1859795) (lf 116559507521576)) (node (lf 10773132750418740527108) (lf 5839118407) (lf 3178773) (lf 15772319828))) (node (node (lf 10134560903) (lf 3288719399) (lf 53332555817045) (lf 3375457)) (node (lf 46730922074117) (lf 1387137825643986964) (lf 1925347) (lf 92369177608216)) (node (lf 12684845197) (lf 12953575611) (lf 2056379) (lf 126455917625396)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 3309863) (lf 16912449632))) (node (node (lf 1677860873) (lf 62125695688745) (lf 193520556703776) (lf 3178861)) (node (lf 117108257235077) (lf 105015642742935) (lf 9298240007368015970476) (lf 11275624488)) (node (lf 1269903) (lf 35738356162593) (lf 2105583) (lf 16644489270)) (node (lf 127005875298439) (lf 14832738445) (lf 3424565) (lf 127005875298439)))) (node (node (node (lf 1335443) (lf 1044931881915941000) (lf 5704933395) (lf 3342661)) (node (lf 112711552835717) (lf 132503030833297) (lf 13208364209916567142438) (lf 3219847)) (node (lf 12282175639) (lf 35738221977645) (lf 9445818464107210014896) (lf 1925283)) (node (lf 303139) (lf 1728707) (lf 3260675) (lf 15436636262))) (node (node (lf 11074183301) (lf 7315234853) (lf 972894631594852500) (lf 3473749)) (node (lf 1543675923) (lf 92484965266054652776169490) (lf 132506789404841) (lf 105562780467216)) (node (lf 119307280490633) (lf 12685058221) (lf 141303956185305) (lf 11275165736)) (node (lf 99517145063557) (lf 6912794631) (lf 3375385) (lf 786518))) (node (node (lf 13355835527) (lf 7449600047) (lf 68725987057749) (lf 3490145)) (node (lf 10182981044251920580612) (lf 103366241173652) (lf 68727060930605) (lf 10201096216)) (node (lf 846764701211852940) (lf 12953575599) (lf 1711436586065690716) (lf 16644472884)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 3424553) (lf 16644882534))) (node (node (lf 84122371432583) (lf 62126769446957) (lf 1892579) (lf 3285391)) (node (lf 14295670933) (lf 104465886920854) (lf 13503516619794991923246) (lf 12215148598)) (node (lf 1318945) (lf 1441187619047604256) (lf 17249050873) (lf 116561118134336)) (node (lf 1384489) (lf 6510223439) (lf 3359031) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 1433773) (lf 116562394103954) (lf 3457353)) (node (lf 11745239183) (lf 132504104607889) (lf 1044962122311188646) (lf 3416479)) (node (lf 1253401) (lf 106115557187765) (lf 1007667) (lf 2031779)) (node (lf 1351843) (lf 5704818693) (lf 3416479) (lf 16107724912))) (node (node (lf 1105927) (lf 15906250925) (lf 188022327492630) (lf 3408215)) (node (lf 12013756563) (lf 12550856883) (lf 16712016041) (lf 9664462864)) (node (lf 972865490711134356) (lf 9298023808194401697964) (lf 16712007896) (lf 138549740404776)) (node (lf 11611185285) (lf 5436399685) (lf 3490073) (lf 16107044950))) (node (node (lf 1122313) (lf 12819226791) (lf 12839492372788973043788) (lf 3228003)) (node (lf 117108257235091) (lf 1499191) (lf 16175177933) (lf 10201333784)) (node (lf 990895282450497676) (lf 12819325111) (lf 141304224653501) (lf 13087719478)) (node (lf 96218610196615) (lf 100344827939109294114897932) (lf 3162411) (lf 2031723))) (node (node (lf 92918464454789) (lf 62126769446929) (lf 15637979301) (lf 3408241)) (node (lf 30238247673875) (lf 8254890043) (lf 16040911023) (lf 1335363)) (node (lf 53330676293649) (lf 869299194305052832) (lf 17249018049) (lf 12885778496)) (node (lf 10920688686960707141640) (lf 7583965261) (lf 3506487) (lf 10920688686960707141640))))) (node (node (node (node (lf 9518817198302440767492) (lf 92919941079177) (lf 62128917192721) (lf 3408193)) (node (lf 1206988890464952324) (lf 132504104607919) (lf 129757540286628) (lf 3539313)) (node (lf 47832446984211) (lf 16845873339) (lf 111225344864161882050265136) (lf 1335382)) (node (lf 12953329817) (lf 1153027620096835744) (lf 141303956250817) (lf 14227767363))) (node (node (lf 4630814725) (lf 1532079) (lf 1531270608053633044) (lf 3260747)) (node (lf 97316511015053) (lf 8855301943827363070096) (lf 62129454243881) (lf 3383707)) (node (lf 1261021641035644936) (lf 16980091067) (lf 2056419) (lf 105564391079976)) (node (lf 29140078370853) (lf 14295801989) (lf 3383707) (lf 14227783764))) (node (node (lf 4764917767) (lf 15906218125) (lf 14564360344) (lf 3178845)) (node (lf 46730922074131) (lf 33538661720085) (lf 1007723) (lf 138548129792016)) (node (lf 1532059) (lf 1432179320012849198) (lf 13946297033705294348346) (lf 116560312827956)) (node (lf 56628003282983) (lf 1477237857080344584) (lf 3326245) (lf 1925216))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 138553297895628) (lf 3457383)) (node (lf 12147957909) (lf 1396149973036613654) (lf 16980484301) (lf 16644243480)) (node (lf 10403111055) (lf 1564847) (lf 1153060609606779068) (lf 12214689846)) (node (lf 100617059360903) (lf 15906480325) (lf 3309875) (lf 138554572243056)))) (node (node (node (lf 1204359) (lf 8560081976655523119240) (lf 1728595) (lf 3547567)) (node (lf 13758505101) (lf 132503030833321) (lf 13208364209916567371846) (lf 3252619)) (node (lf 10268893331) (lf 35738222026805) (lf 132507192074417) (lf 15436374118)) (node (lf 12953329809) (lf 811075) (lf 3195139) (lf 786499))) (node (node (lf 13221568645) (lf 3288703013) (lf 119311307415701) (lf 3375445)) (node (lf 7674638256168252850312) (lf 3557187603) (lf 16712016103) (lf 92368640737296)) (node (lf 119307280507029) (lf 12953559213) (lf 1859763) (lf 11274993704)) (node (lf 99517413531813) (lf 6912860231) (lf 3277077) (lf 131955623329876))) (node (node (lf 11208302727) (lf 4228259887) (lf 68725987057755) (lf 3408225)) (node (lf 46732801155093) (lf 11363464594523139899412) (lf 2056427) (lf 98966247473176)) (node (lf 14832607393) (lf 106115691372719) (lf 2072701) (lf 12080472116)) (node (lf 30239724199943) (lf 1679555) (lf 3326247) (lf 15435915366))) (node (node (lf 2751602697) (lf 62126769446959) (lf 1585320401323032608) (lf 3309933)) (node (lf 117110136316053) (lf 104465887019174) (lf 1957999) (lf 12080021539)) (node (lf 1237135) (lf 1441187619047702576) (lf 17248936127) (lf 138550679928886)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 3473717) (lf 6715398561535624495238)))) (node (node (node (lf 1597587) (lf 385069) (lf 6107619411) (lf 3375433)) (node (lf 13758734477) (lf 106114751733905) (lf 131407277777063) (lf 3309947)) (node (lf 100615582834823) (lf 68723839311925) (lf 9445818463007429755056) (lf 16107044899)) (node (lf 319523) (lf 1859779) (lf 3293443) (lf 1925187))) (node (node (lf 13221666949) (lf 7315365933) (lf 990909030104334484) (lf 3490133)) (node (lf 5570224147) (lf 12282405043) (lf 136904835915945) (lf 13087408144)) (node (lf 119307817394313) (lf 139100905971885) (lf 140754200363224) (lf 15771959336)) (node (lf 12148088997) (lf 56630687948871) (lf 3408153) (lf 15435874390))) (node (node (lf 11208417415) (lf 11879702695) (lf 68725987057741) (lf 3514795)) (node (lf 10182981059645083369476) (lf 99517749035156) (lf 13429734148749316948012) (lf 13087473688)) (node (lf 990879889287708812) (lf 12953575599) (lf 1711436586065690684) (lf 138550545711156)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 3457321) (lf 138553901154406))) (node (node (lf 92918464454791) (lf 35737416572945) (lf 15906709731) (lf 3309935)) (node (lf 117110136283269) (lf 855784546461073558) (lf 16175194343) (lf 12885426211)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 17249050865) (lf 12885606464)) (node (lf 26940786663461) (lf 7583965263) (lf 3408183) (lf 26940786663461)))) (node (node (node (lf 2483101701) (lf 1417379) (lf 1744981) (lf 3490121)) (node (lf 11745222791) (lf 8855301943827497320616) (lf 1071984270166769830) (lf 3441021)) (node (lf 18143619768341) (lf 12953559227) (lf 811091) (lf 16912449571)) (node (lf 1368227) (lf 11953868503918561476612) (lf 3449251) (lf 2031683))) (node (node (lf 1543577607) (lf 12684992677) (lf 1540278906820018198) (lf 3424599)) (node (lf 14161240211) (lf 12282388627) (lf 136905372803241) (lf 126453501706256)) (node (lf 972861642219094152) (lf 1564735) (lf 140754200363224) (lf 100067638165556)) (node (lf 12148056197) (lf 4765294601) (lf 3522841) (lf 2031702))) (node (node (lf 22541666164743) (lf 11745419407) (lf 139103053717709) (lf 3309923)) (node (lf 12147925139) (lf 34638307581975) (lf 16175177901) (lf 126454038577176)) (node (lf 990895282853150860) (lf 1564859) (lf 141304224522429) (lf 116560447045686)) (node (lf 127005338443943) (lf 14027432133) (lf 3244331) (lf 2031851))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 15906414757) (lf 3441009)) (node (lf 47830433718291) (lf 8254906427) (lf 1080995317913796782) (lf 1597603)) (node (lf 1319065) (lf 1153027620231151792) (lf 17248952513) (lf 15772155968)) (node (lf 10920940892388331929636) (lf 62128917192781) (lf 3522871) (lf 10920940892388331929636))))) (node (node (node (node (lf 1106053) (lf 128104447402121) (lf 132505178579089) (lf 3440961)) (node (lf 9731940485) (lf 132503030849681) (lf 129757942939812) (lf 3359091)) (node (lf 47832446984199) (lf 12550824091) (lf 13577312605488242360368) (lf 786467)) (node (lf 12953329809) (lf 565315) (lf 1157563659344281792) (lf 14228676692))) (node (node (lf 9463472261) (lf 1925295) (lf 1531274456545656852) (lf 3293515)) (node (lf 6493974569610265067656) (lf 1466419) (lf 7047274537) (lf 83572547584016)) (node (lf 1261025489527685128) (lf 106115557138605) (lf 2056403) (lf 11274838056)) (node (lf 29139809902597) (lf 954875284410613892) (lf 3211529) (lf 14227865684))) (node (node (lf 4765048839) (lf 8707709976289488437388) (lf 16644776088) (lf 3277149)) (node (lf 46732801122323) (lf 1387141674136125476) (lf 1941739) (lf 10200834072)) (node (lf 10403094669) (lf 106115691405495) (lf 2072827) (lf 12080300084)) (node (lf 30239321546759) (lf 1477237857751449608) (lf 3211559) (lf 16107044960))) (node (node (lf 2751537157) (lf 1450033) (lf 193520556802128) (lf 3506535)) (node (lf 14295441557) (lf 105015642841255) (lf 16980484269) (lf 138548666662936)) (node (lf 12819062935) (lf 1581121) (lf 1139548160517701820) (lf 15772074038)) (node (lf 127005875364007) (lf 13758931085) (lf 3375413) (lf 16913465468)))) (node (node (node (lf 1335431) (lf 1044928033423917192) (lf 5839167571) (lf 3178821)) (node (lf 11610988677) (lf 106114751766673) (lf 13208364209916567371814) (lf 3449251)) (node (lf 100615582834835) (lf 68723839311931) (lf 141303419347121) (lf 1925155)) (node (lf 106113677861009) (lf 1614019) (lf 3227907) (lf 1597536))) (node (node (lf 11074117765) (lf 4094042157) (lf 990910679573217476) (lf 3391829)) (node (lf 7674638256168252833928) (lf 3959873587) (lf 15638257833) (lf 98965710602256)) (node (lf 119307280507017) (lf 139101174472877) (lf 1728691) (lf 11275075624)) (node (lf 95119098552453) (lf 6912925767) (lf 3211543) (lf 16644735060))) (node (node (lf 13355786375) (lf 4228243495) (lf 68725718605909) (lf 3440993)) (node (lf 46732801122309) (lf 1387141674136010772) (lf 1941613) (lf 100065759117336)) (node (lf 14832607381) (lf 12953575607) (lf 68727732019261) (lf 15772057652)) (node (lf 56628540203047) (lf 1925325) (lf 3375401) (lf 15772467302))) (node (node (lf 2751668233) (lf 35737416605737) (lf 1859683) (lf 3342701)) (node (lf 12147925125) (lf 104465887019158) (lf 62129856897103) (lf 12080930868)) (node (lf 1564815) (lf 1441187619047702560) (lf 2105535) (lf 12885450816)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 3506485) (lf 8486285992611741450374)))) (node (node (node (lf 873787397950718084) (lf 876603) (lf 5839151123) (lf 3408201)) (node (lf 918828891648401540) (lf 132504104607913) (lf 1071984270166999238) (lf 3375485)) (node (lf 12282159251) (lf 68723839311917) (lf 1007715) (lf 16107462768)) (node (lf 417827) (lf 1613893) (lf 3326211) (lf 1925315))) (node (node (lf 13221798021) (lf 11879686309) (lf 990910679573102740) (lf 3539285)) (node (lf 10134659219) (lf 12550840499) (lf 16712081641) (lf 116557896908816)) (node (lf 720660063086346376) (lf 16980091061) (lf 17181909224) (lf 131952670539816)) (node (lf 11342749829) (lf 56630687883271) (lf 3424537) (lf 876630))) (node (node (lf 13355901063) (lf 12819243183) (lf 68725718556749) (lf 3539297)) (node (lf 10268876947) (lf 846776247694688404) (lf 13429788191944845393964) (lf 116558433779736)) (node (lf 990895282853200020) (lf 1581247) (lf 1711436586065559612) (lf 105565330604086)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 3506473) (lf 16107044971))) (node (node (lf 92919001325703) (lf 62126769446953) (lf 15906709701) (lf 3342703)) (node (lf 7822230218758660702340) (lf 1531963) (lf 132507192058031) (lf 12886237248)) (node (lf 53328528744465) (lf 106115691421873) (lf 17249050817) (lf 12885688384)) (node (lf 22542605918217) (lf 62128917192783) (lf 3424567) (lf 22542605918217)))) (node (node (node (lf 4630585349) (lf 1532077) (lf 51132995510293) (lf 3539273)) (node (lf 95667176464518) (lf 8855234388183685070992) (lf 1071983720075411622) (lf 3473789)) (node (lf 13745439023113) (lf 139101174472891) (lf 811059) (lf 16912769148)) (node (lf 1466531) (lf 14295867589) (lf 3482023) (lf 2031811))) (node (node (lf 2617319431) (lf 11611185293) (lf 188022327394326) (lf 3473751)) (node (lf 7748434236364146507923) (lf 12550824083) (lf 893035) (lf 15771762704)) (node (lf 972865490711134344) (lf 35738356244535) (lf 2056315) (lf 105565196386356)) (node (lf 6641602578041397330052) (lf 7047094341) (lf 3178789) (lf 16912449622))) (node (node (lf 1677795335) (lf 16040452263) (lf 14832804045) (lf 3342691)) (node (lf 14295408787) (lf 1396149973036711974) (lf 139104396091597) (lf 10201423896)) (node (lf 1319067) (lf 12819292335) (lf 139104127525053) (lf 12214517814)) (node (lf 100616656707719) (lf 14832771277) (lf 3260715) (lf 16912449643))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 129757943185604) (lf 3457393)) (node (lf 30238247673863) (lf 12819341499) (lf 1974385) (lf 14227767331)) (node (lf 1319057) (lf 1153027620231151776) (lf 141304224751857) (lf 131954281152576)) (node (lf 10920940888539839889416) (lf 7584096337) (lf 3277119) (lf 10920940888539839889416))))) (node (node (node (node (lf 1335429) (lf 792726454291169416) (lf 16107839692) (lf 3506497)) (node (lf 95117487743109) (lf 106114751766697) (lf 1892455) (lf 3391859)) (node (lf 10256632912558071889926) (lf 9224227824150620029082) (lf 13577312604388730732592) (lf 1335392)) (node (lf 10805780625) (lf 581699) (lf 3162371) (lf 704579))) (node (node (lf 10000343173) (lf 1925307) (lf 119311307530437) (lf 3342667)) (node (lf 7674566190327676371080) (lf 3691421747) (lf 7584161833) (lf 9663963152)) (node (lf 1261025489527668744) (lf 12953559221) (lf 2056371) (lf 13087604776)) (node (lf 10773096719422698307588) (lf 1630279) (lf 3293453) (lf 126458065109076))) (node (node (lf 9597689991) (lf 1433647) (lf 1810525) (lf 3318163)) (node (lf 29138736029701) (lf 1387141674136125460) (lf 1958123) (lf 10939990040)) (node (lf 12684845205) (lf 12953575611) (lf 16980598971) (lf 12080382004)) (node (lf 56628540153895) (lf 1477237857751433224) (lf 3227943) (lf 2031712))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 193520556802080) (lf 3539303)) (node (lf 99516071190661) (lf 105015642841239) (lf 15906480301) (lf 11274616867)) (node (lf 1269911) (lf 35738356260897) (lf 1153060608667254972) (lf 131953610063926)) (node (lf 127005338427527) (lf 15906611405) (lf 3391797) (lf 127005338427527)))) (node (node (node (lf 1597575) (lf 1044931881915957384) (lf 6107603027) (lf 3227973)) (node (lf 13758472325) (lf 132504104607917) (lf 13208337187768711561254) (lf 3187075)) (node (lf 10268893319) (lf 68723570860085) (lf 9445818464107210014928) (lf 1335403)) (node (lf 1335331) (lf 1630403) (lf 3252619) (lf 15435874371))) (node (node (lf 13221601413) (lf 7315267629) (lf 990910679573217428) (lf 3424597)) (node (lf 1204243) (lf 3691405331) (lf 136905372803303) (lf 100065222246416)) (node (lf 119307817394325) (lf 16980123837) (lf 137454121795762) (lf 126455112319016)) (node (lf 11611218085) (lf 5839052807) (lf 3277079) (lf 138552693194836))) (node (node (lf 11208351879) (lf 7449468967) (lf 53332555767885) (lf 3473761)) (node (lf 10182836929063844724740) (lf 103366241173668) (lf 68727060930637) (lf 105563317338136)) (node (lf 14832607373) (lf 12953575607) (lf 68726792364093) (lf 131953475846196)) (node (lf 56628540137479) (lf 15705145538) (lf 3408169) (lf 131956831289446))) (node (node (lf 79790579942186610048679940) (lf 62125695672361) (lf 13060772241828601151522) (lf 3211631)) (node (lf 14295408773) (lf 100617260679318) (lf 62129856897071) (lf 12214255651)) (node (lf 855771900466610318) (lf 11806208975238779502624) (lf 140754267521214) (lf 13087801408)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3522869) (lf 8486322024707295297670)))) (node (node (node (lf 1089541) (lf 10994736881380318609442) (lf 14295916691) (lf 3424585)) (node (lf 9731956871) (lf 132503030800529) (lf 1071984270166999206) (lf 3391869)) (node (lf 12282159239) (lf 68723570810925) (lf 1007699) (lf 2031651)) (node (lf 811043) (lf 5704884293) (lf 3350935) (lf 16107044931))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 188022327492678) (lf 3359063)) (node (lf 14161207443) (lf 12148170899) (lf 16175145129) (lf 9664380944)) (node (lf 7969714099905612644488) (lf 16980091053) (lf 17181909208) (lf 16644374568)) (node (lf 12148121765) (lf 13356253318) (lf 3473689) (lf 1925206))) (node (node (lf 13356032135) (lf 16040468655) (lf 12839366271999406669900) (lf 3162467)) (node (lf 99516071190675) (lf 103366241058964) (lf 16980517101) (lf 10201251864)) (node (lf 990895282853200012) (lf 12819325111) (lf 1711436585126035516) (lf 12214362166)) (node (lf 100617059377319) (lf 7315497029) (lf 3522857) (lf 16108052592))) (node (node (lf 84122371432581) (lf 62125695639569) (lf 15906709669) (lf 3375473)) (node (lf 1237015) (lf 4228358203) (lf 16175194287) (lf 1597475)) (node (lf 53330676293657) (lf 141300197728433) (lf 17249018097) (lf 126456722931776)) (node (lf 26940786663433) (lf 6510223437) (lf 3473719) (lf 26940786663433)))) (node (node (node (lf 2483200005) (lf 1925293) (lf 1531274456545771588) (lf 3162443)) (node (lf 26940249612297) (lf 8855301943827497320592) (lf 1908841) (lf 3506557)) (node (lf 18143619751945) (lf 12685107381) (lf 679987) (lf 98967321215016)) (node (lf 1859747) (lf 117111747289221) (lf 3514795) (lf 16912449603))) (node (node (lf 4764803079) (lf 15906218149) (lf 136903762026649) (lf 3490135)) (node (lf 1220629) (lf 6863008549520194945170) (lf 909419) (lf 131951059927056)) (node (lf 972865490711117960) (lf 35738356211759) (lf 8389615707) (lf 12080144436)) (node (lf 1368103) (lf 1477237857751449668) (lf 3227941) (lf 15435874400))) (node (node (lf 2751537159) (lf 16040583343) (lf 16980353237) (lf 3359079)) (node (lf 117110136283283) (lf 1396149973036711958) (lf 139104396091565) (lf 15771828248)) (node (lf 12819112087) (lf 12819292335) (lf 1153060609606910172) (lf 12214599734)) (node (lf 127005875314855) (lf 15906513101) (lf 3309867) (lf 16913358972))) (node (node (lf 756683911430455428) (lf 132503030849705) (lf 129757943185572) (lf 3482023)) (node (lf 47830433718279) (lf 12685107379) (lf 62129856946257) (lf 14228414548)) (node (lf 1581217) (lf 9445602264933595480224) (lf 141304224751809) (lf 16644571200)) (node (lf 10920940892388331929608) (lf 6510223377) (lf 3350935) (lf 10920940892388331929608))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da2a1c4c30a85 0xecc21b47e7875a 0xc2422f85648fd3 0x1fb6346864c8fd7) (w 0xacc17647ef8b6a 0x3b40d882d68fe3 0x1fd620684388fe7 0x1fde11d823d02a1)) (q (w 0x1fe62a88517083d 0xd261a483530451 0x1fee2d186370879 0x1ffe09287fd8b62) (w 0xb1a400c3e50129 0x18da401c2a70196 0x201e30988058d46 0x14741704809887a))) (q (q (w 0x167c33185f9091e 0x10f431e863f0b3a 0xeb4252859d838e 0x203635185f09017) (w 0xa9c09082df0b62 0x1a6434b480f8196 0x125a409c64b1023 0x40409048158a56)) (q (w 0x206626b855e902f 0x10e440dc8050b61 0x207e0348125103b 0x10ba410c51f0871) (w 0x157a411c55f0a4a 0x103421048258a8a 0x50406d8150904f 0x42c08780149053)))) (q (q (q (w 0x20b640886789057 0x2092417c5010aa2 0x1d443a988318ae2 0x20d60c1813c9067) (w 0x20de2a285750ac5 0x20e631b86a30c55 0x1e0241dc6990c05 0x5ba41ec5790ae2)) (q (w 0x15142b1483f86aa 0x210e35186489083 0x1a162d186850a41 0x1dfa422c5710a65) (w 0x211e41e87e50aea 0x2126331867f0c79 0xbc2425c80d0bc9 0xd84176484d86c2))) (q (q (w 0x214634c862c909f 0x210c31b48538c96 0x194242ac4371087 0x216630388578ca6) (w 0xdbe1b7885b88d2 0xb2242ec84f0ea9 0x18ba42fc5990bce 0x60c41f48618d1a)) (q (w 0x218e2a28560907f 0x1802083c5ad020d 0x5ec0b745ad901a 0x219e143822890cb) (w 0x1592434c2a70591 0x19da435c447099a 0x159a436c65f0d46 0x191c312486f89ae))))) (q (q (q (q (w 0x21c610b83c90bbe 0xb42439c1dd05dd 0x21de06f8875856e 0xb5a43cc29506f5) (w 0xd541c0487b8356 0x165c2f0487d8306 0x77417845e1842e 0xdf2440c34d10ff)) (q (w 0xcd42b14883869e 0x221e2a38228910b 0x1d0a444c17b026d 0x10ba445c0e301ca) (w 0x21641b8488d88be 0x8d4114488f88d2 0x224e34c85e69123 0x1e7638c879d0029))) (q (q (w 0x225623084dd0acd 0x225e31986530bd9 0xa9c44cc4230592 0x227619a82d09137) (w 0x8a244fc1d705e1 0x194c319435986b2 0x228e44b84229143 0x832452c5710a69)) (q (w 0x197a453c1990336 0x14b417748a98d46 0x22b628f84229157 0x4fa2efc5df042d) (w 0x1e2441548af81c6 0xbbc378482b8e06 0x2272458c19b033a 0xf7c23e489d8566)))) (q (q (q (w 0x22d620388b387b6 0x1a5a45bc5790ee1 0x38409f483b9076 0x174434686049173) (w 0x22f61f184e89177 0x185a31dc68d0c75 0x230632688bf8d1a 0x231623488c3878a)) (q (w 0x16322fac68d0be9 0xc2ed88c78d16 0x120411f84e89193 0x8fc10848cb88fa) (w 0x8a2466c4e90472 0x1a342e843338666 0xcca468c67b119f 0x231c31043338642))) (q (q (w 0x1552463c3c90006 0x1552469c5990d2e 0x17c417048d59026 0xa9c16245a38b46) (w 0x2366345862091af 0x185246dc2b305a5 0x14e246ec62d0d32 0x8e423f48df8886)) (q (w 0x238e271847e91c3 0x8a2472c2a705b9 0x11fa473c323066e 0x165c2ca48e98366) (w 0x8e428688bc8b2b 0x6cc23f82110902 0xd5c11d82288b2f 0xacc3f882d305a2)))))) (q (q (q (q (q (w 0x23ae15c852e917b 0x18fa476c34d05d9 0x23be2fc863f8ca6 0x8a243ac0db10e9) (w 0xff423448f18572 0x23d6409846a91e7 0xdb247bc34506f9 0x119a47cc46710b2)) (q (w 0xe3c1db485590aa 0x166c34d855091f7 0xdfa47ec4210c5e 0x103421b48ff8612) (w 0x240e1fe846a9203 0xe3c28884e1079d 0x241646a846689c3 0xb82483c5490451))) (q (q (w 0x13442a948ef91de 0x242e329861a9213 0x7fc1e2890d8baa 0x9d425383fd121f) (w 0x16ee2d085ba9223 0xcac1a44913824e 0x24560bf83830702 0x8a41a4831b06f9)) (q (w 0x245e0bf8915050e 0x154421288610d35 0x11fc24084cd072a 0x155428b842090c3) (w 0x166c2cf869b0c66 0xdf22cfc5e90bda 0x163400145e982fe 0x18bc210458d8b1e)))) (q (q (q (w 0xb1c34d851f0b36 0x12122c7c59f0aaa 0xdea2cdc4cd0342 0x11aa317c25904a6) (w 0x19c092463382ea 0x32c189858e80cf 0x79447882ec9233 0x2fc212491b8336)) (q (w 0x247e15982ce923b 0x1742490c3ff0d59 0x16842eb45d18fda 0x17ee2d085fa8baf) (w 0xf123f6c1db0451 0x1b4491c3fd094e 0x249e0a18156924b 0x17ba434c0cb10d1))) (q (q (w 0x232410b45ef8b42 0x24a630a83be9193 0x11aa495c1b7123d 0xff4319492d9182) (w 0x14642cf82c68c67 0x246418980cb125f 0x24c61fe83be9233 0xf0a2edc5db042d)) (q (w 0x18841e4493380da 0x24d618c82288c43 0x24de198831f0451 0x20ec2ab49398ef6) (w 0x24f628b85549277 0x16643168697083e 0x19f633f867c8c5b 0x11ac283893f8c9e))))) (q (q (q (q (w 0xff449689229283 0x251646083be9287 0x251e2b885770fc5 0x25262f386990b65) (w 0x1a0a4a5c17d0159 0x168630485070b42 0x2024a6c03105a1 0x8ec168494f8052)) (q (w 0x254e06582c892a3 0x18624aac57d0a69 0x255e2db86198cfe 0x49a05cc0b9057d) (w 0x2374211495992ae 0x5a60b480a492b7 0x257603680690d55 0x256603689591245))) (q (q (w 0x16ca4afc4e508fd 0x161c001496190a2 0x19fc2e945878b12 0x10ea2e9c5b70b13) (w 0x40440b89639036 0x23bc21d4965881a 0x241e265890692cf 0x25a621089610241)) (q (w 0x254e0c8819512a5 0xde24b5c0fd0249 0x1a342da496d830a 0xc1a4b7c6050b6b) (w 0x15142b749718572 0x25d615382e092e7 0xede1c78057076d 0x10ea4bbc3a30901)))) (q (q (q (w 0x25bc09249798a3e 0x31c093496f86e6 0x25f60a0815492f7 0x1a5c16385190aa9) (w 0xb822ccc5990bce 0x210c23445e781ee 0x4924bfc43d0d2f 0xe8c219495792ae)) (q (w 0x260e1d184349303 0x3744c2c1410179 0x244e4898654930f 0x101a4c4c43f0a71) (w 0x262e05280ab0116 0x25fa4c6c85908d5 0x201c491498f87fa 0x264e35185cc9323))) (q (q (w 0x5040b745f18be2 0x265e05f8138932b 0xf124ccc17b0271 0x2fc210499b80b2) (w 0xb2e2cf82ca933b 0x4d22cfc84308c9 0x268607b899f80b2 0x2724d1c3010671)) (q (w 0x181c1b949a584b6 0x194623586510ca6 0x24024d3c27306e5 0x192431bc6a30c6e) (w 0xc9449a46a388ca 0x26a60dd82d2926b 0x14ca4d5c0b70831 0x212c16349ad887e))))))) (q (q (q (q (q (q (w 0xdc42d682e29097 0x12041f1847e935f 0x7fc48683c29363 0x26d646881fe9367) (w 0x49a4dbc11105d9 0x1b425381ff0ba6 0x26ee03681fe9373 0x24ac11449bd894e)) (q (w 0x26ac29749bf926a 0x1e5626584c90f2a 0x24d24d5c51b0915 0x27061c0837d0502) (w 0xdf41c1828d0691 0x2ae04c80aa9387 0x271625584710931 0x8a24e3c08902b5))) (q (q (w 0x8dc14e49c989f2 0x272e1c0837d04ae 0x247a4e6c8dd078d 0x10824a6c2b3129a) (w 0x19924e7c7f51072 0x12ac29a49d18ca6 0xc6c195822893a7 0x275e1ca848293ab)) (q (w 0x10ea4ecc4b50e9d 0x277624889db9092 0x123c30dc9d10c35 0x217607b885c93a3) (w 0xbac1a2834b137d 0x277e28d848e937f 0x125a4f0c8070785 0x1a3433d49e388e2)))) (q (q (q (w 0xbb412c81ec93cb 0x4f24f3c52d1156 0x20e421d49e98096 0x27ae20683ad104e) (w 0x39c09f802905a5 0x27be141838093db 0xe041c1834b13a9 0x8a44ea88f693e3)) (q (w 0x23de4f8828f0506 0x10da4f9c5150915 0xa3c1a449f58c7a 0x198a4fbc37d0706) (w 0x264c32f46638cfe 0x264e23c84308cbf 0xbaa4fcc3a70939 0x27ee1a7856f0926))) (q (q (w 0x27f609e80270271 0x14ea4ffc4ab0a71 0x38c16b453b895e 0x185e4f286169403) (w 0x1ac20083c70a0e 0x280e129838093cb 0x281619289350692 0xd24140809904c5)) (q (w 0x270c1928935140a 0x6fc1d38498940b 0x28264ef843a940f 0xc1a505c3450451) (w 0xd3c1754a0d8286 0x9c01482d6941f 0x284e26684829423 0x1eca50ac4d70ac1))))) (q (q (q (q (w 0x1ee250bc7a7081a 0x9544484a19875a 0x286e02684989123 0x15ba50ec0eb0861) (w 0xb3a50fc49d0a46 0x14ac1694a218a56 0x289612b856e9447 0xa513c3490702)) (q (w 0x8e424145958b2a 0xd2c50182ea9453 0x28ae1af83589407 0xbaa516c4eb0add) (w 0xd7c2b78a2f84ba 0x9641774a318a8a 0xb4a12cc2b30fe2 0x9cc35f495192a2))) (q (q (w 0x182c3044a3384ea 0x182e12982f08c13 0x22f251aca2b0fe1 0x241c2b748bd84b2) (w 0x12c02780a4946f 0x28ee25a85349473 0xbaa51ec4b50ecd 0xc741144a3f80a6)) (q (w 0x95c4b9431d865a 0x149c2b74257863a 0x290e23884949483 0x182e1a5860b0701) (w 0xf124e7c40d139d 0xac2184a45900e 0x29261a682f0948f 0x292e35882770ef9)))) (q (q (q (w 0x183a526c1110271 0x213a46cc3c911b2 0x29461598a4f8222 0xc96192828f0705) (w 0x294e2af85230905 0x2692017c02f1001 0x67415f4801809e 0x13ee26384fa857f)) (q (w 0xe9220cc3910831 0x66c0f543a5871a 0x7be0cd81ee83d7 0x13a20f6c19b03d9) (w 0x6640de44e9898a 0x2e618280b8837b 0x1352182c1991121 0x12f426944d5897a))) (q (q (w 0x7460c981d089a7 0x74a0eac19303a9 0x65415841d38326 0xe6e1c2839a8563) (w 0x11ba278c4bf09e1 0x6440d3446f8982 0x6a60c881a8834f 0x24e2440c1171101)) (q (w 0x87c27048918dea 0x233626288cc89c3 0x270a42ec10110b9 0x9dc4f24939830a) (w 0x95e1bb8256934b 0xa1bbc1851409 0x162c00145938b26 0xe2c880028b17)))))) (q (q (q (q (q (w 0x85a2c8c5d9042d 0x178c15842178bba 0x176630f83c88563 0xf222eec6230791) (w 0x189c1e445e38c4a 0xf6631483d88793 0x11ba30fc65908dd 0x196c23746238cba)) (q (w 0x11be32b846e8c4b 0x1482313c6870a41 0x1a4c2a145218d12 0x189e34c86268a87) (w 0x14821ecc67f07b1 0x194c2dc45218d1a 0x164634785908b73 0x11ba2ecc68f0bb1))) (q (q (w 0x1a442c5446f8d1e 0x16fe34585be8b17 0x183a2e3c68b0b8d 0x1a2c30f460f8d16) (w 0xe33880028c3f 0x177210bc671042d 0x191c2d345dd8ce2 0x164e32385928b4f)) (q (w 0x170a2f1c6470bc5 0x17fc2e545c38bfe 0xe461c880148b97 0x521c6c38d0029) (w 0xe3c00a45ff8dee 0xe4e1c98014871f 0x521e5c3cb0029 0x1e1400a46298e4e)))) (q (q (q (w 0x194e3b780148c8f 0x5232bc7a10029 0x1e2400a46598f32 0x19763ac80148cb7) (w 0x52338c7910029 0x1e3400a467f8da6 0x1a263a080148d0f 0xf3a00ac6b30029)) (q (w 0x1bec1e740138026 0x2600483ce8d17 0x1a2a007c00f079d 0x67405c43cf8e22) (w 0x17fe0c785fe8173 0x188a1c9c19f0725 0x65c3124623832e 0x11be0cb846e8c4b))) (q (q (w 0x18a230fc1970c3d 0x1bfc32346298dd2 0x194e37a86528c8f 0x196232bc71d0cad) (w 0x1c0c32d46598e2a 0x1976378865c8cb7 0x19fa338c70b0ce1 0x1c1c343467f8d8e)) (q (w 0x1a2637686888d17 0xbc200ac6a90029 0x129c4d2468d9236 0x95e1ba82568d1f) (w 0x155a1bac4b90b2d 0x10c422385291426 0xaa44644597886a 0xb1c0d286918556))))) (q (q (q (q (w 0x4c3ce4693859a 0x1a663ed8009001e 0x1aa6089810d0719 0x1ace089810d0f39) (w 0xb7a369c1df0931 0x95414f46f18bf6 0x6cc15b82d28def 0x1c4651582ec8df7)) (q (w 0x1632393c3ad0e91 0x10e421e8415075e 0xacc0d882d28e83 0x13cc0ef84968eb3) (w 0x95c1a983808edf 0xa345054257863a 0x1e161c1837d0502 0x240a12bc25706f9))) (q (q (w 0x103c463478982ee 0xff41e3478d8822 0x1e6649683c68f23 0x224c42888ad058d) (w 0x158c11c88868f43 0x24bc2c745678ace 0x70c0e488c88b1f 0xa341408228910f)) (q (w 0x22b607c858c851b 0xfee1fa83fb0791 0x7fa463c2b51419 0xdca48dc12505b6) (w 0x6440fd492d84ea 0x11241e4492f8326 0x1f6c14686c0934b 0x16ec48d49c38e32)))) (q (q (q (w 0x19ac26a491b8bae 0xabc16f44d58bc6 0xc2d5466b81f2 0x27960e3848e8b57) (w 0x1a62502c3e70ac5 0x1514431856307ce 0x3c00986529417 0x7141704a138012)) (q (w 0x295e1aa837e94ab 0x11aa456c0fd1159 0xd3c1bc4a5988a2 0xd0410b85fc94b7) (w 0x130c2a842f785ee 0x297e2a0855494bb 0x29861c48385083d 0x295a531c17f14ad))) (q (q (w 0xacc1684a578af6 0x299e28e848e94cb 0x29a6125824905c5 0x155a52ec4bd14b9) (w 0xc3452f4a6b845a 0x29be0c28a5694db 0x123a069c5ab01a5 0x7f2021c0410086)) (q (w 0x1b41e245ab80da 0x29ce1f883c494e3 0xe3253ac0b101a5 0x16c4b54a77806a) (w 0x30c059842092d7 0x29ae1178a6a8167 0x10ca53cc0f30cad 0x66453b4a7b81e2)))))))) (q (q (q (q (q (q (q (w 0x284e3bd8a1294ef 0x177a53ec5731081 0x125a133c26704da 0x196a53fc4f503ca) (w 0x1edc0098009001e 0x230646083c69503 0x17f41a14a8388d2 0xdc445d81fe8687)) (q (w 0x11aa542c33f1177 0x18141b648c39186 0x118434c4a878b6a 0xa0c1a48a369513) (w 0x299251bc57b051e 0x2a2532c32701e2 0x137c2b043dd87ba 0xf0a545c2290666))) (q (q (w 0x17ec3334a8d872a 0x2a4642c8466951f 0x492549c57110c5 0xdc22e9c1ff0ba6) (w 0x11a432a86091236 0x97c49a4a9584ea 0x61449c83771382 0x2706228846686ef)) (q (w 0xa3e14782830451 0x2a5e0ce8199059d 0x49c54cc7ef08d1 0x2a76228876a9537) (w 0xb5a460c8c108c9 0x203416f4a9f864e 0x24ec1b94aa18c02 0xb5249dc31509a2)))) (q (q (q (w 0x9740f54aa3856a 0x7fa0f5c499092a 0x71c45d45d18ba2 0x119c42984209177) (w 0x28165028a9290a7 0x56a442c4471109 0x116c4124aa58116 0x264054482589ba)) (q (w 0x15ba554c285154f 0x2ab627b8aab86c6 0x2abe078893705a1 0x14ca558c0970149) (w 0x73416e4ab38aee 0x73c1704ab5867e 0x176c2c988ad156f 0xe141df4ab98bbe))) (q (q (w 0x75c1754abb870e 0x1dbe258876e957b 0xede24a83b7092d 0x23ea55fc3130aa5) (w 0xff42324ac180aa 0x5d41ff84689587 0x6fc07b82f0958b 0x2b2627d856e958f)) (q (w 0x95a565c4190a5d 0x13cc51b4257869e 0x286e0258a1a959b 0x4ea567c5790a6d) (w 0x10e2568c2ef0096 0x210c21c4ad38a2e 0x145c4824ad588ce 0x95e2ba825695af))))) (q (q (q (q (w 0x4fa56cc57512e5 0x2640b74adb80ee 0x2b7e2bf853695bb 0x2752570c4b50a71) (w 0x2502513c32b144e 0x4f2571c2790806 0x2b960388181021e 0x2b9e27683ab0915)) (q (w 0x2ba6282893f08d5 0x2bae192834906f9 0x2bb609c8049027d 0x2bbe482851715a9) (w 0x1202578c57b10f9 0x23d42ab4af39446 0x2bd6436849091eb 0x11fa4efc9df0fcd))) (q (q (w 0x10ca26dc4db036e 0x149c296856508f6 0x11dc2b0447b85a2 0x2bde2bb8a3a88ef) (w 0x119428a83bd091d 0x18b433186490aaa 0x18e431e88051022 0xeb4228840d0fce)) (q (w 0x38403b8134877b 0x12ac238847c95f3 0x271257ec4cd15f7 0x97c5174aff874e) (w 0x45408b8628945f 0x2c0e07989a89603 0x28fe1598a3f0fe1 0x10f2582c57d1475)))) (q (q (q (w 0x29045074b07875a 0x7b2584c1e509f2 0xa3448a4b0b80a6 0x117c41b4b0d8636) (w 0x11c41db4b0f865e 0x3fc2ca4b118956 0x18841e4874101f6 0x2c56424848e9627)) (q (w 0x24e258bc3950859 0x3b44d44939961a 0x6141468378961b 0x2c6e12981ec9633) (w 0x24aa58ec6130789 0x59c0a94b1f8662 0x104c56a4b2182c2 0x204c2ab4b238896))) (q (q (w 0x204e22984cf1206 0x29ae18a8a6b06e5 0x2c960c9819505b9 0xb1a593c1010875) (w 0x1ec45c4b29854e 0x29862288a609173 0x482595c32f0ac5 0x27943924b2d82ee)) (q (w 0x1e5c25784bb0f1e 0xe1c24f83bf07fa 0x198c30c838b070a 0x2cc62758b10965f) (w 0xb5a599c897058d 0x8fc0de4b358366 0x2ce60c18138966f 0x2cee1c5838713c9)))))) (q (q (q (q (q (w 0x1582595c5751655 0x2cf62728545065a 0xb1a378c6f10c81 0x18241b94b3f8bde) (w 0x2d0e0c1837c9683 0x4d25a2c17102b5 0x1c925a3c18100fa 0xf842184b498972)) (q (w 0x5ec09f4b4b885e 0x2d3e21f8ace969b 0x2cea5a8c5790a69 0x2a841b64b3b894a) (w 0x2d4e57b87969543 0xa9c3134b558942 0x2d66255853296af 0x2d6e1c283871261))) (q (q (w 0x14d244ac8950749 0x135c23f4b5d8aee 0x238c1d2848096bf 0xe1c59789f496c3) (w 0x20e453049f58712 0x5dc21f86d09073 0x192453084690f06 0x10dc31c880510a2)) (q (w 0x1e7a597c389070e 0x11d429948399072 0x2d96034812496c7 0xde25b3c4b91311) (w 0x43c09a4b698692 0x2db620b842e96d7 0x1202121c24309d1 0x2ccc2114b6f88e2)))) (q (q (q (w 0x242618a89089667 0x14e25b8c24109d1 0x242c55d4b738966 0x22fc3024b758cca) (w 0x1e3c5ba8b3a96ef 0xff424f87570956 0x2cee29a8b490f16 0x2cea5a4c2750a09)) (q (w 0xff45974b758af2 0x2de618982c4965f 0x1d5c4fa8b2f0a71 0x1e7c3c58b750eda) (w 0x2aea3abcb3b0ae2 0xff43f384a1100e 0x1d5c3c3476d8712 0x1d5c5ae87968eaf))) (q (q (w 0x1d5e3ab8797096a 0x10144fac08b0159 0x151419a8a149577 0x1d5e3ab879a965f) (w 0x14a42408b3708f9 0x2cee0ef820c966f 0x2b425bac5390f35 0x4444f34ad18226)) (q (w 0x1be4218852d15a2 0x1e2a5bdc0e50eae 0x2df6318861916b6 0x1e7c5be8a610f15) (w 0x2dec3c185370ae2 0x12d425c89ff0f2e 0x2dd63cd8b75093e 0x1a325bdc1110ead))))) (q (q (q (q (w 0x1d5c3c986f91456 0x2df411f848096fb 0x2dec3cd84ab15f6 0x2fc09a4b7d88e2) (w 0x135c2b9855e96ff 0xe1c21b4b818a8a 0x2c1441c8b838712 0x21340df848e9073)) (q (w 0x1e5c5ad86131152 0x1e1c3c18b551072 0x1e3c3cd843f0f16 0xe1c5ba8b7b16fa) (w 0x14da41cc7570716 0x10fc29b4b758ae2 0x2df60ef82ee96f7 0x1aa25c2c0eb05a5))) (q (q (w 0x39409c4b878746 0x2e1c3cd843f02f6 0x2e1e41c87570df2 0x2d6c3cf8b050f2d) (w 0x1f9c3c74b8994c2 0x1e7c2b885350956 0x2d6c30a885114c2 0x1e0c1c48af70f2e)) (q (w 0x1e0a1c4c78b170e 0x18643c58b871712 0xe2431c863d10a2 0x127c29c43898f0e) (w 0x129c59d87248f07 0xd423f85090f2e 0x11c424f87570056 0xae412f822894c3)))) (q (q (q (w 0x77c0d782ef05e2 0x97e3ab87930df2 0x97c39284a716a5 0x1aa41d283e308fe) (w 0x2c44238853514c2 0xe2424f8b550f1e 0x2e1c41c87570df2 0x6cc06b82d284bf)) (q (w 0x97e12f879a8713 0x236a3c9c5c703a9 0x10ac24048398366 0x2986189836c8857) (w 0xb8240bc0cb102d 0x4c3234b539042 0x2d563d4800f0012 0x24dc463c35b118d))) (q (q (w 0xa441428229120e 0x3540708646850b 0xcf405888c896b7 0x232616e8ab505c2) (w 0x2e1e0d982b5059d 0x126a433c27b10cd 0xd40de449b89e6 0x11fc23e823b1713)) (q (w 0x135c437855f0a46 0x93c0e84b8b8afa 0x1b4a0e8c48b091e 0x3c416946d388e2) (w 0x2b9e2508ae6971b 0x2e3e06280cd0b29 0x19fa5c8c4510c59 0x1b7c004800f0026))))))) (q (q (q (q (q (q (w 0x2e5651589729727 0x2034080882105bd 0x9c1034b97900a 0x1a4416340278062) (w 0x222608788888d23 0x120a5ccc4410271 0x12b436944e789ce 0x41452a81a68da7)) (q (w 0x177c2ed85930b7e 0x8c611885568b7f 0xb125cdc26109f5 0x204444983170462) (w 0x2e762938a028463 0x9d4247865f125d 0x12d43848713075a 0x65c0c9849f0956))) (q (q (w 0x2e7e38085350cbf 0x1c4c5d0c4511585 0x215c2b885770e36 0x6545bc4ba38bf2) (w 0x17c40fc4b798322 0x1bbc373806b164a 0x24e41a689170d4e 0xdf413282550676)) (q (w 0x63c0c983090706 0x1b9a2f8c1910e1a 0x9e413a86a700fa 0x2e9605f8998922f) (w 0x1a9a5d3c4b90dcd 0x11ac373817900fa 0x17b42c4885703f2 0x1640c881930bd6)))) (q (q (q (w 0x1ec37d85fe9753 0x2cc428246fb80ea 0x175c1d686830e12 0x1b9c0fc8911094e) (w 0x2ea45bc86eb0df6 0x1c0437e83fd08a2 0x16448b8ba5087e 0x15e437981910326)) (q (w 0x1c6c2bb8713017e 0x129c4974ba58ae2 0xc243758b350dce 0x175c2f7837316f2) (w 0x114423586550c12 0x4d437e817107fa 0x4ec2bc86f3087e 0x1a9c0c381349753))) (q (q (w 0x1c6c5d28ba904f2 0x1bcc2bb85710e26 0x2e9638280bf0af2 0x17dc373858903f1) (w 0x1bbc2ff82e100f6 0x6540c981110216 0x12402c80f70322 0x245c2bb87129753)) (q (w 0x245e2bc86f31752 0x2d3421f8ba30df9 0x1c140ca819305c2 0x245c07b81110dde) (w 0x1b9a48bc0bf174a 0x2d42ff4b4d9072 0xd624a6c94d05a2 0x3b42ff4359836e))))) (q (q (q (q (w 0x4825d1c0b5022e 0x276c2474a87950e 0x2ea6255870893b7 0x8a405b830311d5) (w 0x6ec23881e50bfe 0xcec3848a3f05d6 0x181c0fe836d094a 0x4942db85b90b12)) (q (w 0x1c340c7819300da 0x1c140bb89510322 0x236c15982d10612 0x2e8c5a680f71746) (w 0xc0e1fe88c2816f 0x253405b83270de5 0x63c4df82b300a6 0x2dc37982b30e1a))) (q (q (w 0x25361ca8484816f 0x964386818f126d 0x63c1ac49bf816e 0xacc4df82cf0e1a) (w 0x2de05b87f104b2 0x65c0c983ad091d 0x22a44dfcba906b3 0x2dc52886c4947f)) (q (w 0x287621f8a1c816f 0x2d360c881930b55 0x1c224f1c1e513c5 0x9d44974ba386b2) (w 0x2eae29682d29753 0x14d25d6c10105c1 0x23bc21c4baf8972 0x17dc2c485aa91df)))) (q (q (q (w 0x6540c9810105c2 0x127c5d786e70322 0x16ae05b86ef0a6a 0x99419481830705) (w 0x1c4c2578ba29763 0x24bc5d886f304ea 0x1b9c2fb85890cc6 0x1b1429a849f175e)) (q (w 0xca45a14ba38b56 0x2c9419d8b9f0de6 0x1bbc5d786e71746 0x1c042d586c5016e) (w 0x2e7e27989728b57 0x1c5a5d1c8a906b1 0x15c438b45ab8b56 0x2ece5a686e69763))) (q (q (w 0x14122d5cbb10b55 0xff413a892f11a2 0x2ec61fe850491a3 0x14e25dac5cf125d) (w 0xf8c1d24bb78972 0xe04298813c9773 0x2c94170833b01ee 0x26fa592c1950326)) (q (w 0x2eee24f85f70cc6 0x11442e78851104d 0x2fc13286fd125e 0x20d409a8b25087e) (w 0x127c38285ab0e36 0x404362818301ee 0x1bbc0ca819305c2 0x17325dec701016e)))))) (q (q (q (q (q (w 0x1640fe8a3f947e 0x6440c98bbb177a 0x248a5ddc49f0e02 0xd641d686651216) (w 0x2eec32f86f2977b 0x2bca5d3cba70e02 0x108420f80bf072a 0x6540c98bac95e7)) (q (w 0x1a9c03e8374975b 0x11ac384817908e2 0x2eb436283fd06b2 0x192c29a85790de6) (w 0x18ac42885fb1152 0x11442068af30c6a 0x1c0405b86ef0e1a 0x1c142d5871b174e))) (q (q (w 0x288c1ba46a78366 0x49405f80590a6a 0x5dc2fc85b9165a 0x2e9c2d5870d175a) (w 0x1c0408087050366 0x1bca05bc0b70dde 0x1b1405b8af396a2 0x2e9c35386fd1312)) (q (w 0x2d4446886f28d4f 0x1c1435386e7174e 0x2ea45d185cc91a3 0x1b9c5d38b510de6) (w 0x1c22353c7010d4e 0x234427586a71622 0x1b1409886fa8d4f 0x2dc238853906ea)))) (q (q (q (w 0x128437387090a6a 0x1a9c2d5870d094e 0x2de5d38b510de6 0x2d722d5c5830a69) (w 0x2de05b8713174e 0x209a353c17b0269 0x2dc38b46fb88a2 0x3ac1938b34816f)) (q (w 0x2cd61ff846a91a3 0x11fc24083e31199 0x2da60c18b689747 0x27ba5d3c319170d) (w 0x2bac19289350692 0x1bcc5a78716864b 0x1bac44986fd16f2 0x5fc44149ef816e))) (q (q (w 0x64416285790612 0x65405b86eb1126 0x2dc5bc86ea9107 0x2bac44186f295d7) (w 0x99449748839126 0x220e44187169753 0x1b9c5d6c4b916a1 0x17dc2c48717169a)) (q (w 0x6540c9810105c2 0x2efe24f8b509777 0x220c3778bbb0e2e 0x27bc3628aeb0de6) (w 0x168c2e648839126 0x1ec0d6821093df 0x75c43385ff0452 0xbc415d82b903ba))))) (q (q (q (q (w 0xd3c386818f05da 0x19844df89888bff 0x26fe37e87171106 0x1c24575c4af16b9) (w 0x1c5c441866106b2 0x1bcc0bb84689777 0x1c141fe85791783 0x26fc362864b0a6a)) (q (w 0x220c38b8bbb0e26 0x1c242598bb29777 0x26fc3628bbb06b2 0x1c5c44186610b9e) (w 0x26fc24f8b5c937f 0x2efc5e04bb38e2e 0x1c145d9871307fa 0x26fc38b88830c96))) (q (q (w 0x220c4c486c49107 0x1bf438b89bf093e 0x163c5d285349107 0x1c1405b86eb08a2) (w 0x64c18982e101ee 0x220c05b86eb032a 0x13cc1db419395e6 0x175c5d48b24937f)) (q (w 0x2ef433380590312 0x197c38486f306b2 0x1c1425c86e70956 0x64c24f84b50e26) (w 0x6242f841938e2e 0xb145bc89170de6 0x1bac0c881950592 0x64c2f98893016e)))) (q (q (q (w 0x65416541938e2e 0xb2e05b86eb0322 0x17c60c981110ddd 0x1c5c2f884b90bfd) (w 0xdf22f8c1930dde 0x2d4438b45ff944e 0x14f41a785fe944f 0x2ed22ffc70d031e)) (q (w 0x27c413285ff0c4e 0x65c386818f032a 0x64c377840d0af2 0x289c24f85f10dce) (w 0x63e44181830e2e 0x14d425c865f0dcd 0x64e38b818f0de6 0x1c1422889170595))) (q (q (w 0x1bcc05b86eb0626 0x1c5c0c98883031e 0x10842288704831f 0x32c20685ed1142) (w 0x1bac4a980b70dd6 0x220c0c786c5016e 0x64e2f782c4831f 0xd64332863f086d)) (q (w 0x10342558709075a 0x1c5c29a849f0e2e 0x63c38d87170ae2 0xb2e2148afa832f) (w 0x1c6a1acc5250865 0x12e4214c18f114a 0x24bc42f85ce8a4b 0x245c29286e704ea))))))))) (q (q (q (q (q (q (q (q (w 0x2b7c29b87130de6 0x6440ca843f15c2 0x65c37e80b70dd6 0x10a424f818f0e36) (w 0x1b9c51f8b4c816f 0x1b14214849f0a4a 0x6341c040b7816e 0x64627b831c831f)) (q (w 0x2832055c27d0155 0x2dc38b41958572 0x65e25789be816f 0x157a05bc0b70e01) (w 0xd41d2442988c2 0x97e12f86d08a4b 0x187a2f8c38b0c49 0xe2c31145ff8716))) (q (q (w 0xe2e1c5846e8c3f 0x2cf2121c3eb0485 0x15cc5cf446f8aea 0x189614c8a6e8c47) (w 0x281232fc573165d 0x12f426a46658a8a 0xc962bd832489ab 0xa8a362c2711275)) (q (w 0xe22150c2a10432 0x15c433242a3856e 0x19961af8b088713 0x2a52368c4b51715) (w 0xf940ab46e782ee 0x269420f43e587c2 0xfc402f878d171e 0x3341df83c307ee)))) (q (q (q (w 0x113c1e446eb816e 0x273420f46ef8892 0x108444b82cc8de7 0x157c2b084470612) (w 0x1c060e382e08dfb 0x2552382c101139d 0x20145a947098976 0x3ec21d470d901a)) (q (w 0x1c5e1d68713882a 0x1c6e090881b0fe9 0x122a3c6c4b90411 0x404091448b875a) (w 0x217e07d84389037 0x220e03a81dd0419 0xb8244bc3ad0875 0x13c248bc103055e))) (q (q (w 0x16a4067492f849e 0x2402067c0b70b0e 0x8ac0d4493b8752 0x25562de81a892a7) (w 0x1a2a4d2c0e715b5 0x27224dfc10f0216 0x1fd24e4c49d098e 0x210e22884651086)) (q (w 0x2816124824f0a09 0xb7c16e80410211 0x289e272855e8213 0x221a349c0b70d25) (w 0x2dc2c34887816e 0xe05b80028b0f 0x16522c5c0b70b15 0x2dc2c64595816e))))) (q (q (q (q (w 0x164e05b85928b1b 0x17822efc0b70bbd 0x2dc2ed45e1816e 0x164605b85908bb7) (w 0x1d0210bc0b7042d 0x2dc4384741816e 0x99e05b826690e3 0x29d2069c0b701a5)) (q (w 0x2dc17b4a3f816e 0x22b605b88ac85ef 0x2c4a537c0b71571 0x2dc4644a75816e) (w 0x1a4605b86909193 0x16fa54ac0b7171d 0x10fc36b40b7816e 0x3543ce45bf8f76))) (q (q (w 0x1d40ee820e9573 0x1b8421f87aa841f 0x354070879c95b7 0x164c2e481d295e7) (w 0x17762ee86449613 0x123a322c5930bbd 0x16fc3d14b138762 0x2c961ff86c28b7f)) (q (w 0x151c17781d70451 0x164c2e04b2f8a4e 0x11244294b3d834e 0x2d36080871a90a7) (w 0x4c004800f0d15 0x16541e44b538f86 0x2e2e2308b9296f3 0xdb41b9833d04cd)))) (q (q (q (w 0xfc41d483be971f 0xb8428e848c973f 0x56a5d2c5fb1152 0x2b620acc15902ba) (w 0x149c2af415d8322 0x1fb60cd87ec8323 0x115e2ec864308ad 0xb14163801f1679)) (q (w 0x6e60dc84848c87 0xd0a083c58b020d 0x2c40674343842e 0xbb40eb88f0819f) (w 0x39c4d448f185e2 0x2ea61cb8b78967b 0xb7a4fcc1bf13f1 0x11fa5d9c2a70202))) (q (q (w 0x13141e6847d0a4a 0x6fc24e45258992 0x2eee4868200976b 0x125a026c04d11f5) (w 0x12b423f4bbd8952 0x2f0609e86de977f 0x18825e1c0e30dbd 0x23ec24e45ff8bfe)) (q (w 0x2f1e0e388e4978b 0x48a5e4c1a113ad 0x13444384bcb8196 0x2f3e2bc856e979b) (w 0x2c2e1758b0b05d9 0x1f6a424c8490fcd 0x132c2638355179e 0x2f4e1d683be97a3)))))) (q (q (q (q (q (w 0x12e423e83950f6e 0x1c325eac4c9098a 0xcc1d24bd78202 0xb8428f8b2697b3) (w 0x1314265855e97b7 0x11fc5c4847c97bb 0x1324262821f1713 0x2f8620a862697bf)) (q (w 0x10e25f1c0e10269 0x14c4f44be58206 0x132426383b693d3 0x89410f829b0952) (w 0x23a25f3c4ad17a2 0xeda474c4c9098a 0x2f9e26484c717ce 0xc4c5f4c8e90e99))) (q (q (w 0x1dec45287df17d7 0x12845ea4bed97a2 0xdcc30288bf07fa 0x262436f817717da) (w 0x1dec5f387cd04ca 0x2f4429a85770fae 0x1dec48c8be897db 0x2fb43d4845117a2)) (q (w 0x2fa63ed88a50fbe 0x19543048beb06e5 0x2f443bd826508d6 0x2e43ca4beb88a2) (w 0x2fc09a81550222 0x1d3419c83130b1e 0xff45f5817111d2 0x11445f486df00fa)))) (q (q (q (w 0xa7c5f687a908c6 0x87c29a85770fae 0x1dec1e68227044a 0x1f6c45287df17a2) (w 0x2f743ef42278f86 0x2f7607182d28f2b 0x277a48cc4511231 0x2fa63db89df875a)) (q (w 0x28261da81051411 0x1e5622384510f29 0x12943b281c717d1 0x22a44028be70f9a) (w 0x15bc232864906c2 0x1ea43ca84c70996 0x15dc28783ef135a 0x223a3cac4c7098a))) (q (q (w 0xfbc3ca86df02ee 0x15dc2b7850f0676 0x1ccc14d87c30fb6 0x131c265821f044e) (w 0x1dec13284c5044a 0x5dc1b8422797a2 0x5142b6816e8a1f 0x25c08780a7026a)) (q (w 0x14fc2268550828b 0x15b653382dc8aa3 0x1f6c25c84b50535 0x89c5e88225043e) (w 0x5c40bb8bc0843f 0xa6e0368200844f 0x1e5640288a913bd 0x21c233ac5e10ce9))))) (q (q (q (q (w 0x5dc5e149ad89de 0x2f06161837294cf 0x2f0e26484c508fd 0x131c2658355179d) (w 0x14964c4852497a3 0xeb40368bbb14e1 0x149436f87b707fa 0x128c5a8877b04ea)) (q (w 0x23a45e187330342 0x132426383b70f9a 0x14d43e185770fae 0x1874152819291d3) (w 0x109c5ea81a10a5e 0x128423e8bdf1786 0xc4c48c87a907fa 0x131426588e90e9a))) (q (q (w 0x22943ef8b510ef6 0xedc3e685250dbe 0x1f5c3e184c9098e 0x64e29c85350aee) (w 0xede0e885930b91 0x122a292c1a10599 0x1f5a474c7e70a36 0x10c23ebc193096a)) (q (w 0x12e43994bbb81ca 0x2a441b947338326 0x175c0d082009523 0x11a41ca86550906) (w 0x132626484c51506 0xff413a8193093e 0x5dc399806d0fae 0x2a25e1cbd10ef6)))) (q (q (q (w 0x218c2af816d029e 0x131c265857112e6 0xdba0b6c21f098a 0x25cc431833b0612) (w 0x9d426284c70ae2 0xff45e8877b0e66 0x61c457421f8fae 0x15bc35e874d0a62)) (q (w 0xcec02c806b0626 0x132c44784c906e6 0x9d40c9849f098e 0x1f7c5e186df0e66) (w 0x11a432a8609043e 0x1f5c5e8877b07fa 0x202c4d08910843f 0x299c5288765038e))) (q (q (w 0x89a1b7c3ad02e2 0x3dc02c87a9087e 0x71c4058911077a 0xdbc3a68313075a) (w 0x64c25587cd0f6e 0x1f7c3998bc30dbe 0x5c40bc86bd02da 0x13f41e68407043e)) (q (w 0x5b65e8877b0fae 0x213429889e903d9 0x132c1b081110ade 0x7c40c98225098e) (w 0x5b43b242258e66 0x1b7c10f8171044a 0x1f0c0c984ab1786 0x64e0608a6e82db))))))) (q (q (q (q (q (q (w 0x48210fc309058d 0x3045bc422581f2 0xdbe15482c4844f 0x19a21e6c021147d) (w 0x221c24744c58b22 0xaec08a8986898f 0x1b41e344c9882e 0x176c0e2858c8997)) (q (w 0x1af613a836a8cd3 0x119c234844b07f5 0x3ec07f85948dbf 0x150418785528e67) (w 0xc54138836a8e9b 0x1dee1fd84688ecb 0x8be282822f0a01 0xe023d4c17714c1))) (q (q (w 0xf45ed47b7869a 0x20e201fc101007e 0x3bc4c147c3817e 0x1f5e03888888f9b) (w 0x2e623efc33f016d 0x1454246483981c6 0x223e03583c49113 0x2f8a457c1c70f29)) (q (w 0x944282498780f6 0x2986082858c93d3 0xb12504c1cf1411 0x17bc1b588e503e6) (w 0x16ba0f9c6090bf6 0xe92001c1090006 0xaec4c241098056 0x299e1cc84248b5f)))) (q (q (q (w 0x1632537c2330a0d 0x5b43ed4bc3819a 0x16c07f812282db 0x2f4608285948fb7) (w 0x7f4100824903a9 0x154e2a085528493 0x1f52109c21303a9 0x9d40ff4bd58a02)) (q (w 0x150e2a1868497b7 0x254e0fe895303fd 0x2f7e21d83bb0245 0x108a5f1c14302dd) (w 0x1de25efc40d17be 0x2f9e25e84c3157e 0x25ca158c5930561 0x22725f4c4f906c6))) (q (q (w 0xc342a9489d81c6 0xe641d48b788aa7 0x1e4e3c985da97d7 0x802595c5451655) (w 0x1a125f6c019003e 0xb325f7c4c30982 0x41a5f8c1a30622 0x97c067410784be)) (q (w 0x7fc1278502819f 0x13cc521424f84d2 0x17fa5f9c4a91487 0x150a2ffc3a9075a) (w 0x150e1d485ff0bc6 0x17fe13782690bb5 0x2fd622a844d0c41 0x41a1b7c30f06dd))))) (q (q (q (q (w 0x172c0ea41078162 0x7561d483ad0792 0x1a122e5c5ff03f5 0x294a17dc2dd05f6) (w 0x135c43783090a4a 0xe5c1d78bea8a4b 0x6740cd82ea8d0b 0x2fe602c81fe97ef)) (q (w 0x15ba5fdc1030875 0x13cc5de4bfd89e6 0x71c2484bbd88e2 0x3006254847c97ff) (w 0x141a601c4e50379 0x11c46004c0584ea 0xd260b683489803 0x1a32114c16d0451))) (q (q (w 0x5b445e468d82da 0x24560b68914917b 0x239a1bac16d06e9 0x5b449b48e782da) (w 0x232e0b688ca926f 0x275249ac16d1269 0x5b44f849d582da 0x27de0b689f693e3)) (q (w 0x28aa182c16d0609 0x5b418e4a2b82da 0xcce0b68332863b 0x1c4251ac16d1469) (w 0x5b4004471182da 0x1e160b687848013 0xa322b3c16d0acd 0x5b4007428d82da)))) (q (q (q (w 0x4e0b68012801f 0x2a2a51bc16d146d 0x5b45574a8b82da 0xdde0b68376955f) (w 0xc92147c16d051d 0x5b4566432582da 0x95e0b68256959b 0x2c6247bc16d11ed)) (q (w 0x5b449c4b1982da 0x2e560b68b949273 0xa12433c16d10cd 0x5b45b4428582da) (w 0x23c60b688f096d3 0x5723f6c16d0fd9 0x5b4597415d82da 0xbee15682fa82db))) (q (q (w 0x1a22597c10b0cad 0xcfc2ef4c078012 0x302e507865c9813 0x303600480130cb9) (w 0x19c2607c0130cad 0x30460048013001e 0x652609c34906f9 0x9ec1438867120e)) (q (w 0x30560bf835514b6 0x301e009800f180d 0x305e1c182870691 0x302a60cc2310c85) (w 0x674003800d0336 0xd844784c0b8022 0xde260dc11111e3 0x307e1a48c1d90ce)))))) (q (q (q (q (q (w 0x308600480130c51 0xe0c1be834510cd 0x30961b182289847 0xda0e8c04303a1) (w 0xc4c2ab4c27810a 0x30ae28c82c49853 0x303a5b7c4ad16dd 0x177a607c009001e)) (q (w 0x1d1a616c30b0622 0x1552617c6d90196 0xda42834c2b9856 0x12dc26b848486d3) (w 0x30ce1d7843a9863 0x30d60ce819905a5 0x30de37080cb0e9d 0x30ca61cc36311cd))) (q (q (w 0x239c4204c33820a 0x30f60d9891e9877 0x2af25b7c1b316dd 0xacc19888911456) (w 0x3dc42748918dea 0x30fe22088b8957b 0x1c9a052c0990149 0x21fa620c3a70da6)) (q (w 0x384345487f8226 0x50c1144c4381aa 0x239c0ad81550112 0x311e2de81a6988b) (w 0x20e260ec1431839 0x6ac48f483982f6 0x312604c8864923f 0x213429381df1591)))) (q (q (q (w 0x2172564c361109e 0x2df242ec0f711da 0xcfc4724c4b8576 0x1442472c4f1125e) (w 0x313625884f30516 0x3032610c00f1841 0xd141144c0d801e 0x313e2778504868b)) (q (w 0x55460fc143183d 0xfa4149809498a3 0xd24628815106f2 0x1d45b543e9983e) (w 0x2d0e60b8b4296d7 0x2ea21a2c34b0689 0x3242ca4ba98732 0x2fc3534c178186))) (q (q (w 0x30764ea8c1c8d4f 0x314066858d17e9 0xc1260fc423083e 0x21fc441820f06ae) (w 0x314e0bd8b9898a3 0x308c4f8827b13a9 0x1bb262ac1891847 0x1e7262bc19911b6)) (q (w 0x1e3262cc117022a 0x2340a88c5b846e 0xbac51581650fee 0x23608b81150d12) (w 0x12cc0b2c8fb0931 0x31762218bb68fef 0x317e2428243006d 0x141262ec41b18b9))))) (q (q (q (q (w 0x8dc515493f927e 0x2312630c2eb040e 0x1ab402c81791882 0x31060bd8b47026a) (w 0x3102359c6b31469 0x2eba490cb471242 0x4444904c418ae2 0x1d4462e8747017e)) (q (w 0x110c56f47c38f86 0xb4419388909243 0x3172448c0bf0566 0x1cf42bc8c230312) (w 0x1f0c448875115bf 0x247a3e1c0bf18ae 0xbac1ae8a2b126e 0x30f4159893703ae))) (q (q (w 0x22441b08bf69123 0x1bb40af808c9123 0x316a046c2e705d2 0x2343a8415f8476) (w 0x310419c408d9122 0x1d4417582b902be 0x273c228874682bf 0xba60eb88e70ea6)) (q (w 0x1bb43e1808d02be 0x23607b83651122 0x3184013812901e9 0xb9c515823b046e) (w 0x2d4376841b02be 0x1bb43e1808d05d2 0x23607b83651122 0x1d4c05ac5711081)))) (q (q (q (w 0x273c223874708a2 0x3dc44887510f86 0x3d6426808d811a 0x123c28a846d10c1) (w 0x1144210862b1152 0x14d43a385710ea6 0x103439384b9035e 0x77c47887490ea2)) (q (w 0x1f0c04680f5037e 0x2b7a046c8910dda 0x22443a8808d0dda 0x3d62598534811b) (w 0x1e72094c1af12bd 0xfa20afc10b021e 0xb9e19387f310f6 0x231a174c4f5092d))) (q (q (w 0x2cd219cc229120e 0x2c5459343e982f2 0xa1c13d83388f87 0xc9c1aa817f06f2) (w 0x21ee0ba86c090c3 0x2b5405f817105cd 0xb9e38c840d139e 0x20e40bd8c3f02bd)) (q (w 0x5dc56a48918836 0x114420688910dc6 0x40441c86e29123 0x106c3e3889101ee) (w 0x218241cc08d0ed2 0x20e641c877f0e32 0x6cc430c3351401 0xb5c05f8b4c9123)))))))) (q (q (q (q (q (q (q (w 0x1b8c3f28177066a 0x81c03986c0918f 0x8a43ce81d9158a 0x19242b284e50fe6) (w 0x1fd41738805088e 0x2e9c38c88670dc6 0xca416782b70a4e 0x2244463877f0366)) (q (w 0x1f940d987690f8e 0xca64af822885cf 0xb9c08088910dc5 0x2343b488390fca) (w 0x2e1c5108328811b 0x83410882530666 0xca6085865c85cf 0x120423f83e309d1))) (q (q (w 0x20e625c8af70fe7 0x20e2448cb911251 0x38c16b8a230662 0x247e0bc88c2918f) (w 0x231e04681b3118d 0x24a6071893705ad 0x1a0a500c40d0fcd 0x229c1734adf8c12)) (q (w 0xe4c5b042e78366 0xa8c173807b00ea 0x23420d84b90366 0xcc5dc48c7918e) (w 0x232019c48108fe 0x492046c8c718ba 0xecc4bf403f807e 0x15e43bb43f587ea)))) (q (q (q (w 0x2c562678bcc918f 0x1192593c10b0d11 0x2d864288b358c96 0xff4228840d083e) (w 0x114439386a2970f 0x2fc1848b448d47 0x215c413855708d6 0x19e434088511022)) (q (w 0x133412183e70a02 0x11c457d84eb1196 0x2e1c1ca86a31622 0x114457b874f07fa) (w 0x1d4425c87530e8e 0x2b7c1b843e7811a 0xf9c62087508d47 0x9ac1b8408d811a))) (q (q (w 0x30cc1d789e087cf 0x2b7e1d288ca93c3 0x2b3a5a2c6190789 0x43c5974b878886) (w 0x2e9e39983c8965f 0x13fc60f803d13b9 0x10741df83c307e6 0xeb41898abf0aaa)) (q (w 0x186431c881110a2 0xf620688970c7a 0x82a4eecae71751 0xb1a5dcc1af11c2) (w 0x2b9c60f48219042 0x14540e788510cc6 0xf44b386390c7a 0xa9c20683ad112e))))) (q (q (q (q (w 0x73c33189dc95cf 0x259c31e85150a7e 0xeb444b803d15ce 0xf606282a7081a) (w 0x1fd24eec8931831 0x2b9e16385e5100a 0x22842118beb1201 0x29b43ef4bcd900a)) (q (w 0x204411882df058a 0x190431c85fb0bde 0x184a3efc2a70626 0xea41df8beb8c6e) (w 0x2a5420e83c907e6 0x2f342f64c1f811a 0x113460f82c70bca 0xa9c189840d08aa))) (q (q (w 0x17bc60c4bcd811a 0x2f7a60cc6410c72 0x17b440285b91142 0x2f7e40188a18bca) (w 0x11c460fc1df0fed 0x2f7a611c6d300aa 0xca25efc0cb0202 0xeb43e84329821e)) (q (w 0x1f7c21d83a71486 0x1da42c780c5019a 0x1e6c20680f70222 0x246437184510626) (w 0x106c6294a43896e 0x1b8c521858f017e 0x1f1c48c831308a2 0xd9404687e50b0a)))) (q (q (q (w 0xbc42b588149487 0x230a5bec1df16fa 0x5e45714c3f80b2 0x5e413c865095c7) (w 0x2df62598b7c8ca3 0x1641d481791189 0x4d43778b250d86 0x23405f8a95168e)) (q (w 0x4442214c578f3e 0x316e25c85390836 0x261a62ec807077d 0x1ec4664c6182f6) (w 0x120423f838d07c6 0x213c441852b0576 0x2bdc45888f1035e 0xb645218c5b0972))) (q (q (w 0x12e429c841b0886 0x8e410848839486 0x11c40da847f1072 0x43c08587bf0d16) (w 0x14e40968ae7007a 0x3dc15383130972 0x22841634839811a 0x1f1441c8c2f0db2)) (q (w 0x290c16080f70aee 0x1d7c15387570626 0x277241cc08d1106 0x184c4028c33179a) (w 0x16420083c50c2a 0x2d1c09a80af0d72 0x261c2068c430d16 0xa9c0f8831302f6)))))) (q (q (q (q (q (w 0x40c5e648b1811a 0x1d4353858f15ce 0x23418982a70072 0xe541018480919b) (w 0x100437984710fee 0x1ae402c8bcd0f7e 0x4d405783af075a 0x310c34588b1168e)) (q (w 0x1f140bd8987119a 0x80e25c840d0aee 0x1b6416381011141 0xa9c41c8203185e) (w 0xc4c52182c10ebe 0x80e4418757011a 0x834129c25303dd 0xf44f548398422))) (q (q (w 0x6d419486590ce2 0x234087810b1072 0x232a458c0f70eae 0x43c0858a770796) (w 0x23362388ba3036a 0x14e409688a71162 0x220c52184b90aee 0x1fd2453c20308a2)) (q (w 0x31406687df8fbe 0xc4c45386cd0b1e 0x246422888830eae 0x229e07b808d0406) (w 0x2fc30c899b0269 0x103444b89eb0c7a 0x247c35748b1875a 0x2fc0838b470076)))) (q (q (q (w 0x18ac40284369337 0x5ec458899b104e 0xe6448c8451081a 0x23418983ad1122) (w 0x15a62b48b109123 0x1d9c1fe88910ec2 0xff432848918aee 0x4d2328c7cf0d76)) (q (w 0x5ec1ff8179187e 0x306450048b18d7e 0xeb4458803d020a 0x2d1c06282a703e2) (w 0x234189858f017e 0x2fc5a3865108a2 0x114404683130b1e 0x4144ee8b34807b))) (q (q (w 0x22442b4803c8ca3 0x210a01ec7570aee 0x31415381f10ca2 0x23422883130b1e) (w 0x1b342bb86e107fa 0x80c48c88a7007a 0x290c04688830eae 0x45408b8656807b)) (q (w 0x8340da8b2e8407 0x3dc1d68967037e 0x194446687d28ca3 0x10342bb8539025a) (w 0x1946153871d0972 0x4d462b805913c1 0x10340bd80bf083a 0xd9c1fa88709087))))) (q (q (q (q (w 0xb7c163833d0622 0x19040e685fb0bde 0xeb4153889712ce 0xfd64028a00839b) (w 0xe6405b48918bca 0x17ec4288ab50846 0xc2c50086410c72 0xb1c16481030622)) (q (w 0x113c2248843039a 0x224404682a7081a 0x247c36141cd8f3e 0x210e09a8b4700b2) (w 0x210a1fac3f50c55 0x10340bd81cd133a 0x7361fe83f5075a 0x251a1fac5691485))) (q (q (w 0x19441fa87d3039a 0xf43e488830ed6 0x150a0e6c08d1486 0x25a42d8833d089e) (w 0x205c4b28853101e 0x1b9406581770202 0x220c3b582a7039a 0x103401e87c90f3e)) (q (w 0x15e43ba403d811a 0x1f420e6c03d0f8e 0x30521fac9eb0da6 0xfd22a1c7190612) (w 0x18ac402843b074e 0x44437180cb0842 0x3dc3f28451081a 0x194645c815e87eb)))) (q (q (q (w 0x1b4e20d84410306 0x203e01e877f0dc6 0xb8440bc24d05ed 0xc5c2fd88439766) (w 0x32c210858f0c6a 0xfd43b482a7101e 0x3dc3f28451081a 0xfd601e808d039a)) (q (w 0x2b0a2a1c5430b1d 0x2fc21088510c96 0x103420d81831732 0x15ec3f087e508a2) (w 0x1dfc0e683f50dc6 0x32c4e743f5807a 0x7341fa87e508a2 0x150c3b4480f811a))) (q (q (w 0x1144065880f0202 0x2340e683f50fca 0x134a1fac03d0efe 0x15a43bb44c5898a) (w 0xff42cf87e68a87 0x114420685430b3f 0x1e040e685770efa 0xfd42bc803d07ea)) (q (w 0x736070815e807b 0x5c2c780c50fbd 0x3dc088815f0ed2 0x114404683130f36) (w 0x23c410c8ac887eb 0x163c05f8c528a87 0x234189841b07ea 0x1dfc3e384510dc6))))))) (q (q (q (q (q (q (w 0xd7417943f58fca 0xfd448c87c68fbf 0xfd63f2808d0efe 0x203e14a87191229) (w 0xc6e433831b1685 0x2fc441cb610841 0xff4228840d1672 0x106c3e384410da6)) (q (w 0xfd440787e10dc6 0xc6a369c03d0fca 0x200a18dc87d0306 0x295c407c7690612) (w 0x17bc0bf82950f6e 0x103406584210c6a 0xf404687c708a2 0x224636983f50fca))) (q (q (w 0x6143db880f06fd 0x18cc36083550526 0x18d442885ef0c96 0x1f843e384510842) (w 0xfd436980cb1122 0x1f9401e808d081a 0x1b4e08b8c1e87eb 0xf61fa803d175d)) (q (w 0x2de21fac317102d 0x1e423dbc3b50766 0x1d455c480f92b6 0x22e40af813d1732) (w 0x1b8c20d844102f6 0x354628879c9123 0x4440bd8b99130e 0x9e41b848a78836)))) (q (q (q (w 0x16841b548b182f2 0xb1c1b384688b43 0x17ec2f7864905be 0xa9c3fa8641100a) (w 0x233633e85069173 0x247e144827d0451 0x22c2378c6f10fe9 0x22c6201817910b6)) (q (w 0x219c60e816d12e1 0x5fc1bc889f050e 0x5dc38d416d869a 0x1c6e2a588470196) (w 0x227e428864b11e5 0x1ccc21b83fb0d2d 0x10da1fdc01d0776 0x49c2d888050d0a))) (q (q (w 0x3ec3cd840d07f6 0x15cc3f0889f0846 0x1034065817710a6 0xcbc0b643fb8e36) (w 0x4043b483fb0efe 0x22443e3871b01ee 0x5b638c803d011a 0xfee0e783b512cd)) (q (w 0x1a5e19e833f0c89 0x289a38dc33d1811 0x138c34c48538a8a 0x227e2a2855f1123) (w 0x5b60b6803d1512 0xd9c32085ef1005 0x32c5a687f50de2 0x23fa1b3c101054e))))) (q (q (q (q (w 0x15c40b646f18676 0xffc1e2403d807a 0x23fe25c820e9007 0x16545cf86ef08c9) (w 0x214400d86190c96 0x108c44d880f0c62 0x22e40818105081a 0x4442a1463187fa)) (q (w 0x1bbe47385628a87 0x158a01ec03d175d 0x2ab4407c8e71716 0x2b2a44dc6c70a8a) (w 0x203a05cc0b90282 0x284a407c6c70a8a 0x4141fd495b88c2 0xdf412a856687f7))) (q (q (w 0x274c3df4567922a 0x7141d7896692cb 0x233626688cc838b 0x20da4b4c46f0691) (w 0x28da4b8c32f1716 0x624609450b8a16 0x2b2a4c3c46f065e 0xdf41a48011033a)) (q (w 0x11bc23985450312 0x106c197853510c6 0x203417d446f92e2 0x15144ad856285f7) (w 0x12440fb850288e7 0x1864331867d1246 0x157c1fe863d099a 0x13dc4ad877d0fce)))) (q (q (q (w 0xeb42a2856f09d6 0x1dd45f4877706c6 0x1c8c206847311ce 0x7de23786f5007a) (w 0xb5c168852708ed 0x2ffa239c0e308df 0x15142b784eb1092 0x23ec0f54477875a)) (q (w 0x266e33e8bb092e3 0x7de2a5883d03ed 0x14da033c17500cd 0x7dc08c841b0886) (w 0x7d409141f78afe 0x23bc32088690b76 0x40415387f51142 0x271229bc0cb081a))) (q (q (w 0x2ea2434c3a7037e 0x18bc5854385870a 0x138c2af48a185d6 0x138c4ad855e933b) (w 0x152c41e85451426 0xccc49541f783ee 0x15fc38789869257 0x24824adc1f70ef2)) (q (w 0x7dc3bc895b0836 0x256e12e84fa83ef 0x1dda4c3c4df0691 0x20f429a49cf8942) (w 0x7de0fb849f0a96 0x261e311898710c5 0x12020e2c1050389 0x2b624eec47d1806)))))) (q (q (q (q (q (w 0x25a64b4831d09f2 0x2fda4f0c4f9092d 0x25241664a01869a 0x28de25087d0944f) (w 0x1f82521c32f1415 0x211c5214ab98942 0x3132521c1f70a96 0x1fb44f04ac989be)) (q (w 0x290c3bf47ed8452 0x8dc28841f783ee 0x24c34c49e189be 0x654114409382b6) (w 0x1bf4065889a9487 0x2e522aec40d0aba 0x15742af46fd89ee 0x239c19b86fc8abb))) (q (q (w 0x218c26e86988dfb 0xaa426344dd8ae6 0x131e163851d0556 0x309244dc14110c9) (w 0xd444a4acb86b6 0x2e2423e847f0476 0xd626b84a908e2 0x1b0211dc4d710c5)) (q (w 0x11940bc83ef1552 0x111c0a5814f10aa 0x1b8c08881368297 0x6f405f80cb0052) (w 0x135c3a88a530a4a 0x214437587a0829f 0x1bae31e86190c72 0x53c065817b0dc5)))) (q (q (q (w 0x52c37583950a4a 0x17bc324833711ce 0x10343f38641100a 0x7dc38c879b0fb2) (w 0xeb425284410f8e 0xd411d83090fa2 0x2c143a887370836 0x227c0a681388297)) (q (w 0x259c37180f702f6 0x1da41538bdf038e 0xeb411d83090296 0x1cdc20680350fa2) (w 0x2c1420d84410ea2 0x13ec4b940358ae6 0x536088813c8297 0x2134255895b12e5))) (q (q (w 0x53e088853506c2 0x15942728a2b1485 0x10a627184288477 0x301a292c1771699) (w 0x5dc1b983090712 0x16e02d81248dd7 0x131a3d0c4ab1149 0x111c1cc85630612)) (q (w 0x198c5f888270846 0x18e431e85ef10a2 0x12941d687e70c82 0x1e5c2a287a10f9e) (w 0x131e20681f70faa 0x218e0bb806d1535 0x111c31e88cd0abd 0x151436d859f0fce))))) (q (q (q (q (w 0x22561fe844316b2 0x158c3b083091651 0x1f9c2238545029e 0x17bc4288805104e) (w 0x103434186790cee 0x13542f78bf0913f 0x13b422784490c82 0x10342a5859f0fce)) (q (w 0x7dc1fe886304be 0x2a4c61c897289ab 0x133427584d50e16 0x274c44f85070a0a) (w 0xff413a8863112a 0x103420d84c7094e 0xcec5e344c783ee 0x1d9a44ac4a508ee))) (q (q (w 0x19042fd8895029e 0x30dc3d087cf0fce 0x2fa4473414f881a 0x1f9c20e8c5c912b) (w 0xff4206859f075a 0x15142148c10913f 0x53c25389d3113e 0x5dc4ac414f898e)) (q (w 0x225644a8562898f 0x1514466c4291841 0x10a45a9414f829e 0x30120a7c14f0a8a) (w 0x7943ef4959899a 0x2ec426a85068fbf 0x10343f3863d0cfa 0xff40fb8275094e)))) (q (q (q (w 0x8a415c89b689ab 0x15c40a74a439456 0x19f44ac8832829f 0x10dc2cf863d088e) (w 0x1d2439383fd094e 0x7dc3a787a10a96 0x53c38f8747081a 0x24343c8414f806a)) (q (w 0x278a3c8c01917da 0x13b44d6490d89f2 0x216e42d8372935b 0x68c16249e382f2) (w 0x1514448856494a7 0x7340aa48919512 0x53c184889082ab 0x218e1fe8862839b))) (q (q (w 0x1459981bd13ad 0x2b0417988fb054a 0x7944b9849d0ab2 0xcdc4738a2b09f2) (w 0x1d4423887191122 0x23924ebc14f081a 0x40c2c5866f1276 0x18c40e288b90732)) (q (w 0xa9c1fe84a7081a 0x2034402867d1762 0xa9c16385e50bd6 0x1e6c3ec89d70ed2) (w 0x129c0fb82750ea2 0x53c01a87e10e6e 0x53c3e381cd090e 0x1f4426a87e0839b)))))))))) (q (q (q (q (q (w 0x1cdc01a81cd0f8e 0x10620e6c14f0ea2 0xae447583070176 0xc1e02f81fe8177) (w 0x2e40af802502a1 0x11040bd8139027e 0x1b8c05f841b08e2 0x15143a881cd0196)) (q (w 0x1c43ce4419829e 0x98c0c382a089ab 0x1342208051026e 0x7944e48ac111f6) (w 0xc8c4738a2b09f2 0x106c2388891066e 0x2fc0fb871906ca 0x2c82026c0cb0dc6))) (q (q (w 0x4fc2ad815f004a 0x11040bd8be90272 0x106438c88e70836 0x13406586e3017e) (w 0x53c01a8751039a 0x1f1c253889e804b 0xd401287d10fc2 0x960a781cd0e6e)) (q (w 0xd604d82611789 0x2cf2026c0e516b5 0x44419440518566 0x98649b83388137) (w 0x22f2150c5730df9 0xe1c3424329986a 0x106625e8b148673 0x26b22adc3870f6d)))) (q (q (q (w 0x96c01a4631897e 0x5160be8144806b 0x11ea0eac3af03a9 0xcd407882d708be) (w 0x516038814484b7 0x8ea0eac38703a9 0x1b440d423b91ce 0x28c41b08b0a870f)) (q (w 0x53c23dc2b30ae2 0x14940fb466f8f42 0x151444287048a4b 0xccc1c446858ae2) (w 0x2a2a37ec3631726 0xcd4239470586b6 0x167c51e4473914a 0x1d84452875f110a))) (q (q (w 0x1ede2b88545081a 0x11cc36d46858d0a 0x1b1c37e481b8ae2 0x15c4206847708e6) (w 0x2ffa23bc81b094a 0x11da37ec4eb0cc6 0x1cb223bc7b70d0a 0x11cc36445258a4a)) (q (w 0x15c423b87210a4a 0x53e0a787a10cde 0x1f3a239c187027d 0x27fa23bc4a7094a) (w 0x4a411445258886 0x8ee11d85230a8e 0x49a0a7cc41029d 0x8ea337c17300d2))))) (q (q (q (q (w 0x127c38c890d1512 0x6841f08c308477 0x15cc26e855d0d32 0x12843f084d71702) (w 0x1d442a2823b0fa2 0x53c0e687d902da 0xd9e1b381f68477 0x1b8c1b3823b0ed1)) (q (w 0x229a11dc14f0ea2 0x53c3ec816d093e 0xf621b3c23b039a 0x148c2b240838106) (w 0x138c1f2847c87b3 0x2e43f683230d32 0x5ec38c84710252 0x2a245c040b98a8a))) (q (q (w 0x2e43e88ab90253 0x5b424f823b0836 0x53c1b387d9039a 0xb9c47181088173) (w 0x2a3c247410996de 0x1f442388108839b 0x4260d9849f0942 0x15145f487050c45)) (q (w 0x111c5c0423b8ae6 0x1f9c31c88510842 0x1c64206823b0fa2 0x53c3f0814f0172) (w 0xb9e25181fa8477 0x28d2191c5a30b61 0x53c38c82591256 0x13c212cc0f70172)))) (q (q (w 0xcfc1d483678cea 0x2ec46028233067a 0xdcc1b887e71202 0x193c30488050cfa) (w 0x103423486550c92 0xf961fe8275094e 0x1e74414808b0d31 0x38c09b807100ee)) (q (w 0x5c40bc86c1066a 0x1f6420d844107ca 0x40437180f703ee 0x9643b487c707cb) (w 0x96611d80b9029e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920247373133037572),(4,1671301),(7,1671303),(9,1671315),(10,657604719426961424),(18,1139509673046237269),(19,792726454291046533),(23,108313439240333),(25,1044959372592316565),(26,127008761045135),(30,9187239715325478625365),(31,6937351691901245574968838457573383),(33,13208337187768711176199),(38,84122639843412),(40,100617461899397),(45,10330361346455935041543),(51,10330613552982870114321),(65,70620673229270291127007510141151084548),(70,761165517469425716),(73,9150575955843663265940),(77,84122774044726),(82,6494042131851214160008),(85,7674633757517434462344),(89,12544200348019135275027),(90,139104932823228),(91,3456759799952514301659015063176339587286056964),(92,1139509667610402836),(93,75566202609103227361648823),(103,1918569482702643314692),(105,25389877416323669033009156),(122,140754200354985),(131,1992356458997481521156),(132,76473708630548493384949865),(148,16980574449),(162,1157539463712350343),(165,9445872508401847091374),(166,972878135564640392),(167,1139547600761561108),(170,74961518230264142246387863),(172,120958896734348),(174,9335137974922853720226),(175,136349710737540),(178,1044962122310926470),(180,6493974575108024533128),(182,9150346227178059522133),(199,9445602264932789985425),(200,1153060608667254963),(201,28317776302989068642130713966038496449290116964356),(202,1126004373065261239),(203,136905372786914),(211,1315075283132653572),(212,1315079681447600132),(220,1062977068563013765),(222,810742502202318980),(226,3210102794234831904775),(230,11474343244840013709350),(232,7261830578286269596025549368918039),(233,10847144907794660253702),(234,262470492369517728868474404903),(245,70126220951332925597876358),(246,1035923583082487942),(247,1035927981531652230),(249,1072075721353374567144484126761),(251,139094060081216),(257,1135007721545826428),(263,8560113505701406646407),(265,10847144912193042309126),(267,1806001728584532012),(271,1387212592636117012),(274,10330424396850718212115),(275,17614096554156082120614521895129235460),(276,102266259734690),(279,13577312605488242360365),(280,15385147558008279416877),(285,1139472284215058452),(289,138554573168781),(292,6004321182859828938078344638955526),(295,7464659628803211030386869069488136),(297,1035927981732978822),(299,1139516820879065248),(300,9334444361196610183188),(301,16980287669),(303,548888),(304,99517480665250),(307,14905446628855839596585),(322,1085467027878199441),(326,869296994543485073),(327,1085473625552068770),(333,10920940892388331913241),(336,1139543209560957090),(337,99517144965267),(344,163425616602537183589726994436),(351,837769598330101906),(357,9187541525227841986773),(371,89464680079540369936924708),(372,8892375605650314879142),(379,3910998008641286946860),(381,15237452002731508555814),(385,34155991763780351859884040),(386,105015844151461),(387,10920940892388331929607),(397,1153027618821652633),(398,1139516821281816738),(401,1265541735216627734),(402,1085473625216401568),(404,100617461874836),(409,1139514621721690274),(412,32039855025580842439712786),(417,3910993502292410744876),(418,869299743725289634),(420,106115691282594),(428,1130524467044843668),(435,33551602663459632861003820),(436,911158025053409133867278262305),(439,1387177408666705956),(442,77682782190773638266167432),(443,1153027619626958993),(450,32039855016569794759639046),(451,10330568524684251570196),(452,139104932700348),(453,26106183779),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(461,1459212463857246212),(466,116561924366468),(475,487301631484059930168359232224634370834436),(478,37782732329133344192692262),(484,15053020595190753755202),(485,923326993851793540),(486,25389988159855548839403526),(487,1671331),(492,1139540463332327612),(494,66800715491499987898056844),(498,42041865852448120049620020187522998295),(499,11806425149670294937632),(500,1585320401322909713),(506,37782842860965802996572199),(509,3800421137435417001991),(524,309519165997544756919495245870),(532,140754468946125),(533,8560307183028324827285),(555,262472305979671137239970709570),(567,9445872504550737748116),(569,972861642084851848),(571,131956831232041),(573,9335174024060367970472),(581,13208364209916567371863),(589,1085495069048881318),(610,33853944816841031409844268),(611,34155733387751284633968660),(612,14295687315),(613,12101532530699741241369),(617,1639371844329504812),(618,9150274191577006022788),(621,1085495068713197741),(624,77380144857964063204180141),(627,1017926228882333860),(628,1135039063399170220),(632,1648378493358686254),(637,131957436235950),(645,1085495616254386338),(647,11806353092076257017881),(656,1896082519909613618),(658,136904701542552),(667,3210116305033915342873),(669,1153058409979633880),(673,9445813930266516013209),(680,1711436585126027349),(681,1711436585125814331),(685,262474421489161483201370275844),(691,77380587498735597725696160),(692,17249018087),(694,886458763716739087169086742566),(707,1751936540138848260),(708,3481897),(709,1769950938648330244),(710,1787965337157812228),(711,4612100396326377136148),(712,1751958533056086060),(713,1823994134176776196),(714,1842008532686258180),(715,940899719710343969995888762940),(716,15385147558008749203476),(717,127556503052325),(718,31435871731111196889522198),(719,4169428084752466501714),(720,279807093712908628154984661040),(723,3318029),(725,136905372795073),(726,2629943),(727,945856537129287827),(730,3449113),(732,3514649),(733,3547417),(735,119302783664152),(737,3350821),(739,3252519),(741,8032567097705384015269002236706852),(744,13023869716791220813832),(745,257506036793998641153001570312),(747,3547433),(748,14352044320389790793794),(749,1783483730447679532),(750,12876304794493026664514),(751,1819512527466643500),(752,1842030525603495980),(753,14942340130748496445506),(755,1396198901304148006),(756,140750441922748),(759,3547445),(760,27112816739),(762,3449143),(765,3547447),(767,14610330271413866733609),(772,3547457),(773,9445602261084432236694),(775,3252549),(779,3023177),(780,3481929),(781,2941257),(783,27381252195),(784,14610298737421724516418),(785,139104396042430),(786,132504104698001),(787,1878068121400131634),(788,756685010740740136),(790,15385147558010427047996),(791,1153027620096827559),(792,279808000370424893023302664236),(793,12987016787981905371153),(795,227054990303302),(797,3449175),(799,3514711),(801,6247145584145743035067464222392326),(802,262463237744553761983627837444),(803,954843394345042004),(808,9150557930998920847511),(809,864771401797632064),(811,1134987379439861884),(812,1080944183911415920),(813,80273342496854),(814,819735405523927094),(815,16980517045),(817,3481959),(818,1153048511153365167),(820,17613609726801645310645872814238875652),(821,1396149973036507155),(823,1261043631469527057),(824,1035908187637710950),(830,3481969),(831,684627416702812184),(835,729663412976517216),(836,810728206269186100),(837,80273342496864),(838,1040435979809554582),(839,508966136084504593),(840,51177427936563469212387987540404125700),(841,51177427936563469212387987541813526534),(843,2150098845719631841347876782391300),(844,2031820),(849,1661864000788758560),(851,84122706968597),(852,7268841412844082880644),(857,74960153139684087954612356),(862,11806425149670295044137),(866,4612194975767178092576),(872,9335174030110164943016),(873,9187519004478375534743),(879,1010265462141191375150966652960),(883,2292169806060213014473984528556040),(885,6490997546090686473844322405318681),(887,9445872513898734010530),(888,9445602257235134111805),(889,31435465893740974772355080),(891,8855301951524280041616),(893,12544348973408069525524),(894,128457186346152573771636777),(896,11437445226701466705942),(900,139104932995241),(902,1860034478551121942),(904,824256599887724694),(905,1540278906014343187),(907,1540287703248216083),(909,14905446628856175190060),(915,1035926876180766772),(921,15089828501747556081668),(928,14648255073431129866244),(934,1711436585125765173),(939,1491011),(940,824258248953725061),(946,11806479219254303899693),(950,508963389251969091),(951,1085494518957400233),(957,1010265461698437987236273733664),(961,16711876713),(962,77378373745326065200660625),(964,12987016787981905698841),(966,1121493075581255844),(968,279805884528780543951089344517),(969,262474118076966323544475885574),(970,1860043827621584934),(972,31435650392705808942235656),(974,136349240836228),(976,16980582631),(980,96718677692073663508422681),(993,2109625644049759195788039638269977),(998,120960776315013),(1003,972861642084851847),(1005,10330568516986596392967),(1007,1040432131183337622),(1011,188023401275474),(1012,1540287703248683087),(1013,1139548160517644349),(1014,70126220951326327857029282),(1015,2892057),(1016,104465887043734),(1017,9298240004618699767972),(1018,188022327517206),(1019,9187519004477435986054),(1020,114860497212369227316109380),(1021,227054990180374),(1022,154487222747158),(1023,3210048738393241862152),(1024,11208360079),(1025,12101532540045724098568),(1026,3383639),(1027,2810185),(1028,180875501813782),(1029,463918594066292758),(1030,3383607),(1031,1153060604505948184),(1032,3416445),(1033,4612194978516762591264),(1034,1071984270166614182),(1035,3910998008641286930471),(1036,1153060609606951132),(1038,154487222845462),(1039,3210102781588770308113),(1040,103374521163246356008189972),(1041,77380587570808037050065044),(1042,1153060609002741965),(1043,1531274456680013844),(1045,84122774044758),(1046,3121521),(1047,309521886228302930912586989648),(1048,139104932954332),(1049,1062970470419103796),(1050,972883632652992648),(1051,139102986444988),(1052,70126183859670450447646854),(1053,3121473),(1054,141303955292224),(1055,869279400746729614),(1056,140754468700348),(1057,421967749017635955110772473907013205827606),(1058,139104932921560),(1059,17247993920),(1060,197369250111570),(1061,1400652473018236948),(1062,12282282134),(1063,12282380438),(1064,3416405),(1065,140754468700333),(1066,3579082729299630407712),(1067,3514721),(1068,2892097),(1069,3579028674007997480992),(1070,6752310019544418820119),(1071,1540278906819649555),(1072,139100368961689),(1073,4169401045559093174292),(1074,855768601864618126),(1075,869296994543542434),(1076,136904700387367),(1077,1139548157295566941),(1078,3023207),(1079,1153060609002799292),(1080,262470492037476332793191841836),(1081,824256599686299783),(1082,12617949331),(1083,117110606307475),(1084,9445818439365111021737),(1085,1116971878934913049),(1086,140750441808025),(1087,855784545856987271),(1088,106115154387079),(1089,3579082728200118861844),(1091,2150190453584585897409895756611588),(1092,13208422760010325221414),(1093,84122639433780),(1094,1139529467276443796),(1095,12101532530699875459089),(1096,16980574396),(1097,3416373),(1098,9445872513899472584866),(1099,1540287703248683030),(1100,25692699239112873404039188),(1101,855768051907453070),(1102,139100503318681),(1104,633894820470041541673359917224),(1105,1391659019605147668),(1106,16980582632),(1108,3383655),(1109,116010759012502),(1110,14647012062339038109700),(1111,15237479035876023918633),(1112,508960088569397265),(1113,127558517137613),(1114,131956966441169),(1115,1157562007659642944),(1117,2109625634075198725154377962881032),(1119,3449161),(1120,3837359667078345818120),(1121,31435650392705809076453384),(1122,3837359660480604667912),(1123,1157562008867749952),(1124,3456759802610970310560007358970267057571020804),(1125,9298240004618700030148),(1126,1153060609606352936),(1127,3449129),(1128,959372835650085017),(1129,1878069772278267964),(1130,1589839396126556220),(1131,1387141674270367780),(1132,11990861078954968186946),(1133,100617461989524),(1134,2793801),(1135,136904768651416),(1136,1044959370243580068),(1139,139100905914530),(1140,13209409048328719360087),(1142,106115154460822),(1143,3210102794234831880214),(1144,824253301151514774),(1145,193521630584864),(1146,37782916796576829731733536),(1147,9445818439364641046688),(1148,3579082717203660242976),(1149,1630342),(1150,37783433354950489835978772),(1151,9187302804207531401351),(1152,188022327517254),(1153,1585329197751697440),(1154,4612235510914415558688),(1155,138000387637410),(1156,14020088513050473668653),(1157,3514697),(1158,127558852468911),(1159,31435023104310517017395208),(1160,34155733387751284634075144),(1161,1589788262325714952),(1162,140750441808034),(1163,1396163716931960851),(1164,4612122914324849532953),(1165,8782540868951955669640180626825224),(1166,1531305793096949828),(1167,837766848812695697),(1168,1139547609151053976),(1169,12101573072442370629640),(1170,12101573072442370629657),(1171,990895284665188492),(1172,815247201072857241),(1174,11806425149670160670752),(1175,1648378493358686247),(1176,12101573076292473503812),(1177,12101532525202183102489),(1178,869298644079460514),(1179,103915996954786),(1180,140750441693329),(1182,1711436584052219964),(1183,13023910283276955811888),(1184,279807093712985204193264795680),(1185,34155733486833225215246344),(1186,1589827848435712068),(1187,141303955292272),(1188,2531609),(1189,936845489248239752),(1190,129757942677573),(1191,756695457309204614),(1192,99517749108884),(1193,732948758678933967724783665156),(1194,1747425245675167748),(1195,1481701871268839432),(1196,111229919670200760267186217),(1197,131957436235943),(1198,92368640614409),(1199,1139538264241578148),(1200,2793753),(1201,1265559329550417942),(1202,140754199298144),(1203,26297162157928486757777430),(1204,1139537712271302818),(1205,10330424401798990340103),(1206,869299194305052817),(1207,19647258394216945212899336),(1208,8560329705972183662726),(1209,140754468847806),(1210,1396146124611698710),(1211,1044959372659425413),(1212,1540278906014556182),(1213,10330415389651463372805),(1214,990895282853150867),(1215,3579060207452397240342),(1216,990909030103941253),(1217,990910679572709509),(1218,945853788350218387),(1219,77380587593332080957161634),(1220,136904768659609),(1221,8855229876885664153736),(1222,1445708812874547232),(1223,4169401057655667294230),(1224,12654975394653657178120),(1225,8597155632980245651604),(1226,855771900198150286),(1227,972865490711134229),(1228,118757524684948),(1229,15680241429891131383856),(1230,1153060609606779085),(1231,720660063086346249),(1232,720660062951104521),(1233,9298023808193998979227),(1234,7969808679346279424133),(1235,11806208974137992675345),(1236,99517748904069),(1237,13208364209916567248966),(1239,19647332212727234408218646),(1240,127558517104804),(1241,31434654160421843571621896),(1242,13614165527149926465544),(1243,104465887019161),(1244,34153925476212827893211156),(1245,10920940892388331929625),(1246,10920981424784978264089),(1247,84122774044768),(1248,1585335794821406752),(1249,1116998822943662096),(1250,136904701427878),(1251,8117414164280642797713),(1253,633897844481704544924962390160),(1254,1535784652907249672),(1255,1035933474995642432),(1256,12138426031493557567526),(1257,17181909223),(1258,106115557081250),(1260,1121524412400402484),(1261,257522661627167870579594543126),(1262,76473118397796776538341508),(1263,13209409045030117236774),(1264,77380587593335931865112749),(1265,3579028674007997480977),(1266,108202698242201285109932073),(1267,69521019978091384634785926),(1268,111225344837124888371527727),(1269,3800443658184345960468),(1270,7969808689242353901701),(1271,1337599329254555670),(1272,9445602261084499361952),(1273,13208422760010325221446),(1274,7674768869354546274440),(1275,9445818439364976591008),(1276,1071983720074371111),(1277,77380476876838841680847026),(1278,972865490711134341),(1279,16711999704),(1280,12953510051),(1281,9445602261084633686176),(1282,13577312602188096593959),(1283,1044962122310148135),(1284,108211478896886720403791879),(1285,140754468929724),(1286,1126004373065261234),(1287,106115154460838),(1288,103366240837765),(1289,13691781184),(1290,1153060609606951100),(1291,126458065109075),(1292,131948912369735),(1293,1044962122310688903),(1294,9187437930889862357145),(1295,9445804949457486725286),(1296,124807187701924),(1297,124806717800596),(1298,1153058956312453295),(1299,1265544484197007380),(1300,1017921279804940452),(1301,105015642783906),(1302,140754267127919),(1303,131403921899695),(1305,1080943079768596521),(1307,136354877808745),(1308,6494006103054195196039),(1309,17181909233),(1311,25389877416324768745963524),(1312,140753461821619),(1313,824254400864469145),(1314,1544791852162007048),(1315,7969952822021810364549),(1316,106115154362518),(1317,8855301925678172479529),(1318,972878135564640404),(1319,12282380441),(1320,12282405017),(1321,11363464594523139973161),(1322,11437229051169969717255),(1323,1085473625686278304),(1324,12987070831176964505632),(1325,869298094457880736),(1326,208915598762076),(1327,1711436584052031547),(1328,119989097627488584571437060),(1329,140750441906352),(1330,117110941868213),(1331,1531274456545263621),(1332,1396146124343336982),(1333,114859759342597481028755488),(1334,1711436584052072507),(1335,111225344837124888237309997),(1336,12101532530699875459097),(1337,12101532540046328512520),(1338,6936846554941240811728777253167108),(1339,108312969494662),(1340,76170185763930494244798588),(1341,990909030104334517),(1342,139104395952316),(1343,8892375605650314944687),(1344,1671254),(1345,3837359660480470450184),(1346,2109531547609381942350203314241544),(1347,19647332235236435579551764),(1350,1477288986652753928),(1352,3579082717203525926944),(1353,139104932954300),(1354,15089819494550180372486),(1355,12617949347),(1356,154487893917728),(1357,3579028655863706583048),(1358,9297978721614351212598),(1359,106115020128404),(1360,19647332235249081641074710),(1361,846779546430898324),(1362,8117490733720645304465),(1363,7674638264415596716172),(1364,8892267488468502978700),(1365,140754267521199),(1366,140754267545775),(1367,959366238379032738),(1368,6493974569610130817159),(1369,136905372795096),(1370,11437445232199360462895),(1371,11437445226701466550279),(1373,8892253978219376681096),(1374,12282380311),(1375,14020088513050138124341),(1376,1630359),(1377,193521630584924),(1378,193520556253201),(1379,104465885880343),(1380,9445872508951669874857),(1381,12819202210),(1382,1085494516742758562),(1383,16711876801),(1384,7969817696441138839687),(1385,188024743452694),(1386,3579082729299630096406),(1387,4612122918174348247072),(1389,9187559531922454118424),(1390,7010550965915685666961),(1391,76171182117836391183908996),(1392,16712081624),(1393,34156139369260889183625233),(1394,118757524643975),(1396,279807698175895011507852148768),(1397,16712081639),(1398,972865490711117959),(1399,37782510945686459863269398),(1400,132504104599705),(1401,136349710721158),(1402,13614192579538177277990),(1403,2040049),(1404,720660063086321797),(1405,136905037242564),(1406,136904701411437),(1407,136904701165639),(1408,824251100920053800),(1409,117110136520837),(1410,16980582641),(1411,188023401275414),(1412,252559716987521837668862312452),(1414,12148162693),(1415,16980287681),(1416,16712057063),(1417,13208337187768711299079),(1419,990910679573217349),(1420,7121298999747663904913),(1421,1035925232349929606),(1422,1855540226450571272),(1423,12282405037),(1424,120956413706380),(1425,4612122917624860639254),(1426,1134986279256858705),(1427,6641517000300547833908),(1428,1387141674270367764),(1429,16980345025),(1430,10330613566177009647636),(1431,1134991228871409788),(1432,16711999599),(1435,8560239617486827618436),(1437,8560329682331811217544),(1439,1950091627557437460),(1440,1950094376806252576),(1442,1914087021606387720),(1444,111225344864159681416273961),(1445,972894631594926228),(1447,136903493427353),(1448,16712007873),(1449,1671264),(1450,14228750420),(1451,15385134050509878386741),(1454,16712081640),(1455,1139543212446990500),(1457,1153058409711075525),(1458,1261025489527685137),(1459,136903493230745),(1460,7121289985950399873177),(1461,761196308224704647),(1462,990910679572709523),(1463,127006747828393),(1464,1135039063399170237),(1465,136904701575337),(1466,16980582616),(1467,2695489),(1469,140754200207513),(1470,9482747977199800098966),(1471,720660063086247957),(1473,22951944259),(1474,959366238378950809),(1475,136903426318488),(1478,117110136520868),(1479,1000352269719158943043713048608),(1480,15385147560759206117436),(1482,9445872507299181199522),(1483,1860034479021023257),(1484,9150539911652139253908),(1485,131957436235919),(1486,9445863475360914858144),(1488,1585335795895246933),(1490,1072180899670766655730818007062),(1491,2150158273491163044391430960373764),(1493,116010624778388),(1494,16711688361),(1495,17181909161),(1496,13577312605488242499632),(1497,11437373172956055117849),(1498,1071983720075411495),(1499,16711876777),(1500,8560307158836116242568),(1501,972894631594852505),(1502,16175128742),(1503,1062976520820433060),(1504,96716463884617087231197205),(1505,119989023840511190087385094),(1507,11437445230550093045801),(1508,129757539246117),(1509,10330559516384411435016),(1511,1126036812013772990),(1512,123615875086332472095555588),(1513,12101532543345400348740),(1514,111230030337156604477898832),(1515,1860034478551121945),(1516,116561924366485),(1517,89464680084053315413131272),(1518,99517749035161),(1520,15385134050510213890067),(1521,855786744276238478),(1522,1540278906819895315),(1523,1711473419906539573),(1524,140754468790447),(1525,180875501936710),(1526,10920940892388331790341),(1527,227056332455986),(1528,11363487112520941248532),(1529,16175128774),(1530,119688268305299409180672066),(1531,12752183459),(1532,10921089541962830520358),(1533,12617964804669589348371),(1534,1153058959735447742),(1535,108202919607636518030991401),(1536,132506990731460),(1538,111225344855152482161532969),(1539,13691682868),(1541,12953346102),(1542,13691699254),(1543,16913105020),(1547,15089819494548301324294),(1549,824253301151514777),(1552,13691584552),(1553,1121523313090568343),(1555,7231862348606625349765),(1556,14020088505352482988085),(1557,114859316620739711664037924),(1558,14905446628856040955950),(1565,1153060607593136290),(1566,103366375415977),(1568,16980582569),(1569,84122639843424),(1570,76472675441733133845823633),(1571,1747420847360221188),(1572,7010550962617083674769),(1573,1040432130579153043),(1575,111225344837137533896097839),(1577,1117009266089312404),(1578,9445602261084029599897),(1580,136351724003460),(1583,623994323909180582197724250245),(1584,92919001432197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3014232833510d5 0x18f4402867d0c92 0x7dc253840d0872 0x151405c84dd87fa) (w 0x53c39b82590476 0x2a8a12cc14f0f8e 0x257c01987ed0642 0x12843e881b308e2)) (q (w 0x8ec12c816d093e 0x53c38c87d90836 0x69416440b98172 0x8ee2958a02829f) (w 0x4043e1851d12cd 0x1124324877a84b3 0x103421c8ad5100a 0x305c2dd896a8643))) (q (q (w 0x103421c83210c82 0x1e8423d43218202 0x14d419a846e88f7 0x15c401280b9017e) (w 0xbcc560849c8abb 0x2ec11481e509f2 0x244205dca2b08e2 0xbbc0df806d075a)) (q (w 0xacc05d87d118b2 0xcd438c85450836 0x2ee0fb865f0fc2 0x1f8405d83210ed1) (w 0xb5c32f81b70376 0x2fc3718177066a 0x1f6401281f70172 0x2ee2ae87370f36)))) (q (q (q (w 0xacc02889510d65 0xf9426e41f78e32 0x1da432f87e10a8a 0x2e405f80bb03ee) (w 0x2ee012855d0e6e 0xd8c31e86fd0add 0x11bc19983ad0fce 0x1d7c29a8965093e)) (q (w 0x2fc206802508f6 0x1cb438385450172 0x9605d87c70ae2 0x18f42fd86630ad9) (w 0x16d401f40bb8c82 0x14ea01fc80d100a 0xae448f43218afa 0xf9662080248667))) (q (q (w 0x11be138826b0bc1 0x2fc0bd86511731 0x32c371841b0882 0x13761f2812888f7) (w 0x9405c847b0ea1 0x13743f0810907ca 0x1f64012816d0836 0x27842b0402587ca)) (q (w 0x188c2798a2b09be 0xbb205cc5450ae6 0x2b2451541098a56 0x1dba0b6c5730c46) (w 0x125a0b6c16d033e 0xf960cd819f09e6 0xbac29582b90fd9 0x2c9a23dc1df1456))))) (q (q (q (q (w 0x207409044dd821e 0x105c4c244df81ee 0x15763fe81208a77 0x2fa45a988e70711) (w 0x22522b0c5710e0e 0x110a2b6c5450ae2 0xc8426b86d10596 0x119c2238c3a8597)) (q (w 0x16ec32a8947121a 0x1c543b3806d024e 0xc860bb84ab0a96 0x5dc26388691371) (w 0xb2e165832104ea 0x1582190c3a71519 0x12a405c42cb8596 0x218c3f040b98e32))) (q (q (w 0x1f1c3b480b90ac3 0x116c61040b98596 0x157c2718c208597 0x1ca42a285710596) (w 0x2e601280b90e6e 0x12ac4868571101d 0x2e605c86e30d9a 0x274a165c93f08d1)) (q (w 0x157e05c854b107a 0x1a622d1c969106d 0x12a426b847d073a 0x1eb43f0865188e2) (w 0xff454d465f804a 0x1b8c39b867580da 0x151c4e1465f8cbe 0x117c197856306fe)))) (q (q (q (w 0x197c0b88175069a 0x15d437180250f5a 0x157c3b480b90efe 0x244a05cc55f0f8e) (w 0x794114454780da 0x214077815a8abf 0x138c1ce84828cbf 0x1eb425988de8d0b)) (q (w 0x308c5be46b3804a 0x68434286988da3 0xbcc152852b0592 0x1a160ef80f706c2) (w 0x5b437ec8f30fc1 0x4842dd865502db 0x1b443bf868502ee 0x2e4359845f1082))) (q (q (w 0x1ace22d86988d0b 0xa9428f84df05dd 0x3d43bf8177058e 0x95411444df83be) (w 0x15642388bbe84ab 0xc2416681a109be 0x2aa26fc0b90d0a 0x644120822902fa)) (q (w 0xcec36082f30572 0xc241b9836d0142 0x3dc22383ef1082 0x484233846900b2) (w 0x1c643bf8177024e 0x211a055c1df01ea 0x2df407b812102ee 0x1dfc0bb816c8323)))))) (q (q (q (q (q (w 0x215c30180ab0322 0x137c2f688930b72 0x2292055c0b90a96 0x2ac3e3816d8966) (w 0x5b43a840ab8172 0x2672055c0b90156 0x1d6c2a28c0d08b6 0x2ac3b48571004a)) (q (w 0x6465a285b68157 0x81a07ac57f01e9 0x1114218802b14ee 0x14b415c8867004e) (w 0x2924175811518b2 0x1c640ef8881069a 0x9e01280f50f5a 0x2ac01380f50ed1))) (q (q (w 0x6b459d40278172 0x90615482c68157 0x2e4013816d0dc5 0x2e606e897c804f) (w 0x1e94383845f0ad9 0x940808b2d0f8e 0x5dc31186fc82db 0xcec2dd86550f8e)) (q (w 0x5b42d8880d1766 0x87c1c44431804e 0x8ac1b9421f96a6 0x1d0226fc311059a) (w 0x176c2e381d30002 0x608082d90eae 0x431188f30fa9 0xb84243817709be)))) (q (q (q (w 0xcf419d82a70202 0xa9c10f8bb3067e 0x201430386550862 0x16e42dd8893101a) (w 0x7c40b685b30b62 0x117c44a416d804e 0x211c2a286f503a7 0x942a5816d0ee2)) (q (w 0x3d458787ac82db 0x20b6c02502da 0xb8c54382ad045a 0x29a4402817705be) (w 0x40459685b1101a 0x188c479874e8003 0x195437580010676 0x2cb42dc85bb0c0e))) (q (q (w 0x3d439e874702ee 0x7c40b687510e96 0x60138101090e 0x2ecc19d86230ac1) (w 0x1f1c59685b1101a 0x1e8408087370efe 0x168a07ac001004e 0x1eb40b6c7190d66)) (q (w 0x1ca210fc0f5004a 0x10f2218c025161e 0xb842acc1bf15fe 0xe1c2d8880d100a) (w 0xa9c00081010862 0x3d610f80f5004e 0x16c440285590e19 0x3d43a8871f070e))))) (q (q (q (q (w 0x601381010002 0x117c37740278dc6 0x1b5436381d281eb 0x9c2b88545004a) (w 0x9cc10040018002 0x3c009838c804f 0x87e1d1839d079e 0xf3e02e83af0ffd)) (q (w 0xf3a02dc0ff00b5 0x68c05b43cf81fe 0x12cc5be8534816f 0x15665e082008863) (w 0x16dc2dc85890c0e 0x132a2b0c275024a 0xa9c05b456d894e 0x74a05bc2d90eae))) (q (q (w 0x1f3462c41d38a8a 0x2234296836105da 0x422f80bf088a 0x2641b182628b47) (w 0x311427c81db04fa 0x129c2b045c782fa 0x171c39b456180da 0x5dc40f86c10ac2)) (q (w 0x1f843b4877f0202 0x223420585a30e32 0x2c3c22f80bf088a 0x943d680010f8e) (w 0x158601287ad0ca2 0x156630485d70ab1 0x9d42ac865508d1 0x129c03683fd02ee)))) (q (q (q (w 0x171e0bf85668b47 0x74a311ca990249 0x168c37446518e0e 0x67c37a87150fee) (w 0x2c3c0e9800d0336 0x74a328c5710ca2 0x15c432884af07ca 0x2d52000c5610002)) (q (w 0x1bfc5f488e70712 0x158401280010ae2 0x74e22d8c068003 0xf9641984e3180d) (w 0x43a181d30a96 0x342000c6e3004a 0x34612f85870b52 0x311222dc41517c9))) (q (q (w 0x105421c456182fa 0x1e42083c0d1020e 0x342010c4a70042 0x9d442d45a98162) (w 0x1e84000465187fa 0x1a160868c4a8003 0x36606c80e90d15 0x29a368c06b03fd)) (q (w 0x41452a40a7812e 0xd161a2868c8dd7 0x2f1a346c01f01a1 0x25a44c346ef8bf6) (w 0x4844a48b288dfb 0x1c3605f8b288e0b 0x16c444988051041 0x2b1c21e47418b66))))))) (q (q (q (q (q (q (w 0x1dee522843c8edf 0x19a3a0c7410241 0x1a436040678202 0xcb41a4815c8f23) (w 0xcb623a843482bb 0xd6e1ad8361057d 0x58612b81611099 0x49a0c8c191024d)) (q (w 0x255c1e24475944e 0xb8428d81cc8f43 0x96428f81cd92ce 0x1916156864484b3) (w 0x9623dbc4eb11d1 0x1f0e0e382598202 0x1fb60e383ad04b1 0x2fe23fbc84b1765))) (q (q (w 0x128439747fd84ca 0x1df2407c4770e6a 0x12943f6481b939e 0x9e03580268fdb) (w 0x342180c30102dd 0xffc35f481d88b6 0x20860f482ea903f 0xd0a414ca970dd9)) (q (w 0x3ac219425184a2 0xdb4138871a9067 0x177422c483786e6 0x1776038813488b3) (w 0x21065c1845b17a1 0xf0a425c5870c19 0x1f9c1d6840b162e 0x218e1fb83c890b7)))) (q (q (q (w 0x2f52433c10314c1 0xe6a434c4bd097e 0x21ae1e283bf003a 0x16942c5841517f5) (w 0xefc1e2801d00de 0x1be12f83ad1412 0x165222cc41308b1 0x24ca2d2c0c70182)) (q (w 0x219c55b4881875a 0xcf438d85db0b26 0x217e20a885e910b 0xede1d68717076d) (w 0x10ca446c3e30ac9 0x16043bf4895873a 0x22a41db457d8afa 0x18c32483b7900a))) (q (q (w 0xeb4462846900ba 0x168e2d184c68b03 0x8a244fc0f70f41 0x152453f849509c2) (w 0x13cc566856f0a46 0x21a224ac34f0af6 0x14d2270c7d507fa 0x21a640a82f10ad6)) (q (w 0x2afa453c3371525 0x70433448b99022 0x22f62668abe8cd3 0x134a46fc4a71761) (w 0x5e423444d387ae 0x23960bd814c91c7 0xaec17782050a71 0x239403d80750c8e))))) (q (q (q (q (w 0x11c04e42058222 0x2262023c12d10ca 0x14ba04ec1a50732 0xbca432c19d033e) (w 0x943a2489980ae 0x66c2af48e58e86 0x2d522afc471093a 0x1092474ca81004a)) (q (w 0x16ec0648127003a 0x23ae32588510caa 0x190a486c4a117a5 0x64090491389a2) (w 0xed412c4019824a 0x642ca492b839e 0x181440685b50cd6 0x29b42ed49338c02))) (q (q (w 0x15142b2493b94d6 0x874111829c8acb 0x2fcc02b8bbc927f 0x251e18b8a5280af) (w 0x41a4a4c52d1695 0x288c4bb4107903a 0x112c1e4481d8376 0x1d74012875a92af)) (q (w 0x444445832892bf 0x7a402649658582 0x12ac240404d85de 0x191c018803292cf) (w 0xaec295886903d2 0x124c2b74869809a 0x14c4426852705ca 0x13602689ff10d2)))) (q (q (q (w 0x136026812b13fd 0x44c09680ab0c8d 0x12cc218868508f6 0x191a055c9ff0dfe) (w 0x51409a82bb00ee 0x5e435a8111136e 0x1a0c304837302e2 0x22d4275856b1692)) (q (w 0xc4c13a84711622 0x25943a18535116e 0x1ca425383fd009a 0x1e9445287af0156) (w 0x27ea026caeb0f56 0x8dc114890705fe 0xd3c332838106fa 0x136255804c8157))) (q (q (w 0x23da095c1111331 0xa3a172c1890b06 0xffc46242ff8572 0x150429f841888f7) (w 0xdae189836a8927 0x27f4178804b0c8d 0x60c1a688350576 0x2bd446f466591da)) (q (w 0x60435a46858946 0x244402c806b027a 0x6fc3d287a3075a 0x1ca43328771109a) (w 0x1eac02687a7040a 0xc4c163420595ee 0x15c43ca87af0bca 0x60409a856f017e)))))) (q (q (q (q (q (w 0x16403584eb0d6a 0xeb413a89110d0a 0x238410846658942 0x14c4323807b035a) (w 0x1ca42a18c1b03ba 0x149c29582bb0cca 0x6fc5278361054a 0x16fc4b287430dfe)) (q (w 0x1eac08c804d0f4e 0x213410287a515ee 0x149c4ad8bce840b 0x1dc41a788ed05e2) (w 0x44457b804d040a 0x8161d6898e809b 0xdf22a1c6310a01 0x22f4242466593aa))) (q (q (w 0xb3416381a10a32 0xa9c3fb46b58626 0x6640ce8bdc8fef 0x20e403e829e906b) (w 0x664006821b0412 0xa7e25c82210336 0x86c2a584ab0fe5 0xe9210dc19f0332)) (q (w 0x11fc1f180071312 0x67c0cc84b50902 0x18fc4ef47f38e32 0x2f1c2fb85f90cc6) (w 0x71c41a86890e06 0x3400380110946 0x52a434c7f30e2a 0x219c0e6414b8ae2)))) (q (q (q (w 0x7ec4a381a50bb6 0x1c3c37c85cd0bca 0xcf419f81c7054e 0x146c3f3470f875a) (w 0x1c743ca870e914b 0x9d4434833b0296 0x1c5411081c70946 0x1a2438184870fe6)) (q (w 0x194c3638719106a 0x88600680070022 0xb64110829f0dd1 0x1c6436384870fe6) (w 0xa7e13a86288443 0x6741108a4f0cb9 0x1b1c0088007001a 0x10fc25588448443))) (q (q (w 0x86c38e80250c8e 0x1c0c3f982210e16 0x1c00886c70e32 0x340b2421b801a) (w 0xa110c19f0336 0xe15380c5019a 0x1082387c0c51785 0x4432d47f38822)) (q (w 0x1c6241ac007001a 0x21a610d86c7169e 0x124a45ecb510435 0x1a142ab855509de) (w 0x1c5413286950612 0x2bdc43e879506fa 0x60c37c845106aa 0x9438e821b0d8e))))) (q (q (q (q (w 0x1c1c2bc83ad038e 0x1c31488bd093e 0x21a437f8011001a 0x86a37cc21b106a) (w 0x1be638c86f9175a 0xbc237fc5831475 0x1be432e834d0136 0x66c00680070022)) (q (w 0x21f237cc21b0d8e 0xeac276868504ca 0x1b1c60581c70df2 0x2bdc38a821b0af2) (w 0x1b1c5d786e88d8f 0x443ce821b0af2 0x1b1e383800d000e 0x1be618483131051))) (q (q (w 0x20a60cf81991361 0xdc2351c6a31761 0x5dc13a892516ee 0x44003879c906b) (w 0xa7c3514869801a 0xe9c41a8628853f 0x4424b849d0966 0x67c0cd800d000e)) (q (w 0xa7a0cfc3650436 0x1c008849f0966 0xd9410d8177001a 0x67e0cf84eb0442) (w 0x219420587e70cb5 0x20140cf86710a8a 0x1c00884690c92 0x86c0bb83fd001a)))) (q (q (q (w 0xdb20cfc71906ca 0x5dc32a86090df2 0x67c38e83650436 0x6640ce8b8c833f) (w 0x5dc0cf88f2833b 0x1bb20cfc3650436 0x12ac110419d833a 0x21a414fc70b0443)) (q (w 0xff4080897e86db 0x86c0bb8497875a 0x197210dc36d06ca 0x1c008821b17ee) (w 0x196c0cf833b001a 0x67e0068011000e 0x86e0cf8a010de9 0x19721b6c3a90879))) (q (q (w 0x3400380110436 0x1ba4149878c8437 0x8140ba87c3002a 0x19c425086c7075a) (w 0x3400380110442 0x67c37a819b0332 0x1c008879d0436 0x1b1c14f4015801a)) (q (w 0x1e7410d80150202 0x196c00680070022 0x560068011000e 0x67e1cb84cf0ff1) (w 0x155200ac0150e0d 0xc5438d421b889a 0x1743224221906e 0x49400c866b05be)))))))) (q (q (q (q (q (q (q (w 0x67a14fc5b50bea 0x3242c9419f88aa 0x1b45e543978186 0xdf41828382889b) (w 0xe4c27e88ca860b 0x115600a83cb071a 0x18a224ec4e90905 0x12ac0f544b396de)) (q (w 0x19162238a7a8beb 0x128425384b30ce1 0x1152259c015071a 0x12e446544558972) (w 0x191c12d84548cd7 0x2a0425982c1011a 0x284a22ac0150796 0xe4c2fa46a394ca))) (q (q (w 0x17d600a8455071e 0x25441118a2f0abd 0x17d415980f1155e 0x1a8a1c7c015071e) (w 0x186432786450f12 0xeb43e183c50cba 0x2d4c1fe838f0ce2 0xe3450e867f00da)) (q (w 0x541e58a810722 0xe3e22a86290966 0x3dc4928807112d 0x1034528884f0cfe) (w 0xf2c54083ad0566 0x18a43388b53002a 0xf2c1c7864708aa 0x2cc44174455802a)))) (q (q (q (w 0x2bf45a9845107fa 0xacc297853d08aa 0x12cc1c8838d0726 0xe3c47486570c8e) (w 0x11562fa80150796 0x23a432b845116a5 0x541e5838f0c8e 0x10342cf8b528967)) (q (w 0x2a0422a86710966 0x541e5838f0c8e 0x11560de849c871f 0x167a24ec0150d0d) (w 0x9432b84b388a2 0x541e58a81081a 0x12ac465449d893a 0xe4c27e849d0ce2))) (q (q (w 0xf2c5408025071a 0x8d4514449d802a 0x13f42a5866a8abf 0x541e5838d0726) (w 0x17d462086568beb 0x191621f8bba8beb 0xd3c17585791481 0x1f0c2d1865d1426)) (q (w 0x7b41d686450cfe 0x12ac10c867109f6 0x13f42a588cb08aa 0x129c1c8838d0726) (w 0x17d43148a8116a6 0xe3c344849d0c8e 0x19fa22ac0150796 0x5845bd86530b46))))) (q (q (q (q (w 0x25cc111825d057e 0x19c41d6835b0296 0x15c44ee852f0956 0x2d4c22a86570a8a) (w 0x127432385f50c52 0xe4c27e838f0d12 0xf2c5408391071a 0x49a0b0c79d002a)) (q (w 0x6a2111c125079a 0x164c2de85c90426 0x7c08080fb0b0e 0x80409381250082) (w 0x9d4253806d1376 0x148c1f0888c8427 0x35c073865a86b7 0x434089865a871f))) (q (q (w 0x1dc038865a8797 0x1d403d865a879b 0x1276060858a88ab 0x13ee2ab883b1259) (w 0x30aa297c179134d 0x208a2e4c8931022 0x14e22fac43516c6 0x1741db464588f2)) (q (w 0x114c23543b780c6 0x1b4311464787ee 0x19760e389748c47 0x240c335c5c90c95) (w 0x12d426c847c8cff 0x1a8e14089d48d0f 0x14ba173c27505cd 0x73237cc3ff131a)))) (q (q (q (w 0xdaa411c1c7075a 0xfc44bf436b84ea 0x73c1918124905f 0x1174216432380ba) (w 0x1740208124906b 0x21a622e80089077 0x56a446c14102a5 0x4da45ec1531346)) (q (w 0x7d602c81f50bce 0x259a1e9c3d30735 0xe8c61345e788e2 0x238621f81389197) (w 0x8ae116822b0599 0x10f2474cb750f91 0x4044028bd7140e 0x256e567873c91e7))) (q (q (w 0x256a4b2c9cb0add 0x15c45bd495b887e 0x25d60bb820492cf 0x23943a981d307c9) (w 0xff45a441d38ea6 0x107441d822287cb 0x5dc26581271376 0x129c39f86cb00da)) (q (w 0x16ec38f827507fa 0x19ec45f86830bae 0x249430d84908447 0xd542f44491894a) (w 0x40442e873a8bd3 0x1d442bc85e89077 0x217646a84648bd3 0x20ec31148d588a2)))))) (q (q (q (q (q (w 0x1d0c4ad86cb02ea 0x100c293853d11aa 0x9ec3a789650e3e 0x24e448a86ad0a16) (w 0x27541a9874702fe 0x1bb429a85e90612 0x1d442bc81d306ca 0x2e9434a43538e8a)) (q (w 0xbfc1bd450b8d42 0x151e2a3890285ff 0x27522f4cae10e9d 0x141a34ac9f70506) (w 0x1e12137c4a704de 0x209a351c9f10d46 0x254a376c38712c2 0x50c0a847858732))) (q (q (w 0x256e26c8c009077 0x2586031805d0b19 0x26165f9805711f5 0x261e1d883ab0709) (w 0x108a4c6c7e910e1 0x6a60d48399003e 0x291a211c071014d 0x5d45b2498f81d2)) (q (w 0xf141e983c2933b 0x25e04b80a887a7 0xa0414689d5124d 0x1a603487a08153) (w 0x12722b9c5731049 0x149c175449d818e 0xbf411b8254904b 0xa341a38be284ab)))) (q (q (q (w 0x13ac5da42fd82fa 0xd1e13a8b4903fe 0x50c179880102dd 0x146c0e842f38572) (w 0x22a4402843d086e 0x19660b0865883a3 0x1ee200ac0150e29 0x139a38ac72b17b6)) (q (w 0x3b432c44e7836e 0x28cc52540db81b6 0x1ce41f287c881db 0x87c23e43e58fc6) (w 0x1eb401287ba9003 0x20d62968834924f 0x5822eec10f0bb9 0xb5c0dd82d1056e))) (q (q (w 0x269e0c18b6a9347 0x1bf2079c0f31039 0x3bc46546fd8aea 0x22062528880903b) (w 0x2a2417c3a9105d 0x129441140a98316 0x276066809c9047 0xeda191c0fd0645)) (q (w 0x5e437c43b780da 0x232e52e893a8df3 0x1722001c25f0005 0xe5420e8c290b36) (w 0xf222cdc3131022 0x40439982b117de 0x85455f80ff01f6 0x1ccc1e484bd0986))))) (q (q (q (q (w 0xac60048658842b 0x49c09280fd182d 0x165460b82248987 0x896261806300ba) (w 0x130e3d887ed0f7d 0x1f9a49dc0dd16d9 0x71c25283ad0176 0x274c3e949ad881a)) (q (w 0x280c0f68a0e9363 0xf4a055c1130156 0x5d436143d39096 0x26de15d89b69097) (w 0x1b94488817b133d 0x27260e387ed075a 0x1f8a4e5c3f108d1 0x1ce458884f3094e))) (q (q (w 0x12943e949cf8fca 0x303a4e7c739139e 0x11c42f3847f07c6 0x275e3f281a10956) (w 0x19a41fe82330a05 0x13ac17c85ff03f6 0x1f7430f8b1116ae 0x3142c687d30f3e)) (q (w 0xb141648a95019a 0x18f42eb85ef0cfa 0x1f943cf86410c72 0xa9c20681c5139e) (w 0x1f4c4eb87c90e72 0xbec2c485ca8467 0xb2217cc5e50bd6 0x219c30f82f90d4e)))) (q (q (q (w 0x6fc04e804b1082 0x12ac23889c503d6 0x24043fa83a701ee 0x14dc37289d70466) (w 0x1ce4206879f0fba 0x1f4c15382d9139e 0x17320f5c7530fca 0x211c43e42338f2a)) (q (w 0xbe613282750f02 0x1fb4372823303f6 0x7ac39c81c7139e 0x1c742bc893885f7) (w 0x1e0438d89ac8a07 0x7fc03586c30a06 0x40c2c9823305f2 0x1f743f688230dca))) (q (q (w 0x71c4e787e50f3e 0x103415383fb0e72 0xbec39c81a50346 0x22120f5c75303d6) (w 0x2bdc3f24233956a 0x7ac17dc7e305f3 0x9840db892883d7 0x1f4c588871d09f2)) (q (w 0x1f4c29287e503d6 0x1ce2281c7e50836 0x276a292c5030fda 0x1f8a29bc3b5020a) (w 0x1f943e48af71392 0x2c942c183768b97 0x16449183c50fc6 0x172c3c08183026a))))))) (q (q (q (q (q (q (w 0xeb43ca861301c6 0x273c3e4871d01ee 0x1b9439c8503038e 0x7ae0f587e50a4a) (w 0x140c0f5880b0e71 0x25945ce829c83d7 0xd3c1c0837d046e 0x23b4055853486ef)) (q (w 0xe041bb828d0572 0x1f9438e80ab8306 0x2e1c0f5876b069e 0x1f943c0841b107a) (w 0xa363c087e50dfe 0x18644928a4f0dc9 0x7ac3b587390c7a 0xeb43e482f90fc6))) (q (q (w 0x140c55e88968a07 0x140e0f5876b081a 0x1f94292c56913a5 0x107430c890c8b97) (w 0x1f4c3f3859f0c7a 0x1f241fe840d0b96 0x18c22ffc2f90fc6 0x2fc416383e50616)) (q (w 0x112422785ef0cfa 0x1f9c2cf86410c7a 0x140c15282b30ea6 0x273c39c840d0f3e) (w 0x1f2414682f90fc6 0x7ae2ff81eb0ed6 0x7ae0f585cb0fa5 0x7ac3f287dd0079)))) (q (q (q (w 0x7ae25089b0807b 0x7ac25085690fa5 0xf617d803d0fca 0x2cbc4c7852d13d9) (w 0x7ae0758139027e 0x3ac4c780291755 0x7ae0bd81ea8053 0x7ae0f5843f0fc9)) (q (w 0xe12146c1810bb9 0x1094210840f0822 0x1ebc01e87bc85f3 0x2ebc05541eb83d6) (w 0x2702055c579069e 0x7e217dc8510c96 0x143c126806d0352 0xe5c2e085df04ce))) (q (q (w 0x16ec2eb8a6b00b6 0x5dc39f874b0c12 0xf4536840d0842 0x16e3a288e50e86) (w 0x5dc02d86551381 0x1d0c3a288e5007a 0x1a7c42b89c080b7 0x239401e817700b6)) (q (w 0xf417d87430e8a 0x1d140bb874311ca 0x296202dc41b08a2 0x70c24641f982ee) (w 0xea453942fb89de 0xc341568aa08617 0x215c49986de855b 0x26bc30381cb07cb))))) (q (q (q (q (w 0x5dc080826b0a1e 0x4041f286068397 0x1b7c14f864c87cb 0x5dc15687650bc2) (w 0x1cf439d81cb0202 0x1d2c39f81d306a6 0x181401f83e48397 0x1d2c0bb81cb0c02)) (q (w 0xd4c39e81d30e7e 0xb7a01fc73b0202 0x72e406880512f2 0x179a14fc39f0869) (w 0x6fc0d089c50642 0x22fc46781ff0536 0x8841f3429b80da 0x1744b085931196))) (q (q (w 0x204459681250186 0x195432586090b76 0x250c3a743219206 0xd4c39e81771566) (w 0x1d3a1f2c06d0e8e 0x2c4457d82130a12 0x11ac32a85bb0bae 0xf9439383ad0772)) (q (w 0xe540bb873f0a66 0x1d1c1a9873d0e8a 0xf9625587268427 0xf9446183fd13b1) (w 0x1d140bb8213093e 0x1b43a383530e7a 0x216c25787488427 0x16c3a184c70e9e)))) (q (q (q (w 0x16c4402844703a6 0x1b409385b70c32 0x1cf43a381770e8a 0x1d3a1f2c49f06a6) (w 0x1c9c1dc84af068e 0x14a424f83e5074e 0x16dc33e8589085a 0x111c21a80bf024e)) (q (w 0x16c3a183950426 0x5dc3a2806d03a6 0x2cdc1a9873d0e8e 0x111c216843501de) (w 0x1d0c0f883950426 0x74c1a9873d00b6 0x2edc38f405b8e8e 0x153c5a0405b80b6))) (q (q (w 0x129c2658c050c3a 0x2edc38f822304ea 0x1cf40bb811903a6 0x1d1c1fe805b06a6) (w 0x15b45b9871e8427 0x193445f890d0e92 0x1cf40bb82131206 0xff402d874506a6)) (q (w 0x20a02dc74f0e8e 0x155c2d385e3062a 0x193c30488110442 0xff448186550c96) (w 0x267419f833d0832 0x34a041c1770032 0x174041845108b6 0x16d459681250032)))))) (q (q (q (q (q (w 0x20bc39f874b0c76 0x5dc0e981011646 0x20e1a9873d0e8e 0x8843c484530bc5) (w 0x84e0bb86050c9a 0x1d2202dcae100b5 0x74c22882218b3e 0x10ea111c747081a)) (q (w 0x107c41383bb019e 0x19e433b8851100a 0x88c58884eb11be 0x16c032805f04ea) (w 0x1d1c3a28451081a 0x33e1a9873d03a6 0x33c38f87830119 0x1c7a067c5e90e8a))) (q (q (w 0x1d0c02d86cb16ce 0x222c2394347819e 0x1ac35680cf00b2 0x33e02d86cb068e) (w 0xd1e228840d083d 0x103457b859f0e9d 0x1d243a381d308a2 0x263a1d3c74513fe)) (q (w 0x3dc26e88970816 0x20140bd813f0272 0xff425083c50c26 0x1c9c3a48747019e) (w 0x222c3a1874513fe 0x16e02d86cb074e 0x16c067caf70e9d 0x192c28b88d280b7)))) (q (q (q (w 0x1d3c4e98222874f 0x1d0c3a2853115ee 0x1d121dcc05b087e 0x16c21f87430446) (w 0xf961dc85348447 0x5e4356814512e1 0x2c4445a84eb15d2 0x9d4253822308e2)) (q (w 0xf942bb874f07fa 0xd4c39e82d90772 0x1d0c3a381d308a2 0x88e0f8805b087e) (w 0x4444db8af90d11 0x5c40bc86ad028a 0x22d4275856b15d2 0x12ac4e984711622))) (q (q (w 0x1d0c22883530e7a 0xff40e9805b087e 0x129c11087470e9e 0x1cec57b874f04ea) (w 0x11441a9873d0446 0x1d0c206874703a6 0x51602d8745087e 0x88639d86d30861)) (q (w 0x1d3c25085690e91 0x1c7c5d7808d0aee 0x10fc3a28743028a 0x1c4c069408d80b6) (w 0x6409283bb00ba 0x18ec2da8083165a 0xfc4178b230426 0x1cfc3a582d90202))))) (q (q (q (q (w 0x1cf43a3817703a6 0xa6c33d403f86a6 0xff458884eb1692 0x88438f84a704ea) (w 0x1d1c0cb874f007e 0x1d1436583530e7a 0xfe02d84430836 0x176c135833f0a1d)) (q (w 0x1b144758321115a 0x204453686550c12 0x16e0bb89030c96 0x20e1f883a91189) (w 0xfe0468471007d 0x742069c41310a9 0x1b4031858b0b8a 0xf3c07d81010c92))) (q (q (w 0xff41028469118a 0x1cf43a381770942 0x1b2c067873f06a6 0xfc3a4808d0e4e) (w 0x13e4131403f8e8a 0x33e1ff888e811b 0x6621e80190ab5 0x16420a2c6a306ed)) (q (w 0x13441374197867e 0x84e03183c683a7 0x2c6201fc03f0ea1 0xfa0a8c1510286) (w 0x24d401f4221864a 0x9be06f8a788447 0x136a14dc5d712a5 0xb5a190c4710952)))) (q (q (q (w 0x292192ca210856 0x27521a9c9d50152 0x5260be814915ba 0x2e121a8c35113a9) (w 0x42c32c43778566 0xeee22884208773 0xf9607780dd0cb1 0x160c1c083510705)) (q (w 0x205a1c1c5830d2a 0x2ecc18b82e117de 0x10341538b290202 0x18ac31a85ef0bf6) (w 0xee21f3c0cb0df6 0xb5c0d88c53134e 0xfc630586648363 0x10660f68b1b0149))) (q (q (w 0x228220fc2ab17c1 0x12417842ff85fe 0x7ac37240498096 0x89e06382268857) (w 0x1b52218c8dd0849 0x166c316443b809a 0x113e33584668893 0x1b843f189190f55)) (q (w 0x12ae06586fa88e7 0xbb21d0c3a10011 0x5435486590576 0x12be01287b0802b) (w 0x4744b0882f0c41 0x133454944dd8182 0x5162bc81448a07 0x2bb4086807702c1))))))))) (q (q (q (q (q (q (q (q (w 0x10fc0c388e1027e 0x11845aa416181ca 0xf9e48c83e688c3 0x142601286fb0079) (w 0x2a7a294c71b1541 0x143a298c03f01e2 0xdb453a426784ce 0xb841fa82c686db)) (q (w 0x4042fc85ed1766 0x21a414f43f5854e 0xc4c594429f8012 0xab619e82ac8a1f) (w 0x4e2299c5b907e9 0x9e44f143b98772 0x4141d7843c84f3 0x112c29f885c8ab7))) (q (q (w 0x15ae00f85928ad3 0x163a2b6cbad0ee1 0x112622883130892 0xb7c16e80410005) (w 0x1e92001c5fb054e 0xa9c0f94041895e 0x108e0c0842283e7 0x1a5a168c2d1007d)) (q (w 0x1d5c2fd81f30dd6 0xee2257c2a705b2 0x6060c08ae5134a 0xac6009800f0561) (w 0x1dca02dc45100b5 0xfa1dcc771004a 0x2024185425b84b6 0x1d5c02d45838752)))) (q (q (q (w 0xe24158405b85b2 0x166e48c87a28713 0x18ca1c1c17f0705 0x258409245a78fde) (w 0xb9e0e382e68b6b 0xbaa0cbc33d032d 0x28ac4a780850832 0xca44a881171602)) (q (w 0xacc29286e911b6 0x5f40888af88833 0x10660be84188b97 0x200a0dcc2390371) (w 0xfa2f3c6ab12ba 0x1ba41c14327864e 0x17fe49c86aa8bd3 0x179a305c4cf10d5))) (q (q (w 0x15e437488bf1272 0x10fc364872b075a 0x17a43968729101e 0x17fa2f3c5250e5e) (w 0x1b242bc86e9158a 0x179c396864d087e 0x12cc39c45e78e52 0x14943978025081a)) (q (w 0x179c39685e90e6a 0xc241c444b38e56 0x12cc5674389858e 0x62c14c89f48967) (w 0x17a653489e88bcf 0x18e03180c70245 0x107a0e8c3ad03a1 0x3c401f441f8a82))))) (q (q (q (q (w 0x164142894a81e3 0xfc37481010ffe 0x17fe259872302ee 0x22c2ff84190e41) (w 0xff456287350d56 0x1cbc23483ef075a 0x464078803f0a4a 0x1cac259872302ee)) (q (w 0x40419487208833 0x217c00c45ff81ee 0x195432485bb100a 0x17fc59187310832) (w 0x1cbc01f83d101e2 0x12cc39181770a4a 0x10d200cc7390e56 0x2e1429c847908ba))) (q (q (w 0x64364843f1292 0x225200cc0f1007e 0x11e644b84198816 0xf0c24f839d0d69) (w 0x16dc01188930c32 0x31c4bd84750b66 0xf24310873312c2 0xc4c1e887310e4a)) (q (w 0x17fc20c87e88bff 0x12cc391817708f2 0x1cbc38b83ad08ba 0x112c06944198a4a) (w 0x1ccc4b0897a81a7 0x18842da83c90c42 0x1a7c2dd88571396 0x1c9438b84190d42)))) (q (q (q (w 0xeb406983d10e62 0x1cbc259872302ee 0x137409244198a4a 0x3ec2ff41258242) (w 0x204432489cb024a 0x190431c88050b76 0x1c941d680d30832 0x149439783d10e62)) (q (w 0x496259872302ee 0x29a20cc72512c1 0x284355808b02fa 0x28602c846907de) (w 0x147c00d87e90429 0x166416382cd0896 0x180c40288931022 0x176a053c3130c02))) (q (q (w 0x17bc163822b0552 0x92c05084190caa 0x1cbc05387a906e6 0x1c8c18981770a4a) (w 0x1c9439883d10966 0x92c4c640a181f6 0x1ea41b9851f0552 0x181c16384df0896)) (q (w 0x16e44498599100a 0x5dc18985b30b62 0x4840508126814f 0x3bc06e8629014e) (w 0x1c940bb8125017e 0xf44292872f0e62 0x10d2050c4b30e46 0x39406ec45d073a)))))) (q (q (q (q (q (w 0x1cac05086c9087e 0x1f9a00cc7390032 0x167c39a40a18c72 0x1034292872f15ee) (w 0x1ca4395873908a2 0x38c01f40198032 0x496189858e81c7 0x166210ac7f1007d)) (q (w 0x8ae2d980a708a6 0x251200cc0191841 0xadc01f43d187fa 0xfbe56b8854856f) (w 0x10bc21a86451755 0x29c0934419807e 0x112c48240a782ee 0xcc401f44798a7e))) (q (q (w 0x6ae0d5803e8663 0xfa15fc2c1057d 0xb4c01f42cf859e 0xc6618c803e85a7) (w 0xfa075c0eb007d 0xb5c01f42d585aa 0x35e06b803e85af 0xfa06fc0df007d)) (q (w 0xacc01f40e781ce 0xad615a803e8567 0xfa18fc31f007d 0x6dc01f41b38366) (w 0x6ee0dd803e836f 0xfa0dec2c10379 0xca401f4335866a 0xdd61ba803e8653)))) (q (q (q (w 0xfa259c937007d 0x284401f44dd91b6 0x16d6528803e89bf 0xfa2ffc951007d) (w 0x26a401f460793da 0x18ce510803e8c53 0xfa322ca23007d 0x2c3401f4665963e)) (q (w 0xa8e151803e8cd7 0xfa142c285007d 0x269401f467991a2 0x146028803e8d13) (w 0xfa34ac89d007d 0x21d401f426184c2 0x1a7e61e803e8d2f 0xfa354c929007d))) (q (q (w 0x7dc01f46ab90c2 0x3ce079803e83ef 0x22f2000c2c10001 0x20cc01f42c18582) (w 0x1ad643b803e8d5b 0xfa273c4e7007d 0x36c01f44db89b6 0x1b0e4d1803e81b7)) (q (w 0xfa364cb03007d 0x2eac01f41eb83d6 0x1b4e3ac803e8d97 0xfa014c029007d) (w 0x6c401f437786ee 0x10ae215803e8363 0xfa1c7c38f007d 0x9bc01f4325864a))))) (q (q (q (q (w 0xc86190803e84df 0x4d201fc181007d 0x14943d341818796 0x1ff409a46df8f5a) (w 0x27e41e246e98702 0x38461346fb83fe 0x1c4e0d182cc81c3 0x1c7608b81150cb5)) (q (w 0x53a38fc45d0561 0xe0c3dc414f818e 0x271c13047218e06 0xc7c16a47238966) (w 0x1914240431f856a 0x19a418385928e4b 0x19a60748982860f 0xde2012c0250079))) (q (q (w 0x165a01ec281031a 0x38c194418d8342 0x4bc18082288e4f 0x19140ec823704aa) (w 0x834029804f0c66 0x115441c83750422 0x12e415181b30a72 0x152c16c85250e06)) (q (w 0x1e8a029c7bb175e 0xda2151c7bb16ce 0x1a8434e80030cfa 0x494189855711ea) (w 0x65c623436988a2 0x3342f7800311ae 0xc32a84648007 0x1284092836909a2)))) (q (q (q (w 0x7c408c87b507fa 0x14c18985250f66 0x1ec43dd82a308a2 0xc57b87b88007) (w 0x1eea001c7bb0ee6 0xe00187bd1882 0x81a029cbb70f75 0x196c0ee82ef0666)) (q (w 0x1c0c1e5818101aa 0x81e2e5818700fa 0xbbc15c891f11fd 0x60406a865b03ba) (w 0x1c0c10381b50796 0xc3ae807d030e 0x1bdc10742078f76 0xbbc29584b91772))) (q (q (w 0x35432d81dd10fe 0x4c638483cb0262 0x1ef4098817b0301 0x1ec408c85bf08a2) (w 0xc3ae8053040e 0x239c4be41818f76 0x4cc15d82ef03ae 0x1ef4098818108aa)) (q (w 0x1ec4381844708a2 0x4643dd80530b7e 0xc3ae83cb040e 0x192c4a6862c8263) (w 0xc4c47a83e9099a 0x23c2099c3ff02f2 0x128457184cd114e 0x1ecc38187090f72))))))) (q (q (q (q (q (q (w 0x1adc3b987bb0a4a 0x1d741e587b1040e 0x4ca0c0c1310006 0x1ef447884b9035e) (w 0x1c0c1e581310302 0x14c2df80030eba 0x1adc3b981190f76 0x3182029c7b1040e)) (q (w 0xc3ae80530222 0xe3c1e5887280a7 0xca2098c2b301ce 0x14c09886d30796) (w 0x1eea001c0030eba 0x2a4a001c003175a 0x2e5427286510612 0x16bc32d40538ae2))) (q (q (w 0x149438185dd13ce 0x172c088817b0006 0xd844b941318f76 0x9740a541338ae2) (w 0x14940888361109a 0x4ce3dd8b050266 0x68c00d88c90711 0x175c2f781fb0e2a)) (q (w 0x237c1d886830bf6 0x1ec43c387b50d0a 0xa9c29287b3038e 0x9d43dd81330eba) (w 0x52e001872b0f72 0xff418485030a0d 0x203433e86010d7a 0x25cc19d8bc70bee)))) (q (q (q (w 0x1ee413a814b09d6 0x1cac3d885250f66 0x15c4099875d0006 0x95428841338f76) (w 0x13dc473414b92e6 0x285425a84d70296 0x4cc2b885450e06 0x2bdc3dd41338f76)) (q (w 0x232402f87148297 0x1e1c3da85f30b9e 0x22220c0c72b038e 0x14fc31888df10da) (w 0x2044536855503f7 0xda426884cf0302 0x114409283fd019a 0x1ec408c87870b7e))) (q (q (w 0x71c09987bd0626 0xa9c3dd85250f66 0x1cac0a587b904ea 0xf5c0fd41818006) (w 0x8c46148a6d0aaa 0x1ecc3c388111722 0x114413a83130a4a 0x1c540fa82e683f7)) (q (w 0x7ec103c5f30b9e 0x5ec2288125017e 0x71c3d881330f7a 0x14943d980030e56) (w 0x52c3dc82a70f76 0x5ec10341fb8302 0x1ecc001872b038e 0x81e3dc87bb0a4a))))) (q (q (q (q (w 0x7d446483b11221 0x7d613a8021038e 0x1c5402c882b026d 0xe8c0fa85f70b12) (w 0x235c4a381a10b2e 0x81c44988111652 0x6040fd87a301ca 0x1ec40bd87870f6a)) (q (w 0x71c09987bd0626 0xa9c3dd85250f66 0xc395814b0f72 0x16fc0728a4c8303) (w 0x1ec408c84510f46 0x4c20fac7bd02f6 0x5843d18125017e 0x1ee40fa86f90d6e))) (q (q (w 0xc4c0c0875d15ee 0x1ec43dd81330f7a 0x1ecc25280030e56 0xc39587bb0a4a) (w 0x1e8c2df84188263 0x46422384511116 0x1d72099c7bb0f62 0x1cac15282b30e02)) (q (w 0x52e0a587b88303 0xb8418485ad0a5d 0xa9436186b701ee 0x181c073868913fa) (w 0x52c098817b000a 0x1ecc39581c70f62 0x7d600187bb0a4a 0x7d441580e30271)))) (q (q (q (w 0x7d63ae813102f6 0x177c2c980af0799 0x74c01086b709de 0xbe453683e91762) (w 0x214440888570d06 0x17542eb83b10756 0x16438a89110b9e 0x128c27e87870f6a)) (q (w 0x1ec40a583fd04ea 0x1cac0e381310266 0xc3ae85250f66 0x4643dd81f50b7e) (w 0x1adc1ca8c26815f 0xc242f986f90c5a 0x18a40dd86c30302 0x4d407b882b000a))) (q (q (w 0x7d42df80e3015e 0x5ec29287b30232 0x52c001872b0f76 0x2be09881330f62) (w 0x1c9a099c13100a2 0x4c405781330796 0x1ef40988694815f 0x140c6024133815e)) (q (w 0x68417385d70d06 0x128c09883350d56 0x1ef43d8814b07fa 0x14943d9872b015e) (w 0xc099875d0f76 0x2bc3908772815f 0x23543de41318f76 0xc2419784030a7a)))))) (q (q (q (q (q (w 0x24e41be86b712ca 0x1e8c27e870306aa 0x2bc3b9813116f6 0x1ec43dd800302f6) (w 0x1eec05787730af2 0x85c2fe83408007 0x4c615b853a815f 0xbfa099c2b705a1)) (q (w 0xbec348414b90f2 0xb1c0d181a50a3a 0x9a46274181859a 0x7ee42586e483eb) (w 0x2262103c1010e09 0x13fc4f9420f80aa 0x10da10bc5570aaa 0xecc40288a91356))) (q (q (w 0xffc471425d89da 0xb8622e8aa48547 0x1cdc2a285711199 0xbec00c872c85f7) (w 0xfcc28040198e6e 0xbfe1f0846285f7 0xb52199c70f05f1 0x2c3c4934341923a)) (q (w 0xdd658387ba86d3 0xb643ab83070bbd 0xe26080855c860f 0xe3e19f833d060d) (w 0x2c821d9c0e5124d 0xecc493845f010a 0x1a7c00c43b382be 0x86e29f821a8797)))) (q (q (q (w 0x6940c088871625 0xb3428e82a90556 0x161a0c0c4a5058e 0x1d6a154c0f901fa) (w 0x114436f42ab953a 0xb3624385250fca 0xf3642888110ff1 0x186063806108e9)) (q (w 0x24820d9c1b30031 0xcbc2e3845f0006 0xb2a20cc57f0e06 0x1c0c02983fd09d6) (w 0x9d429287b30946 0x5dc58287b90032 0x10643b980030dae 0x12244cd85b680a7))) (q (q (w 0x1b426389b9024e 0xb2e0bb82750946 0x1b9a029c0530f61 0x1b5c22ac3fd00da) (w 0x14943d984a30006 0x1ec4029875d0032 0x10643b98b050f72 0x151421482b080a7)) (q (w 0x310402942b18ae2 0x846108801880a7 0x39e07381bb05ad 0x1c2a099c0d70265) (w 0xadc16944198d8e 0xff440f40d781ae 0x2bb420d84408853 0x122638f843288eb))))) (q (q (q (q (w 0x1f8425388c1072a 0x56c01786ac898f 0x1eb403584c7088e 0x270c3f0840308ea) (w 0x1f1c1bc803d0506 0x62407187190452 0x39c099879d0692 0xf6168852d0e32)) (q (w 0x17745cc86b50f39 0xa545b4413382be 0x66433c81ab0362 0x24fc01e41b185ae) (w 0x8d40d880190266 0x60c110835506f2 0xf607382d70332 0xf2073c52705a1))) (q (q (w 0xad416b83050af2 0x28941bd403d85a2 0xf2099c3490452 0x2edc00c403d8306) (w 0xf6193803c8333 0xf203ac0750031 0x14fc19c403d81c6 0x187c1a3890116ae)) (q (w 0x31454a8851100a 0x2e84441864b0c92 0xff43b082a7038a 0xf412f87cf028a) (w 0x640c487cb081a 0x15e418d87bf08a2 0x2bdc29281190832 0x886206859e8363)))) (q (q (q (w 0x208a11ac4510362 0x12940e386e901ee 0x142405f8bad0032 0x190431c85d710a2) (w 0x10341aa81830fce 0xf415381b10af2 0xa9c41180188507 0x1bfc0558766860b)) (q (w 0xa0c08c85250832 0x2eb400c40ab846a 0xf419d8bc7046b 0x6c43f386410bf6) (w 0x71c3684283881a 0xe0c00c86b908ee 0xe04132831b1272 0x1f9c32085d70506))) (q (q (w 0x103408c85250832 0x2ac0c481b10af2 0xb9462a81448363 0x46429284190ebe) (w 0x2ac0d881890af2 0x5160e3890e8157 0xa055c0ab0005 0x1eaa055c0ab004a)) (q (w 0x2bdc3d541b1960a 0xd942b642838156 0xd9445b42e58156 0x1c34374431b8156) (w 0xc2445785cd0bca 0x3dc0c1835506fa 0xa0c251803d060a 0x1b7c1728019038e)))))))) (q (q (q (q (q (q (q (w 0xc055804d0eb6 0x12406c40ab8636 0x10fc3af8a4d029a 0xa0e25c801881b3) (w 0x62055cb4f0155 0x7c2d4420d841a 0x1a940bb86b885cb 0x5cc0bc86d8860b)) (q (w 0xc6e2368bc882e7 0x11821a3c18715f1 0x12d43ce437b88be 0x14343c643818cb2) (w 0x11fc1c6819b175e 0x29dc1c98659096a 0x14f445c86148337 0x109c32d88651102))) (q (q (w 0xe5437f86f51566 0x195c29286710832 0x12d423f84cd16be 0xe3453b83930cb2) (w 0xe340ce819b0032 0x196425a8829074a 0x231a0cdc79d071a 0x5cc182419d8a4a)) (q (w 0xc1608a85ae82e7 0xa7a1c1c4ab0049 0x10142f3429f81de 0x38603b80e0871b) (w 0x1a8a1d2c9c10049 0x12fc1b344198316 0x109e25e84c486cf 0x22ba0fac4a303e9)))) (q (q (q (w 0x73c29b4461894a 0x5261a88148839f 0xbca1a8c3bd0049 0x6141a942f386ae) (w 0x9e62018278830b 0x2da1a9c17d0e45 0x5f40a840b7834a 0xd5e25d801882a3)) (q (w 0x62143c2870031 0xa2c00c42898512 0x6b60d680188517 0x620d5c1ab0031) (w 0xa4c00c427b84f6 0xa5614a80188527 0x621dec4b70031 0x12c400c4403895a))) (q (q (w 0xa5e14b801888eb 0x6213fc27f0031 0x1f400c427d84fa 0x1ee03d801880fb) (w 0x6203cc0790031 0x75c00c407380e6 0x7660ec801883af 0x620edc1db0031)) (q (w 0x77c00c41e183c2 0x6be0d7801883bf 0x620dac1b50031 0x82400c41dd83ba) (w 0x6610580188413 0x6f20f6c1f103d9 0x7c414e41bd83e2 0x1fe0f8807e8417))))) (q (q (q (q (w 0x8aa040c1f10101 0x6cc24041f18626 0x14d42bb86588457 0x6f214ec3810f3a) (w 0x8fe23e8481047e 0x194a1c0c1df0931 0x52a23ec75503ba 0x12d411f414b869e)) (q (w 0x12660ef82f0847f 0xe4c0cd823f0cb1 0x8fe1ab8b5c8337 0x66e3ce86590336) (w 0x1141d680631611 0x48c00d82c8808b 0x1e4056401b818e 0xa72164c0870512))) (q (q (w 0x77c426439383ba 0xe5c3f985928957 0x1f6429287ca895b 0x1b6c05587768963) (w 0xff44ac44b78a4a 0x12e63e387e10aca 0x30a225dc57d10dd 0x77c50744c588a2)) (q (w 0x25e0548096898f 0x8040e4802307a5 0x18ec46787171376 0x22fc440806d075a) (w 0xbee27682fa87a7 0xa7227bc27d154d 0x120a281c4c9012e 0x6f2284c3eb005a)))) (q (q (q (w 0x120c1f6823d005a 0x534024829c805b 0x43c085829c829b 0x1b413a88ba837b) (w 0xcb4418423d8942 0x3943e4884508be 0xfb619e80b6865b 0x1640ff81c701b1)) (q (w 0xdac0b8833b027e 0x1efc30185cf125a 0xc4c13a80e50a4a 0x632286c0ab0eea) (w 0x233c1e08027072a 0x362013c06b117e 0x24b41b581710676 0x1ae420080270c0a))) (q (q (w 0xc4c072875f02c2 0x143440880ab0eea 0x42c1d1829c804f 0x2bb409c81a10b2e) (w 0x2044013817b11ae 0xeb4189850d1126 0x1dd407285250f7e 0x1fa013c7c70156)) (q (w 0xfc576813f0052 0xa72014c0e502f6 0x1fe296841715a2 0x245c55a83ed05cd) (w 0x17ac406858905ba 0x3660e382a70bca 0x100c23881b512ed 0xddc03f899282c3)))))) (q (q (q (q (q (w 0x146028853901d6 0x310a0c6c2831311 0xdde09c813d00ea 0x26fc621807b027d) (w 0xdde0bd8377021e 0x94e10882530419 0x44408789bf036a 0xddc292812d0506)) (q (w 0xbc40eb8228825b 0xae63888a2b0572 0xf061ab828b0421 0x213c42682bb0725) (w 0x8ac1f18ade8727 0x14ac15f828308fe 0x1d41e0800b043a 0xe54451850e8017))) (q (q (w 0x8e416784850d4e 0x2c1418211046e 0x1dd429281ef00ea 0x103401280410156) (w 0x4b41bb843f0f4a 0x822005c75f0432 0xf12020c3570516 0x1f435c840117d6)) (q (w 0x1efc25083ad00b2 0xddc21f87a50a4a 0x876141820c83df 0x2c02087c503de) (w 0x290a005c12d0726 0x18dc2f2404183ae 0x94353850f0457 0xb3c09783008517)))) (q (q (q (w 0x13c11482b505a6 0x35c345404f83b2 0x1f140f7828b009e 0x1043af8acb15ee) (w 0xeb405587750e0e 0x10fc3d285250f7e 0x13e005812d06ee 0x82413f8acb008d)) (q (w 0x5040f787c506ae 0x87403a807d0d16 0x13c00583770e0e 0xbc40d78a2a8017) (w 0xb12023c7070ebe 0x1dd418982a70456 0x14943df83ad0156 0x10fc3d281b3004a))) (q (q (w 0x13e00581a106ee 0x1d7c02381af0081 0x4b4383800b009e 0x2432023c1b50017) (w 0xe54200846d13a2 0x8e40dc86b908fe 0x83410881bf0512 0x1f1425083ad0506)) (q (w 0x13e29287bf0782 0xa0c02780410419 0x11c005807b0e0e 0x10414182528083) (w 0x2c002807b008e 0x2b8401480058a4a 0x9c474400b887e 0x14943df8005094a))))) (q (q (q (q (w 0x9e21f8ae10f8a 0xa628782e511ad 0x10fc19640418626 0x36441181050082) (w 0x2b843e2800b054e 0x4643e0841b087e 0x2ac3ba85250f7e 0x2ec480400b800a)) (q (w 0xa9c0e389470e36 0x40c2c9822b004a 0xa9c04e8823038a 0xeb425287c10f16) (w 0x10620685250f7e 0x123c0d485151211 0x20442c4866305ce 0x12942f985f710a2))) (q (q (w 0x267c0ff4047838e 0x23f42eb8171017e 0x24245fa86a109f6 0x123c5ff851509da) (w 0xc542688275038e 0x154417d8620809f 0x21444088677033e 0x134402786611152)) (q (w 0x170402382dd0466 0xeb425288670b26 0x3dc012840d038e 0x26ca023c8230206) (w 0x6a2027c39900ca 0x214440882e71212 0x199c33085c10bae 0x147415789e50b26)))) (q (q (q (w 0x9420680470a32 0xeb40e38275009e 0x14741fd4047894a 0x2bdc3e28047039e) (w 0x2c3d2840d0082 0x2ac3ba87c10f16 0x14943df8005094a 0x44c086829c8017)) (q (w 0x2c2da875e8083 0xb1c0248b7e808f 0xbb417882a503da 0xdac496833b02e2) (w 0x13e18986090bde 0x27620686410fcd 0x78c0ff8c43133d 0x13c1af82f1037e))) (q (q (w 0x24b40b885d704ea 0x27408883130c12 0x12943d28025008e 0x2bdc3e285250f7e) (w 0x2ac3ba800b0ebe 0x9c0284005800a 0x2c3af8005087e 0x2e3e6807e800b)) (q (w 0x1f1a013c1b309b9 0x1f409a4005800a 0x13e15d88ec808f 0x14609a80e50881) (w 0x90203fc2e51651 0xd9c28040bb861e 0x434027411383a6 0x4360398ab0809f))))))) (q (q (q (q (w 0x4b617582550411 0x3fc1da89630fb5 0x8a40d5821081ff 0xba2097c1d90096) (w 0xa720cfc47503b6 0x26004800f0026 0x3e1de81b30909 0x4e3e987ed0ed5)) (q (w 0x11642f80450879 0x29d2097c12f0411 0x1f9c28f8413029e 0x1d403d819a829f) (w 0x1600287b08353 0x29ba0d5c46f0791 0x2aec00441b9845a 0x1c006829c838b))) (q (q (w 0x9ec13040078022 0xd540bf8379050e 0xa5443e400d864e 0x153c2a140118af6) (w 0x4ea0e7c44b08a6 0x14ac1a041e381c6 0x7be242847f072a 0x86c31084cf0aad)) (q (w 0x24f41dd421b97ea 0x87622888511022 0x25b200cc2930031 0xf7c203422b8526) (w 0x2b604480ad048a 0xe02116c0050db1 0x592119c4c70a56 0xd3c178823300aa)))) (q (q (q (w 0x156263852b03be 0x4e409f810b0351 0xf8c5b882d68217 0x6cc23f84810066) (w 0x8a20b2c4710806 0x6cc0cf8033063e 0x11d400384710642 0x13341ca83cc833f)) (q (w 0x8e60c38aa48467 0xca0dcc1b905ed 0x36c36140338c66 0xb2c20e84ca81b7) (w 0x36a120c3fd0f12 0x2fb45334245864e 0x116213fc38f04ab 0xa2e40287e704ba))) (w 0xa6c9fd0299 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537709519003701),(1,1253462),(2,1253472),(3,163),(4,204),(5,66498890031627178523959444),(6,106113744142376),(7,1085497265722130472),(8,132504104411176),(9,76170812957718852141391897),(10,72542818049827336828797060),(12,70124818728548651848761384),(13,93097618525725993520513029),(16,4169401036213244305413),(18,8322211925),(19,100615246479400),(20,51177813346913291423969205097666371590),(22,584376010969011970168548925481),(23,108313439240333),(25,8560244116687334580276),(26,127008761045135),(30,12953264180),(31,8855410017022669627444),(32,100615582834820),(33,13208337187768711176199),(34,56830176109915692101598325660096602134),(35,5903647236803349585960),(36,104465886683271),(38,1121512867729973332),(39,106115154256019),(40,9150562429650276106376),(41,16980582486),(42,1044962120096473128),(43,16175128711),(45,309519165886895821522853093401),(48,18135842833758628912242693),(49,1261037034399776773),(51,84628386433217748785111057),(52,31435023104301719850500113),(55,487341180580491557492088282609732657807376),(57,79723788034088),(58,84121834545192),(60,79723788017704),(61,84121834528808),(62,84122371432488),(63,6247190149987231109240604946784262),(64,684622468900487209),(65,3837359664329499344904),(70,8523251542751781896334),(73,9150575955843663265940),(75,544756488549360165234882478215),(77,84122774044726),(78,237501424525397),(80,228705331503186),(82,6494042131851214160008),(83,1393940871747516479141375800033539079272562696),(84,8117436684477937098892),(85,16711688345),(86,594268044864537546374780166280),(87,3910998008641085620268),(89,12544200348019135275027),(90,139104932823228),(91,51509734987502575441508606129801043986),(92,990909028627644563),(93,1387177408666705940),(103,12101532540045724295185),(104,3099161102320341663748),(105,4612122917624860950560),(107,90170222338100),(108,6267544374017579297857590547357737),(109,1080967273655443508),(110,118761551667348),(111,117107988783156),(112,882795697186939013),(113,10268876852),(115,138001326964788),(117,117108257234996),(118,1080969473349263401),(120,14295408692),(121,127557644099636),(122,9445872513898264248482),(127,31133049957863237821300743),(131,103366367688835184147349508),(132,124807321936022),(133,7969714099905477648424),(134,6493974569610130808872),(137,500916415587235269225560750272547620503593),(146,4612100396326712680468),(148,16980574449),(149,118759537975444),(150,574461306725703301763538632744),(151,574460399773021121163970379816),(152,959349193935314996),(153,77380476696671216616177826),(162,257522660963008507887502041096),(164,7121294481851969314957),(165,77380144821913824970334370),(166,65289004846184688071655570),(167,465557455375871997211187723817059923337241),(168,58337681405919667629990028),(170,74961518230264142246387863),(172,120958896734348),(174,1139543209829441698),(175,136349710737540),(176,127007888285736),(178,9298240004068003446824),(180,6493974575108024533128),(182,1139547060670472385),(185,83572547919905),(192,487335527000796358573901588477979444715540),(194,66498041373286456242569352),(198,136903493099560),(199,9445602264932789985425),(200,31435023104301719850483720),(201,28317776302989068642130713966038496449290116964356),(202,1126004373065261239),(203,14352044306644888641580),(204,16711876648),(205,80273342496821),(206,141303955112000),(207,1085494518016802856),(211,1315075283132653572),(212,689131016530862120),(213,2292174755704676234238833057022001),(214,95118829854760),(215,11611185192),(216,1139547609150390356),(217,11073388584),(218,11074052136),(219,11611185204),(220,7464206540633064714832879181865006),(221,11074052148),(222,10268893316),(226,1085464277958140040),(229,15237402456538739040278),(230,257522661221262924919569956886),(231,4103507276490550193379988303330092996650025004),(232,124832438029156795439038504),(233,13577366650331427348521),(234,262470492369517728868474404903),(235,100617059360808),(236,96218475716648),(237,127005338427432),(238,100616522227752),(239,127005875298344),(240,127004801294376),(241,972861642218995764),(245,138548733771828),(246,1035923583015108649),(247,841870561897551867150017929268),(248,382498151756759435198178190410558245904404),(249,130868618329269356340879401),(250,13577312601638340780073),(251,1116993323170693172),(252,106390084249001693230407705),(253,9297843639466133823521),(257,1135007721545826428),(258,4169428084752130506774),(259,26296350433634148407255060),(260,1044931881714614312),(261,8855234388183684874281),(262,1044926384022028328),(263,896320791733747847),(264,1044931881580167208),(265,12101532530699741110277),(266,104465886789684),(267,63145591211940777074078479154420432956),(269,8032775075259019681438149892390972),(270,15385147560759206051860),(271,1745093),(272,4169428084752466501717),(273,869298643609600052),(274,123622995615119366364069913),(275,2150158270771006118239077379776518),(276,102266259734690),(277,869299194304798760),(278,786456),(279,13577312605488242360365),(280,15385147558008279416877),(281,15385652018895737552981),(282,16711688232),(284,8117490733720175542417),(285,9445755388969857966240),(286,279805581116707001826910928921),(287,16712081448),(288,58492684724692180905938662918130573337),(289,138554573168781),(290,1080970022434512948),(292,6004321182859828938078344638955526),(295,7464659628803211030386869069488136),(296,4095654600562530762796),(297,70126183859667699789512744),(298,841888691062047214720103292933),(299,1139516820879065248),(300,31435871731111196889497625),(301,16980287540),(302,15237519568823500070991),(303,548888),(304,95669055668276),(307,8194885793540530675556662273974297),(311,9298118361792853803060),(316,508960088569380881),(317,106114751782952),(318,97318524297256),(319,31060210447868074948668515386345249033307017256978),(321,16712015912),(322,1085464827848171572),(323,106114751766568),(324,97318390079528),(325,562167075479499767774363877153175889346626),(326,84122572824711),(327,1085473625552068770),(330,132504104607784),(331,132503030603816),(333,1072144329443128163047143702532),(334,9798992004),(335,14497259653),(336,1139543209560957090),(337,193520556580881),(340,14351864157159685283844),(341,9298113876332685008950),(342,4611978784842451255318),(344,16980582640),(345,12282388532),(346,12550823988),(347,12013690932),(348,824253300681654312),(352,623988277804234894565006475317),(356,7674624745369370665000),(357,34155954870277359087591444),(358,1135034113918247005),(360,103366039601204),(361,97867541938228),(362,846774597487591476),(363,103365100077108),(368,7859236316688711581841),(370,3099219650765100589062),(371,89464680079549716725309476),(377,842273746370871440),(379,3910998008641286946860),(380,102762605791365006471888902),(382,7121240438656440869006),(383,138553297895621),(385,34155991763780351859884040),(386,115461003051155),(387,402911936814849507324783453167166844715012),(389,12101532540046865457160),(396,106115557187636),(397,129749016420389),(398,1139516821281816738),(401,3800277004653611393031),(402,8560266648430977515572),(403,12953559092),(404,100615381483572),(408,12684992564),(409,8052958443916356020440079561826310),(410,16980090932),(412,32039855025580842439712786),(417,3910993502292410744876),(418,8523265057398753345686),(419,84122707042437),(420,106115691282594),(424,3800466176182483124262),(425,8117351107837740326964),(428,1130524467044843668),(429,1139535514053419196),(436,16980574401),(437,96718677764131257546350633),(438,6936846554941240802716077688799236),(439,1387177408666705956),(442,188033132191766),(445,16980353108),(449,12544222867120810532889),(450,32039855016569794759639046),(451,10330568524684251570196),(452,3210048751038095368212),(453,26106183779),(454,1085480223091335304),(456,950348591616016516),(457,100615381352488),(459,14942245541958624911366),(461,1459212463857246212),(464,1613957),(466,1585320400987529248),(467,1589839394113216572),(473,1139547055435473041),(475,8376892688969767052951997208797193),(476,139102449565760),(478,16175145000),(484,15053020595190753755202),(485,103366374359080),(487,47830903496711),(488,13023910279977951084612),(489,8539151965798574574463154324316185),(492,1139540463332327612),(494,66800715491499987898056844),(498,131955690741894),(499,37782510923167361879416857),(500,1585320401322909713),(503,37782510945686460534587424),(504,77378373754333264455401622),(506,8681180827412480528035263201615892),(509,3800421137435417001991),(513,15638257704),(524,1153027619761176721),(527,126035128822244115048996883),(529,936832844864520327),(531,4132561606655657492524),(532,131951059804241),(533,138546787024920),(536,1481734860644581396),(541,1121512867729408024),(548,126039076547078578135113781),(550,10330559516385485201430),(551,37782510945671615986565152),(554,34155991763765507446349849),(555,262472305979671137239970709570),(557,188022327271443),(560,1860043276791767081),(569,623994323171112632275012427829),(570,132506789404712),(571,131956831232041),(572,563003285842657312),(573,3837359654980496269320),(574,58034601211620937035071528),(580,1080981022651744404),(581,13208364209916567371863),(584,279807698139001511263187812377),(585,37783470270965980770877486),(586,8892375605648100352162),(587,34155954870289454655078425),(588,1040435979809374248),(589,1085495069048881318),(590,14499438108649850052614),(597,127005875159080),(598,1002834193910409017964586123268),(599,589386673542740154712599896617036934168580),(600,876646),(601,103915527094324),(603,136896043286552),(604,7464553206765949362589355941044265),(605,1139543211641372736),(609,1035880694544670745),(610,114852565035850290759737397),(611,1040437629077045288),(612,14295687315),(613,12101532530699741241369),(617,1639371844329447468),(618,9150274191577006022788),(621,1085495068713132084),(623,103363288014900),(624,1657456611449176161),(627,1017926228882333748),(628,1135039063399170220),(632,1648378493358686254),(635,7674633752568625463336),(641,36558090552372158076407597225940713604),(644,1017926228882071685),(645,115154243070420634778779670),(647,11363757335096324431892),(656,1896082519909613618),(658,2040039),(660,8194355942810861777645007618179094),(663,11806353092076122742801),(664,117110941712436),(665,5699666615675684975715017262571540),(675,34155733486817281692606484),(681,1711436585125814331),(684,8782540869556344792471200375939080),(685,188022327271431),(687,124257968726189),(688,9335043388883439091857),(691,77380587498735597725696160),(692,563003285842821180),(693,14942159957622517809158),(697,139104395894989),(702,141304224686144),(704,141574580437472459415200891464920724668441),(705,3837359664329499262984),(707,1751936540138848260),(708,3481897),(709,1769950938648330244),(710,1787965337157812228),(711,4612100396326377136148),(712,1751958533056086060),(713,1823994134176776196),(714,1842008532686258180),(716,15385147558008749203476),(717,64077680562490220864774169),(718,31435871731111196889522198),(719,4169428084752466501714),(720,279807093712908628154984661040),(721,34155733387751285439406105),(722,15089733919008555704326),(723,10367579129515149041681),(725,136905372795073),(732,3514649),(733,3547417),(737,3350821),(740,15385147558008749203492),(741,100615582785669),(744,13023869716791220813832),(745,257506036793998641153001570312),(747,3547433),(748,14352044320389790793794),(749,1783483730447679532),(752,1842030525603495980),(753,14942340130748496445506),(756,7464694291124163338986240199745558),(759,3547445),(760,27112816739),(762,77380587629354832205881492),(765,3547447),(767,97868145918004),(772,3547457),(773,6653432572926306143540192748372038),(775,3252549),(779,3023177),(780,3481929),(781,2941257),(783,27381252195),(784,14610298737421724516418),(785,3579028660811978711062),(786,132504104698001),(787,1878068121400131634),(791,1153027620096827559),(799,3514711),(801,6247145584145743035067464222392326),(802,124805576818740),(803,1585335794821341216),(808,4169401045560368373792),(812,131951194325124),(814,11437445226701668032534),(815,8117526762517664243845),(817,3481959),(818,12282339380),(820,990910679572750469),(821,11946467380),(823,1261043631469527057),(826,4169401032364349661204),(830,3481969),(831,309519165554831896453243502624),(834,279807698139001511263657599014),(835,1121528813534683332),(838,3099219650764966346758),(839,508966136084504593),(840,51177427936563469212387987540404125700),(841,51177427936563469212387987541813526534),(843,12617670708),(844,2031820),(852,783716505988833332),(854,8117526774614708133940),(857,139104865722581),(866,4612194975767178092576),(868,117109934825524),(869,116009483796532),(879,14227914836),(885,11437373169107428777991),(886,27808503967441504128147476),(887,15975344272682642743337),(888,9445602257235134111805),(889,31435465893740974772355080),(892,3579082717203525869585),(893,54504352009753514187822073206347735048),(894,1139543212379611298),(898,18135916674775919785852948),(905,11363464594522804396052),(909,14905446628856175190060),(910,100615448461398),(911,16107938005),(914,1044942876696543284),(921,15089828501747556081668),(928,26296350424615403810635796),(934,1711436585125765173),(939,1491011),(950,508963389251969091),(951,12618428730957686685735),(957,3837314624484330881032),(962,6004316231099044674818780978003976),(964,12987016787981905698841),(968,136349105725449),(969,262474118076966323544475885574),(970,1860043827621584934),(972,31435650392705808942235656),(974,136349240836228),(976,31435023104301719850500104),(980,96718677692073663508422681),(987,13209409119247219351639),(993,31435871731111196889522201),(998,120960776315013),(1003,972861642084851847),(1007,1040432131183337622),(1011,188023401275474),(1013,1139548160517644349),(1014,463918594066292761),(1018,188022327517206),(1019,26296424243129542303227924),(1021,227054990180374),(1023,3210048738393241862152),(1024,129757943185621),(1026,3383639),(1027,2810185),(1030,3383607),(1032,3416445),(1033,4612194978516762591264),(1034,1071984270166614182),(1036,1153060609606951132),(1037,1080990367291875392),(1038,959356890315292805),(1040,1040435979809603719),(1041,3800421122591674408982),(1042,138001461469350),(1043,1531274456680013844),(1046,3121521),(1047,436896997912608790),(1048,139104932954332),(1050,972894631259308211),(1051,1000352269977598010409483690016),(1053,846779545021481100),(1054,141303955292224),(1055,869279400746729614),(1057,421967749017635955110772473907013205827606),(1059,17247993920),(1060,197369250111570),(1062,12282282134),(1063,12282380438),(1064,3416405),(1065,140754468700333),(1068,2892097),(1073,123314344747334449559617602),(1076,14832803973),(1077,99143871166979902219583558),(1078,3023207),(1080,262470492037476332793191841836),(1085,1116971878934913049),(1086,140750441808025),(1088,12101528030948404568089),(1089,3579082728200118861844),(1091,2150190453584585897409895756611588),(1093,84122639433780),(1094,990879888885047436),(1096,16980574396),(1097,3416373),(1099,1540287703248683030),(1101,855768051907453070),(1103,45640786973546038176194568),(1106,188023401373783),(1108,3383655),(1109,116010759012502),(1112,508960088569397265),(1113,127558517137613),(1119,3449161),(1120,3837359667078345818120),(1121,31435650392705809076453384),(1122,3837359660480604667912),(1130,4612235510913945960508),(1131,1387141674270367780),(1132,11990861078954968186946),(1135,13577312605487772336169),(1136,9187437903399185727636),(1139,139100905914530),(1141,13023815693936053395461),(1142,106115154460822),(1143,3210102794234831880214),(1145,124830151204916428095807513),(1146,37782916796576829731733536),(1147,9445818439364641046688),(1148,3579082717203660242976),(1149,1630342),(1153,1585329197751697440),(1155,138000387637410),(1157,3514697),(1158,12101573075742046683204),(1160,34155733387751284634075144),(1161,419248647526212502388084480795719975976966),(1162,140750441808034),(1163,1396163716931960851),(1164,4612122914324849532953),(1165,8782540868951955669640180626825224),(1169,12101573072442370629640),(1170,12101573072442370629657),(1171,16980574420),(1173,3837386685925652897799),(1174,11806425149670160670752),(1175,1648378493358686247),(1176,12101573076292473503812),(1180,140750441693329),(1181,120960776315027),(1184,279807093712985204193264795680),(1187,11363757328498919055401),(1193,732948758678933967724783665156),(1194,1747425245675167748),(1195,1010196854899879905402200621122),(1197,132506654974148),(1199,139102449483830),(1200,1787965337627672585),(1203,139104932765849),(1204,1139537712271302818),(1205,10330424401798990340103),(1207,19647258394216945212899336),(1209,140754468847806),(1210,34155954870289455326109718),(1211,1044959372659425413),(1215,3579060207452397240342),(1216,990909030103941253),(1218,1974503),(1219,32040334654437557770166290),(1221,8855229876885664153736),(1224,12654975394653657178120),(1226,855771900198150286),(1227,972865490711134229),(1228,118757524684948),(1230,1261061223655587857),(1232,720660062951104521),(1242,13614165527149926465544),(1243,104465886814355),(1246,10920981424784978264089),(1249,1116998822943662096),(1254,1535784652907249672),(1258,106115557081250),(1269,3800443658184345960468),(1271,1337599329254555670),(1282,13577312602188096593959),(1285,140754468929724),(1286,1126004373065261234),(1291,126458065109075),(1292,131948912369735),(1293,1044962122310688903),(1295,9445804949457486725286),(1301,105015642783906),(1302,140754267127919),(1307,136354877808745),(1308,6494006103054195196039),(1311,25389877416324768745963524),(1316,106115154362518),(1323,1085473625686278304),(1325,869298094457880736),(1327,1711436584052031547),(1329,140750441906352),(1333,114859759342597481028755488),(1334,1711436584052072507),(1336,12101532530699875459097),(1342,139104395952316),(1345,3837359660480470450184),(1346,2109531547609381942350203314241544),(1352,3579082717203525926944),(1354,15089819494550180372486),(1364,8892267488468502978700),(1365,140754267521199),(1366,140754267545775),(1370,11437445232199360462895),(1373,8892253978219376681096),(1375,14020088513050138124341),(1377,193521630584924),(1381,12819202210),(1382,1085494516742758562),(1383,16711876801),(1385,188024743452694),(1386,3579082729299630096406),(1389,9187559531922454118424),(1392,16712081624),(1394,118757524643975),(1396,279807698175895011507852148768),(1399,37782510945686459863269398),(1400,132504104599705),(1401,136349710721158),(1403,2040049),(1415,16980287681),(1422,1855540226450571272),(1424,120956413706380),(1425,4612122917624860639254),(1428,1387141674270367764),(1429,16980345025),(1430,10330613566177009647636),(1439,1950091627557437460),(1444,111225344864159681416273961),(1448,16712007873),(1455,1139543212446990500),(1464,1135039063399170237),(1469,140754200207513),(1475,136903426318488),(1479,1000352269719158943043713048608),(1480,15385147560759206117436),(1482,9445872507299181199522),(1483,1860034479021023257),(1484,9150539911652139253908),(1485,131957436235919),(1488,1585335795895246933),(1491,2150158273491163044391430960373764),(1515,1860034478551121945),(1516,116561924366485),(1523,1711473419906539573),(1528,11363487112520941248532),(1534,1153058959735447742),(1538,111225344855152482161532969),(1558,14905446628856040955950),(1565,1153060607593136290),(1572,7010550962617083674769),(1583,623994323909180582197724250245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c0ea830f0ad1 0xebc1d683fd140a 0xe2c20f858683ab 0x6941cd860d0b22) (w 0x7544de81fd04d2 0xeb41fe81d300da 0x93c08941d5875e 0xeb40ea84cf0e9a)) (q (w 0x1b449284cb0616 0x63a089c81107fa 0xf5c213418f869e 0x65e0cb8954849f) (w 0x20445c884d30aad 0x17c1c2429388a2 0xafe153894680bf 0x13145c88a6d049d))) (q (q (w 0x93e189881108a2 0x2cb2162c30f14bd 0x1d5c2c9839701f2 0x1dc0e240f985b2) (w 0x7ce18981f2859f 0xb7603980790cb1 0x66a174cc2d0d21 0x1cc03c81530282)) (q (w 0xa5c55d845d0116 0x36003800c80e7 0x2aea0cdc0e50471 0x73c0c04187830e) (w 0x2ee05d83fd03a6 0x60614b817d0389 0xf645af41c580fa 0x2d24128836a839f)))) (q (q (q (w 0xefc02f83c48473 0x1b0402c818080bf 0x1b02093c66f024e 0x220c0c3ff038a) (w 0x94628985231166 0xa5e1fe83d108d1 0x11fa175c4a10db5 0x7c0c942ed8806)) (q (w 0x235c287833d04e2 0x17bc3d48373156a 0xa9c18986090bf6 0x5dc1898650803f) (w 0xbee07286da8327 0xa72180c5590ca9 0x12e218fc28d068e 0x11a4184864f0cfa))) (q (q (w 0x1f841fe84a70ca2 0xa7401880ac8643 0x55c086814105ba 0xcdc10c817d0ac2) (w 0xc600380890512 0x1dc43ba84510f01 0x206426b82508113 0x29613e80a4815b)) (q (w 0xd2c2b1862f1049 0x1c2bf832f1876 0x1f8c22887aa821b 0x1f4c22887a682af) (w 0x9f618b871284a3 0x15f414a83bd0159 0x8e011839a815b 0x197c04280790309))))) (q (q (q (q (w 0x11ea03cc00702fe 0x25a144c6c10f22 0x1c0bf84050116 0x1641c68790812f) (w 0x84e1cc8212865b 0xcde2c486190df5 0xcf6208840f130d 0x2b61b286b30159)) (q (w 0x176a1a0c45d0011 0x2a21a5c30f062e 0x1c17e80a30e3e 0x1e2425383008147) (w 0x9d40bb854700da 0xe6421882128153 0x8a600382288427 0x245217ec0070691))) (q (q (w 0x1c4834301800e 0xd5e00388e68693 0x88a1afc0070965 0x1c4ea4223800e) (w 0xdde0038a2a86cf 0xe4218ec0070639 0x1c1474381800e 0xe160038acc851f)) (q (w 0x24e212bc00704ad 0x1c5ca438b800e 0xa160038284871b 0x1aa2130c00704c1) (w 0x1c37e438f800e 0xe6600389688723 0x572150c0070541 0x1c07a415d800e)))) (q (q (q (w 0xed6003856081eb 0xd121ddc0070acd 0x1c24a4345800e 0xf060038418877f) (w 0x5421e6c0071595 0x1c0c24151800e 0x5260038148830b 0xfc21a9c00706a5)) (q (w 0x1c09943d1800e 0x52e003814a8267 0x4ba1ebc00711ed 0x1c281412f800e) (w 0x4b6003812c87b3 0xdf2003c0070571 0x3540d442b985fa 0x2bca06ac13d0272))) (q (q (w 0xd1c3ce413d95ca 0x20ec11442fd851a 0xcda1a3c0a506ae 0xfa4574864f09d6) (w 0x129c1fe806b02f2 0xa1c15c433784ea 0x26d215cc30102fe 0x7d60fa82690386)) (q (w 0x29c2134c9cd0849 0x214430c8421067a 0x1b413485b30b6e 0x10c30d805e84d3) (w 0xbe428d840f0762 0x1d6a021c4210166 0x934057404d809a 0x2be42884ac80bf)))))) (q (q (q (q (q (w 0x2ce3d389190fa5 0x9d45a483d30cf5 0x80401183c6849b 0x1a0c33d85d7117e) (w 0xda43f240238a0a 0x17a402242f98efe 0x20145eb867d0b72 0x17942f585ed101a)) (q (w 0x1160808b290fee 0xebc2ad88071261 0x20bc08f8582867b 0xe5419e85a50792) (w 0x40402280bf086a 0x68400c404587fa 0x235c0f08a1b0d82 0x16c42f28659133a))) (q (q (w 0x11c40b088f31276 0x1e6c2228045093e 0x40422387e10fb2 0x1f1c3dd86e30ed2) (w 0x169429983868033 0x24ec3e686590072 0x4042c184450792 0x1dea022c4a700da)) (q (w 0x11422b83a907e6 0x1e6c00c806d094e 0xbe43bf87e10fb2 0x1da4080841b088e) (w 0x1f1a00cc7bb0dc6 0x1f4417c801908a6 0x40415388428033 0x18fc00d836c808b)))) (q (q (q (w 0x17cc2fc88930b72 0x4041538453008a 0x1da400c87c7062e 0x1b8c3dd87d90f36) (w 0x87c41a401985f2 0x132432c88210d32 0xd3c22384450f9a 0x5d4541401b8efe)) (q (w 0x10b43608791072a 0x154296849f0456 0x62022c34f098e 0x1f1a00cc7d10036) (w 0x6617c80190896 0x152c00c82cd0f8d 0x17a00cc7d105f2 0x8c45cb8bd7058a))) (q (q (w 0x119432586491022 0x1f843ec87c707fa 0x1da4153801905f2 0x44a00dc7bb0dc6) (w 0x3dc2558055894e 0x19f42aa85170872 0x175c4088805117e 0x192c324864d0c9e)) (q (w 0x1e6c1fe84650caa 0x1f8437187bb0fb2 0x17e20d87c705b2 0x1f841fe871f0089) (w 0x175c45f867d00aa 0x1954325864d0c9e 0x1f1c22283fd08ca 0x1f843dd87d90f36))))) (q (q (q (q (w 0xc2420d82d90dc6 0x1f1a022c7d100be 0x209c428864b1742 0x6c02287ad0196) (w 0x1b8c3bf87e10f76 0xfd200cc01905f2 0xff410283c5023e 0x6e08084a1075a)) (q (w 0x18f431f86190f8e 0x40417c87d906ea 0x6437187690f76 0x22c0c240458fc2) (w 0xb7422386990456 0x192436089251586 0x18f440281750c32 0xd3c1d68375040a))) (q (q (w 0x13243f087bb0f8e 0x1b040ba828880ab 0xf6c41a82ee80bf 0x22c32c83d91472) (w 0x1a64051871f053e 0x1114264805501ee 0x12843e3805f0316 0x1b8c3dd83ad0fc2)) (q (w 0x663bf80450032 0x10341fe84511105 0x643d680cb0f8e 0x1f8437187bb05f2) (w 0x18844b0896e8033 0x5dc409882f0356 0x2c8c38280c10202 0x43f28313055a)))) (q (q (q (w 0x5dc3f087d90f36 0x1b8c3b481010032 0x8143e840458f76 0x640bb87690202) (w 0x1143f087bb0dc6 0xf242d28740808b 0x154a02ac3cf105e 0x9c415283431226)) (q (w 0x1ea41b982ef0496 0x3ec30485ef1022 0x15432a864b01ee 0x64c0ef83cf08d2) (w 0x1eec3ec879b0896 0x1f8440983fd05b2 0xbb202fc1770626 0x23d40d084cd08e2))) (q (q (w 0xff402f80a90cfe 0xc4c02281770fc2 0x643dd80010fca 0xa2a02fc7d10dc6) (w 0x11a414b864907aa 0x106c0bb87d90f36 0xeb41fe8487146e 0x22941db40a98f76)) (q (w 0x1e244618649100a 0xb640bb879b0152 0xeb41fe8487146e 0x482054c7bb0fc2) (w 0xf2402e85a503e2 0x5dc069882f0f42 0x147459f405d875a 0x23142c08655023a))))))) (q (q (q (q (q (q (w 0xc4c409805d08d2 0xff41d685a30152 0x5dc3dd87d90f36 0x121c3f08a3705b2) (w 0x1eb448c802480bb 0x1eec022805f00ba 0x20da00cc0190dc6 0x1162c986410c12)) (q (w 0x2ca200cc0190f8d 0x16c444981cb0de2 0x21ea02ec1230b66 0x2fc3e387ff00e6) (w 0x5fc34c832d00ba 0xeb437187ed052a 0x17600c857b0f76 0x1e743ff809710f5))) (q (q (w 0x13241a0832d053e 0x1da434c87c7088a 0x1eec3e883ad00ba 0x176371877f0032) (w 0x17402fc9850031 0x1da41f387c680bb 0x1ce3dd80250dc6 0x16ec1df844d08e9)) (q (w 0xe0c4f586350fa2 0x1b8c065801908a2 0x1cc3e387bb004a 0x1763bf805d0f5a) (w 0x1ce0bf836706f1 0x6414a82f103ae 0x4043b4834d01ee 0x1eec3bf86e300ba)))) (q (q (q (w 0xffc0ba81908153 0x1a643ce80970d82 0x642648341053e 0x1b43dd83ad088a) (w 0x1a6204bc4a50dc6 0x44e05f80fb81ba 0x2a43e88445012e 0x1b8c02e81010ed2)) (q (w 0xd204bc77f0f76 0x1f7c13180358a56 0xdfc1b384f503ca 0xa3a054c17f069a) (w 0x4760bf829905e6 0x25c08e857b0151 0x4043b480f70032 0x1dfc3dd86e300ba))) (q (q (w 0x20143f3405d8f8e 0x103437183830c56 0x1eb43e887c70f76 0x17600c898500ba) (w 0x1f9204bc5730d31 0x7c409340a98252 0x643dd87d90f36 0x44c02e86e302ee)) (q (w 0x6405489190f5a 0x1b8c02e87c7088a 0x114c02a40a98fa2 0x1e6c3b4810115de) (w 0x5dc23c87bb0fb2 0x44e371805d0626 0x126c40a820f11f5 0x13cc08981df06c2))))) (q (q (q (q (w 0x43f2801908ea 0x2a63e380a90f76 0x44e22f82a114f9 0x249c3e887ed0ed2) (w 0x643dd87e50002 0x29a000c0a90dc6 0xf3c46283f7044e 0xeb425280d30106)) (q (w 0x1eec3ec879b0fa2 0x1b8c054806d02ee 0x17c02e87c70002 0x9ec18e837c8003) (w 0x15d443e818306aa 0x663f2877f0002 0x1dfc102816d0fa1 0x1f843dd87e5124e))) (q (q (w 0xd541cc837c80bb 0xa9c41187d1108e 0x5c43dd87e50efe 0x1da202fc01900ba) (w 0x1f943bf805f04ae 0x1dfa02ec05d02e2 0x73202fc927015a 0x52a053c2a7038e)) (q (w 0x18fc1ba40a982ba 0x2a43b4865d0bf2 0x15f402f83910fa2 0x1763bf87e500ba) (w 0xc0415c827b06cd 0x9ec0ed808c80bf 0x1cc1438228811b 0xd540b18143011a)))) (q (q (q (w 0x182c27688d8811b 0x57a054c5070a0a 0x2a404f86c100f2 0x111c22980e5026a) (w 0x19241e2846500b2 0x18f440286190cfa 0x8141d6837502e2 0x1f643cd87d1146e)) (q (w 0x1f841fe85690002 0x155203cc41b0f76 0x1924408880515a6 0x1a6204fcac30c96) (w 0x2340af8153011e 0xd405e408d8306 0x2e40a08367107e 0x23409a81a9082e))) (q (q (w 0xd600080e50306 0x1f8403c809f088e 0x114404f40798f76 0x1743bf80790f5a) (w 0xba03cc7bb0fc2 0x2e421981530656 0x2017c141082e 0x1dfc03c829515e2)) (q (w 0x2c84047815e80f3 0x40c181350d32 0xeb44c88374811b 0x124c280408f8f76) (w 0x70449786270cfa 0x10e447786390c7a 0x17c41ce84330816 0x19cc3dd879b054e)))))) (q (q (q (q (q (w 0xd141958092815b 0x1f4405687690222 0x160c2f18699011e 0x1eb4072808d00b2) (w 0x27c223845308a2 0x1f643cd81830ad2 0x129c1fe87bb0002 0x1dfc02e80790fc2)) (q (w 0x23614c818e80bb 0x186404680cf0d81 0xdd4053863d0ed2 0x1eec00083ad094a) (w 0x12943ca8b1c811f 0xe143e84093875a 0x42bd8af1011e 0x1763bf807900ba))) (q (q (w 0x167a03cc1a90269 0x23e1fe8465074e 0x4d40d4807d005d 0x111c22887ad01ca) (w 0x1f42017c0010306 0x1f8401780ad811e 0x20043d640b98f76 0x11c420186210666)) (q (w 0x133426784370752 0x20142aa85570a2e 0x192c32488511022 0xff405c856908ca) (w 0xbc3ec879b0fc2 0x4143bf80f70032 0x400887bb00ba 0x126405c40bd8efe)))) (q (q (q (w 0xa5403940b9869a 0xd3417881d70172 0x3dc3bf80bd0ed2 0x25200cc01900ba) (w 0xe02039c4e309ca 0x2c7204ac07100ee 0x1ac1d684a508c2 0x1fc0fe40b987fe)) (q (w 0xf1430e85d70bde 0x1fe08283ad038e 0x175c45f84f90df5 0x564341867b06ce) (w 0xb426682430a0e 0x254360840904ee 0x1a641ce8433082e 0x16403f87d108e2))) (q (q (w 0x11443d680e5026a 0xff407b8119088e 0x40c1854b094e 0x1f82016c7bb0fc2) (w 0xb942e44095815a 0x106c561864b0b32 0x408287e10232 0x163a056c02d0f76)) (q (w 0x2b43d68441132e 0x1dfc0008183005a 0xbe400c805d01ee 0x1240158014805b) (w 0x62407281350866 0xd3c22384510f5a 0x10ca00ac8ed0a5a 0x3a409a802b10d2))))) (q (q (q (q (w 0x60c04a81e90cb2 0x23b42968a49009e 0x11040a6402b802a 0x13c1a781830056) (w 0x1eec17c802d0ed2 0x17407b877f0002 0x1b0405c87d08057 0x2bc414c802d870a)) (q (w 0x2312024c7bb0002 0x24a04ac3ad094a 0x12943ca409387fe 0x1f440358092815b) (w 0x149c0df8bfd0d82 0x23b4524834f011a 0xac02487690af6 0x3dc3bf80010f76))) (q (q (w 0x282a00cc01900ba 0x6418487e5108e 0x111c0aa802e8057 0x1dfc00c81890612) (w 0xd0401a402f8002 0x1fd41ba87ad0fa2 0x14406a40358f76 0x1924402803501ee)) (q (w 0xaf40d4802f1586 0xd241148143141a 0xd541bc827b050e 0x6401581890612) (w 0xbe3f080010efe 0x8040ff81c1016d 0xd6253806b04ee 0x82a024c71f0335)))) (q (q (q (w 0x1a3c12383950abe 0x1e6c229854f10e2 0x11c436087e10fb2 0x116c01a40518896) (w 0x19242fd85d7100a 0x185c18540358caa 0x2b0c2a780510a0e 0x1ac05c87d1006a)) (q (w 0xc5c18787d90d82 0xff43dd80190056 0x9943f0802f094e 0x544220813c806b) (w 0xd434c808b0092 0x624184835506f2 0xd6000877f0032 0x11041ca80e50911))) (q (q (w 0x23b40a688c10a5a 0xff40c48111002a 0x1ac1a7804f0fc2 0x65200ac7e1094e) (w 0x296c00a89c30a92 0xbc01a8769069e 0x6401581890612 0xb200ac0010efe)) (q (w 0xf5c3b48a570c4a 0x62400a857b0022 0xc243bf80010f76 0x132403c40118032) (w 0x56072811102f6 0x6603583ff0129 0xae15188590a5d 0x1a62016c07709a9)))))))) (q (q (q (q (q (q (q (w 0x39416082911576 0x117c1da402f8002 0xd941a0802e806b 0x5e400c402f8022) (w 0xdc1cf84068033 0x13e1648087035a 0x1eb4074839f006d 0x1f4434c83510122)) (q (w 0x6fc0ef807b035a 0x4444268393000e 0x2140528228806f 0x5c0394051809e) (w 0x1fac38d815b0b26 0x9e445883090622 0x5ec3ec879b0d82 0x156c22d87e10022))) (q (q (w 0x3942a2845f0f76 0xd1a00bc001124e 0xc402ec6990116 0x117c072801700fa) (w 0x43b4817b124e 0x235c2b58836802f 0x5c3f283130a1e 0x17bc402845b0ab6)) (q (w 0x11a432a86490c12 0xff43dd87d90f36 0x5e00887690fc2 0x117c01880e500b9) (w 0xc603e817b124e 0x54c160823702d1 0x5ec072845d0092 0x41432140498116)))) (q (q (q (w 0x27c11880c50bde 0x114409286550c96 0x1a6402487ad1742 0x1f401887e50626) (w 0xa9c00b81790d82 0xd94000879b0ed2 0x5e3f087bb0022 0x5c0008015124d)) (q (w 0x1f9418980368063 0x4400080170062 0x117c19040178f76 0xc60088017124e) (w 0xbf41b180991329 0x5e436083b3006a 0x394008817b0062 0x5a018c001124e))) (q (q (w 0x1f9418987e10ca2 0x164a01ac0110062 0x143c38d845b0042 0x7cc40286eb057e) (w 0x1a0c33b85fb0bde 0xb7a02ec2a704ea 0x156c40688930052 0xdac32086010c06)) (q (w 0xa6153831303e6 0xe7422e83590add 0x13ac014833b0d32 0x106c072805d11be) (w 0x408c87d90f36 0x1f941b2858504ea 0x4400b87690062 0x57a014c7bb0fc2))))) (q (q (q (q (w 0x2e6409f807380ee 0x1e62288125017e 0x1b0401487ad0882 0x40bd803502f2) (w 0xa601887e50022 0x4264802d0091 0x8c433e8238806b 0x193c28c85410c12)) (q (w 0x2e8446a86550c96 0x2401a87ad08a2 0xb6432881790d82 0xc43f283130052) (w 0x1f841fe8017094e 0x5e00883650fb2 0xa622d855b0d19 0x17bc402850f11ae))) (q (q (w 0x60423486550c92 0x5c00081190836 0xc600887bb0626 0x5c00883bd0891) (w 0xd432583a4806b 0xc63dd80310f5a 0x143c46b82e50a51 0x203444986eb057e)) (q (w 0xa9c5c786010c06 0x223417e40358626 0x1a641a080f70116 0x126072817b105e) (w 0x192c08282e50b31 0x114c3238aef089e 0x11e436080490bc6 0x1e6c20d80350056)))) (q (q (q (w 0xc4c00081190fb2 0x5c09487e50062 0xd600887690f76 0x1b0409f80730271) (w 0x114409286f9017e 0xc401a87ad0882 0x4a43f2831302f6 0x443b480170002)) (q (w 0x1dc042802e8063 0x5e436081710002 0xd600b8011012e 0x1a64045845d02a5) (w 0xa3401a879d0282 0x1b040b8800101ca 0xd6008803102f2 0x1eb422080790049))) (q (q (w 0x5c40bc86c1006a 0x1eec00880010062 0x5600080150063 0x24016808b005d) (w 0x5ec264802b0d82 0x44c3f283130002 0x4400a80170062 0xc401b8000802b)) (q (w 0x543d680250626 0x93a015c0110f76 0x2a44325824b04da 0xc4c22883a511f2) (w 0x543d6802b004a 0x5c27e87bb0022 0xf844ad81ec8057 0x50415d815305de)))))) (q (q (q (q (q (w 0x542208137005a 0x10142118aa915e6 0x44400481c50116 0xac0b881790d82) (w 0x4400080170062 0x12941d681448003 0x600087c68023 0x1de200ac1a500c1)) (q (w 0x1e0200bc6dd0156 0x1dc2015c6e50156 0x1b5a016c6d50156 0x2ac37040038006) (w 0x14c3de402f8efa 0xd62bf805e8063 0xde29287d30eee 0x28b2024c17f0775))) (q (q (w 0x1fec33b8501079a 0x14e2a283ad07fa 0x3dc08080070ea9 0x2dec367405380a6) (w 0x20c442984cd00a6 0x1dd43c0881b08be 0x149401b883d046a 0x1dc201bc0010062)) (q (w 0x9401b87af006a 0x12201bc0010062 0x1f4c197845f0afe 0xf42024c0010a4a) (w 0xf040bf81fb113e 0x4c0368355107a 0x2c3c3e483fd075a 0x149401b84770062)))) (q (q (q (w 0x12602480010156 0x40248b0f0055 0x201445487b68057 0x29c43aa8613071a) (w 0x17d2024c3ad0fda 0x12436780e5087e 0xff441e845f10a6 0xac3ba87770f02)) (q (w 0x4018852508ee 0xdec595402b806e 0x9401587af0ee2 0x1d9a015c0010062) (w 0x117c01a87ed021a 0x1df401787e30f56 0x94292802b0f9e 0x1f4a015c0010062))) (q (q (w 0x201ac5250562 0x125c3b540378562 0xc4015803502ee 0x12600080370f92) (w 0x14e042804f0581 0x25d401a405f81de 0xdc3e480310056 0x14b44c040378002)) (q (w 0x3dc1c9884f01de 0xde38f8049006e 0x140427583cd12e5 0x1fec42984cd0cee) (w 0x12841fe85711062 0x1ba024c45f075a 0x1e5445f82db1162 0x192432688051152))))) (q (q (q (q (w 0x2382030c3fd0942 0x13dc0b78173028e 0x25cc1ef83eb1736 0x5c429283cd0012) (w 0x117c4298831016a 0x1be2a2857101ea 0x3dc1fe806108d2 0x742c540618092)) (q (w 0x1f9c2e2890d082a 0x193440281d1117e 0x2314234803b0c92 0xee1fe84a1075a) (w 0x12407b806100de 0x4018803504be 0xd60158037045a 0x39421f817b0215))) (q (q (w 0x401b80350dca 0x2d41848650806b 0x168a01bc45f02ee 0xdc0004049875a) (w 0x1f4a01bc02b006a 0xc429280370092 0xde01580350002 0x401b82b10f91)) (q (w 0x3dc0bd88e0806f 0x10fc2b885f480c3 0x429286db05f6 0x2fc4174406f88be) (w 0x19427780d10b26 0x4408180d90d0a 0x97c13a81c7020a 0x25ca039c3fd075a)))) (q (q (q (w 0xcec40288a90f6e 0x133428385a10cee 0x15c405a88310612 0x117c03784a307fa) (w 0xd413a80010062 0xae0158037045a 0x128c053812b0ed5 0x1f4c1d6843f01ca)) (q (w 0x1b9407280610a4a 0xc401a80370056 0xac43d7402b8002 0x401880250056) (w 0xac15887e28057 0x394005402b8002 0x411a87728017 0x149411a8776806b))) (q (q (w 0x1860ba8068806f 0x77423e83e500a5 0x6a029c2dd0eaa 0x18fc30c867d09c2) (w 0xeb4080843d0c7a 0xec102401b8942 0x1a611a80008077 0xbc4132816b1315)) (q (w 0x114c22580530152 0x19f43248ac3088e 0x152c31e88050c32 0x149440d87790836) (w 0x1d5426482dd06c2 0x13e077804e80a7 0x10f407b80070726 0x1ac426482dd00a6))))))) (q (q (q (q (q (q (w 0xec3aa817102ea 0x1db403483ad0036 0x40158035006e 0x8d43ba401b87fa) (w 0xe4a00dc0010036 0x3bc02840358e3a 0xd0c01a82dd05ea 0x1d7412582710992)) (q (w 0x7c0be87a906e6 0x11a435b86550c12 0x1ed43d983fd04f2 0xc4c00085250f0e) (w 0x7e00d81770056 0xe4c01ac1170539 0x2f9c41684e0806f 0x5f416e804e80a3))) (q (q (w 0x1d8426480070726 0x1aec02a80f70202 0x4292878f0f96 0x11e413c8813003e) (w 0xac00d831302ee 0x814080803a809f 0xdc16e805e8077 0xac2a5817d0992)) (q (w 0x13c3b6803a80a7 0x7e00d8177003e 0x10f406380c10089 0x1f043c58101040e) (w 0x16407b87fe8077 0xe8c2408c5f0212 0x1160778283036a 0x152c2648361006e)))) (q (q (q (w 0xeb41e7803b0ebe 0xc4c3d885250f7e 0x400f801b0056 0x18441fc839a806f) (w 0x47c2d283c50786 0x17bc30c80630a1e 0x10f4320863d0b76 0x12841d681011256)) (q (w 0x1d7c38f80528077 0x106c01b81730076 0xac00d83650232 0x1e2c00085250f7e) (w 0x218a00dc01f0f62 0xc8c417897f0b4a 0x7e15381010712 0xe4a01bc2350ef9))) (q (q (w 0x15407b8361008a 0xfbc00f84530ece 0xdc189817701a6 0x1e5c015854b1432) (w 0x429287cf0faa 0x6e00d87c50f72 0x18441a588130735 0x3041d885a50b1a)) (q (w 0x19d454188c5018e 0x7d43da87870836 0x1ecc1fe84a300da 0x7e01580010a4a) (w 0x5d435b85790715 0x1dca00fc001003e 0x7e015801f0326 0x9240ea82c31025))))) (q (q (q (q (w 0x193c2e285d70cfa 0x127408086550c96 0x231431184691506 0x1f2c3c78675079e) (w 0xde03683fd0a4a 0x5d435d819d0715 0xac23b8777006e 0xac0c980010a4a)) (q (w 0x2b0c229814e806f 0x1a0432784e10eda 0x18642f7880504ba 0x249430e86131216) (w 0xee2928477075a 0xac20d8001006e 0x26f200fc01b003e 0x184c2eb88050ede))) (q (q (w 0x100413b8a710c3a 0x15e41a783c10d72 0x1fb43af83ad0946 0x53a01bc5250f7e) (w 0x13b426785ef100a 0x934602861d0c26 0xf4c33d83ad14e2 0x122a022c4a304ea)) (q (w 0x198c10088810636 0x190431e85d70c32 0x2afc3f384cd09fe 0x1b4251853f0826) (w 0x145c424404f84ea 0x13c22b8555042e 0x1a6c02283f307f2 0x1dd4189827507a6)))) (q (q (q (w 0x1e2c20d83ad006e 0x14943df84a30f82 0x4015801f0f62 0x3dc030401f8036) (w 0xf041e886bf0852 0x1d9c0bf834d0af2 0x14943e784770f86 0x1ffc2298ba6806f)) (q (w 0x11e400a83ef0106 0xdc3be831302ee 0xac50c847700da 0x14943e787d50f2e) (w 0x7c3e287b90002 0x8d436740158036 0x235c01482c68037 0x187430985ef100a))) (q (q (w 0x69c46b401f854e 0x13b42f28677045e 0x18442ec85c304ba 0xf14435801d0c1a) (w 0x14c366801f1262 0xd941d686dd04be 0x114c22383fd0ad2 0x9e435286db011e)) (q (w 0x1494175801b0626 0xac11680030836 0x7600a8001087e 0x74014c1990001) (w 0x1640a48184803b 0x28c4918a630e3e 0x2e407b86130d4a 0xeb4153882308c2)))))) (q (q (q (q (q (w 0x54c11d8508806f 0x2410f83e5053a 0x45c0b383670e3e 0x1b3426483d106fa) (w 0x15e40bf8355006e 0xde29286db0d9e 0x11615380731045 0x183433b825d0bb1)) (q (w 0xeb41fe886b0152 0x7240108106809f 0x22a405686810176 0x184c48585ef100a) (w 0x23c229804f0c3a 0xc4c1fe825f0ad2 0xdc029c6dd04ea 0x4292843f0db6))) (q (q (w 0x8b401580030836 0xa02ac01d002a 0x7400a822d006e 0x1bbc30e40378002) (w 0x248c0fa831705ee 0x3dc09b805900fe 0x4ac3aa82a71046 0xff4055801702f6)) (q (w 0xdc07284b7075a 0x8b401580030836 0x7423b8055002a 0x2200bc0010a4a) (w 0x149417d803781ba 0x11dc029800280bf 0x14e01580010a4a 0x2c14e87d70d5d)))) (q (q (q (w 0x111c49d842f0cd2 0xc4c0228019011e 0x14402f805301ca 0x149423b805506ca) (w 0x5c000802b0006 0x106c00a822d003a 0x1b8407280368017 0x54000800b15b6)) (q (w 0x110c014400b8836 0x88200ac00b0232 0xb425b801788a2 0x5400cc22d0006) (w 0x76005802b0002 0x110c0008acf0ee5 0x1dda014c00b0232 0x1dd202ac525159e))) (q (q (w 0xa402a803b159e 0xac00081190886 0x400c801d0016 0x1ec200cc00b0056) (w 0x2cc3df401d8b36 0x9f40e186928053 0x3fc2eb85ef137a 0x1e9420680cb013a)) (q (w 0x12413a878b0f82 0x149400e8029002a 0xc4c005854b0002 0x10da00ac02b0032) (w 0x2c45c888050672 0x15a4441864b0c92 0x285c1fe8ba1013e 0x14943e582510f4e))))) (q (q (q (q (w 0xc4c005854b0002 0xc116802b0032 0x17941b7401d802a 0x17642c881a104ba) (w 0x9ac138860d0422 0x164027886b04ca 0x23c2b483c508a6 0x10ec141875b003e)) (q (w 0xeb4250825f0626 0x1284028801707fa 0x64005800106ca 0x54001822d0056) (w 0x74c257401d803a 0xc4c5d0805d0caa 0x7e06680c507fa 0xc141ae81ed1155))) (q (q (w 0x444146829d136e 0x1aec00f87610b96 0x1b6c09286f9017e 0x2c2a582510f4e) (w 0x144001825f0626 0xd94000852508ee 0x114026401f8056 0x11dc028800b00a6)) (q (w 0xac1b280010a4a 0xc00b8003003e 0x8b400e801f0056 0x2e1a00ac019002a) (w 0x2c000877d0156 0x10340504019802a 0x741188292803b 0xa9c1fd8a950cda)))) (q (q (q (w 0x11a00ec313081a 0xfa407b86bf02f6 0x103431c864b112e 0x6bc0208006803f) (w 0x13341418485036a 0x20445c884c5072a 0x2fc00e8767003e 0x1e5c29287cf024a)) (q (w 0xc4c3dc87ab02ae 0x1f1400c84730002 0x54005802b0a96 0x68c4438350800f) (w 0xc4c40885c9058a 0x28409280cd018a 0x1e5c00085250f9e 0x1eac20681570faa))) (q (q (w 0xac2a587c50f72 0x6400380150016 0x1a1a000c00115ee 0x1e2918009043e) (w 0x22005c45312ad 0xcd4448401585c2 0x40f589670002 0x213c36482028033)) (q (w 0x1f9200ec0010566 0x9ba00fc00104b6 0xf2c013812d03ba 0x414181b30566) (w 0x6fc02c820c804f 0x12841d682590f42 0x5dc57b87e307fa 0x6cc3e485250fa6))))))))) (q (q (q (q (q (q (q (w 0xa600081010506 0x1dac01482350f01 0x643728031004e 0x740094027803e) (w 0x149400c86e50062 0x412d8027003e 0x6600081308027 0x7600081bb1039)) (q (w 0x1b2c10f83410d59 0x6cc00fc00101d6 0x61c00440278002 0x6f400c829d00e2) (w 0x5ec0758285059e 0x13e455540098002 0x87c1a0835f06b2 0x4200ac001002a))) (q (q (w 0xa61ff806b04e6 0x1dfc01480090d81 0x25da004c001007a 0x1e72015c0010376) (w 0x12a4015815f0032 0x243e8847100ae 0x26000800501d6 0x16400e815f0269)) (q (w 0x3ac01480110d82 0x9d400283fd02f6 0x401e877f0fc2 0x24bc54284f08033) (w 0x178c30786730046 0x20c229844b0c42 0x1d5c0358179066e 0xff413a84a705b2)))) (q (q (q (w 0x7400a86c0803b 0x5ec00c87d108e2 0x1400485850fc2 0x3ac009854b0836) (w 0x401e877f0fb2 0x1637180270006 0x2615b80df05a5 0x2200ac52b09b5)) (q (w 0x111401b40098002 0x407880050232 0x1da407581f6800b 0x163718001000a) (w 0x111400080f101f5 0x17fa002c0050232 0x1200cc00101e2 0x2b84002401d8332))) (q (q (w 0x841d88a3e8047 0x9e16589110ba6 0x9d420d817700da 0x14943d987b90946) (w 0x8c3d88001000a 0x1d743ab801d038e 0x1429280030f66 0xee11f80048057)) (q (w 0x19141ce8b7108fd 0x4009854b0e4a 0xc9401d804181e2 0xac0d98283008b) (w 0x62015c001000a 0x400284b5002a 0x9840038aac802b 0x40028577002a))))) (q (q (q (q (w 0x1ee413a8026800f 0x71c03684a5000e 0x1ecc3d881770056 0x14292841b0eba) (w 0x5600080030eae 0xc64111827b025d 0x39c15a81328033 0x14c419381b705a2)) (q (w 0x4002857901e2 0x5600a8773004f 0xa0c00e81b30089 0x1672015c001000a) (w 0x3c401b4045875a 0x118432440378002 0x13b42ca800b1586 0x9d4488868500ca))) (q (q (w 0x414081800715b6 0xeb425281c7008a 0x10fc36e86db045a 0x1d5c009841b006e) (w 0xac0028525002a 0xac00a87ed006f 0xdc23b8454808f 0x149402387cf0056)) (q (w 0x11c3df8007000a 0x7a01bc0050a4a 0x3ac4cc809b0376 0xdc00286cd087e) (w 0x1ccc005401f8002 0x20c46180210f42 0x1b41d682cb07fa 0x4c0bb84a304ea)))) (q (q (q (w 0x1d8c01580150eae 0x7c00285250ec2 0x1d7c01b80070ece 0x10fc3674007806e) (w 0x1c25a802316a2 0x63400d400b800a 0x1640084013800a 0x3ac01f813b01da)) (q (w 0x425b8acf0d9e 0x10fc01386ce8037 0xff402280f70036 0x2c01780130946) (w 0x1c0028015096e 0x1fb42d587768017 0x1429284b50076 0x4e00a800b000e))) (q (q (w 0xa0c00e80410649 0x400980050366 0x543f6800a8027 0x9c3bb400b8026) (w 0x1c00285250016 0xa7400c87748017 0x74004832501e6 0x400281b30506)) (q (w 0x543f6822c8013 0x1efc003800b0012 0x1600285250016 0x1c00280270ea9) (w 0x132401a8328800b 0x1415986c901e2 0x1ec12940058002 0x7641c74007853a)))))) (q (q (q (q (q (w 0x260038075041a 0x1ac13985d107d1 0x1b8c01e877e8017 0x1d408781e28027) (w 0x35c220819f000e 0x1437181b3077a 0xf3462440078002 0xadc0a085ff04c2)) (q (w 0x1f5c167829d02be 0x40bd80e3050a 0xa44c287d0802b 0x5436040198ed2) (w 0x1b8c00384410032 0x1f42003c003000a 0x114420681650b3e 0x249c3f087ad004a))) (q (q (w 0x9200ac001000a 0xbfc2734017802e 0x14130835308c6 0x245c18340198002) (w 0x175c0df830d062a 0x8450f88d50bf6 0x220c47d853d0caa 0xd8c27c856f1586)) (q (w 0x1b043eb8019048e 0x5c3e88471066e 0x38c22084a707fa 0x1f842c2801504ea) (w 0x10340128451000e 0x1f643b486e3124e 0xc00283650f5a 0x1e00080130002)))) (q (q (q (w 0x4e16a835b17b1 0xc9c34b84df0539 0x824108804b0002 0x40d983bd052a) (w 0x135c19a81ce802b 0x1eb422384510fca 0x41de81b3000a 0x5dc3f084670037)) (q (w 0x7bc26c8698803b 0x89433682930612 0x16ec428881114d6 0x7432a864b0c12) (w 0x6c1de81b302ee 0x400287ad0fc2 0x3c29580128037 0x1f9426b833516be))) (q (q (w 0xef400a877f0036 0x43f080050366 0x4e01287ba801f 0x5600287ad08a2) (w 0x29b4535871b04cd 0x16ec408896b01f2 0x195432588eb0c12 0x143d6846702ee)) (q (w 0x3c00a81770fb2 0x4c00387690eae 0x1f92007c0050f5a 0x1eb422384510976) (w 0x18943604015800a 0x103456a401b82ea 0x6c3b487bb0202 0x143d68001064e))))) (q (q (q (q (w 0x1dfc1938015000e 0x3e00087e1001e 0x56240823308fd 0x1eb200dc5a700cd) (w 0x32009c0050026 0x1f6402d877f0002 0x56a006c0050f5a 0x7612184e907ba)) (q (w 0x120c0dd80811315 0x13e413181e7003a 0x6410c82810132 0x1b041aa839508e2) (w 0x6c37987d1017e 0x1eec20687ed0dda 0x13f408c832702fe 0x16c3bf854b07fa))) (q (q (w 0x34253806d0fb2 0x400287ad08a2 0x1c3b4800f0026 0x10ac00281b0800f) (w 0x94001400d8002 0x36003800d001f 0xc7c34b830906a1 0x1a009c00101c6)) (q (w 0x35c004401995ee 0x1b84004c1b30506 0x400c80070a4a 0x11407b80128037) (w 0x71c252800b0d7e 0x1f3c0ab801b0006 0xbc37087670f56 0x14006854b0032)))) (q (q (q (w 0xb5a005c0070a4a 0x94018400d8066 0x46422181988027 0x1fb43d14019800a) (w 0x4642218ae08037 0x1fb43b9401d800a 0x1c00e800a803f 0x1c00c800a803b)) (q (w 0x8c3f687b88047 0x2c3b385250f9e 0x22005c007003a 0x1400386d50a4a) (w 0x268400840098002 0x222c0bd8003008a 0xff4250800904ea 0x1436f86d5005a))) (q (q (w 0x2600080070016 0x3600080050019 0x460d98283066a 0x1912007c00f0011) (w 0x192c00a821d017e 0xc2400ac3fd08d6 0x1c0d98283001a 0x7600084510016)) (q (w 0x1044173861f0a41 0x9fc0cb85e1055e 0x954536854d067e 0x2144408892d06e2) (w 0x193425e86090bae 0x11ac4a086550c96 0x1144362827507fa 0x3c00e84770002))))))) (q (q (q (q (q (w 0x2c27e80070a4a 0xa0c006400f8012 0x382006c0010366 0x7600081bb0742) (w 0x7414e81bd1135 0xcc41af83cd0132 0x38c27e828d01b6 0x5c35d401d8002)) (q (w 0x1c2928003003a 0x2400781790016 0x1b6c00b8002801f 0x2c0038525001e) (w 0x2242cf400f8012 0xf400183b9081a 0x12dc004800b000a 0x260008007001e))) (q (q (w 0x19542eb87850f31 0x1b3a00bc00108d6 0x140078009170e 0xaac1104009800e) (w 0xc292876112be 0x143ad800b000e 0x1c00c80038012 0x174c07e8a3e8013)) (q (w 0x11dc165806d0042 0x71c13a84fd0a4a 0x902007c00102ee 0x1b448d861d0caa) (w 0x3c13a8177047a 0x14943ab800908ee 0xc00584fd000e 0x1e9c02d8012801f)))) (q (q (q (w 0x1494002800f0962 0x3e0058003000e 0x20441b88a6d0685 0x195432584ef0c12) (w 0x128c13a81f915d2 0x760bb84510d8a 0x460008011000d 0x443b582ab0029)) (q (w 0x6cc141800d0612 0x1d6c0058177000e 0x40078003000a 0x14009875a801b) (w 0x3400e800f000e 0x1d6c3b1876107fa 0x1c2928005001e 0x8d2006c0030016))) (q (q (w 0x1436f87710036 0x1384436848c801f 0x16f414d40118982 0x48c02182a90c6a) (w 0x1b40e3821304d2 0x2bc2e040158002 0xc0c00b864b0762 0x5e03683fd1206)) (q (w 0x1a0c10d81b905c5 0x17342eb850b101a 0x5c2c689530236 0xe5c06480c30b82) (w 0x12441d583b1002a 0xff403681f5038e 0x1144009401b8002 0x46c4f78952803b))))) (q (q (q (w 0xb4400b85c1054a 0x71c05f80c9072e 0x5200bc00100da 0x561fe801b09da) (w 0x5c00a84bf0021 0x91401c801d0026 0x11dc007801f064e 0x40e384fd0a4a)) (q (w 0x3c5c38776801f 0x14943ab80050012 0xc08c800b000e 0x4645c34009801a) (w 0x343aa80070006 0xaca001c0050012 0x410a40058002 0x260008664800f))) (q (q (w 0x8b2000c0010cd5 0xc3e3400b8006 0x3400c800a801b 0x149400184c2801f) (w 0x1d7c007800b001a 0x241bb40038006 0x1e00180070006 0x45c08a80010539)) (w 0x18005000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h111 h114 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1015 u28 28),(R u36 Z2030 36),Z3614⟩,⟨(R Z191 u100 100),Z1216,(R (R u114 Z2591 114) u122 122),Z3831⟩,⟨Z522,(R u85 Z1481 85),(R Z2880 u64 64),(R Z3997 u107 107)⟩,⟨(R u79 Z808 79),(R Z1657 u92 92),Z3305,Z4077⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1065 85),(R (R Z2140 u44 44) u58 58),Z3665⟩,⟨Z372,Z1233,(R u36 Z2653 36),Z3879⟩,⟨(R (R Z588 u28 28) u44 44),Z1533,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4018⟩,⟨Z883,(R u114 Z1757 114),Z3339,Z4100⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3724⟩,⟨Z462,Z1288,(R u37 (R u21 Z2719 21) 37),(R Z3915 u60 60)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1577 u15 15) u63 63),(R u57 Z3112 57),Z4037⟩,⟨Z941,(R u36 Z1841 36),Z3495,(R Z4135 u112 112)⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R u78 Z2375 78),Z3786⟩,⟨(R u78 Z496 78),(R (R Z1365 u28 28) u59 59),Z2795,Z3936⟩,⟨(R u111 (R u79 Z757 79) 111),(R u127 (R u79 Z1598 79) 127),(R Z3206 u122 122),Z4058⟩,⟨Z972,(R u101 Z1936 101),Z3525,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1037 u92 92),(R (R (R Z2062 u100 100) u103 103) u112 112),Z3619⟩,⟨(R u78 Z287 78),Z1220,Z2613,Z3837⟩,⟨(R Z534 u15 15),Z1500,Z2887,Z4003⟩,⟨(R u78 Z815 78),(R u37 (R u1 Z1677 1) 37),Z3318,(R Z4084 u107 107)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 (R Z1075 u69 69) 85),Z2154,Z3675⟩,⟨Z403,(R u57 Z1242 57),(R u114 Z2674 114),Z3899⟩,⟨Z593,Z1539,(R u121 Z2942 121),Z4023⟩,⟨(R Z908 u50 50),(R u36 Z1770 36),Z3412,Z4119⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),Z2330,Z3758⟩,⟨Z474,(R (R Z1312 u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),Z3922⟩,⟨(R u78 Z705 78),(R u127 Z1583 127),(R u127 (R u121 Z3144 121) 127),Z4043⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),Z3505,(R Z4139 u112 112)⟩⟩,⟨⟨(R u36 Z159 36),Z1189,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3810⟩,⟨Z500,Z1384,Z2803,Z3982⟩,⟨(R u111 (R u79 Z765 79) 111),Z1614,(R u127 (R u111 Z3245 111) 127),(R Z4062 u60 60)⟩,⟨Z982,(R u101 Z1940 101),Z3566,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1041 u92 92),(R u57 Z2074 57),Z3641⟩,⟨Z292,Z1224,(R Z2619 u59 59),Z3868⟩,⟨(R u79 Z544 79),Z1511,Z2907,Z4008⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z3323,Z4090⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),(R Z2167 u122 122),Z3712⟩,⟨(R u1 Z408 1),Z1256,Z2680,Z3903⟩,⟨Z606,(R u78 Z1543 78),Z3095,Z4028⟩,⟨Z923,(R u36 Z1775 36),Z3432,(R (R Z4124 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1144 21),Z2341,Z3762⟩,⟨(R Z481 u14 14),(R (R Z1337 u92 92) u122 122),Z2768,Z3926⟩,⟨(R u78 Z718 78),(R u79 Z1587 79),(R (R Z3179 u58 58) u64 64),(R Z4047 u60 60)⟩,⟨Z957,Z1905,Z3510,(R Z4151 u60 60)⟩⟩,⟨⟨Z172,Z1197,(R u121 (R u114 Z2516 114) 121),Z3823⟩,⟨(R u78 Z504 78),(R (R Z1392 u92 92) u123 123),(R Z2832 u63 63),Z3986⟩,⟨Z777,(R (R Z1631 u28 28) u64 64),(R u127 Z3291 127),Z4068⟩,⟨Z989,(R u36 Z2016 36),Z3572,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1060 85),(R (R Z2112 u107 107) u109 109),Z3656⟩,⟨(R u79 Z334 79),Z1228,(R Z2644 u123 123),Z3875⟩,⟨Z565,Z1527,(R u57 Z2925 57),(R Z4012 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1727 36),Z3331,Z4096⟩⟩,⟨⟨Z88,(R u85 Z1106 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3718⟩,⟨(R u65 Z449 65),(R u121 Z1274 121),(R u114 Z2688 114),(R Z3909 u112 112)⟩,⟨(R Z614 u92 92),Z1548,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4032⟩,⟨(R u114 Z928 114),(R u36 Z1819 36),Z3437,(R Z4129 u107 107)⟩⟩,⟨⟨Z141,(R u85 Z1166 85),(R Z2354 u14 14),Z3769⟩,⟨Z489,Z1341,(R u114 Z2791 114),(R Z3931 u112 112)⟩,⟨(R u78 Z722 78),(R u127 Z1592 127),Z3199,Z4052⟩,⟨Z968,Z1931,Z3517,(R Z4156 u60 60)⟩⟩,⟨⟨Z179,Z1202,(R u114 Z2583 114),Z3827⟩,⟨Z515,(R u21 Z1456 21),(R u127 Z2850 127),Z3991⟩,⟨Z797,(R Z1653 u92 92),(R u127 Z3297 127),Z4073⟩,⟨(R Z1010 u28 28),(R u36 Z2023 36),Z3578,(R Z1010 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1018,Z2031,Z3615⟩,⟨(R (R Z268 u5 5) u14 14),Z1217,(R (R u114 Z2592 114) u122 122),Z3832⟩,⟨Z528,(R u85 Z1482 85),Z2882,(R Z3998 u107 107)⟩,⟨(R u79 Z809 79),(R Z1658 u92 92),Z3308,Z4081⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3666⟩,⟨Z382,Z1234,Z2654,Z3881⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1536 78),(R u121 Z2939 121),Z4019⟩,⟨Z894,(R u114 Z1758 114),Z3341,(R Z4114 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3742⟩,⟨Z463,Z1305,(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1579 u15 15) u63 63),(R Z3129 u63 63),Z4039⟩,⟨Z943,(R (R u36 Z1842 36) u44 44),Z3496,(R Z4136 u112 112)⟩⟩,⟨⟨(R u36 Z156 36),Z1180,(R (R Z2376 u109 109) u112 112),Z3789⟩,⟨(R u78 Z497 78),(R (R Z1366 u28 28) u59 59),(R u114 Z2796 114),(R Z3937 u60 60)⟩,⟨(R u79 Z761 79),(R u127 (R u79 Z1599 79) 127),(R Z3207 u122 122),Z4059⟩,⟨Z979,(R u101 Z1937 101),Z3560,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1038,Z2064,Z3620⟩,⟨(R u78 Z288 78),Z1221,(R Z2615 u59 59),Z3854⟩,⟨(R u79 Z539 79),Z1501,Z2892,Z4004⟩,⟨(R u78 Z817 78),(R u37 (R u1 Z1678 1) 37),Z3319,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1077 21),Z2158,Z3707⟩,⟨Z404,(R u57 Z1245 57),(R u114 Z2675 114),Z3900⟩,⟨Z595,(R u78 Z1540 78),(R u121 Z2943 121),(R Z4024 u107 107)⟩,⟨Z920,(R u36 Z1771 36),Z3417,Z4120⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),Z2332,Z3759⟩,⟨Z475,(R Z1313 u58 58),(R u101 (R u85 Z2746 85) 101),Z3923⟩,⟨(R u78 Z713 78),Z1584,Z3158,Z4044⟩,⟨Z953,(R u101 Z1890 101),Z3506,Z4148⟩⟩,⟨⟨(R u36 Z160 36),Z1191,(R (R Z2461 u44 44) u64 64),Z3816⟩,⟨Z501,(R (R Z1389 u92 92) u123 123),Z2806,Z3983⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R Z1628 u28 28) u64 64),(R u127 Z3246 127),Z4063⟩,⟨Z983,(R u101 Z1941 101),Z3568,Z983⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1044 21),(R u57 Z2076 57),Z3652⟩,⟨(R u78 Z293 78),Z1225,Z2627,Z3871⟩,⟨Z546,Z1513,Z2911,Z4009⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z3325,Z4092⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),(R Z2168 u122 122),Z3713⟩,⟨(R u1 Z421 1),(R u121 Z1265 121),Z2682,Z3905⟩,⟨Z609,Z1544,(R (R Z3099 u122 122) u123 123),Z4029⟩,⟨(R u114 Z924 114),Z1782,Z3433,(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),Z2343,Z3763⟩,⟨(R Z484 u14 14),(R (R Z1338 u92 92) u122 122),(R Z2776 u50 50),Z3927⟩,⟨(R u78 Z719 78),(R u127 Z1588 127),(R (R Z3180 u58 58) u64 64),Z4048⟩,⟨Z959,(R u37 Z1906 37),Z3512,Z4152⟩⟩,⟨⟨Z173,Z1199,(R u114 Z2568 114),Z3824⟩,⟨Z505,(R Z1393 u123 123),(R u127 Z2837 127),Z3987⟩,⟨Z794,(R (R Z1632 u28 28) u64 64),(R u127 Z3292 127),(R Z4069 u107 107)⟩,⟨Z990,(R u36 Z2017 36),Z3574,Z990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1061 85),Z2117,Z3658⟩,⟨(R u79 Z343 79),Z1230,(R Z2645 u123 123),Z3876⟩,⟨Z566,(R u78 Z1529 78),(R u57 Z2926 57),Z4013⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1737 u50 50),Z3333,(R Z4097 u60 60)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),(R (R Z2194 u44 44) u59 59),Z3719⟩,⟨(R u65 Z450 65),(R u121 Z1277 121),Z2691,Z3911⟩,⟨(R Z615 u92 92),Z1553,(R (R Z3104 u92 92) u122 122),Z4034⟩,⟨(R u114 Z929 114),(R u36 Z1822 36),Z3439,(R (R Z4130 u60 60) u107 107)⟩⟩,⟨⟨Z149,(R u85 Z1167 85),Z2372,Z3773⟩,⟨(R u78 Z491 78),Z1358,(R u114 Z2792 114),Z3933⟩,⟨(R u78 Z723 78),(R u127 (R u79 Z1595 79) 127),Z3200,Z4054⟩,⟨Z969,(R u101 Z1932 101),Z3521,(R Z4157 u60 60)⟩⟩,⟨⟨Z181,Z1213,(R u114 Z2586 114),Z3828⟩,⟨Z516,(R u21 Z1462 21),(R Z2855 u103 103),Z3992⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1654 u92 92),(R u127 Z3299 127),Z4074⟩,⟨(R Z1011 u28 28),Z2025,Z3579,(R Z1011 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1025,Z2053,Z3616⟩,⟨(R u78 Z284 78),Z1218,(R (R u114 Z2593 114) u122 122),Z3833⟩,⟨Z532,(R u85 Z1490 85),(R Z2884 u64 64),(R Z3999 u112 112)⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1666 1) 37),(R Z3316 u112 112),Z4082⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1068 85),(R (R Z2143 u44 44) u58 58),Z3668⟩,⟨Z400,Z1235,(R u36 Z2657 36),Z3895⟩,⟨(R (R Z590 u28 28) u44 44),Z1537,(R u121 Z2940 121),Z4020⟩,⟨Z897,(R Z1760 u100 100),Z3352,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z104 1),Z1128,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3746⟩,⟨Z469,(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z3920⟩,⟨(R u78 Z702 78),Z1580,(R u127 (R u121 Z3132 121) 127),(R Z4040 u107 107)⟩,⟨Z944,(R (R u36 Z1843 36) u44 44),Z3500,(R Z4137 u112 112)⟩⟩,⟨⟨(R u36 Z157 36),Z1182,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3791⟩,⟨(R u78 Z498 78),Z1378,(R u114 Z2797 114),Z3938⟩,⟨(R u79 Z762 79),Z1606,(R Z3209 u122 122),Z4060⟩,⟨Z980,(R u101 Z1938 101),Z3563,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1039 u92 92),(R u57 Z2067 57),Z3632⟩,⟨(R u78 Z290 78),Z1222,(R Z2616 u59 59),Z3861⟩,⟨Z541,Z1504,Z2900,Z4006⟩,⟨Z820,(R u101 (R u65 Z1692 65) 101),Z3321,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1078 21),(R Z2164 u122 122),Z3708⟩,⟨Z405,(R u57 Z1248 57),(R u114 Z2677 114),Z3901⟩,⟨Z600,Z1541,(R u121 Z2944 121),(R Z4025 u112 112)⟩,⟨Z921,(R u36 Z1773 36),Z3424,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),Z2335,Z3760⟩,⟨Z479,(R (R Z1314 u28 28) u58 58),Z2753,Z3924⟩,⟨(R u78 Z716 78),(R u79 Z1585 79),Z3167,Z4045⟩,⟨Z954,(R u101 Z1892 101),Z3508,Z4149⟩⟩,⟨⟨(R u36 Z161 36),Z1193,Z2488,Z3817⟩,⟨(R u78 Z502 78),(R (R Z1390 u92 92) u123 123),Z2812,Z3984⟩,⟨(R u111 (R u79 Z770 79) 111),(R (R Z1629 u28 28) u64 64),(R u127 (R u111 Z3247 111) 127),Z4065⟩,⟨Z985,Z1957,Z3569,Z985⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1057 21),(R u57 Z2080 57),Z3653⟩,⟨(R Z296 u69 69),Z1226,(R Z2641 u123 123),Z3873⟩,⟨(R u79 Z550 79),Z1515,(R u57 Z2923 57),Z4010⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z3327,Z4094⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R Z2169 u122 122),Z3715⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),(R u114 Z2684 114),Z3907⟩,⟨(R Z612 u92 92),(R u78 Z1545 78),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4030⟩,⟨(R u114 Z925 114),Z1785,Z3434,(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),Z2346,Z3764⟩,⟨(R u78 Z486 78),(R Z1339 u122 122),(R Z2778 u50 50),Z3929⟩,⟨(R u78 Z720 78),(R u127 (R u79 Z1589 79) 127),(R (R Z3181 u58 58) u64 64),Z4050⟩,⟨Z962,(R u37 Z1910 37),Z3514,Z4154⟩⟩,⟨⟨Z175,Z1200,(R u114 Z2579 114),Z3825⟩,⟨Z509,Z1447,Z2839,Z3988⟩,⟨Z795,Z1634,(R u127 Z3294 127),(R Z4070 u112 112)⟩,⟨Z992,Z2019,Z3575,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1062 85),Z2135,Z3660⟩,⟨(R (R Z349 u69 69) u103 103),Z1231,(R Z2646 u123 123),Z3877⟩,⟨Z567,Z1530,(R u57 Z2927 57),Z4014⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 Z1755 114),Z3335,(R Z4098 u60 60)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1108 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3721⟩,⟨Z455,(R u121 Z1280 121),(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨(R Z616 u92 92),Z1554,Z3105,Z4035⟩,⟨Z930,(R u36 Z1830 36),Z3488,(R Z4131 u107 107)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1168 85),(R u78 Z2373 78),Z3774⟩,⟨(R u78 Z492 78),(R (R Z1363 u28 28) u59 59),Z2793,Z3934⟩,⟨(R u111 (R u79 Z754 79) 111),(R u79 Z1596 79),Z3204,(R Z4055 u107 107)⟩,⟨Z970,(R u101 Z1933 101),Z3522,Z4158⟩⟩,⟨⟨Z184,Z1214,(R (R u114 Z2588 114) u122 122),Z3829⟩,⟨Z520,(R u85 Z1475 85),Z2859,Z3995⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1655 u92 92),Z3301,Z4075⟩,⟨(R Z1013 u28 28),(R u36 Z2028 36),Z3610,(R Z1013 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1036 u92 92),(R (R (R Z2058 u100 100) u103 103) u112 112),Z3618⟩,⟨Z285,Z1219,Z2594,Z3835⟩,⟨(R Z533 u15 15),Z1496,(R Z2885 u64 64),(R Z4000 u112 112)⟩,⟨(R u78 Z814 78),(R u37 (R u1 Z1672 1) 37),Z3317,(R Z4083 u107 107)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1073 85),Z2145,Z3670⟩,⟨Z401,(R u57 Z1239 57),(R u36 Z2666 36),Z3898⟩,⟨(R (R Z591 u28 28) u44 44),(R u78 Z1538 78),(R u121 Z2941 121),Z4021⟩,⟨(R Z906 u50 50),Z1765,Z3378,Z4117⟩⟩,⟨⟨(R u65 Z115 65),Z1129,Z2329,Z3756⟩,⟨Z473,(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z3921⟩,⟨(R u78 Z703 78),(R u79 Z1582 79),(R u121 Z3138 121),(R Z4041 u112 112)⟩,⟨Z945,(R (R u36 Z1844 36) u44 44),Z3501,(R (R Z4138 u60 60) u112 112)⟩⟩,⟨⟨Z158,Z1187,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3792⟩,⟨Z499,Z1379,(R u114 Z2798 114),Z3981⟩,⟨(R u111 (R u79 Z763 79) 111),Z1609,(R Z3210 u122 122),Z4061⟩,⟨Z981,(R u101 Z1939 101),Z3564,Z981⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1040 u92 92),(R u57 Z2070 57),Z3635⟩,⟨(R u78 Z291 78),Z1223,(R Z2618 u59 59),Z3866⟩,⟨(R u79 Z543 79),Z1507,Z2906,Z4007⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z3322,Z4089⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1080 21),(R Z2166 u122 122),Z3710⟩,⟨Z406,(R u57 Z1251 57),Z2678,Z3902⟩,⟨Z604,(R u78 Z1542 78),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4027⟩,⟨(R u114 Z922 114),(R u36 Z1774 36),Z3427,Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),Z2340,Z3761⟩,⟨(R Z480 u14 14),(R (R Z1336 u92 92) u122 122),Z2767,Z3925⟩,⟨(R u78 Z717 78),(R u127 Z1586 127),Z3178,Z4046⟩,⟨Z956,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3509,Z4150⟩⟩,⟨⟨Z162,Z1195,(R Z2511 u50 50),Z3820⟩,⟨(R u78 Z503 78),(R (R Z1391 u92 92) u123 123),Z2813,Z3985⟩,⟨(R u79 Z771 79),(R Z1630 u64 64),(R u127 (R Z3259 u123 123) 127),Z4066⟩,⟨Z988,Z2011,Z3570,Z988⟩⟩⟩,⟨⟨⟨Z35,(R u21 (R Z1059 u5 5) 21),(R u121 Z2100 121),Z3654⟩,⟨(R u79 Z331 79),Z1227,(R Z2642 u123 123),Z3874⟩,⟨(R u79 Z555 79),Z1518,(R u57 Z2924 57),(R Z4011 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1723 36),Z3328,Z4095⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3716⟩,⟨(R u65 Z447 65),(R u121 Z1271 121),(R u114 Z2686 114),(R Z3908 u107 107)⟩,⟨Z613,(R u78 Z1546 78),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4031 u60 60)⟩,⟨(R u114 Z927 114),(R (R (R Z1813 u100 100) u103 103) u107 107),Z3436,(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),(R Z2351 u14 14),Z3765⟩,⟨Z488,(R (R Z1340 u92 92) u122 122),(R u114 Z2790 114),(R Z3930 u107 107)⟩,⟨(R u78 Z721 78),(R u79 Z1591 79),(R (R Z3184 u58 58) u64 64),Z4051⟩,⟨Z967,(R u37 Z1911 37),Z3515,Z4155⟩⟩,⟨⟨Z178,Z1201,(R u114 Z2580 114),Z3826⟩,⟨Z512,(R u21 Z1449 21),(R u127 Z2841 127),Z3990⟩,⟨Z796,Z1647,(R u127 Z3295 127),Z4072⟩,⟨Z995,(R u36 Z2022 36),Z3577,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1064 85),(R (R Z2138 u44 44) u58 58),Z3661⟩,⟨Z370,Z1232,Z2647,Z3878⟩,⟨Z576,(R u78 Z1532 78),(R u57 Z2928 57),Z4017⟩,⟨(R u85 (R u65 Z875 65) 85),Z1756,Z3337,Z4099⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),Z2265,Z3722⟩,⟨Z459,Z1282,(R u37 (R u21 Z2716 21) 37),Z3914⟩,⟨(R Z617 u92 92),Z1558,(R u57 Z3111 57),Z4036⟩,⟨Z936,(R (R u36 Z1839 36) u44 44),Z3491,(R Z4134 u112 112)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1170 85),(R u78 Z2374 78),Z3784⟩,⟨Z495,(R (R Z1364 u28 28) u59 59),Z2794,Z3935⟩,⟨(R u79 Z756 79),(R u127 Z1597 127),(R Z3205 u122 122),(R Z4056 u112 112)⟩,⟨Z971,(R u101 Z1934 101),Z3524,Z4159⟩⟩,⟨⟨(R Z190 u100 100),Z1215,(R (R u114 Z2589 114) u122 122),Z3830⟩,⟨Z521,(R u85 Z1478 85),Z2862,Z3996⟩,⟨(R u79 (R u78 Z806 78) 79),Z1656,Z3303,(R Z4076 u60 60)⟩,⟨(R Z1014 u28 28),(R u36 Z2029 36),Z3613,(R Z1014 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
