import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 57349) (lf 1441187618913386528) (lf 1007699) (lf 10604077086)) (node (lf 46731190509587) (lf 7449731087) (lf 3449251) (lf 1597547)) (node (lf 10551681742394114621454) (lf 51132995575837) (lf 3293515) (lf 10551681742394114621454)) (node (lf 7315234853) (lf 1612349146718289990) (lf 3441021) (lf 7315234853))) (node (node (lf 10000375941) (lf 1026932878448541828) (lf 2039929) (lf 16912449571)) (node (lf 86321931657349) (lf 7583965201) (lf 3244315) (lf 138552693194836)) (node (lf 53330676293661) (lf 53332690001999) (lf 3539287) (lf 53330676293661)) (node (lf 132503030833321) (lf 136904835899561) (lf 9664200720) (lf 132503030833321))) (node (node (lf 1677860873) (lf 1477237857751449608) (lf 1153060608667254972) (lf 12080144436)) (node (lf 1253401) (lf 1531274456545771540) (lf 3260715) (lf 139653010145376)) (node (lf 417827) (lf 123710025162959) (lf 3457381) (lf 417827)) (node (lf 171531867422744) (lf 110016824868412175078228012) (lf 13087473688) (lf 171531867422744))) (node (node (lf 43433863667727) (lf 6241755205) (lf 141303956250849) (lf 15033172032)) (node (lf 87421711769747) (lf 6376104027) (lf 3408193) (lf 138554572243056)) (node (lf 1376390) (lf 1013431976714698912) (lf 3482023) (lf 1376390)) (node (lf 68723570810925) (lf 140203907735759) (lf 116558702215196) (lf 68723570810925)))) (node (node (node (lf 1106053) (lf 811075) (lf 679987) (lf 139648580960286)) (node (lf 46732801155093) (lf 14027448463) (lf 3358983) (lf 16644595832)) (node (lf 14966579343) (lf 105181121517887267174711324) (lf 3178833) (lf 14966579343)) (node (lf 11611185293) (lf 1908841) (lf 3359103) (lf 11611185293))) (node (node (lf 1543626759) (lf 647239) (lf 8523849851) (lf 1376323)) (node (lf 117108257235077) (lf 123709085573265) (lf 3440925) (lf 14362173526)) (node (lf 88521357631641) (lf 53332689936415) (lf 3211615) (lf 88521357631641)) (node (lf 1482805) (lf 909419) (lf 123154966773776) (lf 1482805))) (node (node (lf 92919001325703) (lf 1679555) (lf 210015244730462) (lf 123157382692916)) (node (lf 10330320810210796666888) (lf 120960574849172) (lf 3244337) (lf 136354743648356)) (node (lf 55528894275589) (lf 122610245099679) (lf 3424615) (lf 55528894275589)) (node (lf 12685107355) (lf 139104396091565) (lf 125354526933016) (lf 12685107355))) (node (node (lf 44533509398541) (lf 7315496973) (lf 1157563659344281824) (lf 16107044928)) (node (lf 981886983952629915) (lf 1810525) (lf 3522881) (lf 139654889193596)) (node (lf 15637749897) (lf 1153045214430625952) (lf 3375481) (lf 15637749897)) (node (lf 139100906021045) (lf 62129856716849) (lf 131951865233436) (lf 139100906021045)))) (node (node (node (lf 1597587) (lf 5704884293) (lf 2040021) (lf 1597475)) (node (lf 46732801122309) (lf 16040714383) (lf 3178773) (lf 17047249022)) (node (lf 35736342749209) (lf 139103053652125) (lf 3473749) (lf 35736342749209)) (node (lf 1450033) (lf 8121098345) (lf 3473791) (lf 1450033))) (node (node (lf 13355786375) (lf 5839118407) (lf 8523833403) (lf 15033761888)) (node (lf 47830433718291) (lf 5839167571) (lf 3440927) (lf 138552827412566)) (node (lf 123705863954585) (lf 69825364451359) (lf 3440993) (lf 123705863954585)) (node (lf 3557072917) (lf 1941613) (lf 138548129792016) (lf 3557072917))) (node (node (lf 92919001391241) (lf 1925327) (lf 141304359002353) (lf 131953475846196)) (node (lf 10738671752) (lf 1540282755446358038) (lf 3424565) (lf 16108052592)) (node (lf 125905692598437) (lf 1843297) (lf 3195245) (lf 125905692598437)) (node (lf 68723839311931) (lf 1957999) (lf 139648178307096) (lf 68723839311931))) (node (node (lf 7674638256168252850312) (lf 13758931085) (lf 3227907) (lf 14227767363)) (node (lf 85837127663781805736230924) (lf 51133398294557) (lf 3424585) (lf 85837127663781805736230924)) (node (lf 1532077) (lf 55531981545509) (lf 3473785) (lf 1532077)) (node (lf 139100905906333) (lf 13577312605488242360368) (lf 11275583518) (lf 139100905906333)))) (node (node (node (lf 2483200005) (lf 6778560517) (lf 2072757) (lf 15301640227)) (node (lf 99516071190675) (lf 6510223437) (lf 3277079) (lf 14227955796)) (node (lf 53330676293663) (lf 1826911) (lf 3408215) (lf 53330676293663)) (node (lf 62126769446957) (lf 7584161893) (lf 85771570872336) (lf 62126769446957))) (node (node (lf 1122313) (lf 7047094341) (lf 1711436586065690684) (lf 16644374648)) (node (lf 47830836371475) (lf 5839151123) (lf 3309861) (lf 15772418144)) (node (lf 123705863938193) (lf 69825364353055) (lf 3539297) (lf 123705863938193)) (node (lf 4362510361) (lf 68726792429645) (lf 11275534360) (lf 4362510361))) (node (node (lf 112711552966797) (lf 5436448837) (lf 141304358904033) (lf 548928)) (node (lf 32437673631771) (lf 1818839) (lf 3309881) (lf 16913358972)) (node (lf 99517413499013) (lf 12986944728738600452128) (lf 3375473) (lf 99517413499013)) (node (lf 35738221977629) (lf 69826572574799) (lf 98966515908636) (lf 35738221977629))) (node (node (lf 10335977619) (lf 7449747535) (lf 3318163) (lf 15033172035)) (node (lf 8117414157133615939732) (lf 53332555767837) (lf 3162443) (lf 8117414157133615939732)) (node (lf 3288702989) (lf 13134550210374361710628) (lf 3219847) (lf 3288702989)) (node (lf 2089147) (lf 8892402629997261095088) (lf 116558836432926) (lf 2089147))))) (node (node (node (node (lf 548869) (lf 565315) (lf 1007667) (lf 131951999451166)) (node (lf 46732801122323) (lf 100949364644900102929432590) (lf 3482023) (lf 16107044931)) (node (lf 10551960966121102983190) (lf 68725718556701) (lf 3342667) (lf 10551960966121102983190)) (node (lf 7315365933) (lf 196819964199010) (lf 3473789) (lf 7315365933))) (node (node (lf 13221601413) (lf 1026937276495052932) (lf 25233924200) (lf 17046683683)) (node (lf 99516339658901) (lf 62128917192721) (lf 3277083) (lf 139652204838996)) (node (lf 35736342700049) (lf 69825498701911) (lf 3391835) (lf 35736342700049)) (node (lf 132503030800529) (lf 136905372803241) (lf 13087408144) (lf 132503030800529))) (node (node (lf 9739988966106397196292) (lf 1477237857751433224) (lf 2089087) (lf 13087703092)) (node (lf 18143619768341) (lf 1531270608053633044) (lf 3309867) (lf 15301697636)) (node (lf 811043) (lf 140202833862871) (lf 3506533) (lf 811043)) (node (lf 4094124083) (lf 139104396091621) (lf 116558433779736) (lf 4094124083))) (node (node (lf 87420906365063) (lf 7315497029) (lf 1157564759124410608) (lf 15301640256)) (node (lf 102815008792731) (lf 104576584825608357357961242) (lf 3440961) (lf 139654083887216)) (node (lf 11879653541) (lf 1153045214564941984) (lf 3359091) (lf 11879653541)) (node (lf 68723570810909) (lf 131957436268750) (lf 117658213859356) (lf 68723570810909)))) (node (node (node (lf 1597573) (lf 1614019) (lf 1666398938913718322) (lf 1376291)) (node (lf 29139004465157) (lf 14966972615) (lf 3383707) (lf 16912449603)) (node (lf 1318945) (lf 123709890977949) (lf 3375445) (lf 1318945)) (node (lf 12684992653) (lf 7584161893) (lf 3383707) (lf 12684992653))) (node (node (lf 4764917767) (lf 712775) (lf 8389615707) (lf 1597608)) (node (lf 117110136316053) (lf 132506252353741) (lf 3522845) (lf 15772336214)) (node (lf 88521357631633) (lf 69825498701855) (lf 3318163) (lf 88521357631633)) (node (lf 3557187621) (lf 876643) (lf 15771762704) (lf 3557187621))) (node (node (lf 84122371432581) (lf 1794253) (lf 210015244632158) (lf 125356405981236)) (node (lf 87971199090824) (lf 1761367) (lf 3309873) (lf 138553766936676)) (node (lf 10773132750418740527108) (lf 140202699579599) (lf 3457383) (lf 10773132750418740527108)) (node (lf 1532059) (lf 132507057627309) (lf 131951596797976) (lf 1532059))) (node (node (lf 82209907429036952849055752) (lf 100344827939109294114897932) (lf 3162371) (lf 16643981376)) (node (lf 1286173) (lf 53332555817045) (lf 3547567) (lf 1286173)) (node (lf 1044931881915941000) (lf 827491) (lf 3408249) (lf 1044931881915941000)) (node (lf 139100906021021) (lf 62129722499121) (lf 136349911810076) (lf 139100906021021)))) (node (node (node (lf 106662426886276) (lf 6778626117) (lf 2039989) (lf 14227767331)) (node (lf 83417800140907063963435012) (lf 1712209) (lf 3293461) (lf 117661971955796)) (node (lf 53328528793625) (lf 9298167940976811344076) (lf 3490133) (lf 53328528793625)) (node (lf 35737416622097) (lf 925801) (lf 3506559) (lf 35737416622097))) (node (node (lf 1171591) (lf 5839052807) (lf 2072701) (lf 15302197348)) (node (lf 17044108140551) (lf 6107603027) (lf 3522847) (lf 139652339056726)) (node (lf 123705863954577) (lf 69825364418639) (lf 3473761) (lf 123705863954577)) (node (lf 33538661720085) (lf 68727060930661) (lf 85772107743256) (lf 33538661720085))) (node (node (lf 86321394720901) (lf 1794243) (lf 141304359002337) (lf 136351522422836)) (node (lf 87971199090824) (lf 1540278906820018198) (lf 3506485) (lf 16643981419)) (node (lf 99517145063557) (lf 53332690051153) (lf 3309933) (lf 99517145063557)) (node (lf 68723570860085) (lf 8523751535) (lf 86871887822876) (lf 68723570860085))) (node (node (lf 7674638256168252833928) (lf 8707854109071898083468) (lf 3252619) (lf 14228676692)) (node (lf 103914654638235) (lf 68725718605853) (lf 3457353) (lf 103914654638235)) (node (lf 15704998060) (lf 59930162274341) (lf 3506553) (lf 15704998060)) (node (lf 1135011022429913244) (lf 13577312604388730732592) (lf 98966650126366) (lf 1135011022429913244)))) (node (node (node (lf 4630683653) (lf 55531042086981) (lf 1876181) (lf 1925155)) (node (lf 117108257235091) (lf 7583965261) (lf 3293463) (lf 15772319828)) (node (lf 35736342732825) (lf 53332690034775) (lf 3424599) (lf 35736342732825)) (node (lf 62126769446929) (lf 8121032805) (lf 86871082516496) (lf 62126769446929))) (node (node (lf 1140924423) (lf 1477237857751449668) (lf 1711436586065559612) (lf 16912810108)) (node (lf 47830836371463) (lf 1744981) (lf 3326245) (lf 131956428636256)) (node (lf 123705863905425) (lf 105785658228184424664121374) (lf 3375461) (lf 123705863905425)) (node (lf 8120705077) (lf 68726792429613) (lf 98966247473176) (lf 8120705077))) (node (node (lf 17043571204103) (lf 6241787981) (lf 141304224751857) (lf 1597504)) (node (lf 50029859676187) (lf 1761478) (lf 3391803) (lf 17046683755)) (node (lf 1026915284316102788) (lf 1585320401457250336) (lf 3408241) (lf 1026915284316102788)) (node (lf 68723839311925) (lf 69826572574767) (lf 10469507100) (lf 68723839311925))) (node (node (lf 1220629) (lf 6375989319) (lf 3326211) (lf 15033983072)) (node (lf 8117414157133615890572) (lf 68725987057741) (lf 3195211) (lf 8117414157133615890572)) (node (lf 7315267629) (lf 13134568224772871192612) (lf 3375485) (lf 7315267629)) (node (lf 2089119) (lf 9445818464106941382832) (lf 117658348077086) (lf 2089119))))) (node (node (node (node (lf 548883) (lf 581699) (lf 811091) (lf 136350046027806)) (node (lf 46731190542357) (lf 14027448519) (lf 3514795) (lf 16107724912)) (node (lf 10551960966121102983182) (lf 68725718491165) (lf 3391821) (lf 10551960966121102983182)) (node (lf 12685025453) (lf 196819561496646) (lf 3506557) (lf 12685025453))) (node (node (lf 11074183301) (lf 1630279) (lf 17249018089) (lf 12080971828)) (node (lf 117108525703317) (lf 101553901350691461298487312) (lf 3293467) (lf 123159664394326)) (node (lf 53330676293657) (lf 53332690001951) (lf 3178845) (lf 53330676293657)) (node (lf 3959857203) (lf 136355549880548) (lf 116557896908816) (lf 3959857203))) (node (node (lf 84122371432583) (lf 12175328519692063703106) (lf 1720444884832075870) (lf 116560312827956)) (node (lf 13745439023113) (lf 12544200348022960848916) (lf 3326251) (lf 15772450916)) (node (lf 1351717) (lf 123710025162911) (lf 3359079) (lf 1351717)) (node (lf 11585104750433446281242) (lf 132507057823949) (lf 117657945423896) (lf 11585104750433446281242))) (node (node (lf 113260302033030) (lf 7315628109) (lf 1157564759124410592) (lf 876608)) (node (lf 102814874558611) (lf 14832853147) (lf 3473729) (lf 138555109113976)) (node (lf 11342749833) (lf 9445746397716005126304) (lf 3391859) (lf 11342749833)) (node (lf 68723570745373) (lf 1974385) (lf 123155772080156) (lf 68723570745373)))) (node (node (node (lf 1204359) (lf 1630403) (lf 2072825) (lf 12080021539)) (node (lf 46731190509573) (lf 16040714439) (lf 3211529) (lf 16913031292)) (node (lf 35736342749213) (lf 123709890863261) (lf 3391829) (lf 35736342749213)) (node (lf 8707709976289488437388) (lf 8121032805) (lf 3408255) (lf 8707709976289488437388))) (node (node (lf 9666409158693288476679) (lf 5839052807) (lf 8389615675) (lf 14228455508)) (node (lf 99516339626117) (lf 123709085556881) (lf 3359007) (lf 131955757547606)) (node (lf 123705863954589) (lf 69825364451415) (lf 3375457) (lf 123705863954589)) (node (lf 29140480991253) (lf 1007723) (lf 131951059927056) (lf 29140480991253))) (node (node (lf 92918464454789) (lf 1695939) (lf 140754603065566) (lf 12080472116)) (node (lf 10738671764) (lf 52232641372183) (lf 3277107) (lf 139653278580836)) (node (lf 10773348923200854310916) (lf 122609976598687) (lf 3506535) (lf 10773348923200854310916)) (node (lf 1548349) (lf 139104127393965) (lf 136349643374616) (lf 1548349))) (node (node (lf 6493974569610265067656) (lf 14027432133) (lf 3187075) (lf 16912449600)) (node (lf 51129237069845) (lf 68725987057755) (lf 3375433) (lf 51129237069845)) (node (lf 876603) (lf 1876069) (lf 3424633) (lf 876603)) (node (lf 103915996946589) (lf 13577312605488510992464) (lf 138548935098396) (lf 103915996946589)))) (node (node (node (lf 1089541) (lf 6778691653) (lf 2072805) (lf 14362001443)) (node (lf 83418980732527781374738436) (lf 6510223439) (lf 3326229) (lf 123159530176596)) (node (lf 35736342749201) (lf 9298167940976811344028) (lf 3539285) (lf 35736342749201)) (node (lf 62126769446959) (lf 991337) (lf 3539327) (lf 62126769446959))) (node (node (lf 13355835527) (lf 113263053914246) (lf 68727732019293) (lf 1376363)) (node (lf 47830836387863) (lf 5704933395) (lf 3178789) (lf 125359358771296)) (node (lf 88521223381137) (lf 52232641437727) (lf 3490145) (lf 88521223381137)) (node (lf 11363464594523139899412) (lf 68727060930637) (lf 86871619387416) (lf 11363464594523139899412))) (node (node (lf 95118293082253) (lf 1053962173398220994) (lf 141304358969585) (lf 138550545711156)) (node (lf 1269787) (lf 1540282755446259734) (lf 3522869) (lf 16644923512)) (node (lf 125906229469349) (lf 1585320401457348688) (lf 3342701) (lf 125906229469349)) (node (lf 68723570860061) (lf 7584211023) (lf 10469269532) (lf 68723570860061))) (node (node (lf 1204243) (lf 5436465223) (lf 3260675) (lf 14362001475)) (node (lf 6936696433977169445004) (lf 53332555767885) (lf 3490121) (lf 6936696433977169445004)) (node (lf 1417261) (lf 13134568226422340206660) (lf 3539321) (lf 1417261)) (node (lf 1135011022027194524) (lf 132507192107217) (lf 10603724830) (lf 1135011022027194524)))) (node (node (node (lf 10000343173) (lf 55531042021381) (lf 1876149) (lf 16107044899)) (node (lf 99516339626131) (lf 7584096337) (lf 3326231) (lf 131955623329876)) (node (lf 53328528777241) (lf 69825498701915) (lf 3473751) (lf 53328528777241)) (node (lf 11216124826914795126800) (lf 8121098345) (lf 11275468816) (lf 11216124826914795126800))) (node (node (lf 1677795335) (lf 1477224662940811272) (lf 14020088513050138345532) (lf 17047027838)) (node (lf 10256524826167014998022) (lf 51132995510293) (lf 3195179) (lf 136354475212896)) (node (lf 1008894837821505680) (lf 123710025195735) (lf 3391845) (lf 1008894837821505680)) (node (lf 8120606745) (lf 110016382146554406048989228) (lf 10201071640) (lf 8120606745))) (node (node (lf 25840603766799) (lf 7315529805) (lf 141304224751841) (lf 14227767360)) (node (lf 32437673615379) (lf 14899929286) (lf 3350935) (lf 17047576702)) (node (lf 1026919682631049348) (lf 1585320401323032608) (lf 3441009) (lf 1026919682631049348)) (node (lf 68723839311917) (lf 8523735119) (lf 10469531676) (lf 68723839311917))) (node (node (lf 46730922074131) (lf 5302181903) (lf 3350935) (lf 15301640259)) (node (lf 1302559) (lf 68725987057693) (lf 3244363) (lf 1302559)) (node (lf 4094009381) (lf 13134568226422339960868) (lf 3391869) (lf 4094009381)) (node (lf 17047175326) (lf 9445818463007429755056) (lf 123155906297886) (lf 17047175326))))) (node (node (node (node (lf 9518817198302440767492) (lf 680003) (lf 811059) (lf 138549069316126)) (node (lf 46730922074117) (lf 16040730831) (lf 3547567) (lf 16643981379)) (node (lf 122606352326811) (lf 105181121531399715726917660) (lf 3359055) (lf 122606352326811)) (node (lf 15906250925) (lf 196819964198982) (lf 3539325) (lf 15906250925))) (node (node (lf 1543577607) (lf 5839118407) (lf 17181909224) (lf 1376320)) (node (lf 99516071190661) (lf 132506252353743) (lf 3326235) (lf 125358687682646)) (node (lf 53330676293649) (lf 69825498701903) (lf 3277149) (lf 53330676293649)) (node (lf 11289668610479358230546) (lf 893035) (lf 117657408552976) (lf 11289668610479358230546))) (node (node (lf 92918464454791) (lf 1695949) (lf 210015244730478) (lf 117659824472116)) (node (lf 1677910025) (lf 1531274456545656852) (lf 3211569) (lf 131956697071716)) (node (lf 55528894341157) (lf 140202699612375) (lf 3408231) (lf 55528894341157)) (node (lf 1548475) (lf 132507057823917) (lf 123155503644696) (lf 1548475))) (node (node (lf 1187857) (lf 6241755149) (lf 1157564759124345056) (lf 1925184)) (node (lf 120407060603027) (lf 14967070875) (lf 3506497) (lf 139654620758136)) (node (lf 15637815465) (lf 1153045214564843680) (lf 3252619) (lf 15637815465)) (node (lf 103916399665309) (lf 62129856946257) (lf 125354795368476) (lf 103916399665309)))) (node (node (node (lf 1597575) (lf 1613893) (lf 2040037) (lf 524323)) (node (lf 46732801187861) (lf 13893165199) (lf 3457297) (lf 17046683715)) (node (lf 53328528793629) (lf 139103322218653) (lf 3424597) (lf 53328528793629)) (node (lf 7449485359) (lf 860261) (lf 3441023) (lf 7449485359))) (node (node (lf 1122439) (lf 581639) (lf 8523833435) (lf 14362673238)) (node (lf 7822230220957683957892) (lf 132505178579089) (lf 3408159) (lf 136353804124246)) (node (lf 88521357598865) (lf 52232909938719) (lf 3408225) (lf 88521357598865)) (node (lf 4094074901) (lf 1958123) (lf 136349106503696) (lf 4094074901))) (node (node (lf 92919001325701) (lf 1794255) (lf 141304359002361) (lf 15772057652)) (node (lf 10268868744) (lf 1540282755446358086) (lf 3375413) (lf 16107044971)) (node (lf 99517413531813) (lf 140202699579551) (lf 3178861) (lf 99517413531813)) (node (lf 35738222026805) (lf 9298226494919463764140) (lf 138548666662936) (lf 35738222026805))) (node (node (lf 7674638256168252850316) (lf 14832738501) (lf 3195139) (lf 17046683712)) (node (lf 85837127663781805736280084) (lf 68725718605909) (lf 3408201) (lf 85837127663781805736280084)) (node (lf 10994736881380318609442) (lf 59930162520101) (lf 3449251) (lf 10994736881380318609442)) (node (lf 139100905971885) (lf 13577312605488510992432) (lf 139648446742556) (lf 139100905971885)))) (node (node (node (lf 872488965) (lf 5704818693) (lf 2072789) (lf 15033172003)) (node (lf 86321931657363) (lf 7583965263) (lf 3211543) (lf 125358553464916)) (node (lf 53328528793617) (lf 9298167940976408625308) (lf 3359063) (lf 53328528793617)) (node (lf 35737416605713) (lf 66528037642341) (lf 83572547584016) (lf 35737416605713))) (node (node (lf 1630343) (lf 5436399685) (lf 1711436586065690716) (lf 1925288)) (node (lf 47830433718279) (lf 6107619411) (lf 3227941) (lf 15033262176)) (node (lf 123705863938201) (lf 69825364418591) (lf 3514795) (lf 123705863938201)) (node (lf 103366241058964) (lf 68727060930605) (lf 10200834072) (lf 103366241058964))) (node (node (lf 112710479126669) (lf 1679437) (lf 141304358969569) (lf 139650057355316)) (node (lf 17044376608787) (lf 14899929286) (lf 3227961) (lf 16912449643)) (node (lf 125905424130181) (lf 1585320401457348640) (lf 3285391) (lf 125905424130181)) (node (lf 35738221977645) (lf 7584210991) (lf 11275567132) (lf 35738221977645))) (node (node (lf 1543675923) (lf 6376005711) (lf 3293443) (lf 14362894422)) (node (lf 8117288054694580748428) (lf 68725987057749) (lf 3539273) (lf 8117288054694580748428)) (node (lf 3288703013) (lf 13134568226422340206628) (lf 3187075) (lf 3288703013)) (node (lf 1532063) (lf 9445818464107210014928) (lf 13087522846) (lf 1532063)))) (node (node (node (lf 11074084997) (lf 954875284410613892) (lf 1745077) (lf 16643981347)) (node (lf 117108525670547) (lf 6510223377) (lf 3408153) (lf 136353669906516)) (node (lf 35736342732817) (lf 53332690034719) (lf 3490135) (lf 35736342732817)) (node (lf 97318390276241) (lf 132506789388457) (lf 98965710602256) (lf 97318390276241))) (node (node (lf 1677795333) (lf 1477237857080344584) (lf 1711436585126035516) (lf 12080119860)) (node (lf 10256777027746147745798) (lf 1531274456545771588) (lf 3244331) (lf 138553498501216)) (node (lf 303139) (lf 140202833862875) (lf 3424613) (lf 303139)) (node (lf 8120705049) (lf 110016824881924623630434348) (lf 10201096216) (lf 8120705049))) (node (node (lf 43432789811215) (lf 5436448781) (lf 141304224686305) (lf 14362001472)) (node (lf 10404369013426366930962) (lf 14899929286) (lf 3375425) (lf 136355548954736)) (node (lf 1384583) (lf 1153045214564942032) (lf 3457393) (lf 1384583)) (node (lf 68723839311901) (lf 8523735087) (lf 13087506460) (lf 68723839311901))) (node (node (lf 29139004465171) (lf 7449862223) (lf 3416479) (lf 15302418532)) (node (lf 52228882915351) (lf 68725718556749) (lf 3260747) (lf 52228882915351)) (node (lf 3020201997) (lf 1062977070777794724) (lf 3416479) (lf 3020201997)) (node (lf 4362575921) (lf 1007715) (lf 125354929586206) (lf 4362575921))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6da375c22b059d 0x566056815903da 0x1bb60568153036d 0xb42377c4290891) (w 0x100415f46f18562 0x160428886f3886e 0x14fc2a084810906 0xecc10a839906fa)) (q (w 0x1bd620084488907 0x145a37bc57f0a79 0x1bee27686f98b16 0x14bc37ec57f0af9) (w 0x1c061ab84370dff 0x7ae0f581f102e5 0xf4c22341f18882 0x1c1615882c08e07))) (q (q (w 0x15ec383c58b0b11 0xcdc21d84490e13 0x1bf42ad470b8852 0x1c3e1f684370e1b) (w 0x1c4620984190dc9 0x1c4e336845d0cc1 0x15a238ac13101a1 0x142a38bc5890b16)) (q (w 0x102a38cc5170b16 0x142c2b1c48b0ac6 0x197420b866c8e37 0x1c7e2c5852c8e3b) (w 0x1c6416147218b12 0x1c9622b84268e47 0x139c242853506b5 0x152c2b0851c8e4f)))) (q (q (q (w 0x1cae20283788e53 0x14bc396c57f0a19 0x1c7e38f85168e5f 0x143423f852f06b9) (w 0x1cce38f82ce8e63 0x80229ac5370a69 0x15bc28747278e4e 0x1cde1a282d88e6b)) (q (w 0x1ce616784010889 0x137a39dc429088d 0x162c2bd473d8b16 0x1d0624b80bc8e7f) (w 0x15143a1c58b0ab1 0x1d1e20686548e8b 0x11e424d47498826 0x126e20b869e88f3))) (q (q (w 0x14ac280474b881a 0x1d360b782450986 0x9f613e82810e71 0xa060b7847d0989) (w 0x112a262c0970195 0x11f424e473987a6 0x1a263448012893b 0x1d3e2a085610a21)) (q (w 0x16220fcc1f902e5 0x1cc4163473d8e7a 0x1d4e29b85128ea3 0x1d5609b81290bf9) (w 0x15aa3abc56f0ad9 0x162c2a247598e5a 0x11223aec53b0eb7 0x130c0b7475f885e))))) (q (q (q (q (w 0x16263a185888987 0x5aa3a1c7590845 0x17dc00947618342 0x1d8e2b785808bef) (w 0x34a3b2c2fd0875 0x4642da47678142 0x1dae2b7851a8ed3 0x1dbe167876d8b1e)) (q (w 0x14c43b8c56f09e1 0x1dd61ad82410ee7 0x1dde24084f10481 0x5ca3bcc56708e1) (w 0x13f20f4c1e903de 0x7be12280070ef2 0x1de623f857d0875 0xd743bdc6ff0875))) (q (q (w 0x1dfe1ff83768efb 0x13ba3c0c323059d 0x8ec3c1c50d0afe 0x1e1e39084488f0b) (w 0xdd223dc47d08f5 0x14f415f847d880a 0x15ea29ec47f0a1a 0x14dc28f47898df2)) (q (w 0x12042c786ee8a3f 0xac4167851b8a36 0x1e3621484368f17 0x1e3e17c808f0581) (w 0xd723c8c4290875 0x1ccc1ab47938dfe 0x1e5610a86628e67 0xd5a3cbc29d06b9)))) (q (q (q (w 0x61c1fb477b8ef6 0x61e1fb83cf07f6 0x13d21e7c3b70871 0xa8c1ad43f78a6e) (w 0x1e6610a82be89eb 0x16023cdc0850bb1 0x1004160479d8e6a 0x1604289879f8876)) (q (w 0x13442698481090a 0x11cc238800689a3 0x120428782c088e3 0xb0438c878088e7) (w 0x85432544818562 0x98e13184368f43 0xd72243c48709a9 0x12fc0b744d58ee6))) (q (q (w 0x1dce3ce82c0897f 0xffc1ba47a3886e 0x13f627e82448f4b 0x79e0f681e702e5) (w 0x10ea0f6c6670bb6 0x15f415f87a78802 0x157a23fc47f0a1a 0x15f6299855f8ac2)) (q (w 0x1ea610a83990475 0x113e22784550dc1 0x13ba3d5c2f90ea1 0x158427947ad8dee) (w 0x1e6e044879a89e7 0x1ebe092811d0bb5 0x127a3d8c4030891 0x11ac003449f8e5a)))))) (q (q (q (q (q (w 0xbe41ab446b88da 0x1e2e191878a88db 0xb4a24fc49f0581 0xb04285848b0a2e) (w 0x1ece15887808917 0x1ba242c4850b09 0x1c7c1ad47b580aa 0xc8c31e47b785aa)) (q (w 0x38403c47b98c5e 0x13b204fc09f0f77 0x150c1be47bd8b16 0x3940fe45378a6e) (w 0x116c1fd47bf81c2 0xbe4398878e87f7 0x4bc06847c18562 0x1f1616c862e8f87))) (q (q (w 0x1f1e0f1810f0ef5 0x10da3e4c795057d 0x1c7c1aa47cb8766 0x1f363b582ce8e3f) (w 0x1f3e19281190e65 0x176a3e8c19b0401 0x16143e547d383c6 0x7cc0b881f48fab)) (q (w 0x11142c483ee83e7 0xdd410782c883eb 0xafa3ebc3ff05d2 0x1f6610a843f0f3a) (w 0x11223edc58b0a75 0x1e7421d47dd866e 0x78c04783030e0a 0x1f8618187048fbf)))) (q (q (q (w 0xb023f1c3d30889 0x36c3a647e58606 0x15bc2c747e781b2 0x1fae0b881fc8fd3) (w 0x14fa3f6c7830485 0xdf421c87ef8ec6 0x1fc619e82d686fb 0x1fce37887190581)) (q (w 0x3223fac2a10b3d 0x1e5416140c9893e 0x10e439f8544893f 0x1cfe1b583b30706) (w 0xc0c3b9c7730875 0xe1c39482d28fef 0x1fee2bf85468ff3 0x1d323fec7ad047d))) (q (q (w 0xe123ffc3dd07be 0x1bec11f4801880a 0x15762b7855c9007 0x20161c1854907de) (w 0x582403c02f01a1 0x2ba404c2db006e 0xbc06880cf026e 0x5860b0800d0012)) (q (w 0x1cfe21483d30e7d 0x122e158822b0915 0xdac1e983b31009 0x1d763ae8376900b) (w 0x10f2405c3ff0701 0x14fa406c2c50f3a 0x1d3c1ba453f8ade 0x204606d80ee901f))))) (q (q (q (q (w 0x152a3f4c7e90a91 0x1fec286454b8ac2 0xac43d082c28ff7 0x20561d984389027) (w 0xdf240bc719057d 0x144a1bec2150766 0x150229bc3b30a6e 0x7406645418ac2)) (q (w 0x1574278481981a2 0x10ec3b1856c89e3 0x15b6214855d8846 0x108a3b1c6f90ad1) (w 0x1d8c16847178e2e 0x1bba3b1c2b10846 0x7c0db47178e2e 0x1d64160401d803a))) (q (q (w 0xf4c34e47598846 0x207611586ac9037 0xde428bc7db0a2d 0xdac115821505a6) (w 0x10dc38683f28fb7 0x11ee23d8006903f 0xb7240fc429103d 0x18c03848218686)) (q (w 0xb3c07f80ee9047 0x15fc2b785190952 0x10ea07fc50d0a1e 0x1cf422544a98606) (w 0x902286c3d30402 0xa841e983f109e2 0x1cf61b583828a1f 0xac4412c7430fc9)))) (q (q (q (w 0x20a61a182d8904f 0x13a2415c56b0845 0x20b610084e989d6 0xa841f9482f8b2a) (w 0x20ce1b583849063 0x1db416848358456 0x1db621483370fba 0x1fe241bc22b047d)) (q (w 0x8fa41cc3d30456 0x20d410a85450f7a 0x1ef63f4844a8a8b 0x20ee11583d3070e) (w 0x152229bc5370585 0x23c3f245498ade 0x1fce15887f28adf 0x1f362c783370f99))) (q (q (w 0x20be214882f0fb9 0x12162898485087d 0x12ca289c42906f9 0x89416d44b389d6) (w 0x20fe21487dc907b 0x192420c2150d95 0xebc1f140338066 0x8d6106823480cb)) (q (w 0x88210fc20b043d 0x82c11142218416 0x88e1d383c08417 0xef21dfc3a7077d) (w 0x5040d343bd874e 0x52e09f814a834f 0x20d20a6c13f0299 0xe2c40243c1871e))))))) (q (q (q (q (q (q (w 0x1cfe1c5873e87c7 0x9f2289c3990a25 0xbf43e3427d8666 0xdf61cc837c8f8f) (w 0x20e2402c3931075 0xea43ff48398726 0x143e1c9850e8fff 0x1a23bc477000d)) (q (w 0x11d4003446f88de 0xb6244802c800f 0x5ba23ac4bd02dd 0x13340d3416f8982) (w 0x71626d81c4834f 0x912244c4f90489 0x13fc12244bd89f6 0x133628082448983))) (q (q (w 0x9aa122c5030489 0x141c141426b8a0a 0xb8e29182e28507 0x12b2205c5650815) (w 0x162c01644ad8b16 0xa0e2c58282805b 0x9aa0e2c57f0389 0x15fc171426b8afe)) (q (w 0x102e2bf840a85c7 0x12aa247c561091d 0x15dc24444ab89d6 0x136e2bc85508913) (w 0x11d2237c57908dd 0x15e425e44758af2 0x12de2b384b6897b 0x1a26bc56709ad)))) (q (q (q (w 0x155c0b740078aae 0x13062ab84c082df 0x1292249c52b0925 0x14ac23b44a58a56) (w 0x133629584cc88ef 0x129a25dc4dd0975 0x137424a44a789ba 0x9361268012892b)) (q (w 0x4a26ec6110025 0x83400944eb8d02 0x9261248012841b 0x4a129c2530025) (w 0x19fc00944f98c56 0x13fe339801289f7 0x4a280c65b0025 0x1a4400945038d1a))) (q (q (w 0x141e34280128a0b 0x4a291c6770025 0x19ec009452b8b82 0x155e32180128aa3) (w 0x4a2b0c5a30025 0x4412a40138bbe 0x2e00582548023 0x1f6a007c00f04a9)) (q (w 0x443444255871e 0x159636a800b001e 0x78c2b780ff0915 0xc0c11582b1011e) (w 0x66c1d9883081ff 0xae411684708917 0x133215cc2d105aa 0x1942168c335065e))))) (q (q (q (q (w 0x85436642d587a6 0x15de1cd86cc8acf 0x1a722bcc39b0d2d 0x17622bfc697072e) (w 0x20522c5c1db03be 0x1bdc37e843f0fae 0x168e24583b30ab6 0xad615a82b303dd)) (q (w 0x90a2e0c085058d 0x5141bc44d589aa 0xafc03d8405036e 0x177e39686f7058e) (w 0x1d7a308c31905bd 0xc7c1ab462b863a 0xf4418c844c863f 0x196e04e87ba8c87))) (q (q (w 0x88e26685530445 0xafa339c72106ad 0xc741ab467785d6 0xbac18f467b85d6) (w 0x1c1c37a82c0863f 0xd5c297852d0e5a 0x13c627882428cff 0x1a061b583d30701)) (q (w 0x2c00780110a01 0x14e02980728d0b 0x1a36031805500d9 0x19f434583b306e9) (w 0x2052348c2030412 0x10b421d47218852 0xafa3ebc1d50ebf 0xefa3edc2070406)))) (q (q (q (w 0x20c61d384890a9e 0x1144226483b82f6 0xee410d853c9087 0x211e0e8875e908b) (w 0x21262fa834f0cdd 0x1cf2425c02b0709 0x15042b8484d831e 0x214613f8380909f)) (q (w 0x20ea429c36b06e9 0x107c350485584ca 0x21661b5884a90af 0x158a42dc1fb0c0d) (w 0x10e242ec43506de 0x106442b485f8f4a 0x1a16333868490af 0x97612c825d0a79))) (q (q (w 0xdd2308c2250c21 0x15c2430c3a70756 0x154c1de48638a96 0xec41fe4865899a) (w 0x2c007852290cf 0xafa434c6ab0022 0x1fbc1ba486b8566 0x21be11282dc90db)) (q (w 0x1dea339c6730ddd 0xc7426648718852 0x21433f4327864e 0xacc33b487385f2) (w 0x21d617b83568cef 0x21de2ef81cd08fd 0x10da43cc6f706e9 0x1cbc160487b8856)))))) (q (q (q (q (q (w 0x113243fc35710fb 0xf840c3488180ca 0x120e17b8482830f 0xa5411d827b06b5) (w 0x221604287e49107 0x221e10983b906e9 0x1bca444c7db0ce1 0x1bf439683b90436)) (q (w 0x9e413a83808de7 0xca6194835a9117 0x52a446c34705ad 0x10042ae488f8302) (w 0x14c43ab84228abb 0x10e2449c3571123 0xa3411a489583b6 0x226614e8354912f))) (q (q (w 0xc5618b824b0629 0x11b218bc29f06b5 0x1004375489b8242 0xf4c214870e913b) (w 0xf4c21481f48e1f 0x1d66158875883eb 0x108a404c8090c5d 0xe54211489f871a)) (q (w 0x18e40dd86269143 0x1064312840d1147 0x189407f8808914b 0x42c452863b0826) (w 0x4dc2eb81310be2 0x85443b882a9013 0x21dc20e863290ef 0x18941ca88a78606)))) (q (q (q (w 0x189c40486390376 0x229431d81370bae 0x6ec20f86249013 0x22a6404862d0c4e) (w 0x18b445484110c71 0x107c31648099012 0x28c06648a98c4a 0x22a445385d71157)) (q (w 0x1074319839b0c4a 0x229431d81bb0c4a 0x104c31248099012 0x6a42088160914b) (w 0x13c424548a7914a 0x229c31c44f18542 0x101440648099012 0x100421e480d87fe))) (q (q (w 0x15043a98583058a 0xb12453c3750a86 0xdd420085430ea6 0x20aa21ec80d087a) (w 0x225c226480d8dee 0x143e115850e912f 0x228a404c8090c4d 0xbc06748a38822)) (q (w 0x1ee40fd85f09153 0xc6416c48ad864a 0xecc436843e915f 0x8ac39948b183b6) (w 0x22d601b82da9167 0xd6a45bc29d0e4d 0xc943e248b99122 0xbf444947c58632))))) (q (q (q (q (w 0x10a43bc858c9127 0x22f61ce84229177 0x22e61ce829d1171 0x1baa456c8ad0c5d) (w 0x103431d48bf8df2 0x230e1ab82f71183 0x230417b81db0f3d 0x230c29786fd0e5a)) (q (w 0x103c31948c18232 0x18ec17b847f042a 0x14bc46081af081a 0x18e4451862d1186) (w 0x202431881190376 0x202431887c50c4e 0xb6414582349183 0x231616d80371187))) (q (q (w 0xbe4090867f0c79 0x13e404b85d703f6 0x344066802f00f6 0x109a456c8ad1032) (w 0xa7c3e048c788aa 0x4a409785d70b3a 0x231431788ad0216 0x18c431388c10be2)) (q (w 0x228e451862d1012 0x1d3423b821d10d5 0xa402e805f0986 0x1bcc0828103108e) (w 0x354259872d0dfa 0x1e40ba85390a5e 0x13e40ad835700ea 0x167400e81b70f8a)))) (q (q (q (w 0x4d401781e70be2 0x334067810b0252 0x18dc20c863b05ee 0x18c431a86290c16) (w 0x189431380a31012 0x107431686331146 0x33200ec8a30c4a 0x230c16d405d826a)) (q (w 0x167609780cc82b7 0x1ce2022c0450f85 0x15f41ae46358656 0xe4067457d87e2) (w 0x22b645188a48de7 0x15cc29a87c508d9 0x224423647c58846 0x4843e285f09183))) (q (q (w 0x1ee22f8c6310bae 0x1ee60fd831905b2 0x1c1c20c86ef0c75 0x18f43dc846d0a5a) (w 0xe34319463d83f6 0x18e431e85f1083a 0x18b44518625115a 0x175c40486310242)) (q (w 0xd7200ec627003a 0x107c00e45d79122 0xe0200ec8a30c4a 0x17c611586eb0c86) (w 0x10fa319c10b0199 0x205c375463d8f26 0x20043754643842a 0x1ee61ca87168f27)))))))) (q (q (q (q (q (q (q (w 0x1f023e2c52d06a9 0x6c41bc48018242 0x202639686f70586 0x205e08c832506b5) (w 0x108a448c8090a31 0xe6c43b48a38ad2 0x8e611c8384915b 0x6fc31c81b91149)) (q (w 0x170200ec01d0b72 0x1e1c1ab45b9842a 0x18e60c088308b83 0xae405880b708f5) (w 0xa0a15cc4fd048a 0x1be41ec822704fa 0x16241f6427d8e0e 0x189a141c3d30fc6))) (q (q (w 0x203c161401d803a 0x8fc06382d28b13 0x142c28886f909e6 0xf8a063c2b10586) (w 0xb0a0ffc73f03fe 0x854163447d88fa 0xdac1c583768c4f 0x1e5c37f843e8f0f)) (q (w 0x1d9a17dc2fb076a 0x4741ae4767809e 0x229617b87da9063 0x18a634183a30c51) (w 0x13d2461c3231135 0x213c1bc44f5822e 0xaa41b3484f8846 0xb6414582da9193)))) (q (q (q (w 0x232e02880ca8517 0x4641ab48cd825e 0x234609b80cc919f 0x1e2469c3f7047d) (w 0x7741e748d58132 0x235e2148562879f 0x23660cd82a107e1 0x118446dc3a3084d)) (q (w 0x237e3a182be91bb 0x19640dd841d0c81 0x1962470c40f0d0e 0xa4c1b248e38376) (w 0x20ca472c2e90632 0x228c1c682050eb6 0x103434548a3871a 0x142c2088671114a))) (q (q (w 0x239e0d6840a914b 0x2294474c75b0709 0x1a1c1c78209040a 0x228e470867d1146) (w 0x8d2431c8630845 0x81c16148a5806e 0x1a4431448eb8406 0x4dc2ee46298712)) (q (w 0x23ac03d808f019a 0x103431485430ea6 0x190447088a30cf2 0x177620886710826) (w 0x160429f83990d21 0x1a3c0ed8429102a 0x118422b86590d06 0x104c32085dd084e))))) (q (q (q (q (w 0x238433e840d0d16 0x19f22eec8a30cf2 0x177434388e10736 0x177447186868737) (w 0xb0c18180928c53 0x124c33888890d16 0x52c25c841f0832 0x1bdc1ba83790302)) (q (w 0x1400182070e5a 0x19f406082090406 0x20ac314864111c2 0xe1cd85dd0d0e) (w 0x1132002c10f1125 0x39c03c41818686 0x91c153818681cf 0x4427f418788b2))) (q (q (w 0x80e34d800f0016 0x82604c80a709fd 0x91e04b80a109fd 0xa9e13282e10489) (w 0xe6e1d9880d06e9 0xa6c21b82610475 0x4642cd429b876a 0x4943b44493824e)) (q (w 0x20c048847a8bbb 0x19c617b847e8c53 0x1d9233cc1c702e5 0xd6a341c42903c6) (w 0x952348c29f022e 0x77c3bd42558562 0x235c311476585fa 0x50c11583848ed3)))) (q (q (q (w 0x20ae10a8378901b 0x213a444c41f0c25 0x4fc20e8619042a 0x104c30f83890286) (w 0x6fc2db484f9112 0x5ac0c286788b6f 0x186c0a9804f036e 0x175418188769113)) (q (w 0x184c20c81e70c42 0xe3430d841f036e 0x104c30f841d0c32 0x5cc0e580788bab) (w 0x222426e85d5029e 0x17560af884f0c36 0x175404c80a709b9 0x104c30f85b702be))) (q (q (w 0x6da26ec60b0c1e 0x1ef41c145b7814e 0x186e18c87e28bab 0x18641d9875d1019) (w 0x182c1d183a10c3a 0x1d760a1813f0712 0x111621483230889 0x10e2382c2f70e09)) (q (w 0xa7c1ae47bd877a 0x213e02480ca901b 0x183c26e81bb0c19 0x1044444c61f10ef) (w 0x1d7421346138c26 0x1da23aec8770c3e 0x1e6430e850b08aa 0x4fc0a082f70906)))))) (q (q (q (q (q (w 0x144c30e41418286 0x185c22b84610c46 0x184c158813f0282 0x183c0ed88770c3e) (w 0x4fe3ae84dd0c1a 0x187c09f840f0c31 0x1034444413f90ee 0xc2209fc13f0c42)) (q (w 0x57c0ad414184b6 0x4fc30a860b0287 0xc263f487e2827f 0x822001c0030b7d) (w 0xe3441942098156 0x13761c6873c8907 0xa9a289c38d10b1 0xe2c34042a7874e))) (q (q (w 0x122e1cc848a8b7f 0x61a305c00d02b5 0xe9c111418784a2 0xe6e1cb839a8447) (w 0x9f2278c39909e1 0x474439427d8666 0x183e17f88448c1b 0x9f212ec25b04b9)) (q (w 0xbd4122427d852e 0x239c161461385d6 0x151c28c85f08c2b 0x185e3f682be8be3) (w 0xf0230cc4530899 0x1e743f2461d8ff6 0x187e20184090876 0x188614e83b30c79)))) (q (q (q (w 0xdac311c22b0701 0x1d761e983868d03 0x9f4122847b045a 0x1ba213ec13f0eb6) (w 0x24057476990b6 0x8c40f7400d801a 0x4fc37882cf0162 0x12f4294833a815f)) (q (w 0x1fb611582d283df 0x1cb417f8263057d 0x124404942638dfa 0x332422c13f08d6) (w 0xc9435948598132 0xc8c30448738656 0x22e2304c8730bf6 0x1dfc40a4873864a))) (q (q (w 0x2c00885608eff 0x88a2b0c5ab001e 0x88e1f683f102f6 0x19e20eec1dd0875) (w 0x3de07b80f90316 0x62e1ad825b06ad 0x1ffa2d5c13f0fcd 0x4fc2354679827e)) (q (w 0x1e09f800688d7 0xad2237c13f08dd 0x4fc23d42b5827e 0x11c609f847088f7) (w 0x130a23bc13f08ed 0x4fc14044c3827e 0x12fe09f84be8503 0x5ba23ac13f08e9))))) (q (q (q (q (w 0x4fc3a6416f827e 0xae609f82b88e9b 0xfea09fc13f0c51 0x104437243fb8746) (w 0x103c4204629882e 0x1f9e20686a10586 0x1a7c16182370471 0xffc1ad86290fce)) (q (w 0xa0430983588473 0xea40cc83e907b2 0x14d411c43d9831e 0x133c269875b0ea6) (w 0x112437786f50232 0x18d437042398656 0x133e309867e87d3 0x1044350845b0d39))) (q (q (w 0xf7426784d3884e 0xc37781190c6a 0xea40c782810372 0xcac22484310896) (w 0x1ab441e823a899f 0x1b1c14f86eb0426 0x1be43b88635033a 0x1d340c5852d0a62)) (q (w 0xe241d183a107ba 0x5dc23a84c7099e 0x112c1d486f5031e 0x6d400184310c56) (w 0x6ec0dc801d0472 0xcac22487b10232 0xfa420b881a899f 0x74377844b0746)))) (q (q (q (w 0x143426943e98656 0x46419586ef07d2 0x103437043e9899e 0x184c10d82c48c53) (w 0x1b2c0a382810e9a 0xf7c314845b081e 0xea437a842707ba 0x10c431586ef0896)) (q (w 0x1cb422481b90006 0x116e45b820109c2 0x143436381470cf1 0x80427385350316) (w 0xfa422d83a30742 0x10c4315844b099e 0x7411c81b50006 0x1ec408c81bb0372))) (q (q (w 0xd621f4c32b0892 0x84c14c837504ca 0xf741ef81470e9a 0x143436f839f0d92) (w 0x138427386f70a6a 0x116e1c483a90402 0x126a267c32b0d21 0x1bdc1ba8265058a)) (q (w 0x84c267852f0e5a 0x6741cf86c90cf2 0xffc31586f50dbe 0xe2437786e50006) (w 0x63c1d48475098e 0xcac22484310896 0x112c22d81770c6a 0xc21883ff0c56))))))) (q (q (q (q (q (q (w 0x6e400e8239036a 0x1ec422481bb07d2 0x1aba162c1190656 0x14b437c86eb02b6) (w 0x5ac02885af099e 0x57c19586f50322 0x5fc3a6445b8b9a 0xa7c1ac806b04ce)) (q (w 0x284344406b8072 0x34409e817f812e 0xf741ef806b019e 0xea4195835101fa) (w 0x19c2e6815f0006 0x1440d1816a80cf 0xf4c03386df0b5e 0x1394273848f0a6a))) (q (q (w 0x1734162845b0402 0x8e40da814507d2 0x4640dd81b9003a 0x10c4315844b0f62) (w 0x16ba033c32b0892 0x11ea035c0510d22 0x1fc08181050052 0x41203fc08b01da)) (q (w 0x37c045c1030052 0x20c11cc13f027b 0x129c292807f0282 0x62c13c82450912) (w 0x12b41d4835706b6 0x1fe273853509be 0x41401486eb017d 0x130c06a84790206)))) (q (q (q (w 0x12cc03a819700f2 0x14429c86890b5e 0x464035804f0092 0x33c0c785cd0752) (w 0x6ec2e6807f0402 0x112c37a81190ed6 0x1ec218862b0dde 0x11240dc800300ce)) (q (w 0x1ac06740298656 0xa429881bb0b9a 0x19c03d832b0372 0x129c11c4029803a) (w 0x2fc081406b848a 0x11bc250849701be 0x1aa05fc00308e2 0x14b41ad818b04f2))) (q (q (w 0xea429086f90966 0x184a035c083011e 0x14b41ab835b04f2 0xea409f80bf095a) (w 0x244041808f0006 0x844135852e817f 0x5ec0bc818b0532 0x129c0b784c10c26)) (q (w 0x103c36541038946 0x2154149837b07f6 0x14b41ab835b057a 0x22c25784ad0dee) (w 0x2fc1ee810301be 0xea41e886f50dd6 0x20c047818f0322 0xcac225800300d6))))) (q (q (q (q (w 0x10c41ff86ef0c52 0xcac08c862b0892 0x129409e847680d7 0x66429c84c30966) (w 0x20c048806b07b2 0x18ac1d48119011e 0x63c00184490862 0x1a72035c32b0896)) (q (w 0x2fe1d1808b8822 0x804035863509a6 0x6e4001801d00fe 0x18ac377844b0232) (w 0x19c19584490862 0xa603381b10052 0xbdc10a883b06e9 0xdac05f8067863e))) (q (q (w 0x62c14a829d0d8e 0x1bdc195835706b6 0x8042c985350b1a 0xe8c1c481b90006) (w 0x1654274801d0742 0x173a035c1190052 0x10442e182f7081a 0x164c29a83570372)) (q (w 0x1fe19581190052 0x17b42d881350989 0x1a8428182f9053e 0x2fe0af8411081a) (w 0xa541c7836b00cd 0xa7420686a10d96 0x1bdc0b580bf02ae 0x16340dc83570006)))) (q (q (q (w 0x14d41ad818b0822 0x1ac03f832b0b26 0x13a41008191003a 0x19e08c80290b2a) (w 0x16b205fc29f0b61 0x2fa06fc29f053a 0xd6c0338051081a 0x1fc19585930a6a)) (q (w 0x19e08c8029003a 0x4d403882910065 0x1a742d283f900a2 0x17841d883eb053e) (w 0x10a43e382f70872 0xd5c1ad829300ce 0x14d41008191003a 0xcac2c686fd0b26))) (q (q (w 0x1ac03f841101fa 0x464014859509d2 0x10a4433843880cf 0x1ae22186e508ca) (w 0xe1203fc41502b9 0xe3c1b58379046e 0x163c2a4858d0dee 0x5440ab807e817f)) (q (w 0x51403580bf0d92 0x16bc36f805102d6 0xd6c1498691053a 0x1bf419583510352) (w 0x6442c985350b1a 0x19c2e6801d0402 0x165427481b90376 0x1b7a035c1190052)))))) (q (q (q (q (q (w 0x1b2203fc39f053a 0x71205fc07f017e 0x11d41df842d01ba 0x1324238837509b6) (w 0x6741178237098e 0xa641b5884d070a 0x5dc0a4829d053e 0x1fc36480bf0356)) (q (w 0x163c2a4858d0dee 0x1ac1ad83890da6 0x6e400e800300ce 0x13a429a82010376) (w 0xcac01485950b26 0x14406840298232 0x17ac2e685af026a 0x1ae191867e80cf))) (q (q (w 0x1a0410a88090a8d 0xbac43f407f86d6 0x12406840bf8636 0x40e3b3868901bb) (w 0xdd209ec47b0489 0x89c16741418ffa 0x11bc3a041578666 0x5be03b884482bb)) (q (w 0x5de190831b09f9 0x233a0bcc2110279 0xecc453423785ee 0x1c0a11cc1e30606) (w 0xedc3a642678852 0x9e6115823a84d7 0x193a148c09b019d 0x107436242c58376)))) (q (q (q (w 0x5f40c1837686b3 0x6061d7818082fb 0x1be438386f50dd5 0xdee20686d88307) (w 0x1f94181861f0e35 0x8ac3c943af83be 0xdee17b837a87b3 0xf7621582ef086d)) (q (w 0x199c0dd841d0c9d 0x22d411a82da87d3 0x1be43ad83d887d7 0xfee18c86ee87b3) (w 0x58e0b3816306fd 0x1aaa0b3c3e90d89 0x22940b383c105b6 0x108c2b4875b04a2))) (q (q (w 0xe341ac82c482cf 0x218c1e0416782ce 0xd661eb874c858b 0x22c21f4c4290871) (w 0x1b641c5836b042a 0x1b12218c667081a 0x193c218845b881e 0x1b4434d82f70826)) (q (w 0x1b6421384550822 0xb643554431881a 0x1c1c22483190646 0x1a6c17b87910af6) (w 0x104c32781db0822 0x199c21886dd0852 0x1b72218c40d0db2 0x193c0ed84570e7e))))) (q (q (q (q (w 0x118436886670826 0x103436c84310d72 0x1fb2218c45b084e 0x101431144498df2) (w 0x163c3b585490dd6 0xd5222dc323088a 0x220418c829d06f6 0xdd42a1853504a2)) (q (w 0xecc208869b042a 0x1b641c483a30da2 0xe84362836b081a 0xac42f842518862) (w 0x94435c81810d56 0x1a6c10a83750dee 0xecc1b583890822 0xe84362840d0db2))) (q (q (w 0x60621883a30da2 0x10a42a585910e05 0xf4c1bdc73d04a3 0x103436c81810dba) (w 0x1b141d186d10712 0x8ea0c0c4310742 0x60223ac3750f5a 0x6062188637084a)) (q (w 0x10dc212c79d0f31 0x11e63b787e28863 0x163c20285490c45 0x8ac1e987e308f2) (w 0xd601a8234891f 0x22b224bc2150585 0xc8c3dc449b85ee 0xde444783748943)))) (q (q (q (w 0x2c405b847a8947 0x129e21487e2894b 0xe6e1b582150735 0xd720d2c1a50389) (w 0x96c1f941c585ea 0x10dc12d83ec895b 0x157c2b586fd076a 0x202c38144af8ae2)) (q (w 0x98e1588262898b 0x1f8c263c3ff0705 0x22fc2b444c987a6 0x85439544cf8846) (w 0x6040b386d489a7 0x9dc1f841678cce 0x8cc169418184fe 0x9fe252847b04ef))) (q (q (w 0xeb40b681a70ac5 0x2bc118885082db 0x1c238816d09fa 0x2be3ad86f90562) (w 0x5b62608527060d 0x1ef20d3c525060d 0x12243a6854f085a 0x10b421c430785de)) (q (w 0x122418381a68983 0xc1e1f686ce834f 0x17cc26dc1fb0cad 0x10a4131824489cb) (w 0x7e2273c32d0666 0x4dc45541f982ce 0x7440d3450d8bb6 0x13020d3c2ef0e9a))))))))) (q (q (q (q (q (q (q (q (w 0x89c09e44c183a2 0x7ec3014521842e 0x149e20c866c8a4b 0x23417883010279) (w 0x153e1088244827b 0x16c617f82ef09f9 0x19522a7c54f057d 0x8b42904613882a)) (q (w 0x2ec09f461f8422 0x84430f824505a6 0xcd419780830562 0x18ae09885d28c53) (w 0x12b231ac7bf00f1 0x604170816d04ca 0x12b605d82d28303 0xb4a31bc1fb0be9))) (q (q (w 0x126413d8335017a 0xac409f8007048a 0x1e04180910006 0x9ee324845f0ca1) (w 0x14a411684ad0675 0x1074365433b897a 0x332256c6550933 0x20409e44bd8262)) (q (w 0x5ce0b38172827b 0x7aa0f8c16703e1 0x59c0f341eb82ce 0x7a60b381e883cf) (w 0x3a005c1670015 0x59c008400f82ce 0x3de0b380f68023 0x484122825906b9)))) (q (q (q (w 0x6c001884508f6 0xc03b815c82cf 0x1fb403b809282bb 0x6c0018245092a) (w 0x16f4286866084b3 0x2e00585568a1b 0x14a62e981fb0bdd 0x211c0ee82630e99)) (q (w 0x2ec0b7464f8dfa 0x79c0db46678006 0x19242f2869b8146 0x173a35cc5c70d57) (w 0x11c2362c5bb0832 0xb4c04680810466 0x183c37c82c109fa 0xac42b585690e5a))) (q (q (w 0xac43a187988da3 0x1b6638c87ec8dab 0x2a36ec36b06f1 0x17fa005c011001e) (w 0xdfa007c325083a 0x461cf8151078e 0x1be432c86290c6d 0xafc20e863f0ad2)) (q (w 0x108c2b582b10e5a 0x1d6436a866f0cc6 0x17d40fd866e8deb 0xfd40324703864a) (w 0xfd61b28441050e 0x1c662da80890be5 0x7e238dc7990b91 0x1d060db872b829e))))) (q (q (q (q (w 0x1cb40fd8799001d 0x3e15884230ad6 0x6ec3b7c1fb0be5 0x76c21f4793864a) (w 0x1bd400787928f5b 0x1b442898166801f 0x33409485ef0102 0x1744304841d0d9a)) (q (w 0xb2c0d48769001e 0x1d6c3ac807b064a 0xafc2b985350ad2 0x15ac39687db0562) (w 0xc8418d81bf0846 0x6ec32b41678dea 0x1bd40b3800f0a27 0x59e20e871a801f))) (q (q (w 0x1cb40b381bf0de9 0x59e15884230ad6 0xcec238808104b1 0x17fc19a825989fa) (w 0x107436a86cd03f6 0x1f6c2b486f9001e 0x15ac39682bf0036 0x6a43ac82b10846)) (q (w 0xafc10881670182 0xac4211856b0e5a 0x7ec45685fe82cf 0x59c197841d0ace) (w 0x108c2b5872d057e 0x22432441678562 0x6ec2dd45678b8e 0x59c37a8609837e)))) (q (q (q (w 0x1b560df85ba8da3 0x84400d82b104b1 0x195c3b78335065e 0x59c06087db0037) (w 0x1be4158872d057e 0x1d64211856b0ad2 0x1bd40dd86d1001e 0xdb442088de801f)) (q (w 0x3c24c800f0562 0x7ec314860682cf 0x1cb437c82c1057e 0x108c32a856b0ad2) (w 0x3c34586e902ce 0xf0c1bf400f8562 0x10640074167873e 0x16cc04785ba801f))) (q (q (w 0x2242e442598f36 0x18ac2f243c38c96 0x4bc2cc44998eaa 0x4d42cd46078252) (w 0x1a022cdc6070ba6 0xc00d46078ff6 0x3c3c986090182 0xafc2b486f90eb2)) (q (w 0x1bd4211856b0e5a 0x144c37a81bb0562 0x216a007c6f5001e 0x3c17b83250832) (w 0x171c0df86608037 0x106435f45138036 0x30439586b90606 0x6c00786310a26)))))) (q (q (q (q (q (w 0x16cc0df85da8037 0x18a60af85008a27 0x7b43768741013a 0x18c60f387408c57) (w 0x3c181862b0039 0x6fc0af852a8c57 0x18c404e80ad0c56 0x3c1818513003a)) (q (w 0x18ae05186308a27 0x10742f3822b0905 0x18ac21185690eb6 0x3c181801d0a26) (w 0x18ae0df866c8a27 0x18aa345c4190bd9 0x52a35cc6c50832 0x1bdc1618379011a))) (q (q (w 0x21041e085470e5a 0xac41b581f902ea 0x140a362c4ad083a 0x1b4604c80a702be) (w 0xc0416884b90d89 0x1da400181370d16 0x144c35c80c10832 0x234a00dc00f0036)) (q (w 0x8ac065854d0072 0x1b4425682150782 0x7435c84190036 0xc943b7401b8a26) (w 0x18fa289c01b095b 0x1a2e2dd854d837e 0x1fd412146b98036 0x1894065803900a2)))) (q (q (q (w 0x1bb614982788d8b 0x1b14328845906ca 0x11ec05c87ec8d8b 0xac436282170676) (w 0x1be409b82e90632 0x108c2b983f70ad2 0x192418185d90d72 0xbfc17081ef048a)) (q (w 0x6c320800f0a26 0x28406e855683df 0x17ca06ec137012e 0x3740fd81ef066a) (w 0x3c18185d90d72 0x6c28986490c4a 0x2ec02d810081bb 0x12c202dc13d01da))) (q (q (w 0xaf402d83750a7e 0x204c39685f080b7 0x16c325836b0562 0x114c32083bf06d6) (w 0x195420a864b02ea 0xa4c1af405b8602 0x108c2b8855f07e2 0xb442a9805b0336)) (q (w 0x4ec2ec859f0602 0xba418c810b026e 0x195419a84530c82 0x18640f583f480b7) (w 0x16c1b140ed88a6 0x18641e881f90daa 0x195431f84e508a6 0x6c289864901ba))))) (q (q (q (q (w 0x6e00782e90632 0x16f202dc1bb0cc1 0x6c06ec1bd0376 0xc940dd86368203) (w 0x66c0c041ef8036 0x7bc02d801a8303 0xb4609685f483df 0xa9219dc1370bb5)) (q (w 0x8ec11f88bd0076 0x147437c84f30ad2 0x4fc05d822d05a6 0xc1a882b1057a) (w 0x11c2152c2ff0182 0xb4c05c80bb042e 0x1cb437c82c30456 0xc158856b0ad2))) (q (q (w 0x18dc15284230182 0x13f412284890a12 0x6c00782e105fe 0x18dc19a80c10006) (w 0x176a152c1ef0202 0xcec152866d01da 0x7bc00782e90632 0x2ec13b41018202)) (q (w 0x6c0dd810084ef 0x198c303849e8203 0x114c22683d1082a 0x23c18c82b10cda) (w 0x3c08083030036 0x3e00d81bb03de 0x5ca00dc85d10bd 0x20d4366410183ee)))) (q (q (q (w 0x108c2b4875b083a 0x19ba0f7c00f0cae 0x3e00781ef0376 0x5720f7c7850585) (w 0xf240f8415d8122 0x7de04b80cc83e3 0x1ad20f8c45103e1 0x1f22152c649083a)) (q (w 0x108c2b5872d083a 0x38407b42e18562 0x274056852a81ef 0xac426743bf8b66) (w 0x158a007c00f0793 0x9d4122437186e2 0xd6c33d818b094a 0x81419180c3010e))) (q (q (w 0x14d419187630b7a 0x15a437c87810ae6 0x30e158800f0846 0x55c10b82b90b79) (w 0x1be43c082050646 0xbac16182610ad2 0x1cb415880c30582 0x30e00784230ad6)) (q (w 0x139c03e808704fd 0x15ac15886590b7a 0x3c21185690df2 0x53c071817282af) (w 0xba40f681b701f2 0x38e2ed83370bea 0x38c04e80ad0c51 0x209c33085db05a2))))))) (q (q (q (q (q (q (w 0x7415881570582 0x15ac39683370186 0x149c31f800f0846 0x1c5c00740c38c7e) (w 0x30e31f80c30a4e 0x38e09e847b0a9d 0x30417083030a19 0x38a07cc00f0646)) (q (w 0x149a071c08d0102 0xf2431f80c301f2 0x3e610b81788187 0x69a0abc8330b91) (w 0x1fb20bcc26707be 0x55a0c5c6f90562 0x1d6c0c582cd083a 0x30c2118569037e))) (q (q (w 0x62e1ed844682af 0x193c3c68215077a 0x1c1c37e82bd03ba 0x10a413184cd0aa6) (w 0x2f40008092834f 0xafc181844900ee 0x1cb42b482b1034e 0x1254199832d066e)) (q (w 0x30400184e7093a 0x30c211856b02ae 0x12640664001801e 0xcdc1918001104e) (w 0x32a000c157001e 0xfdc03bc2430072 0x5b412d84230ae6 0x24e06080030932)))) (q (q (q (w 0x8b41698027047d 0x15cc1fb85690df2 0xaf4049813d017b 0xcdc19184230562) (w 0xc0078333065a 0x24e00081570182 0x4f620e84191081 0x1cb404982bf0002)) (q (w 0x24e15884230ad6 0x24c09ec13d0585 0x15ac39682b10002 0x8540bc40018846) (w 0x174c080844702ea 0x1c1c37e8429104e 0x98406080030ad2 0x15ac39682b10586))) (q (q (w 0x24e00787590846 0x1cb4158807b0279 0x28c04984230ad6 0xc8c061800100f6) (w 0x55c0078333066e 0x1bb41b040018792 0x2f407185d9025a 0xc64320857307ee)) (q (w 0xc8c3248333065a 0xb0c00083370be6 0x15ac39682bf05d2 0x24e158800f0846) (w 0x15a42b581a70c25 0xcb432080c30846 0x400787a10666 0x4416a40e38126))))) (q (q (q (q (w 0x4f62148101088e 0xa4c150827b06c9 0x155c03a861f0482 0x213c2cf8039009e) (w 0x4c432088cd0196 0x9f413d41578c92 0x9c120829306ca 0x19042b983f701f2)) (q (w 0x84410b80010c92 0x108c2b486f905a6 0x58a0bcc2b1001e 0x1cc0c883ef0762) (w 0x88c46c82930b3e 0x940b3865107a6 0x1d42ab804f0042 0x55c006822b02f2))) (q (q (w 0x4f432a816d01d6 0x854071875905d2 0xaec09887a10422 0x15cc1fb85690e0e) (w 0x30c21185710abe 0xcb418c86250c82 0x17cc19186490666 0x83c000800f066e)) (q (w 0x406186d50126 0x96c03b40018792 0x1ec04780070932 0x1cb437c83f70586) (w 0x15ac2b48573017a 0xc8c00082b10846 0x304007832d066e 0x16f40c085ca804b)))) (q (q (q (w 0x173c121804308be 0xbfc12d848d06c6 0x1c64003846f025a 0x23c04882590ace) (w 0x157c16180890106 0x2f439686f907ee 0x15ac2b485730ae2 0x6a4158842311c6)) (q (w 0xcdc19183190002 0x94174800f065a 0x2003c2b111be 0x4408040258376) (w 0x1d72021c6630cd2 0x108c2b4875b0456 0x83c10a80250086 0x17d2003c007001e))) (q (q (w 0x3c19b80010376 0x16c2000c01d000e 0xafc041809108e2 0x200c16740078586) (w 0x41e4400f8456 0xeac1d483828003 0x421185690eb6 0x181420985f28003)) (q (w 0x1922021c4bd004b 0x10c03ac6bd0826 0x6dc0a781008087 0x1ca41e0407783ce) (w 0x103c32580938fda 0x8fc27384ee817b 0x2dc06284a501f2 0xcb4158822b017a)))))) (q (q (q (q (q (w 0x190400086530666 0x10c2dd808700fa 0x1ec03b8323066e 0x2142e6407d8002) (w 0x96420980bd8bd6 0xcdc021802500fa 0x10e000807b0646 0x1c4403ec7470ca5)) (q (w 0x136a021c0010086 0x18c437340c380ee 0x4071c413018b 0x16ec05a8092825b) (w 0x17cc207864b11a2 0x4061812d0ca6 0x12b432440938562 0x24c07186570187))) (q (q (w 0x11fc2a340e38002 0xc0c0ef83c1042a 0x17ac36484190dca 0x4f6209841d0002) (w 0x115c0678169084d 0x964000865300f6 0x38c09e86570186 0x1b72021c07b0086)) (q (w 0x163410e80190dee 0x1db43ee80b50cce 0x3ac20e86c90562 0x420c86e50852) (w 0x9603b80248033 0x66000807b0032 0xac410a86f3001d 0x2f420e80010d92)))) (q (q (q (w 0x1ec02180010032 0x1dac37540198826 0xac437780778b1e 0x6432987490086) (w 0x4b409e40198002 0x1ec04940c380f6 0x38e1ec852c8127 0x194c3a484e5046e)) (q (w 0x30c04986490002 0x1942049c0430032 0x109c1d187d90766 0x115c2c583030c96) (w 0x1764329807d081e 0xbe409088b280fb 0x24c2ec807d0c92 0x10c00c80c30cae))) (q (q (w 0x19aa00cc0010562 0x400c863f0826 0xe410a800e8033 0x4dc01280cb066e) (w 0x420e86c90562 0xbdc085806a8087 0x1b9402186bd019a 0x1db2021c0010832)) (q (w 0x1734012806b816a 0xac420c86e50086 0x1a22012c0010032 0x274056804382be) (w 0x96000802500fb 0xac446182f910f9 0x1c4421483ae8127 0xac420e86c906d6))))) (q (q (q (q (w 0x10a061c0010bd6 0x1fda096c0a70132 0x30a09ec42903be 0x13c2012c019004a) (w 0x312020c2150082 0x1f6000802500fa 0x63c13482310b55 0x3c439e8385087e)) (q (w 0x1d6c2c2820101de 0x142c3a984e90956 0xdac18187e50a2a 0x7340fc81750e22) (w 0x181408686870562 0x420e86c903f6 0x439585eb036e 0x2ba061c001025a))) (q (q (w 0x35c13480170466 0x3bc07882d3087e 0xcbc25586f90b0a 0x1fcc28a850b0ea6) (w 0xac418187e50192 0x1b24388836b03be 0x7ec30280b5083a 0x17ac06185cd0236)) (q (w 0x1a1c01286e700fa 0xe1a00bc0190002 0x961e982670fd2 0x19aa00bc413002d) (w 0x5c209807d8002 0x2be16a844a802f 0x1de41f833700ed 0x204a061c7cd107d)))) (q (q (q (w 0x194c207864b0c3a 0x5e00b80190002 0x159200cc3a3118d 0x1442d740c58616) (w 0x49c40640c98916 0x1e6414f8730825b 0xac436c879882af 0x32c027868882c7)) (q (w 0x11c3464167909e 0x5b6212843a808f 0x140a0bcc7a50f95 0x11a0c0c04f0092) (w 0xed41354047833e 0x77640782be834f 0x7743a983ff0fa9 0x3120f6c3b3057e))) (q (q (w 0x8540ee40c5861a 0x1464396861483bb 0x85415887ed04aa 0x6b41bc420586d6) (w 0x1cb437b840b0586 0x88e2a383c0835b 0xac410a836b035a 0x6e42e641ad802e)) (q (w 0x6b621481ac845b 0x1b2422c80010dce 0x112429d42338002 0x85410283ff06ea) (w 0x1eb2121c3b30562 0x15bc18187530b0a 0x966121801684ab 0xb0c2d7807b1195)))))))) (q (q (q (q (q (q (q (w 0xac409b82150916 0x160c2af85810e6a 0x324065425b845a 0x162437b807b0ab6) (w 0xac409b821506ea 0x1812064c3b30002 0x173405a826183f6 0x96c44a83ff0192)) (q (w 0xac412a85eb04b2 0x436f83b3002e 0x1b94364823308c6 0x23442f440c98002) (w 0x141a119c07b011e 0x12f406880970092 0x125a12cc1370ece 0x180c3ee858d0e5a))) (q (q (w 0x8cc09e85e904b2 0xdf2119c6e30562 0xac424b81db0362 0x76c40a85810e6a) (w 0x8ce00b8233002e 0x854066807b0b11 0xecc12a85ef026e 0x8cc1ff84290dc6)) (q (w 0x172a119c0170562 0x5c23082558372 0x14fc1d9878684b3 0x174421488150b02) (w 0x6ac1b882c284b7 0x160439a825b0362 0x174421488150af6 0x6ae0ed82b10372)))) (q (q (q (w 0x6ac12c425b802e 0x5c23084570466 0x23c46885ec8357 0xf4c03f425980f6) (w 0x1fe00b86e90562 0x1b82131c22b0b7d 0x115c0d5846100fe 0x23442f3407f8192)) (q (w 0x6a403d808f0786 0x1c5402484fa8357 0x1d9c2ff80cd012e 0x14841674269826e) (w 0xbbc396876b0586 0x2ec2c6858f05fe 0x1db438583370172 0x10a433e82690fba))) (q (q (w 0x9a6158813d0bce 0x76c13481b90b91 0x5c22b86cd0356 0x9d60dc801684d7) (w 0x32403f826b0d95 0x32607b816680ff 0x181408180970979 0x1f7c2f5813700ee)) (q (w 0x5c11684290562 0x1fe203bc0010dca 0x10ec15e823b07ce 0x1bf411581db112a) (w 0x1fb428e84f30a32 0x25c02140f78562 0x59e08680fe8087 0x40a021c0a10085))))) (q (q (q (q (w 0x17ac09b810383ee 0x7ec302801702ce 0x10c065426b8002 0x90441684f68087) (w 0x16bc08a819b0542 0x8b213dc03900a2 0x1b9403b86e704d6 0x1fa03bc0170002)) (q (w 0x88a03bc077081e 0x1b2403fc2150ce2 0x1af400b86e503b6 0x20da111c00100ee) (w 0x5ac338803909de 0x6840088151041e 0x88c116c39f03f2 0x11a435e846503b6))) (q (q (w 0x1dc00b80010dca 0x1e443c486f08447 0x812135c2f70646 0x81635a86c10852) (w 0xbdc13581630d99 0x1b02102c1db040a 0x11ca0d6c6b5035a 0x1e44015858102ba)) (q (w 0x76c158878b0052 0x1fc366427f85ee 0x76c10281ad04fe 0x9aa0d6c0c1002e) (w 0x1dc0d6420584fe 0xa5c3a98006835b 0xdd423a80270a86 0x8541b5822b0282)))) (q (q (q (w 0x30400180170562 0x90c22a86bb0766 0x115400b86b50d76 0x50609480d0800f) (w 0xffc2a3881d0709 0x8540b681ed0ce2 0xac417b84550596 0x9ae19288ce8487)) (q (w 0x1c00b81db0485 0x7ec3e785fe8487 0xbdc12182b10456 0x88c03b81ad000e) (w 0x1dc0dc85c6800f 0x8120d6c007002e 0xecc3ec420583b6 0x8142e884550b96))) (q (q (w 0x6e417b81db0562 0x6b40dc85c9002e 0x1e1118017000e 0xac410a88910dd5) (w 0x6b619186cb06d6 0x24a01bc0370419 0xac43214093811e 0x5c0d686e88487)) (q (w 0x6b600380770d7e 0xb4c425881702b9 0x1be43ad85330586 0x13bc27684f30e5a) (w 0x85414e822b0f52 0x113c13fc36b0562 0x1dc35f8017035a 0x88c06080070d96)))))) (q (q (q (q (q (w 0x85439186ea80ef 0x8ac0f741ad8562 0x7be1588215053a 0x1c03b82750b9d) (w 0x1de1ff8384800f 0x2ec28e80f70a96 0x3de11582b104ee 0xa5c16786fb0475)) (q (w 0x3dc23d8245066a 0xac417f82ef057a 0x20e04880830456 0x1e111840f000d) (w 0x205a007c039001d 0x176a07bc32501c6 0x1243ef8501012e 0x4c438a84bd1032))) (q (q (w 0x9de19b848e8447 0x19bc21482230bea 0x198422b84610cd2 0xa5e003801700fa) (w 0xae617f82ef0e99 0x8fc14d803f04f9 0x14443a984f30b0a 0x2dc07c82c30a16)) (q (w 0x20e4199832d0162 0x1964158848f0456 0x5c04484610cd2 0x16f422b866f0852) (w 0xa5c330800700fa 0x1c4c372403f800e 0xfe0038001007e 0x19aa03ec21503d9)))) (q (q (q (w 0x1bc2058c001000e 0x1f1205bc3230a36 0x16843d986f9053e 0x1ec0ae88cd0056) (w 0x3e607e85bd0646 0xbdc07c822b0901 0x142c38386ee81f3 0x130c23b80910582)) (q (w 0x74c0f0845b07be 0x17d405c80bb0e16 0x196400b82b101f2 0x2dc337832305ee) (w 0x6841fc40918cde 0xd5408083d10526 0x1c1c29785f5088a 0x142c39683b1016a))) (q (q (w 0x22416087a30fe6 0xe8c21483230122 0x5c15884670cde 0x19b417b80b106a2) (w 0x1baa048c03f000e 0xc9405bc29d0e3e 0xbdc15881fb0bea 0xfc22a86690cda)) (q (w 0x1e00380b10122 0x1af401fc1370085 0x1240fb86888087 0x1af409b87670086) (w 0x16bc0cd850e8087 0x1f7c02185ea8123 0x5c00086e50852 0x59c01f85ea8087))))) (q (q (q (q (w 0x87a058c001007f 0xf1c00883fd0556 0x5a411585450d92 0x6840588039009e) (w 0x7ec30281f90576 0xfc30240b18002 0xfc115827a807f 0x1b7c302801703b6)) (q (w 0x1b9400b80b10002 0x19ac02186e703f6 0x173400380010d7a 0x814373403f8002) (w 0x1fc11686c88087 0x2c600b81db0002 0x7ec30283250e4d 0xa7403381270336))) (q (q (w 0x1b7c14e88010dbe 0x5c0ed80430162 0x1b94335803f0002 0x433581b90002) (w 0x6e42ed403f802e 0x19e46e803e8087 0x2c6119825b0b95 0x172436681ab04d1)) (q (w 0x2c600b81db0162 0x19bc2de84290445 0x9da07cc0170162 0x19bc2fa86690852) (w 0x103c03380f90162 0x20c03e40b1807e 0xac42e585b50107 0x20a07cc0170006)))) (q (q (q (w 0x12642f480838562 0x1ec1a880cd026e 0x6ac07c8017011e 0x5c0fd840f0006) (w 0xdac2f840f9807e 0xac410a82c30e5a 0x4dc0b480d082bb 0x5742ff81670bce)) (q (w 0x6a0aec427081e 0x1d4c20385410b0a 0x14dc2c4850b0a22 0x1f41d982150586) (w 0x3e40ae85cb0b92 0x76c0fd840f0562 0x6e003803f002e 0xecc1b588790be1))) (q (q (w 0x6c33486630f2a 0x1c158840f0162 0x1ba200dc067007e 0x1cb43ad85f10b7e) (w 0xac412c82c30a16 0x1b2c1b5822b1082 0x1b842e784270742 0xfc00380170036)) (q (w 0x5c0dc801b80ce 0xecc1b5858880fb 0x1f433486630f2a 0x19c01f82b1081e) (w 0x19e00b801b0112 0x19b203ec3d30d01 0x6c03380b18372 0x236c01f401b802e))))))) (q (q (q (q (q (q (w 0x94403e4067800e 0x1b8a03ec2050d76 0x1f603e86c104fe 0x17f41d980830b11) (w 0xdac10a82b10d76 0x90c19286028107 0x7ec04182f704fe 0x5c03e8003002e)) (q (w 0x7ec2ff407d80ce 0x1b3405b83250107 0x1ad436382f7040a 0x5c158806700fa) (w 0x23a203ec03f081e 0x142c1b580f98456 0x198433182f70f32 0x103c00d82b100fa))) (q (q (w 0xe8c334407d807e 0x198c33081ef084e 0x1f40448275081e 0x6c01f8007002e) (w 0x19c13f86e0800f 0x1afc00b840f0d96 0x1c01f866d0036 0x5c003866d0372)) (q (w 0x6e0dc866a800f 0x1b9c19b80c90c09 0x4dc187831901da 0x19e36c82c2807f) (w 0x1ec047803f0bd5 0x1d6c1e0403f8002 0x85430e82c280fb 0x1af401f82b10193)))) (q (q (q (w 0x1c00b80010b9a 0xc8c0fd86e6807f 0xfc00083250c0a 0xac400780ca807f) (w 0x17ac09b807b007e 0x173435e8215011e 0x6b2007c001002e 0x332007c00f007e)) (q (w 0x6bc01440ed80f6 0x24c2f581290c0a 0x5c03d80cd0dce 0x40c2f5415d8002) (w 0x400b86e70126 0xdac33c85d48207 0x73c33f82f50d0e 0x2fc302802903ae))) (q (q (w 0x574081810b0252 0xac437380930bd6 0x55a049c001002e 0x1c9a05fc1f105d2) (w 0x1b7c0cd82a3035e 0x7e404785eb017e 0x3b408581350b5e 0x5c158808f0bd6)) (q (w 0x6b40498001000e 0x173401f800f0cd6 0x1054364400f8002 0x1c000800f007f) (w 0x24e0e680fa801f 0x3e00b81b9001d 0x1f0a05fc0010cd6 0x103400340ed80a2))))) (q (q (q (q (w 0x1d4c3c74007817e 0x40e1bf86c8817f 0x1b7a0abc3910ca1 0xe54000415d8726) (w 0x6ae206866b02cf 0x198a0d6c1510ec1 0xf3422041af871a 0xd620e7c1eb02e6)) (q (w 0x29412341d787aa 0x7b610382b483d7 0x69a0b7c00302dd 0xea40eb41a7874e) (w 0x7be047823883af 0xdfa023c12b008d 0xe3c01f412b843e 0x1b4c0d5801d001e))) (q (q (w 0xe3c003400f881a 0x6ae0d681f8807f 0x1722007c167001d 0x4dc00641ad871a) (w 0x6e0de801a801b 0xc23584910129 0x6f60de854c812b 0x1c720fbc8b90cd1)) (q (w 0xea418342058866 0xe5c3314207874e 0xcdc44e42238cd2 0x8b638386f90fba) (w 0x8ce19188050cd1 0x166207cc0f90a59 0xc4a11cc121024e 0xa74103423f85ca)))) (q (q (q (w 0x105436142078d9e 0x1932121c3a909ba 0x1d6c12142478376 0x103436988a10ad2) (w 0x1a6420f82468487 0xe9c08c870105ee 0xd3c3008665075a 0x1adc36b82d90632)) (q (w 0x104434c42479052 0x464380425985ee 0xe9c18c834f0c02 0x199416c8259075a) (w 0x1adc36b82470da6 0x1aa436d82431052 0x193444a86648487 0xea41ca8382848f))) (q (q (w 0x111c2c785490756 0x91a12cc3a9075a 0x112c2c686fd0826 0x1b5c1d483ad074e) (w 0x1b4a12dc8af081a 0x7212cc25b04b2 0x964121425b873e 0x85443042438d52)) (q (w 0x7be10a81ee84b3 0x9a617e81e30ef5 0x9d635f84610dc1 0x103434a86830d41) (w 0x8040cd869d11ba 0x76408f84df0af6 0x161429a880c84ef 0x1034350868305fa)))))) (q (q (q (w 0x1034350427b8d2a 0x1a54090827a84fb 0x19140c1827684f7 0x19742d285e10412) (w 0x33c097812902be 0xd6a13fc32301a2 0x60c296865d024e 0x9fc02885a5053e)) (q (w 0x182c27f427f8646 0x191214bc04f0092 0x19742d285e104f6 0x4bc094815f0412) (w 0x1a4c14b80d1019e 0x1a7446e869504fe 0x1a5c35081db0e7e 0x104c2078645081a))) (w 0x9ee0fd865d0d46 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,548888),(2,37783396443450693290024989),(3,761166618121920597),(5,981897982156111924),(6,68009899583546597808709767),(7,16979255381),(8,1085493417432424617),(9,702641815212294172),(11,6235476935654773530676),(12,140204444623017),(13,16643432473),(14,168),(18,572025879736942662),(20,4685909879624235917343),(22,15237325868953573064711),(25,13825720463),(26,13826056335),(27,13355860100),(31,761166617920594005),(32,37783101282028116039114769),(33,85765463965721),(34,87421443252359),(35,6383334645262242160775),(41,62870636594536924620849285),(45,123153423269941),(46,86321931649169),(50,16108085454),(51,3210116319878328795156),(53,4686035992509906411545),(58,123153356161076),(59,196820836614214),(62,27716788311),(63,4612140935321905438780),(65,140203034181662),(69,136905304703060),(72,614061785501068231806011580424),(73,8117288054694178029629),(74,25388475337673277540712452),(79,117108659953811),(87,14094393435189236449332),(88,138546787033113),(91,4169401061505434837074),(94,9150287705672744869909),(95,15827743311141397766173),(97,4686035992509906731039),(98,9150598491985956544632),(99,31435281426293639801413652),(100,454911396825153556),(110,10201538613),(111,131951059804241),(113,194070782394455),(115,120407060545683),(118,92919404109969),(123,3837359664329566724127),(124,194070782427223),(127,37782141979261094703915037),(128,1409183),(129,74962108724252676436459620),(149,71335183677954199131553924),(150,1585320401322909713),(158,38388006841633956350369812),(159,15089819494550180372486),(160,87421711753352),(161,1761449),(165,1315079681447600132),(166,1315106069726666756),(171,1080962874736451636),(172,99517413433477),(173,1761414),(174,136355548954729),(176,1013426476471877785),(177,454914145738465302),(179,8120885333),(182,37783433323425292444385340),(183,15717068780757343856017412),(185,1523884),(187,119687567288493311217205314),(188,7708197100478707265419444872773700),(190,13134550210374361653293),(191,9150292209824074612856),(192,9297920205609078169724),(193,227057674731607),(195,77078319244940828349309135),(197,1720444884832100399),(210,15385134029617613938714),(211,309519165997544756919495245870),(213,9408924972660785750152),(214,1026904286045216792),(215,125352446599232),(222,12080586777),(226,12986944723789992796192),(231,9445872497405053059229),(235,34156249986663390040768556),(238,32644834507279763912695890),(243,12685058205),(244,16980091061),(245,707149264137011284),(246,32039670540121858879045636),(247,309519165813126866774692110365),(248,9408979020803512574109),(249,138551150149788),(250,38388006967749042185682992),(251,8854982144268119310368),(252,2089132),(255,572025879736918081),(257,981901280825409620),(258,16979230784),(259,1657456611449176161),(260,815235655193903188),(261,125358554259588),(262,109411205955716),(271,116561924366468),(272,125358017388676),(273,1080989263015518272),(278,227057674674207),(281,1080933736067555392),(282,13826056326),(283,106390084249006641368277023),(284,702640713217089569),(287,9298167940976408625307),(289,876630),(290,15053020595190753755202),(291,14020336212679850819691),(292,112709740839044),(294,113809252466820),(296,197370861035633),(297,120406322233476),(298,1080947480969355317),(300,1603340298196131925),(301,16175145189),(302,15385052987366054699085),(304,140204376522782),(305,1612358493171130455),(307,210015244755057),(308,37783433305411991298637853),(309,12986944727638753157151),(314,9482761497890326970464),(315,68460292627852135179212913938478112785),(316,1477237858221293636),(317,9187433404747763359828),(318,136903425753172),(320,1842030525603495980),(321,38387896287284599928373328),(325,1761487),(328,117108257218696),(338,123152013983796),(339,15053034108739421585474),(348,2535563671855448907461402672087084),(354,66527433629783),(362,1080962875139153972),(369,126035018123768025208995866),(381,4612194978516762591264),(388,1616862093402579038),(394,1135030266232471708),(395,1585320401456857105),(399,12986944727088862855199),(403,122408425186410819356295234),(404,12986944721041146249247),(413,1013398437112578076),(445,4686036006805437218917),(461,563016481458921557),(478,13429734148748914294828),(479,6678405983748827086872),(480,24025800791),(487,14020088513050473668653),(492,227056131227735),(494,1711436585126027349),(497,572025879736918064),(500,1711437685778645052),(501,1761486),(507,3514697),(509,210021687222397),(536,37783433354955438108090450),(542,63140865368410444705342629295335899156),(565,1751936540138848260),(566,12986944728738130296861),(570,32644834507279763107266628),(571,1823994134176776196),(572,38387896287276902206029894),(574,881516070650823149021578166292),(575,15385147558010427047996),(577,196820702371910),(578,1535796199658586172),(579,3547445),(580,14352044320389790793794),(581,13577366650332836798481),(585,711647912471830561),(587,1531279404348096532),(588,725163659088871452),(589,6678284371163511267413),(591,12544812837572283203604),(592,572025880273756247),(593,881501563393400308432514744324),(594,15089828501747556081668),(595,1720444885033427038),(596,14020088513048594579485),(597,3547421),(599,113945870734198511432958029),(601,3547423),(603,3252517),(605,3350821),(606,123705729687700),(607,1783483730447679532),(608,1711436585125814331),(610,115465624213973144689246278),(611,196820836663400),(612,14094924830807268589662),(614,14942340130748496445506),(616,11400650838089163833364),(617,13134550210373489418276),(618,31435650392705808942235656),(619,3252537),(621,98966717841460),(628,3547457),(629,80273342496875),(634,12987016787982039638033),(636,92368775725188),(639,954843394345042004),(640,80273342496832),(641,1134987379439861884),(642,1143994578694602878),(643,1080944183911415920),(651,2924887),(655,3514711),(657,963850593599782998),(658,140203839586334),(660,85770362929180),(661,684627416702812184),(666,3514721),(670,126034501659974905484714052),(671,3449189),(672,3481957),(674,3837377678728411791368),(677,3481959),(680,1008886589873487968),(683,810728206269186100),(686,4612231011163079073852),(687,3481969),(688,981897982155816976),(689,1860053722890649650),(690,1117012568181407864),(694,4686036011203080978492),(695,12544348966810663952413),(699,1144039658134380649),(700,1026937271394050132),(702,279807698175895011507852148768),(703,8855464092651978825812),(709,810733703222796349),(717,725163654659670032),(718,87421443276945),(721,4320519713612535568409845679226897),(725,2150128559605231334346751075393563),(728,119688268305299409180672066),(731,846776246755074181),(732,12544240884268098887705),(735,1612358493171130438),(736,4686022487209388245024),(747,4464580493531446640672),(750,711652310518341665),(751,1032498818955718821412696924228),(763,711649014467035166),(772,98966248038465),(773,1761427),(774,4685909895568832045081),(775,15385147564608570695757),(776,14429184071),(779,31435465893740974772355080),(780,1148557009174143198),(781,1720497661725851761),(782,22884950103),(784,37783101282034714921107488),(785,1612349146718290007),(787,1531279404817883156),(789,138546787590169),(793,10268868641),(794,139648514031763),(796,307042983687519092713074475045),(798,37782916796576829731733536),(813,99516473909395),(824,15385147560759206117436),(825,4686035998008270356512),(827,1531277205727518788),(828,38387490355314592152240172),(832,1612349146718314583),(833,14020097521897922011165),(834,119860593524800),(836,1116972980930379896),(837,98966248038452),(840,1585320401456848913),(845,99516809453721),(853,8264880019479850287132),(872,9297974257601169498236),(878,1603338648727093284),(885,188022797295698),(887,210015244755038),(888,1540282755446382614),(891,3416421),(892,3383639),(894,3416445),(895,3121505),(897,567506885738684480),(898,12544348973408069525524),(899,3383679),(900,3137917),(901,4686035995259021262879),(902,3121521),(903,38388006967749042185666640),(904,12147720312),(906,123705729687688),(912,14020097521898996146236),(914,140204444549345),(918,3416405),(919,2892117),(921,29319919527919614859722784),(922,3449173),(923,15101255839),(924,210015244656734),(925,210015244755054),(926,196819964199013),(927,572025879736918076),(929,22885113960),(930,3023207),(931,136901278269492),(932,16711122996),(933,16979525716),(934,262470492037476332793191841836),(935,2924885),(936,29319845709414273399390228),(937,3514709),(939,3449209),(941,3383655),(943,1711436584052031547),(946,37783433305411992103944221),(949,3449175),(952,3449161),(953,37783433282889047305846804),(954,31435650401713008331194376),(955,1896072623096905736),(956,1878069772278267964),(958,37783433305410893599178784),(959,7708197100478707265419444872511524),(961,2793801),(965,4686035998007800537158),(968,1711437685778513980),(970,125350030385216),(971,1585329197751697440),(972,1531279404817883218),(974,3121493),(975,114860497212360430753120276),(976,1026919676791791668),(979,1711436584052219964),(980,12101573074642400837702),(981,29319587432472643843104788),(982,14020088505352482988085),(983,85768416796697),(986,62870636653085369849487502),(987,29319919505397767626555414),(989,87421711712403),(992,29319661241973535297241117),(997,14020088513050473963612),(999,29319845718422572300247071),(1000,11806425149670160597009),(1001,702630265642000437),(1003,1711436584052023325),(1007,4612235505416387600413),(1008,12544348967910376710164),(1009,1720444884832100446),(1012,3137895),(1013,17047068830),(1014,188022327492630),(1015,3121509),(1016,123709756727494),(1026,69826572435543),(1027,10738671751),(1032,703177750965524787600768081940),(1034,14020088513050473963580),(1035,12986944724889504325663),(1036,10738671749),(1037,1080980467325198420),(1038,131955757547591),(1039,314474553079800153584981114928),(1040,140202833797318),(1041,62870636594538024132477063),(1042,37783396443444095414935572),(1044,17114603735),(1045,13134550210374361849892),(1047,314474552120375782775898505247),(1048,12986944727638283100185),(1055,1720444885033213983),(1057,1148557009375576286),(1059,1711436584052072507),(1060,1004420922859847710),(1065,1603340847951945796),(1067,12147720276),(1068,99516540985491),(1071,940942028867007175288410374204),(1074,2271899778577775274351287710793772),(1076,981902380337037398),(1077,1531274456948449348),(1078,14056905430107817787460),(1079,14899929159),(1080,38388006895683750760775712),(1081,4464621025927757037599),(1082,12987070831177568526368),(1085,1711436585126035547),(1088,1153061708447334606),(1089,106397573658627413702639648),(1090,12544348966810663755801),(1091,13134644787616005505101),(1093,1612345847780614223),(1094,140202431144134),(1099,1153061707239186566),(1100,1585329197751713884),(1101,12986944728738130567197),(1103,25233924197),(1104,3080313),(1108,10268868743),(1109,99516541018265),(1110,6678284371163511226453),(1112,2535581006341135292622127065735221),(1113,3579091739247999860768),(1117,1724948484660625468),(1120,36573843403010710727557149),(1122,215),(1124,9445746397715132317841),(1125,761196308224704657),(1126,761195758468890769),(1128,123705595469972),(1130,99516138332307),(1134,136905372737705),(1138,9445746363622755115089),(1139,126035018141776923609833493),(1140,227056131260486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197422a848b0d39 0x15642c8883f0d46 0x1a841e0875b0a96 0x109c207840d0d2e) (w 0x1694305869302d2 0x13c028804909fe 0x188213fc27b0bf2 0x1d14245429785fa)) (q (w 0x4ec34985a50782 0x1a5c14b86951052 0x17842c5810b081e 0x3440af81eb0412) (w 0x1a8432e827f019e 0x7ae00c869d081a 0x197214dc4531101 0x11f432542b5837e))) (q (q (w 0x3c32342bd8f42 0x1bdc42942c38c8a 0xb4610a8852859b 0xb4e434800f0405) (w 0x9e2170c3411191 0x7dc33042798726 0xb4428b86ea83ef 0x432f42eb8562)) (q (w 0x2012102c20505eb 0x76401443078646 0x17e413d862c861f 0xcb60ed80288627) (w 0x237400e432f8cba 0x58646e8160866b 0x9ec351832f0bf1 0x58434a862d0032)))) (q (q (q (w 0x586209864504fa 0xa40f5c1eb0d45 0x9f4209864503b6 0x1c1c13b40298cba) (w 0x1914214881b088e 0x16940f581610826 0x4dc09d86a10bc2 0xa434a865d081a)) (q (w 0x69a014c27f01a2 0x18b20b0c42d0856 0xfb2014c3130052 0x6e42e141a783ae) (w 0x104c32241eb8052 0xb0a0f5c65d03d6 0xd0c30c4277882e 0xb24174843e84f7))) (q (q (w 0x8ea13ec20f06e6 0x8d213fc88b0452 0xbb443d4285850a 0xc0c2ae88248587) (w 0x83610682da8627 0x1a12197c2f706a9 0x6e428043598376 0x13ac00343658a56)) (q (w 0x924126820d10d2 0xdc627c839304a6 0xdc61b8841109fd 0x94c124824d06b1) (w 0xdce1b8868906b3 0x13fc1b9841f0aad 0xdc4344839d0002 0x924126820d10d2))))) (q (q (q (q (w 0x1e0c13c437184a6 0x7721b9c2b1057e 0x10dc0eec40107fe 0xde618188ac86eb) (w 0xdf604c80a70a45 0x178a1c2c1b702be 0x1ac4456830303ce 0x1a4c20e84190d4e)) (q (w 0x1a4a1c2c385083e 0x59406780ab1056 0xdac211856b0dee 0x5140aa86a7071a) (w 0x17140dd8647070a 0x1dca055c01d037e 0x13440da84030812 0x1bdc26982be82ab))) (q (q (w 0xa2403643858e5a 0xedc21f428980e6 0xcf416c438d83ca 0xe761918870872f) (w 0x2a1d4c8dd0c49 0x1942156c2ad0552 0xe2c1bd43ab8752 0x109c230865105aa)) (q (w 0x103c32587250cae 0x84039437b8e92 0x14fc168402181a6 0x13c00e40738b02) (w 0x7760ee8430875f 0x191c1a188971041 0x115c2088645002e 0xdec1c480090c9a)))) (q (q (q (w 0x89416e86468013 0x192c12885bf04c6 0x2432b8747081e 0x4ec01042638c4a) (w 0xa4c15081910b3e 0x98c18c828303ea 0x13c00486570852 0x103c32583b30c4a)) (q (w 0xeac3a3837b0712 0x104400b86448013 0x1c941c486250c9a 0x195c1a186470cae) (w 0x162c45d86ee8043 0x8618c80210c7e 0x34404b802f0aad 0x84027c13711a2))) (q (q (w 0x2402740218012 0x13e20886448013 0x8400485d90606 0x10cc3a340098e8e) (w 0x109c1c483f28043 0xc0c21f85830abe 0x8432a83b30b16 0xa4c2cf85d90336)) (q (w 0xd7c31f813b026e 0x24207864b06c6 0x122a131c6450ca2 0x162c21f85830abe) (w 0x18fc09d81370b3e 0xa0e207864b0766 0x195c226828700c9 0x192c1d9819b103e)))))) (q (q (q (q (q (w 0x18fc14983890ca2 0xd9c213840f0b3e 0x2432882e90506 0xaa4440406584c6) (w 0xba4141836700ca 0x196004865104c6 0xa4c032870f0cad 0x109c1c4828306ce)) (q (w 0xecc13182e90012 0x1944207864b0caa 0x861d484110042 0xb7411282510b7d) (w 0xe2c16a868080cb 0x1954032864704a2 0x194422b865708ba 0x192c004802108c2))) (q (q (w 0xe8c00e4009881e 0xda419e82ac8043 0xc34005406586c6 0x4e4032830b05c2) (w 0x9463ce85b880cb 0x98e1d9838b10a5 0x1892141c38f0c95 0x1cc1ba42878032)) (q (w 0x1f2c202886c80e7 0x1e841d983990f32 0x106c11042a98c96 0xb56164826d0443) (w 0x1312015c02b02dd 0x5be1e9875b0e0e 0x2a170c29d0bad 0xe02185c349069a)))) (q (q (q (w 0xb5e20282d7044a 0xa6a186c22502dd 0xd2c421429b8686 0xfac13b434987c2) (w 0x13602680528697 0x14e04381ed057d 0x72043c1350d15 0xc416d413580a2)) (q (w 0xb342ad434d82b6 0xb361c7848b0766 0x1d6c16d82250905 0x106c32543638ad2) (w 0xd8e450836306cf 0xa4406780a9006d 0x1ce201bc34d05b6 0x5be383816f0c22))) (q (q (w 0xa4620883630ca5 0x2e19e83410015 0x9a2194c2950651 0x1bf442f42698852) (w 0x9c410f433d8dee 0xecc15e40238046 0x87e37b872d0c96 0x9c639c87e90b7d)) (q (w 0x1d9215ec89f0d2d 0x77c2f043638242 0xdc428343698cba 0x16a408a85fc86e3) (w 0x194c000864686eb 0x3c357437b8c8a 0x14c16343818d3e 0xe8e18c873880a7))))) (q (q (q (q (w 0xe120e7c311039d 0xe7c0d54311842a 0x91e1d382468357 0x9ca0e2c2990389) (w 0x59c32f42738796 0x1f2a1c2c66b0cba 0x2c43a4439f8852 0x19e15880668163)) (q (w 0xe2436b80070d61 0x33a003c4110d42 0xd3411a80d1001a 0x1c4400382db0516) (w 0x2c42e784110842 0x109c1388274800f 0xb6437482250632 0x1b2c1a8882905b6))) (q (q (w 0x1e31d8007081e 0x103c36586d7007d 0x18ec20886a1001b 0x232a003c0070d62) (w 0x59c372403f8276 0x2c4006863a8163 0x2c61918182801b 0xb6408382e701d1)) (q (w 0x60403c81c901e6 0x1a8400686b1019e 0x602079c1b7083e 0x3ce07980d310b2) (w 0x1b440798165019d 0x9940f640f38c76 0x41e10a82c7092e 0x1bdc1dd817d07d1)))) (q (q (q (w 0x45c1ae417d8dfa 0x55c21141818546 0x7b60eb86228393 0xe8c32b4235876a) (w 0x195413b82dd1042 0x8de11b85f284cb 0x191400b840f0505 0x9c6312864d0822)) (q (w 0x162c18184850b71 0x1042cf80650bb2 0x103c322864b0766 0x242dd863f0822) (w 0xea432882710c8e 0xe5c15640658e8e 0xaa43ce839e84eb 0xd8213bc64b0852))) (q (q (w 0x4ce1a2813304ea 0x62c37783390571 0x1bf438383cf0982 0x8943d484ef09da) (w 0x193414982ad0fe2 0x17cc1d984290c82 0x167c13b82e90266 0x16ec207864b0082)) (q (w 0x194414886450012 0x1d1c13886470752 0x19422b86570c7e 0x205403d80928267) (w 0x192c1cc86fd043e 0x24c2c680ae8127 0xd8418c800b00ae 0xc0c2ec81390266))))))) (q (q (q (q (q (q (w 0x1042cf827705d2 0x16ec31f840f0c96 0x10a41d486510012 0x195c14886450e8e) (w 0x9c4323806508ae 0x46419585c08013 0x1060a186248017 0x104420787a10c89)) (q (w 0x1d1c17b804e80cb 0x9e2049c0090c92 0x24c3cb85310ee2 0x104323863f024a) (w 0x24324829d00ca 0x1cbc43a40938ca2 0xbdc1588323057e 0x104400c86450cae))) (q (q (w 0x192431f81250e8e 0x19402086470012 0x1762049c6250126 0x2c1b185f30282) (w 0x16ec31f84290646 0x10432380390126 0x24324874705ee 0x103c1cc864a815f)) (q (w 0x104323864d002e 0x195c14386510c4a 0xa5a027c04f015e 0xaa057c12103be) (w 0xafc16086f1043a 0xac43c5872d0ed6 0x19142c6858f05ee 0xc8c04984110dde)))) (q (q (q (w 0x10432380090c92 0xe6430b402b8e8e 0xac41438651053a 0xac322865705ee) (w 0x1d1c325841100ca 0x19240208647009e 0x1de2015c40f0012 0x195a027c52f0802)) (q (w 0x77c090839d050e 0x1d1c01582fd0c7e 0x2432480410c8e 0x2bc207864a8083) (w 0x18fc3a380410ca2 0x2601580090c92 0xae18d82b70e65 0xf72020c61106ad))) (q (q (w 0x1962aa8245077a 0x20c2049c3d70af9 0x4642f9413385fa 0x50618c834f06b6) (w 0xd0c1a782370c91 0xd2c32a41438632 0xd0c32b834107f6 0x163c3ab88a08317)) (q (w 0x2432982d90316 0x25c0af85568317 0x68c028804d0196 0xa4c304801d010e) (w 0x1a441ad85d90b3e 0x15cc29a811908da 0x194c0c586491142 0x83c008404d8012))))) (q (q (q (q (w 0x4631382c70c96 0x52c18881ab0c95 0x32c04385d9011a 0x167c028801100f6) (w 0x24329829f06a6 0x460fc81750e5a 0xbe432a81f10bb1 0x441ae82e905ee)) (q (w 0x15ac304801d03f2 0x194c45085730a6a 0x13419586570012 0x71419482450976) (w 0x22842b98535063e 0x62c3248119072a 0x2432986410c9a 0x441ca837a8023))) (q (q (w 0x4615d80090ca6 0x15cc29a814305b1 0x55c15d837b0392 0x13600486530022) (w 0x9ec132828d0535 0x1e82028c6550ca2 0xa741fb823b082a 0x15cc0ab86490ca2)) (q (w 0x2432986551142 0x194414e814110de 0x14432485730a6a 0xdec45085690e0e) (w 0x13400882bb02ae 0x722026c0090ca6 0x13432b816f0ad2 0x44328815706f6)))) (q (q (q (w 0x4600486530576 0x2432983e50391 0x1d6c18c84c8809b 0xe4402685690e0e) (w 0xdea028c0090ca6 0x194c15d839105ba 0x15a418680510012 0x243298391009a)) (q (w 0x13600885f309b6 0x2415d82d906f5 0x21e093831680a3 0x1ba093c1a30039) (w 0xabc02b81270212 0x176409480870b3e 0x108c2b985351136 0xc641a2830b0c92))) (q (q (w 0x194c15d837b00a2 0x194400885f30012 0x243298395009a 0x4600486530c12) (w 0x13600488a10ca5 0x15a43ad83c106cd 0x191401b8647009a 0x194c0de85bb0022)) (q (w 0x63c1c340098012 0x26004863e8023 0xd201bc24f1101 0xbe43504035851e) (w 0x1d340ca8864809b 0xde1a3803680a3 0x178202bc2f70581 0x80a037c5e302ce)))))) (q (q (q (q (q (w 0x173a084c86902ce 0xbf42f0414181e6 0xa42e1414385ee 0x55e00386be8297) (w 0x7720b7c1b90b89 0x1720c5c3b30732 0x1bf43bf418f814a 0x320d1c3b30dee)) (q (w 0x3d20d5c00f0e0a 0x1bf40bc40f5847e 0x68a0bcc3b30dee 0x1bf41d9833d04fa) (w 0x2e214800a8347 0x1eaa0dec8ab0011 0x1c2439041c98242 0x1f8400641dd894e))) (q (q (w 0x75433c41f1801e 0x1b4018828483ab 0xc601a80550f6a 0x22015c2ed0055) (w 0x161c3cf40358146 0x12ac07840a38a2a 0x22051c3030146 0x56400440f1829e)) (q (w 0x5660db8008829f 0x22056c0ad0011 0x264004409d813a 0x29e05380088133) (w 0x220dbc4130011 0x107c00442038832 0x87e20e8008843b 0x7ca0a9c1530011)))) (q (q (q (w 0x79c00441f38352 0x7a60f4800883cf 0x2211bc65b0011 0x215c004423f8bbe) (w 0x99646a8008849f 0x22104c2090011 0x126c004427190b2 0x9de1df800884eb)) (q (w 0x91a13cc69b0011 0x3cc00441a98352 0x91e2db800881e7 0x2213dc3790011) (w 0xdf400441418282 0x9f620283828013 0xf141fe826d06fd 0xa0e03d88cc84db))) (q (q (w 0x5e2003c40d000d 0xf7415c874d0436 0x3a20bcc3b30dfa 0x1fbc21e421b85ca) (w 0x10041b1428590a6 0x6e00d85cc850f 0x12a2006c00f0019 0x1bc2f5428b83c6)) (q (w 0x8540d1869280df 0x169c24582cd0ab6 0x1a4a0d1c393007e 0x28405485e303de) (w 0x1a9c0ed836b0346 0x6dc206840f0d62 0x7446e86ad0726 0xdac0f740a18cbe))))) (q (q (q (q (w 0x25c2f141ef8726 0x1a4c29181a303de 0x6dc208815f03b6 0x1ab4050840d0d62) (w 0x1a9c357801d11ba 0x286357840f0cbe 0x1ce1c983b300e5 0x4b431382830b4d)) (q (w 0x11fc2c0852f0e6a 0xbdc10a843b0bf6 0x1acc3498429065a 0x103c35380190822) (w 0x76c05086a50d5e 0xbdc03940198cbe 0x16ac0d880ee80e7 0x3b42f185fb0242))) (q (q (w 0x169c1eb83d5031e 0xddc24583ed028e 0x160c255853f0abe 0x10fc10985870b02) (w 0xdac33a86a91162 0xa741d981db071e 0x6435680730d26 0x1a9420786a70cbe)) (q (w 0x169a076c6af0142 0x178c0c780a50b46 0x1cc34980ed05fa 0x1a940ed80190d5a) (w 0x1a9c1c7865f0142 0x1ac200cc6af081e 0x1abc00c80a1881a 0x3b60a281548033)))) (q (q (q (w 0x18bc3578019036d 0x51e0dd865e8033 0x8ea0c7c29d065d 0x3d20d1c2110532) (w 0x3d618a802304de 0xf4c200861b05ad 0x5e60e881788363 0x6662c681950332)) (q (w 0x16ba0e8c2590d85 0xfe0cd801d007e 0x720cdc3090b7d 0x8ee123821382a6) (w 0x1ec13b81df0625 0x16ca12cc1bb048f 0x564137c1e704f6 0x1e40e5817301e2))) (q (q (w 0x170c2e481ad04b2 0x173c0af821d043e 0x16f400e81bb0406 0x9bc123815884b3) (w 0x87c0a985c9035a 0x964295821d0b86 0x740af82030b9e 0x720a9c5bd0376)) (q (w 0xe3c168415182a2 0x50c02685ec835b 0x1a8c00786b2809b 0x96612a8668848f) (w 0x5ba07ac0f501f5 0x17c08240fb8032 0x5ac00e405f8672 0x3c6078801c820b)))))))) (q (q (q (q (q (q (q (w 0x72024c0490039 0x1e64351416b8742 0x15b43a1855d0d9a 0x85414f875082df) (w 0x9de19288b284df 0x1df2042c0850625 0x14a2141c2fd023a 0x1772147c443037a)) (q (w 0x48408c828f03f6 0x7ec2e9428f8216 0x16415582728523 0x1544090801280b3) (w 0x48408c85d284e7 0x4c08685f6852f 0x18cc40380a70132 0xbc38a40138216))) (q (q (w 0x59c2b2429b8026 0x83412981b70012 0x2641048249049a 0x4c14d84bd014e) (w 0xdd2004c10b037a 0x47c2f240138926 0x7c13c82390b52 0x42c05380cb0096)) (q (w 0x1eec2a8401f8012 0xbe01a80cb005e 0x179408f859d0b51 0x24085801f005e) (w 0x47e0af801c8097 0xbc025809904e6 0x7c004810b0bfa 0x8e40228272805f)))) (q (q (q (w 0x2401a8099052e 0x42c01780cd003e 0xbe09a80ca803f 0x46400985e5006a) (w 0x2400f80fd021a 0x11c00e40098216 0x6fc0a940138202 0x1732023c009003f)) (q (w 0x6dc2d7404b836e 0x2402580470246 0x2402540fd808e 0x8dc344404b808e) (w 0x18140098101029e 0x3f40258111036e 0x46c2e64013808e 0x4c02381b70bd6))) (q (q (w 0x41c0d640098012 0x11e20b85028027 0x6a2025c78b0019 0x1f7c00640fd875a) (w 0x4461c782ea820f 0x14207fc0ff0019 0xac405f405182f6 0x34214828b0b0a)) (q (w 0x6b421a88e6817f 0x7400b836b02c6 0x1b74033836d03a2 0xac43f685190dee) (w 0x5e10a800d071e 0x72033c19f0039 0x5a400e411b8342 0x760b2801c8247))))) (q (q (q (q (w 0x934129820d05a5 0x11e28180470492 0x4220afc3590439 0x94c124815f041a) (w 0x6cc3134109849a 0xbdc39683110ce2 0x1ec076415f842a 0x4d409780d3020a)) (q (w 0x14d40968561024e 0xbdc0ed87910b0a 0x141400585f7036e 0x934280842708aa) (w 0x104427f82f70042 0xcd42a882530492 0x11c1b881090d12 0x6dc010c3650017))) (q (q (w 0x2042023c1090d12 0x1eb2069c5eb017a 0x85414240ed85ee 0x12402341098606) (w 0x59609a80d082c7 0x158a072c0e500f1 0x5a63ad87070362 0xe420885450d29)) (q (w 0x3220bdc38f0456 0x5ec15880cf00f6 0x1a52064c40f0d6a 0x3fa064c0c90822) (w 0x854166417b821a 0x961c98024833f 0x198406481bb0d79 0x15a43ad83c1054a)))) (q (q (q (w 0x68606486bd0846 0x4140d4c15103f1 0x1af41ca81a08363 0x3c40fc40c98192) (w 0x6fc0dc80748343 0x1cea03ac0c90b8e 0x19e422341b387be 0x9fc31c41bd8852)) (q (w 0x7461b581ad0dba 0xfdc0e882f110d5 0x15cc39686f70eb6 0x120a104c56b0ad2) (w 0x183c13f8053045e 0x19943ca866306d6 0xe92029c72d072a 0x8362108469082a))) (q (q (w 0x8602483af0041 0xa9c0a4813f0025 0x60436e8883045e 0x1ea40d6811709ea) (w 0x17d433185a10f2a 0x37c0dd865d0cd2 0x1bdc396841503f6 0x15cc29a83f70ad6)) (q (w 0x1b2009c3950846 0x4140c482890066 0x16a019c13500ce 0x7e40fd80330026) (w 0xc2108469041a 0x4e16582430182 0x7dc14e86110f51 0xfdc32e86690cc6)))))) (q (q (q (q (q (w 0x6ec1ca84230ae6 0x16c2108469082a 0x812009c0130216 0xe5400980338376) (w 0x11a4101842108d2 0x44c2eb40138842 0x80c00980dc80db 0xb7a009c42108d2)) (q (w 0xc642268881051a 0xa2434240df83ee 0x73c09a806700aa 0x43c08b85db0b42) (w 0xdc2fa80df0216 0x7e40fd81bb02e2 0xe54019805b0026 0x19c01882de8067))) (q (q (w 0x63c2ed85a10632 0x14d4085810f022e 0x228414e85730bae 0x197433485f505ee) (w 0x7e40fd81bb0cda 0xc602d8033072a 0x6ec019c2f50cb9 0x3243524055872a)) (q (w 0xc6018805480cf 0x61408240df8406 0x99402383af0476 0x87c13c83a501d2) (w 0x7e408f817101e2 0x4c210803703f6 0xb8435640138062 0x17e201bc00105ee)))) (q (q (q (w 0xdc34e869310e6 0xcc0fd800900ce 0xc406f80f30026 0xc606e8013872a) (w 0x17d417b829d00d9 0x19b432e86690b7a 0x7ec1018395003e 0x1afc1cd82a4806f)) (q (w 0x80c01b86950d76 0x802009c0130062 0xa0411281df0022 0x87c03282df0bce) (w 0x7e40ba80f104f2 0x14d442383570632 0xa5427486fd0eb6 0x15ac2b485730532))) (q (q (w 0x108c13a85d70aea 0x90c060800307ca 0x2ac10180f305ee 0x4600981bb0002) (w 0xe5400881bb051d 0x73403d80f48023 0x83c0118671058e 0x7a018c2f70e5a)) (q (w 0x6ec10140118022 0x120c0a18040806f 0x2434b80f104f2 0x14d40dd821f03f2) (w 0x108c2b485730eb6 0x441ca80370d42 0x87c03e8696806f 0x10621185690376))))) (q (q (q (q (w 0x441ca80370d26 0x8944464011803e 0x74412b81a30d0a 0x10543ca86630cee) (w 0x4c1f284330692 0x1cb41ca80330cb2 0x15a43ad856b0dee 0x1974450857307ee)) (q (w 0x4d40d840338022 0x175c14f85a1024e 0x57c331825b05ee 0xde1ca88a10ad6) (w 0x8c01881f30319 0x46c1e3815106fe 0xdc08581f904b6 0xe54009815f0cc6))) (q (q (w 0xcc33688a10ad6 0x198a009c0110cba 0x19740098275043e 0x4e00880330cda) (w 0x16f402980dd043d 0xcc33682f70026 0x15a42b9875b07ee 0x4432e88a10ad6)) (q (w 0x3c413d86aa8023 0x3cc10f81f90d6a 0x198400f805b0406 0xe12008c0110d2a) (w 0x20a400840139052 0xc60b380ab0047 0x8c34983950081 0x108400940238062)))) (q (q (q (w 0x4aa008c0230022 0x1e9c02b4013878e 0x8e17b872d0dfa 0x1332018c0670b8d) (w 0xce18f81c50652 0x2a01bc1d30ebd 0x105c008400b8152 0x4410e81bb0cda)) (q (w 0x294454815a8083 0x12029c01101ba 0xc640dd85db072a 0x16029804105b2) (w 0x110c00281bb1091 0xb641a1805b05b2 0x1f4a002c011043a 0x43c2fa404183b6))) (q (q (w 0x592029c2970bb6 0x104432e40578276 0x198417b866c80b7 0xbdc34e40658cba) (w 0xb0c0d340678dc2 0x1f604d802080db 0x82054c0210195 0x25e06880cd012e)) (q (w 0x19a206ec1e30505 0x1d3c13140df8372 0x1b2079c215058e 0x1bdc37e855f110e) (w 0x14bc29981d303c2 0xdac14e87970c42 0x224079406d8766 0x11e2079c65d0cc6))))))) (q (q (q (q (q (q (w 0x66a07ac2310666 0x43e21482310666 0xbf434186ff1131 0xd5402780b6822f) (w 0x26c005404f853a 0x1c406580630017 0x16bc149812f026a 0x804043835b0322)) (q (w 0xc8c0c184df0a5a 0x2c06540638dce 0x1814031869e80e3 0x4840ec830f017e) (w 0x231435786e70cd6 0x27c05440638036 0x16ba04fc0a50252 0x14b4043805d80ba))) (q (q (w 0x29404f8605045a 0x19ac115804b0d3e 0x231435786e70646 0x18e03185eb0036) (w 0xc941ec408783f6 0x205c296815d0d5e 0x21c30286df053a 0x2a646286af0cd6)) (q (w 0x48417e82870e65 0x2fc3a586e4817f 0xc94090822b01fe 0x1abc33580870c0a) (w 0xaec3a54087918a 0x4141c480f681ff 0xe3c10c86dc81ef 0x5440da86c9012a)))) (q (q (q (w 0x25600d80c1028a 0x1dd4107838f0205 0x3dc01c8123047a 0x100421c83b1012a) (w 0x7e4167811b0812 0x1bdc37e86f90ee2 0x14c405c80bb090e 0x1edc29c852f0a5a)) (q (w 0x76c15d829f0d22 0x8ac33580ff0dca 0x181419280630152 0x6c04385eb013e) (w 0x29402e88c50d5e 0x17600d80870bd6 0x18c0fd82770c09 0x1a7c00682f70562))) (q (q (w 0x17646286af00ba 0x18c02e811904c1 0x114038405d8cd6 0x12f403e80d0808b) (w 0x47c00540638262 0x1a7c005c01b019e 0xb24125822080e3 0x7e40b8821b01d2)) (q (w 0x1e4372882f0dce 0xebc04d803f082e 0x76408680710042 0x1b7c46286af0bd6) (w 0x1a7c03186050cd6 0xfe00d805d0d7a 0x1af401f8137012d 0x1eb201fc01b00ba))))) (q (q (q (q (w 0x16140ae838d046a 0x10b428587530eb6 0x41c2b783ff0856 0xac436f86870606) (w 0x1abc01f800d0cd6 0x47c0bf4071918a 0x21e09b807d8196 0x25600d805d0d7a)) (q (w 0x25401c81350121 0x1b9c00d88c50d5e 0x138c11587768123 0x16bc08a82a10fa2) (w 0x76c03e8039026a 0x4dc46286af001a 0x181400d805d0d7a 0x17ac048815d03f6))) (q (q (w 0x1b7c01f866b00e2 0x17c0d2874c8073 0xc140c981970966 0x20bc2ca858d05e6) (w 0x45441f870b0852 0xb541af403f83b6 0x5c4074821b067e 0xfc373845903f2)) (q (w 0x1b9406a81370bd6 0x16bc20b8079019a 0x841d781350136 0x1a1c03186050016) (w 0x1af446286af0da6 0x19ac01c801b00ba 0x126403e85ea8017 0x17421480c3020e)))) (q (q (q (w 0x2c34f800d0562 0x2314357801b0456 0x5ec04385ea807f 0xfc37381fb0c0a) (w 0x19ac00d805d0d7a 0x2314357800b0d3e 0x3840bf8078807f 0x30c08386050bd6)) (q (w 0x1a7c00682b10852 0x8411580490016 0x2314357801b007e 0x4e136801280bf) (w 0x61c06280590ac9 0x5fc07380130416 0x46c00e817b0bd6 0x7ec0fc81230c0a))) (q (q (w 0xebc02f86e708b2 0xe0401f80210092 0x1abc335800b0d3e 0x6c02e86bd118a) (w 0xbf43be400b8072 0xc1c2f7401383c6 0x45c2f1401b8bd2 0x2a00ec6ad0d66)) (q (w 0x1d43304021881a 0x9a402786e28073 0x7400d81e305fa 0xa74009403f918a) (w 0xc8c21486ad0bc6 0xe601c86a480b3 0x1acc35880590039 0xfc18386e0803b)))))) (q (q (q (q (q (w 0x166462801d0646 0xbf4036840f0d99 0x1a3c37186e90726 0x231400e801b00b2) (w 0x1044123405d8016 0x18e071835a80bf 0x5841da80510125 0x4c31e8321085a)) (q (w 0x2bc01f82fd0056 0x8ac14e839303b2 0x1b6c371866f0dd2 0x7201fc01b00b2) (w 0x762f185c5023a 0x172028c3ff01f1 0xc1c2e840598042 0x6c02c811d0b96))) (q (q (w 0xe401088c5003a 0xc1c00c401d918a 0x3c005808b118a 0x2c02f88c50032) (w 0x8cc337400f918a 0x484007803e80b3 0x324001801b00b2 0x231400e80c10032)) (q (w 0x47409085bc801f 0x7620786628037 0x37201fc1350089 0xe4c14e813300a2) (w 0x1d6c0eb84c6808b 0x14b4215842d076e 0xd74009863d05f6 0xe4c08e81e305fa)))) (q (q (q (w 0x19d42e286b1053a 0x14646286ad0032 0x1160dc80450cd9 0x14b40eb875b0705) (w 0xffc21683b7076a 0x4c015863d06ba 0xc2e781e305fa 0xa741158393008a)) (q (w 0x8402882590036 0x6e208800a8027 0x14414e87c10052 0x4e00580130042) (w 0x3c00981fb00a5 0x2fc19285248027 0x4c370881d0cd2 0x8400788c500a2))) (q (q (w 0xa619282908027 0xae1c9829d00c5 0x42c11c803f052d 0xa4027804d0056) (w 0x10c2d985db0082 0x4c2f185e90bda 0x3e010800f118a 0x3e00788c50071)) (q (w 0x197a009c8c501f5 0x3402d4021918a 0xae20780f28053 0xa400d865d0606) (w 0xa6334800b0042 0x7200cc0190b89 0x55c00d814b03de 0x2c0148669081a))))) (q (q (q (q (w 0x6e4014c00f06a2 0x3420881ea8073 0x142c1ff88e8807f 0x52c04781f1020e) (w 0x2c11583930822 0x10601c88c50032 0x10e005800d0115 0x4f430181fb0dc5)) (q (w 0x1a74158808f02f6 0x6402080430822 0x2c46280290072 0x3c003800a8053) (w 0xb3402b8598800f 0x16cc20785e7042a 0x2c00d85e10372 0x17a400785db000e))) (q (q (w 0xfc05040078052 0x81a007c8c50016 0x1a9a014c0fd0e1a 0x1a943498073081e) (w 0x6c462800f0016 0xfe00e800a8073 0x2240d6874f092d 0xfc1d981eb0562)) (q (w 0x2c007801b0072 0xac438180b68073 0x640a582f7060e 0x2c46280390062) (w 0x6e401cc01b001e 0x16141db80ec8083 0x6ac0aa8753029a 0x7b2021c2f703b6)))) (q (q (q (w 0x10ec01b83b707fe 0x147437e854b01da 0x8441c981db0a32 0x2dc18d829d06e6) (w 0x10ea01bc2f70562 0x13b437e875b00ee 0x1fb4013824109de 0x12dc021813f006e)) (q (w 0xc6c1908177048a 0xdcc05b8211042e 0xa40a582b105ee 0x76c1c9822b053a) (w 0xe400d800b0006 0x10400c8031001e 0x1cc0f54027918a 0x9c007801b0016))) (q (q (w 0x9e46280410062 0xa600d814b0015 0x149201bc0270cd1 0x76c011852f04d6) (w 0x16b42cd802e8073 0xbe297826b025a 0x1b1c0b581a906fd 0x3b410783b10f32)) (q (w 0xbc39686fd0ce2 0x12c371803900f6 0x19c00380eb103a 0x2314356869d0562) (w 0xdc12a800b03b6 0x6c00784330d76 0x6c32e4027804e 0x147c2c98266805f))))))))) (q (q (q (q (q (q (q (w 0x31c10b84a50fda 0x19bc21480f5048a 0xe4c15885f503f6 0xbfc32c80890456) (w 0x5c00e403785de 0x199401b401d816a 0x8400d801d0056 0x6e005800f005e)) (q (w 0x3ac2de833b012d 0x6e00d8007004e 0x6e400d40138026 0x92014c029003b) (w 0x9600780130456 0x165c207819f0b91 0x1742015c1370272 0x239423a4037812e))) (q (q (w 0xdac10a81110316 0x8ac1c982b10766 0xe404b85c88073 0xac01b8457081e) (w 0x6c009801d0052 0x2c003800f004e 0x4e06f800f804a 0x172c09b80970b95)) (q (w 0x1c013800f0026 0x3e0dc8020800f 0x103c331861d093d 0xbc04482b10016) (w 0x52a007c1b9001e 0x4e005800f0822 0x1e6200dc3350061 0xac4331801d8c3a)))) (q (q (q (w 0xfc1b6800d05ee 0x4c462800f0032 0x1b34207800a8043 0x3c00c822b0096) (w 0x20a012c8c50026 0x1f3c0058025081e 0x3417b80210456 0x3c00c80130562)) (q (w 0x840ed807f118a 0x23140078019001a 0x2314007801b0026 0x6ec003c0070016) (w 0x1a9400286c08017 0x1b3400286a6801f 0x6600886a28027 0x1a00dc147000d))) (q (q (w 0x106c3314021858a 0x2c00383950042 0x154003400b8036 0x7f2003c8c50016) (w 0xc04104400b81ca 0x86003821e8037 0x672012c0070439 0xc8c33940278996)) (q (w 0x1c0a74029824a 0xbe00381588057 0x29a018c0070131 0x1c0e04037800e) (w 0xfe00381b68073 0x79a020c0070405 0x1c0f44043800e 0x12e0038236808b))))) (q (q (q (q (w 0x93a027c007047d 0x1c1324051800e 0x156003827080a7 0x9e202bc00704e9) (w 0x1c2514059800e 0x176003827a80b7 0x27202fc0070281 0x1c01a4063800e)) (q (w 0x19e00380ac806b 0x22036c0070425 0x1c0784009800e 0x1de003823a80e3) (w 0x11a003c0070341 0x9f4442407980ce 0x15ac2b4872d0eb6 0x1fe0ab86e480fb))) (q (q (w 0xbc415980db05c5 0x1a7a041c42f0662 0x3c35e40198032 0x1abc00886b2801f) (w 0x171c064800e810f 0x2260a985cc801f 0x17aa045c0110cd5 0x1ec01a808f827a)) (q (w 0x23e05e808e8123 0x47c049c077008d 0x5cc0e381cb00a6 0x7c22180958fd6) (w 0x1341b4816e812f 0x1042bc80590d42 0x110c080802100e2 0x25e04b8025003e)))) (q (q (q (w 0x25c04cc0250d3d 0x26e05586ae812f 0x25e04b80250d29 0x25c04ec0250cb9) (w 0x26e04d865e812f 0x13a04fc4b900b5 0xdbc04f404f839a 0x1bdc188853d08ee)) (q (w 0x14bc04680810076 0xa7c096826f09aa 0xee10a812105f2 0x72402382931045) (w 0x32c03d8031006e 0xde0938135025e 0xd431a80430125 0xd608f8443003e))) (q (q (w 0xbc0e5807102e5 0x1dc023803100a6 0x17c026816e8063 0xe5401881cd008a) (w 0x110c08f8035003e 0x40200fc0210576 0x47c02580470056 0x25c0df801e8057)) (q (w 0x179402e805e803f 0x47c0188043008a 0xd601085c70d6a 0x7e04b801f037e) (w 0xc4022805700bd 0x842de8663023e 0x44c19586728097 0x1042fa80650cda)))))) (q (q (q (q (q (w 0x13633082bb0056 0x14e01081af1181 0x97404281d500f9 0x108c2eb866d0ad6) (w 0x4040d781750082 0x14c195831d0bea 0x1343d785db05f2 0x198c32c86610096)) (q (w 0x7e0108097003e 0x1cc2d780370dbd 0x17ac02f81fd0076 0x1140e38215071e) (w 0x19ac08f80310086 0x842e686c90d0e 0xbdc33940378886 0x1814372832b0077))) (q (q (w 0x116004802b0082 0x6cc1938069004d 0x13842c6825f0402 0x77c01180a30efa) (w 0x10437280730852 0xcac302810102ea 0x17ac05e82f90c1a 0x2401b80c1008a)) (q (w 0x19ac34386c90d7a 0x8404b8243003e 0x8e0318078803f 0x7a013c1df02d9) (w 0x13c23f401f807e 0x11626c8038806f 0x3415e80b10ad1 0x26402f8021082e)))) (q (q (q (w 0x1a7a025c01f001a 0x2419180250076 0x7c02584a10cd6 0xad420b862a8077) (w 0x941c0404b801a 0x12c372801f0596 0x7a025c01f0076 0xa2026c04b0942)) (q (w 0x19ac012869f05ee 0x7c01d804b009a 0x1d400f4029807e 0x7e01486610052) (w 0xa601080410d95 0x179a01dc3350d91 0x734021816f0606 0x1a5c08f8031072a))) (q (q (w 0x1b240108443004a 0x1b1c00f85c9066a 0x198c0df80210052 0x1b1c00f803b0042) (w 0x20640b140298042 0xee098805501a2 0x47c011800b008d 0xbe021802e8017)) (q (w 0x110c005806d00ce 0x110c04a80888017 0x1e5400d85b88087 0x108c2b5872d0cb2) (w 0x6e0108029013a 0x183c3eb81e50379 0x1c1c00d8303010a 0x15ac2b486fd0106))))) (q (q (q (q (w 0x176c04e86590846 0x6e0df80290bea 0x10ea025c04100fd 0x1a7c0ef830304a2) (w 0x10a42f5866b004a 0x6c00f83510096 0x1cdc014800b0086 0x7c19a809b003e)) (q (w 0x6e01d80948017 0x2c021c38f0051 0x7c221801a8017 0x172c0df8668809b) (w 0x1b7a026c00b009a 0x2e005804d007e 0x13616580250709 0x9e0378303004d))) (q (q (w 0x13e005800d00a1 0x15e400582c50051 0x146010800b02ce 0x163411385b1006d) (w 0x1814021883f0186 0xa410a86d30006 0x9a001c00b0562 0xebc02480470f76)) (q (w 0x24400181310196 0xe434f84d70562 0x224027842900a2 0x7c00582cb0052) (w 0xac3024003804a 0x34158808f00d6 0xc06081bf0d3e 0x7c19a800b004a)))) (q (q (q (w 0x7c19a800b009a 0x59c012869c8007 0xfc001800b0dbe 0x110c00d80888007) (w 0x7fc001400b803e 0x2e01f800a8037 0x6fc00f83510095 0x6c364401f8016)) (q (w 0x7c01f8021037e 0xfc335400b8016 0x104336401b8016 0x70c0de401f8016) (w 0x1c1c0b4872107ba 0x15a425786fd02fa 0xf4c1b584230ad6 0xf9411186590852))) (q (q (w 0x7c00186630766 0x6c010800b013a 0x1cf2005c00b0cbe 0x15a434b875b07a6) (w 0xf94012857f0846 0x8400581670006 0x7d40cc866a8037 0x1b4c19b81dd0fc6)) (q (w 0x43c1d984290d0e 0x1b241c5801f0016 0x9e01080030036 0x5d42c6819502f1) (w 0x99c39f83e30cd6 0xe2c01386050202 0x7c34386d3021e 0x9434f86c90006))))))) (q (q (q (q (w 0xfc010800b0036 0x171400285d08007 0x10402f40058006 0xec02b80348017) (w 0x9400c8011012a 0xc0058013000a 0x15dc00040058042 0x1401280190022)) (q (w 0x60df80030042 0x11fc29780330089 0x3c0e682f7042a 0x242e688290062) (w 0x6436486870da6 0x7ec302811f004a 0x437380410dca 0x1b9a002c0210006))) (q (q (w 0xba003c003000e 0x182c023400b8046 0xc0128087023e 0x2cc01e802c801f) (w 0x122423580610452 0x36425a84b7097e 0x34c077805b01ae 0x14441dc84ab0a82)) (q (w 0x16e408485150a16 0x7e40ba838f042a 0xdac34386d30012 0x2f40fd86050d92) (w 0xc0c0ef80050182 0x47c003800b0bd6 0x6404380410dca 0x5400086e7004a)))) (q (q (w 0x160108003001e 0x1642f583030039 0x3436481f900e2 0x1b9c01280190562) (w 0x142e680210006 0x2d400b40078002 0x1c36481fb0c0a 0x437380250032)) (q (w 0xfc0108003000a 0x16001866f0003 0xe00180250031 0x1400182bb0115) (w 0x3f0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h51 h58 h59 h64 h75 h81 h91 h96 h100 h108 h115 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u19 := (R u83 Z936 83)
  have u87 := (R u95 (R u85 (R u83 Z1166 83) 85) 95)
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1630 u31 31) u64 64),(R u57 Z2924 57),Z3975⟩,⟨Z466,(R u37 Z1974 37),Z3333,Z4093⟩,⟨(R Z745 u31 31),Z2347,Z3668,(R Z745 u31 31)⟩,⟨(R u21 Z1083 21),(R (R u51 Z2615 51) u59 59),Z3876,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1761 u100 100),Z3052,Z4013⟩,⟨Z496,(R u36 Z2030 36),Z3445,Z4122⟩,⟨Z793,Z2387,Z3724,Z793⟩,⟨Z1221,Z2688,(R Z3903 u96 96),Z1221⟩⟩,⟨⟨(R u36 Z159 36),(R (R u36 Z1843 36) u44 44),(R Z3208 u125 125),Z4036⟩,⟨Z565,(R (R Z2140 u44 44) u58 58),Z3522,Z4140⟩,⟨(R u21 (R u1 Z847 1) 21),Z2413,Z3780,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2778,Z3927,(R u28 (R (R Z1418 u20 20) u27 27) 28)⟩⟩,⟨⟨Z320,(R u37 Z1910 37),Z3307,(R Z4070 u96 96)⟩,⟨Z645,(R u37 Z2278 37),Z3615,Z4163⟩,⟨(R (R (R u83 (R Z985 u81 81) 83) u87 87) u115 115),(R Z2483 u108 108),Z3830,(R (R (R u83 (R Z985 u81 81) 83) u87 87) u115 115)⟩,⟨Z1518,Z2840,Z3950,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),Z3980⟩,⟨Z475,(R u101 Z1988 101),Z3340,Z4098⟩,⟨(R u95 Z770 95),Z2354,Z3689,(R u95 Z770 95)⟩,⟨(R u85 Z1108 85),Z2647,Z3880,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u51 (R u36 Z1771 36) 51),(R u57 Z3106 57),(R Z4020 u20 20)⟩,⟨Z500,Z2046,Z3454,Z4127⟩,⟨Z804,Z2391,Z3752,Z804⟩,⟨Z1288,(R u37 (R u21 Z2716 21) 37),Z3909,Z1288⟩⟩,⟨⟨Z175,(R u101 Z1890 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4041⟩,⟨(R Z587 u44 44),(R (R Z2165 u105 105) u108 108),Z3547,Z4145⟩,⟨Z903,Z2421,Z3787,Z903⟩,⟨(R u85 Z1481 85),Z2794,Z3932,(R u85 Z1481 85)⟩⟩,⟨⟨Z369,(R u37 Z1915 37),(R Z3316 u96 96),(R Z4075 u96 96)⟩,⟨(R Z668 u69 69),Z2329,Z3619,Z4167⟩,⟨(R u83 Z1025 83),(R Z2487 u108 108),Z3858,(R u83 Z1025 83)⟩,⟨Z1533,Z2869,Z3957,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u36 Z1723 36),(R u122 (R u121 Z2975 121) 122),Z3990⟩,⟨Z479,(R u101 Z2000 101),Z3412,Z4102⟩,⟨Z783,Z2375,Z3712,Z783⟩,⟨Z1182,(R u51 Z2652 51),Z3884,Z1182⟩⟩,⟨⟨(R u65 Z118 65),(R u51 Z1782 51),(R u57 Z3118 57),(R Z4025 u20 20)⟩,⟨Z516,(R u57 Z2067 57),Z3463,Z4131⟩,⟨Z810,Z2398,Z3760,Z810⟩,⟨(R u28 Z1302 28),Z2753,Z3916,(R u28 Z1302 28)⟩⟩,⟨⟨Z184,(R u101 Z1896 101),Z3292,Z4046⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R (R Z2193 u44 44) u59 59),Z3566,Z4155⟩,⟨Z922,Z2435,Z3811,Z922⟩,⟨Z1504,Z2806,Z3939,Z1504⟩⟩,⟨⟨Z404,(R u101 Z1938 101),Z3321,Z4081⟩,⟨Z697,Z2336,Z3654,Z697⟩,⟨(R u85 Z1062 85),Z2551,Z3862,(R u85 Z1062 85)⟩,⟨Z1546,(R Z2884 u64 64),(R Z3963 u20 20),Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u36 Z1728 36),(R u122 (R u121 Z2979 121) 122),Z4001⟩,⟨Z488,(R u36 Z2022 36),Z3427,Z4118⟩,⟨Z787,Z2382,Z3718,Z787⟩,⟨Z1197,(R u36 Z2659 36),Z3896,Z1197⟩⟩,⟨⟨Z141,(R u36 Z1830 36),(R (R Z3180 u58 58) u64 64),(R Z4031 u20 20)⟩,⟨Z525,(R u57 Z2080 57),Z3495,Z4136⟩,⟨Z818,Z2402,Z3764,Z818⟩,⟨(R u28 Z1406 28),Z2770,(R Z3922 u20 20),(R u28 Z1406 28)⟩⟩,⟨⟨Z293,(R u37 Z1906 37),Z3298,(R Z4065 u96 96)⟩,⟨Z621,(R (R (R (R Z2219 u75 75) u105 105) u108 108) u123 123),Z3586,Z4159⟩,⟨Z926,(R Z2459 u64 64),Z3826,Z926⟩,⟨Z1512,Z2814,Z3944,Z1512⟩⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u37 Z1961 37),Z3326,Z4085⟩,⟨Z720,Z2342,Z3661,Z720⟩,⟨(R u21 Z1079 21),(R Z2565 u58 58),Z3868,(R u21 Z1079 21)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z2908,Z3970,(R u95 (R u91 Z1592 91) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z3977⟩,⟨Z469,Z1983,Z3335,Z4095⟩,⟨(R Z747 u31 31),Z2348,Z3670,(R Z747 u31 31)⟩,⟨(R u21 Z1085 21),(R (R u51 (R Z2616 u19 19) 51) u59 59),Z3877,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1762 u100 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4015⟩,⟨Z497,Z2031,Z3446,Z4123⟩,⟨Z794,Z2388,Z3735,Z794⟩,⟨Z1227,Z2691,Z3905,Z1227⟩⟩,⟨⟨(R Z162 u20 20),(R (R u36 Z1844 36) u44 44),Z3211,Z4037⟩,⟨Z566,(R (R Z2141 u44 44) u58 58),Z3524,Z4142⟩,⟨(R u21 (R u1 Z849 1) 21),Z2414,Z3782,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1452 21),Z2790,Z3929,(R u21 Z1452 21)⟩⟩,⟨⟨Z331,(R u37 Z1911 37),(R Z3312 u96 96),(R Z4071 u96 96)⟩,⟨Z647,Z2299,Z3616,Z4164⟩,⟨(R u83 Z1016 83),(R Z2484 u108 108),Z3833,(R u83 Z1016 83)⟩,⟨Z1519,(R (R Z2855 u87 87) u115 115),Z3951,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1692 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3981 u20 20)⟩,⟨Z476,(R u101 Z1995 101),Z3341,Z4099⟩,⟨Z777,Z2359,Z3707,Z777⟩,⟨(R u85 Z1110 85),(R u51 Z2648 51),Z3881,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u51 (R u36 Z1773 36) 51),(R u57 Z3111 57),(R Z4021 u20 20)⟩,⟨Z501,Z2051,Z3458,Z4128⟩,⟨Z805,Z2392,Z3756,Z805⟩,⟨(R u28 Z1290 28),(R u37 (R u21 Z2719 21) 37),Z3913,(R u28 Z1290 28)⟩⟩,⟨⟨Z178,(R u101 Z1891 101),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4042⟩,⟨(R (R Z612 u75 75) u92 92),Z2170,Z3550,Z4146⟩,⟨(R Z904 u20 20),Z2425,Z3789,(R Z904 u20 20)⟩,⟨(R u95 (R u85 Z1487 85) 95),Z2795,Z3936,(R u95 (R u85 Z1487 85) 95)⟩⟩,⟨⟨Z379,Z1931,Z3317,(R Z4076 u96 96)⟩,⟨Z671,Z2330,Z3620,Z671⟩,⟨(R Z1041 u92 92),(R u57 (R u51 Z2490 51) 57),Z3859,(R Z1041 u92 92)⟩,⟨Z1536,Z2875,Z3958,Z1536⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u36 Z1724 36),(R u122 (R u121 Z2976 121) 122),Z3995⟩,⟨Z480,Z2011,Z3418,Z4114⟩,⟨Z784,Z2376,Z3713,Z784⟩,⟨Z1190,(R u51 (R u36 Z2653 36) 51),Z3885,Z1190⟩⟩,⟨⟨(R u83 (R u65 Z126 65) 83),(R u51 Z1785 51),Z3158,(R Z4026 u20 20)⟩,⟨Z517,(R u57 Z2070 57),Z3467,Z4132⟩,⟨Z812,Z2399,Z3761,Z812⟩,⟨Z1305,Z2764,Z3918,Z1305⟩⟩,⟨⟨Z284,(R u101 Z1898 101),Z3293,Z4047⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z2194 u44 44) u59 59),Z3569,Z4156⟩,⟨Z923,Z2437,Z3816,Z923⟩,⟨Z1507,(R u51 Z2811 51),Z3940,Z1507⟩⟩,⟨⟨Z405,Z1957,Z3322,Z4082⟩,⟨Z700,Z2339,Z3656,Z700⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87),Z2560,Z3863,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87)⟩,⟨(R Z1549 u96 96),(R Z2885 u64 64),Z3964,(R Z1549 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1729,(R u122 (R u121 Z2980 121) 122),Z4006⟩,⟨Z489,(R u36 Z2023 36),Z3428,Z4119⟩,⟨Z789,Z2383,Z3719,Z789⟩,⟨Z1202,(R u36 Z2661 36),Z3897,Z1202⟩⟩,⟨⟨(R u36 Z148 36),(R (R u36 Z1839 36) u44 44),(R (R Z3181 u58 58) u64 64),(R Z4032 u20 20)⟩,⟨Z530,Z2117,Z3496,Z4137⟩,⟨Z821,Z2406,Z3775,Z821⟩,⟨(R u28 Z1407 28),Z2771,Z3923,(R u28 Z1407 28)⟩⟩,⟨⟨Z305,(R u37 Z1907 37),Z3301,(R Z4066 u96 96)⟩,⟨Z622,(R (R (R (R Z2220 u75 75) u105 105) u108 108) u123 123),Z3591,Z4160⟩,⟨(R Z932 u81 81),(R (R Z2460 u44 44) u64 64),Z3827,(R Z932 u81 81)⟩,⟨Z1513,Z2815,(R Z3946 u96 96),Z1513⟩⟩,⟨⟨Z459,(R u37 Z1969 37),Z3327,Z4086⟩,⟨Z723,Z2343,Z3663,Z723⟩,⟨(R u21 Z1080 21),(R Z2566 u58 58),Z3873,(R u21 Z1080 21)⟩,⟨(R u95 (R u91 Z1598 91) 95),Z2910,Z3971,(R u95 (R u91 Z1598 91) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z3978⟩,⟨Z472,(R u101 Z1985 101),Z3337,Z4096⟩,⟨(R Z748 u31 31),Z2349,Z3672,(R Z748 u31 31)⟩,⟨(R u85 Z1104 85),(R (R u51 (R Z2618 u19 19) 51) u59 59),Z3878,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1765,(R u122 Z3089 122),(R Z4017 u20 20)⟩,⟨Z498,Z2035,Z3447,Z4124⟩,⟨Z796,Z2389,Z3742,Z796⟩,⟨(R u57 Z1242 57),(R (R Z2694 u100 100) u115 115),Z3907,(R u57 Z1242 57)⟩⟩,⟨⟨Z172,(R u37 (R Z1888 u5 5) 37),(R (R Z3232 u59 59) u64 64),Z4039⟩,⟨Z567,(R Z2142 u58 58),Z3525,Z4143⟩,⟨Z883,Z2415,Z3784,Z883⟩,⟨(R Z1470 u31 31),Z2791,Z3930,(R Z1470 u31 31)⟩⟩,⟨⟨(R (R Z352 u69 69) u87 87),(R u37 Z1913 37),(R Z3313 u96 96),(R Z4073 u96 96)⟩,⟨Z650,(R u101 Z2311 101),Z3617,Z4165⟩,⟨(R u83 Z1018 83),Z2485,Z3835,(R u83 Z1018 83)⟩,⟨Z1520,Z2859,Z3952,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2973 121) 122),Z3983⟩,⟨Z477,(R u101 Z1996 101),Z3352,Z4100⟩,⟨Z780,Z2370,Z3708,Z780⟩,⟨Z1128,(R u51 Z2649 51),Z3882,Z1128⟩⟩,⟨⟨(R Z113 u19 19),(R u36 Z1774 36),(R u57 Z3112 57),(R Z4023 u20 20)⟩,⟨Z502,Z2052,Z3460,Z4129⟩,⟨Z807,Z2394,Z3758,Z807⟩,⟨Z1296,(R u37 (R u21 Z2720 21) 37),Z3914,Z1296⟩⟩,⟨⟨Z179,(R u101 Z1894 101),(R (R Z3258 u123 123) u125 125),Z4044⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z2188,Z3559,Z4147⟩,⟨(R Z906 u20 20),Z2426,Z3791,(R Z906 u20 20)⟩,⟨Z1500,Z2799,Z3937,Z1500⟩⟩,⟨⟨Z400,(R u101 Z1932 101),Z3318,(R Z4077 u96 96)⟩,⟨Z678,Z2332,Z3652,Z678⟩,⟨(R u21 Z1057 21),Z2541,Z3860,(R u21 Z1057 21)⟩,⟨Z1543,(R Z2880 u64 64),Z3959,Z1543⟩⟩⟩,⟨⟨⟨Z35,(R u36 Z1726 36),(R u122 (R u121 Z2977 121) 122),Z3997⟩,⟨Z481,(R u36 Z2016 36),Z3420,Z4115⟩,⟨Z785,Z2378,Z3715,Z785⟩,⟨Z1191,(R u51 (R u36 Z2655 36) 51),Z3886,Z1191⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1814 u100 100) u115 115),Z3166,(R Z4028 u20 20)⟩,⟨Z519,(R u57 Z2074 57),Z3488,Z4133⟩,⟨Z814,Z2400,Z3762,Z814⟩,⟨(R Z1313 u58 58),Z2767,Z3919,(R Z1313 u58 58)⟩⟩,⟨⟨Z287,(R u101 (R Z1904 u69 69) 101),Z3295,Z4048⟩,⟨Z618,(R (R Z2195 u44 44) u59 59),Z3570,Z4157⟩,⟨Z924,(R (R Z2456 u44 44) u64 64),Z3817,Z924⟩,⟨Z1510,(R u51 Z2812 51),Z3941,Z1510⟩⟩,⟨⟨Z406,(R u37 Z1959 37),Z3323,Z4083⟩,⟨Z718,Z2340,Z3658,Z718⟩,⟨Z1076,(R Z2562 u58 58),Z3864,Z1076⟩,⟨(R Z1552 u96 96),Z2888,(R Z3966 u96 96),(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1732,(R u122 (R u121 Z2981 121) 122),Z4009⟩,⟨Z491,(R u36 Z2028 36),Z3430,Z4120⟩,⟨Z790,Z2385,Z3721,Z790⟩,⟨(R Z1205 u20 20),(R u36 Z2664 36),(R Z3900 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨(R u36 Z150 36),(R (R u36 Z1840 36) u44 44),(R Z3183 u58 58),(R Z4033 u20 20)⟩,⟨(R Z533 u27 27),Z2135,Z3519,Z4138⟩,⟨(R Z827 u96 96),Z2409,Z3776,(R Z827 u96 96)⟩,⟨(R u28 Z1410 28),Z2776,(R Z3925 u96 96),(R u28 Z1410 28)⟩⟩,⟨⟨Z308,(R u37 Z1908 37),Z3302,(R Z4068 u96 96)⟩,⟨Z630,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3613,Z4161⟩,⟨(R Z934 u81 81),(R (R Z2461 u44 44) u64 64),Z3828,(R Z934 u81 81)⟩,⟨Z1515,(R u51 Z2823 51),Z3947,Z1515⟩⟩,⟨⟨Z463,(R u37 Z1971 37),Z3328,Z4087⟩,⟨Z724,Z2345,Z3665,Z724⟩,⟨(R u21 Z1081 21),(R Z2567 u58 58),Z3874,(R u21 Z1081 21)⟩,⟨(R (R u95 (R Z1603 u87 87) 95) u96 96),Z2911,Z3972,(R (R u95 (R Z1603 u87 87) 95) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z3979⟩,⟨Z474,(R u101 Z1987 101),Z3339,Z4097⟩,⟨Z754,Z2353,Z3680,Z754⟩,⟨(R u85 Z1106 85),(R (R u51 (R Z2619 u19 19) 51) u59 59),Z3879,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u36 Z1770 36),(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R Z4019 u20 20) u96 96)⟩,⟨Z499,Z2045,Z3449,Z4125⟩,⟨Z797,Z2390,Z3746,Z797⟩,⟨(R Z1256 u27 27),(R u37 (R u21 Z2710 21) 37),Z3908,(R Z1256 u27 27)⟩⟩,⟨⟨Z173,(R u101 Z1889 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4040⟩,⟨(R u28 Z573 28),(R (R Z2143 u44 44) u58 58),Z3546,Z4144⟩,⟨Z901,Z2420,Z3786,Z901⟩,⟨(R u95 (R u85 Z1475 85) 95),Z2792,Z3931,(R u95 (R u85 Z1475 85) 95)⟩⟩,⟨⟨Z353,(R u37 Z1914 37),(R Z3314 u96 96),(R Z4074 u96 96)⟩,⟨Z651,(R u101 Z2317 101),Z3618,Z4166⟩,⟨(R u83 Z1022 83),(R Z2486 u108 108),Z3854,(R u83 Z1022 83)⟩,⟨Z1532,Z2862,Z3953,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1712,(R u122 (R u121 Z2974 121) 122),(R Z3987 u96 96)⟩,⟨Z478,(R u101 Z1997 101),Z3395,Z4101⟩,⟨Z781,Z2371,Z3710,Z781⟩,⟨(R u21 Z1133 21),(R u51 (R u36 Z2650 36) 51),Z3883,(R u21 Z1133 21)⟩⟩,⟨⟨(R u83 (R u65 Z117 65) 83),(R u51 (R u36 Z1775 36) 51),(R u57 Z3117 57),(R Z4024 u20 20)⟩,⟨Z510,Z2053,Z3462,Z4130⟩,⟨Z808,Z2395,Z3759,Z808⟩,⟨(R u28 Z1300 28),(R u101 (R u85 Z2742 85) 101),Z3915,(R u28 Z1300 28)⟩⟩,⟨⟨Z181,(R u101 Z1895 101),Z3291,Z4045⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R (R Z2191 u44 44) u59 59),Z3563,Z4154⟩,⟨Z920,Z2427,Z3810,Z920⟩,⟨Z1501,Z2804,Z3938,Z1501⟩⟩,⟨⟨Z403,(R u101 Z1936 101),Z3319,(R Z4078 u96 96)⟩,⟨Z694,Z2335,Z3653,Z694⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2548,Z3861,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1544,(R Z2881 u64 64),Z3960,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u36 Z1727 36),(R u122 (R u121 Z2978 121) 122),Z3999⟩,⟨Z486,(R u36 Z2017 36),Z3424,Z4116⟩,⟨Z786,Z2381,Z3716,Z786⟩,⟨Z1196,Z2658,Z3895,Z1196⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),(R u36 Z1819 36),(R (R Z3179 u58 58) u64 64),(R Z4029 u20 20)⟩,⟨Z521,(R u57 Z2076 57),Z3491,Z4135⟩,⟨Z816,Z2401,Z3763,Z816⟩,⟨(R (R Z1335 u89 89) u92 92),Z2768,Z3920,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z288,Z1905,Z3296,Z4049⟩,⟨Z619,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3583,Z4158⟩,⟨Z925,(R (R Z2458 u44 44) u64 64),Z3823,Z925⟩,⟨Z1511,(R u51 Z2813 51),(R Z3943 u20 20),Z1511⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1960 37),Z3325,Z4084⟩,⟨Z719,Z2341,Z3660,Z719⟩,⟨(R u21 Z1077 21),(R Z2563 u58 58),Z3866,(R u21 Z1077 21)⟩,⟨(R u95 (R u91 Z1591 91) 95),Z2906,Z3968,(R u95 (R u91 Z1591 91) 95)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1760 u100 100),(R u122 (R u121 Z2982 121) 122),Z4011⟩,⟨Z492,(R u36 Z2029 36),Z3433,Z4121⟩,⟨Z791,Z2386,Z3722,Z791⟩,⟨Z1220,Z2686,Z3901,Z1220⟩⟩,⟨⟨(R u36 Z156 36),(R (R u36 Z1842 36) u44 44),(R (R Z3184 u58 58) u64 64),(R Z4035 u96 96)⟩,⟨(R Z536 u27 27),(R (R Z2138 u44 44) u58 58),Z3521,Z4139⟩,⟨(R u21 (R u1 Z836 1) 21),Z2411,Z3778,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u28 Z1413 28),Z2777,Z3926,(R u28 Z1413 28)⟩⟩,⟨⟨Z309,(R u37 Z1909 37),Z3304,(R Z4069 u96 96)⟩,⟨(R Z643 u5 5),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3614,Z4162⟩,⟨(R u91 (R u83 Z970 83) 91),(R Z2482 u108 108),Z3829,(R u91 (R u83 Z970 83) 91)⟩,⟨Z1516,(R u51 Z2824 51),Z3948,Z1516⟩⟩,⟨⟨Z465,(R u37 Z1972 37),Z3331,Z4088⟩,⟨Z737,Z2346,Z3666,Z737⟩,⟨(R u21 Z1082 21),(R Z2590 u113 113),Z3875,(R u21 Z1082 21)⟩,⟨(R u28 Z1617 28),(R u57 Z2923 57),Z3973,(R u28 Z1617 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
