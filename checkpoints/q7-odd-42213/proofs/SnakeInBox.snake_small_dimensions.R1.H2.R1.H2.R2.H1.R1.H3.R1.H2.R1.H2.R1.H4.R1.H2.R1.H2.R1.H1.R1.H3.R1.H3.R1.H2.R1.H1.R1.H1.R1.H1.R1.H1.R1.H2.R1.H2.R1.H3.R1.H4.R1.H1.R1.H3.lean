import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243495) (lf 123709085573321) (lf 3309861)) (node (lf 7379454313395251101828) (lf 4228341811) (lf 123160135155924) (lf 98965710602256)) (node (lf 6241345557) (lf 106115691421873) (lf 495452590436827174) (lf 126455917625396)) (node (lf 100616656707719) (lf 936859236700815496) (lf 811059) (lf 15772336214))) (node (node (lf 1409359877) (lf 35737416605737) (lf 5704933395) (lf 3211583)) (node (lf 1771031555610981269512) (lf 4362575925) (lf 140202833862875) (lf 12080930868)) (node (lf 6509830161) (lf 1630403) (lf 16712016073) (lf 139650191573046)) (node (lf 468396903785332744) (lf 1794255) (lf 1007707) (lf 139654620758136))) (node (node (lf 2617319431) (lf 12953460881) (lf 51682885648454) (lf 3195211)) (node (lf 5704425491) (lf 69823350956091) (lf 53332690051105) (lf 15033720928)) (node (lf 1351843) (lf 7822338331541218279556) (lf 1941709) (lf 14362001475)) (node (lf 385059) (lf 15906480325) (lf 69826371108926) (lf 385059))) (node (node (lf 40134926016521) (lf 103366241058964) (lf 6510321755) (lf 3342691)) (node (lf 47832446984199) (lf 140200686117039) (lf 15637979301) (lf 116559507521576)) (node (lf 12148056197) (lf 118211393151111) (lf 17248919761) (lf 123158724870216)) (node (lf 7315267629) (lf 14966989007) (lf 3260675) (lf 7315267629)))) (node (node (node (lf 155655) (lf 7449600047) (lf 14027448465) (lf 3326247)) (node (lf 112709673787525) (lf 12819341499) (lf 1826911) (lf 13087408144)) (node (lf 4093812749) (lf 141300197728433) (lf 66527500754985) (lf 139650057355316)) (node (lf 8486285992611741450374) (lf 1044949476249731208) (lf 2040039) (lf 15033262176))) (node (node (lf 4630683653) (lf 11215841098488869093392) (lf 51132995510293) (lf 3326271)) (node (lf 7674638256168252850316) (lf 4094074925) (lf 15101321431) (lf 12886237248)) (node (lf 1581217) (lf 46734143692805) (lf 15638012073) (lf 116561118134336)) (node (lf 92919941079177) (lf 1053962173398220994) (lf 7315628093) (lf 92919941079177))) (node (node (lf 4765048839) (lf 3557187603) (lf 14899929286) (lf 3178833)) (node (lf 5704687637) (lf 69823216705591) (lf 53332622835744) (lf 1335403)) (node (lf 24741763391493) (lf 56630687899719) (lf 69826438291535) (lf 15435874371)) (node (lf 1417379) (lf 15906480269) (lf 17249067201) (lf 1417379))) (node (node (lf 110510650499207) (lf 103366241058964) (lf 53332555767885) (lf 3342701)) (node (lf 10738630792) (lf 12819292335) (lf 129757942939812) (lf 11275165736)) (node (lf 25841275035655) (lf 1646665) (lf 15638077617) (lf 136352864600136)) (node (lf 11879686309) (lf 16040714439) (lf 3178761) (lf 11879686309)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 123709085556881) (lf 3260715)) (node (lf 113809185431687) (lf 1548349) (lf 69825498701911) (lf 123154966773776)) (node (lf 14966546575) (lf 1153027620231053472) (lf 16712016103) (lf 109963377180726)) (node (lf 22542605918217) (lf 647235) (lf 2089175) (lf 15435915366))) (node (node (lf 13221568645) (lf 12953460911) (lf 50583239688212) (lf 3227973)) (node (lf 1543675923) (lf 106115557187765) (lf 14967070935) (lf 1597603)) (node (lf 12953329809) (lf 13758963909) (lf 909419) (lf 12885778496)) (node (lf 128104984289445) (lf 7315529805) (lf 67077457805372) (lf 128104984289445))) (node (node (lf 11208351879) (lf 1482805) (lf 4501428942933745877018) (lf 3277151)) (node (lf 14295408787) (lf 11732696719070832541742) (lf 123709890896033) (lf 17046683683)) (node (lf 10773132750418740527108) (lf 56630687883271) (lf 17114718439) (lf 1597547)) (node (lf 1532079) (lf 7449747535) (lf 141303956119745) (lf 1532079))) (node (node (lf 9731907717) (lf 34638307581975) (lf 6510321741) (lf 3309935)) (node (lf 10738630792) (lf 1581121) (lf 61029942616135) (lf 100067638165556)) (node (lf 56627600613383) (lf 360328107062231048) (lf 1071986469257216176) (lf 126458065109076)) (node (lf 11611185293) (lf 1712209) (lf 3211543) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 1450033) (lf 15101206673) (lf 3211569)) (node (lf 927837190414786694) (lf 4094124085) (lf 12913153249393756520526) (lf 139647641436176)) (node (lf 122058542678158) (lf 581699) (lf 15638257833) (lf 126456051843126)) (node (lf 26940786647049) (lf 1679555) (lf 1761463) (lf 16643981419))) (node (node (lf 13221666949) (lf 12953460909) (lf 120960574849172) (lf 3227975)) (node (lf 10403094675) (lf 103916332548268) (lf 17114587343) (lf 14228414548)) (node (lf 303139) (lf 13490495621) (lf 1958123) (lf 13422362691)) (node (lf 1044931881915957384) (lf 7315628109) (lf 69826438225983) (lf 1044931881915957384))) (node (node (lf 1122313) (lf 32988906012692) (lf 122060556427418) (lf 3162467)) (node (lf 14295670933) (lf 106115691372719) (lf 9445746397716005126304) (lf 105564391079976)) (node (lf 99517145063557) (lf 127007486189767) (lf 9372022478413690945710) (lf 17046683715)) (node (lf 1053944579064430754) (lf 7449862223) (lf 3187075) (lf 1053944579064430754))) (node (node (lf 11342585993) (lf 34088551759894) (lf 761941) (lf 3219847)) (node (lf 14698373275) (lf 35738289143856) (lf 495453140528414790) (lf 109963242962996)) (node (lf 88859811084653856798556166) (lf 114912455614661) (lf 1007715) (lf 139652204838996)) (node (lf 1433647) (lf 53331750395921) (lf 3178789) (lf 1433647))))) (node (node (node (node (lf 155653) (lf 3154436111) (lf 14027448521) (lf 3326245)) (node (lf 1155085) (lf 4228341787) (lf 123160135155916) (lf 100065222246416)) (node (lf 4093911061) (lf 106115691323553) (lf 1071984270166769830) (lf 12080472116)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 679987) (lf 136353804124246))) (node (node (lf 2483101701) (lf 26941055115281) (lf 6107619411) (lf 3244351)) (node (lf 114908697059465) (lf 4362575917) (lf 15101321435) (lf 12214255651)) (node (lf 6510092321) (lf 1613893) (lf 16712016041) (lf 12885450816)) (node (lf 468400752277372936) (lf 1925327) (lf 1007675) (lf 468400752277372936))) (node (node (lf 4764803079) (lf 7084346957107568115856) (lf 51682885648406) (lf 3244363)) (node (lf 46732801122323) (lf 35738356211759) (lf 53332689952801) (lf 15435874339)) (node (lf 1368227) (lf 1630279) (lf 1941677) (lf 14362894422)) (node (lf 876603) (lf 13758931085) (lf 1153061708313116862) (lf 876603))) (node (node (lf 9740205138888510980100) (lf 12617949348) (lf 6241869909) (lf 3178861)) (node (lf 1252030384766599174) (lf 17114341567) (lf 15906414757) (lf 117659019165736)) (node (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 17248919729) (lf 126457259802696)) (node (lf 4094009381) (lf 16040730831) (lf 3293443) (lf 4094009381)))) (node (node (node (lf 286727) (lf 4058562945784431820814) (lf 123709085556937) (lf 3162411)) (node (lf 112711552868493) (lf 12685107355) (lf 53332690034775) (lf 109960827043856)) (node (lf 6241624085) (lf 869299194305052832) (lf 57731273269289) (lf 105565330604086)) (node (lf 8486322024707295297670) (lf 647245) (lf 2040023) (lf 15772418144))) (node (node (lf 4630814725) (lf 11215908654132681342992) (lf 50583239802948) (lf 3350935)) (node (lf 7674638256168252850312) (lf 4094074925) (lf 140202833862863) (lf 548899)) (node (lf 1843361) (lf 11953832472922519257092) (lf 136904835670185) (lf 117660629778496)) (node (lf 97318121824393) (lf 1679437) (lf 8188166236) (lf 97318121824393))) (node (node (lf 9597689991) (lf 3959873587) (lf 6376104027) (lf 3211601)) (node (lf 46732801122309) (lf 69823216672815) (lf 53332488618016) (lf 1925283)) (node (lf 29139809902597) (lf 47833655336967) (lf 69826438291503) (lf 15436636262)) (node (lf 1532077) (lf 1695823) (lf 141304358772929) (lf 1532077))) (node (node (lf 11342520455) (lf 1499191) (lf 6510321749) (lf 3211631)) (node (lf 1310868) (lf 17114325175) (lf 15570862244) (lf 15771959336)) (node (lf 56628003282983) (lf 57729259987013) (lf 17248690353) (lf 139651399532616)) (node (lf 12685025453) (lf 13893165199) (lf 3326217) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 14027432081) (lf 3309867)) (node (lf 11745239183) (lf 4362575931) (lf 69825498701903) (lf 126453501706256)) (node (lf 122056529363086) (lf 1153027620096835744) (lf 15638257865) (lf 116560447045686)) (node (lf 57727112241189) (lf 876635) (lf 2089143) (lf 15772467302))) (node (node (lf 11074117765) (lf 11879702673) (lf 14765695172) (lf 3293509)) (node (lf 3422724115) (lf 106115557138605) (lf 17114587355) (lf 13422362659)) (node (lf 15100813457) (lf 112713432342661) (lf 876643) (lf 15772155968)) (node (lf 1044931881915957412) (lf 6241755205) (lf 7248511036) (lf 1044931881915957412))) (node (node (lf 13355835527) (lf 33538661834773) (lf 14967087323) (lf 3293535)) (node (lf 117110136283283) (lf 106115691405495) (lf 1153045214564942032) (lf 17046986878)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 16040911055) (lf 1925315)) (node (lf 1925295) (lf 6375989319) (lf 17248821441) (lf 1925295))) (node (node (lf 11342520453) (lf 34088551858214) (lf 794717) (lf 3342703)) (node (lf 1269787) (lf 35738356260897) (lf 61029808365639) (lf 105565196386356)) (node (lf 56628540203047) (lf 468414498119122952) (lf 1153052362329948336) (lf 14227955796)) (node (lf 15906218149) (lf 53331750412361) (lf 3227927) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 8265082710607389065360) (lf 3277107)) (node (lf 44533509398541) (lf 499771) (lf 12913288357932669026382) (lf 11274616867)) (node (lf 122058542629006) (lf 680003) (lf 2040041) (lf 12214689846)) (node (lf 57727112224777) (lf 1794253) (lf 2039929) (lf 16644923512))) (node (node (lf 13221798021) (lf 106114751733905) (lf 1761367) (lf 3260743)) (node (lf 10335977619) (lf 105565801316524) (lf 9371954918371161194702) (lf 14362001443)) (node (lf 319523) (lf 14295867589) (lf 1941613) (lf 13423370312)) (node (lf 1044931881915941000) (lf 14027432133) (lf 69827176546398) (lf 1044931881915941000))) (node (node (lf 22541129293831) (lf 29140413874196) (lf 1810525) (lf 3195235)) (node (lf 117110136283269) (lf 12953575607) (lf 1153045214564843680) (lf 11274838056)) (node (lf 12148088997) (lf 127008023060679) (lf 16040960209) (lf 17047249022)) (node (lf 1417261) (lf 7449731087) (lf 3195139) (lf 1417261))) (node (node (lf 13490069641) (lf 12752183462) (lf 761933) (lf 9663963152)) (node (lf 119859250946194) (lf 35738289143840) (lf 495453140528414758) (lf 116560312827956)) (node (lf 88859811120685952352403462) (lf 110514274869385) (lf 1007699) (lf 123159664394326)) (node (lf 3288719399) (lf 53331750363153) (lf 3195173) (lf 3288719399))))) (node (node (node (node (lf 286725) (lf 7449468967) (lf 15101206735) (lf 3211559)) (node (lf 9887797121270329483268) (lf 8254906427) (lf 121510666338508) (lf 105562780467216)) (node (lf 6241394709) (lf 141300197744817) (lf 1908841) (lf 15772057652)) (node (lf 100617059360903) (lf 1044945627757707400) (lf 67076786634802) (lf 139652339056726))) (node (node (lf 4630585349) (lf 35737416605713) (lf 5839151123) (lf 3277119)) (node (lf 6493974569610265067656) (lf 4362575917) (lf 123710025162959) (lf 12215148598)) (node (lf 53330676293649) (lf 46734412161093) (lf 15638012073) (lf 13087801408)) (node (lf 468400752277356552) (lf 1794243) (lf 8523833435) (lf 468400752277356552))) (node (node (lf 2617434119) (lf 3691421747) (lf 47834259308566) (lf 3293515)) (node (lf 3556941829) (lf 69823350956087) (lf 53332622934096) (lf 15436374118)) (node (lf 1351717) (lf 47834058006599) (lf 15906480301) (lf 15033172035)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 17249067257) (lf 10994736881380318609442))) (node (node (lf 9731907719) (lf 12617949332) (lf 6241869909) (lf 3244397)) (node (lf 1252047976952643590) (lf 12819325111) (lf 15839592644) (lf 123156577386536)) (node (lf 1368103) (lf 8486430125394151096454) (lf 15906513073) (lf 13422649416)) (node (lf 7315234853) (lf 14027448463) (lf 3326211) (lf 7315234853)))) (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 14027432137) (lf 3195179)) (node (lf 112161729912964) (lf 12819325083) (lf 69825498701915) (lf 116557896908816)) (node (lf 414364153214615564) (lf 1153027620231151792) (lf 66527500509225) (lf 12214362166)) (node (lf 1384489) (lf 630851) (lf 2039991) (lf 136354475212896))) (node (node (lf 10000343173) (lf 106114751783081) (lf 50583239802900) (lf 3178821)) (node (lf 7674638256168252833928) (lf 499765) (lf 15101321423) (lf 1597475)) (node (lf 15100813457) (lf 11953868503918561476612) (lf 1925227) (lf 123158187999296)) (node (lf 128104984289447) (lf 5436448837) (lf 8188166204) (lf 128104984289447))) (node (node (lf 11208302727) (lf 3691405331) (lf 8255152219) (lf 3293521)) (node (lf 10182981059645083369476) (lf 11732417495893935570990) (lf 123710025212113) (lf 16643981347)) (node (lf 29140078338053) (lf 56629748359175) (lf 13503516619794991923246) (lf 876611)) (node (lf 1925293) (lf 5436465223) (lf 17249018081) (lf 1925293))) (node (node (lf 13490004103) (lf 34638307680295) (lf 6510321749) (lf 3244399)) (node (lf 1212552) (lf 17114325167) (lf 15839297700) (lf 136350717116456)) (node (lf 30239321546759) (lf 40136939708425) (lf 1153052362330144976) (lf 117661971955796)) (node (lf 11879686285) (lf 16040845519) (lf 3178765) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 12819226767) (lf 15101206729) (lf 3326251)) (node (lf 13892722831) (lf 4362575931) (lf 69825364451415) (lf 15771762704)) (node (lf 122058542678170) (lf 1597507) (lf 15638257833) (lf 117659958689846)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 1892567) (lf 136354877866086))) (node (node (lf 13221601413) (lf 106114751766697) (lf 14765695124) (lf 3342661)) (node (lf 5570207763) (lf 105565801365684) (lf 14967038159) (lf 13423108168)) (node (lf 15101075617) (lf 14295834821) (lf 1007723) (lf 136352327729216)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 2089087) (lf 8560081976655523119240))) (node (node (lf 13356032135) (lf 33538661720085) (lf 14832853147) (lf 3318163)) (node (lf 12147925125) (lf 12953575611) (lf 1013431976714698912) (lf 98967321215016)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 17114718415) (lf 16643981379)) (node (lf 1532067) (lf 7449731143) (lf 1157564758855778496) (lf 1532067))) (node (node (lf 13490004101) (lf 34088551858198) (lf 6241820749) (lf 3252619)) (node (lf 12550627475) (lf 35738356162593) (lf 61029808365607) (lf 12080144436)) (node (lf 56628540137479) (lf 468418346611163144) (lf 1153052362061512880) (lf 15772319828)) (node (lf 15906218125) (lf 53331750412305) (lf 3277079) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 26941189333009) (lf 5839167571) (lf 3309875)) (node (lf 26940249612297) (lf 35738221977645) (lf 12913288357382577635406) (lf 11275624488)) (node (lf 1318945) (lf 811075) (lf 1908937) (lf 15772074038)) (node (lf 216195324652584968) (lf 1925325) (lf 17181909224) (lf 17046683755))) (node (node (lf 1105927) (lf 12953460905) (lf 52232641470487) (lf 3342663)) (node (lf 1220629) (lf 1564735) (lf 1843297) (lf 14362632278)) (node (lf 417827) (lf 117111747289221) (lf 7315497005) (lf 14227767363)) (node (lf 385069) (lf 14832771277) (lf 69827176546366) (lf 385069))) (node (node (lf 40134925950983) (lf 270245118056103956) (lf 53332555817045) (lf 3228003)) (node (lf 954862087049461892) (lf 140200686117047) (lf 1153045214430625952) (lf 13087604776)) (node (lf 11342749829) (lf 118210990497927) (lf 16040960177) (lf 116561655005256)) (node (lf 3288703013) (lf 4058707078566841466894) (lf 3227907) (lf 3288703013))) (node (node (lf 110512261177481) (lf 4228358203) (lf 123709890978005) (lf 10939924496)) (node (lf 4093911067) (lf 35738289045536) (lf 468430992672604198) (lf 117659824472116)) (node (lf 100617059377319) (lf 128107132035271) (lf 1007667) (lf 126458199326806)) (node (lf 4228259887) (lf 12396576851988690042896) (lf 3227941) (lf 4228259887))))) (node (node (node (node (lf 548869) (lf 4228243471) (lf 123709085573265) (lf 3309863)) (node (lf 95117487743109) (lf 4501284810151336230938) (lf 123160135106764) (lf 9664225296)) (node (lf 6241624097) (lf 141300197744801) (lf 66527500755017) (lf 136351522422836)) (node (lf 6715398561535624495238) (lf 1044949476249747592) (lf 2089209) (lf 126458870415456))) (node (node (lf 2483200005) (lf 35737416572945) (lf 1744981) (lf 3309887)) (node (lf 7674566190327676371080) (lf 532541) (lf 140202833862871) (lf 12885426211)) (node (lf 1319057) (lf 42336097181701) (lf 16712016041) (lf 109964048269376)) (node (lf 97318121824421) (lf 1925339) (lf 8523833403) (lf 97318121824421))) (node (node (lf 4764917767) (lf 3959857203) (lf 51682885550102) (lf 3342667)) (node (lf 5704425477) (lf 69823350956079) (lf 53332622934048) (lf 1925155)) (node (lf 29140078370853) (lf 56630151028807) (lf 1957999) (lf 15033983072)) (node (lf 1433773) (lf 14832738445) (lf 17249067233) (lf 1433773))) (node (node (lf 92918464454791) (lf 12148048020) (lf 761947) (lf 3309933)) (node (lf 10738630792) (lf 17114325179) (lf 15839592612) (lf 126455112319016)) (node (lf 30239724216359) (lf 8486466157489704943750) (lf 17248886961) (lf 15772221512)) (node (lf 7315365933) (lf 14966972615) (lf 3350935) (lf 7315365933)))) (node (node (node (lf 1106053) (lf 12819243183) (lf 15101206733) (lf 3244331)) (node (lf 9731956871) (lf 104466222637210) (lf 53332690001999) (lf 117657408552976)) (node (lf 12819112091) (lf 1153027620231151776) (lf 1908967) (lf 13087719478)) (node (lf 26940786663461) (lf 745549) (lf 2089191) (lf 139653010145376))) (node (node (lf 11074084997) (lf 11879702697) (lf 46734747664404) (lf 3195205)) (node (lf 1204243) (lf 499757) (lf 17114603743) (lf 1335363)) (node (lf 15101075617) (lf 117111747322053) (lf 893035) (lf 126456722931776)) (node (lf 128104447402121) (lf 6241787981) (lf 8188035132) (lf 128104447402121))) (node (node (lf 13355786375) (lf 92484965266054652776169490) (lf 8255168603) (lf 3211615)) (node (lf 12147925139) (lf 11732696719620923932718) (lf 141302345474257) (lf 16644333688)) (node (lf 10773096719422698307588) (lf 56630687948871) (lf 13503584176538449985582) (lf 1925187)) (node (lf 1433763) (lf 6376005711) (lf 17249018049) (lf 1433763))) (node (node (lf 110512261111943) (lf 34638307680279) (lf 6510321741) (lf 3285391)) (node (lf 1310856) (lf 9371810785588751548590) (lf 1892455) (lf 139649252048936)) (node (lf 56628540153895) (lf 468418346611163204) (lf 1153052362330144944) (lf 123159530176596)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 3277077) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 16040452239) (lf 14027399313) (lf 3178801)) (node (lf 13892706439) (lf 4094124085) (lf 69825364418639) (lf 136349106503696)) (node (lf 999903581619568782) (lf 565315) (lf 15638257865) (lf 123157516910646)) (node (lf 57727649128487) (lf 1695949) (lf 1892535) (lf 139653412798566))) (node (node (lf 11074183301) (lf 11879686313) (lf 14295793812) (lf 3162439)) (node (lf 3422740499) (lf 105565801365676) (lf 17114587351) (lf 14227767331)) (node (lf 1335331) (lf 117111478853765) (lf 1941739) (lf 139650862661696)) (node (lf 1044928033423917192) (lf 5167947789) (lf 69827243532351) (lf 1044928033423917192))) (node (node (lf 891803995215036551) (lf 32988906012708) (lf 14967070875) (lf 3342687)) (node (lf 14295408773) (lf 140200686117051) (lf 1153045214564941984) (lf 100066832859176)) (node (lf 11611218085) (lf 118211393167559) (lf 17114718383) (lf 16644595832)) (node (lf 1925307) (lf 5302181903) (lf 3162371) (lf 1925307))) (node (node (lf 110512261111941) (lf 30239925518358) (lf 6241820749) (lf 3187075)) (node (lf 14698111123) (lf 35738221944865) (lf 61029808136231) (lf 13087703092)) (node (lf 88858040197222780681601030) (lf 468418346611146760) (lf 1153051262549885104) (lf 136353669906516)) (node (lf 8707709976289488437388) (lf 53331750395977) (lf 3326231) (lf 8707709976289488437388)))) (node (node (node (lf 873787397950718084) (lf 35737416622097) (lf 6107603027) (lf 3162431)) (node (lf 44533509529617) (lf 4362575925) (lf 123710025195735) (lf 12080021539)) (node (lf 4362346513) (lf 1614019) (lf 1908905) (lf 136351656640566)) (node (lf 468400752277372964) (lf 1695939) (lf 1040507) (lf 17047576702))) (node (node (lf 1543577607) (lf 11879653521) (lf 52232641372183) (lf 3162443)) (node (lf 3556941843) (lf 35738356244535) (lf 53332690051153) (lf 15033172003)) (node (lf 811043) (lf 14295801989) (lf 1639370194860736556) (lf 14228676692)) (node (lf 483373) (lf 14832738501) (lf 69827176415294) (lf 483373))) (node (node (lf 40134925950981) (lf 32988905898004) (lf 6510321755) (lf 3309923)) (node (lf 47832446984211) (lf 12953575599) (lf 13060772241828601151522) (lf 109962437656616)) (node (lf 12148121765) (lf 127007083520135) (lf 16040730801) (lf 117661166649416)) (node (lf 4094042157) (lf 14027448519) (lf 3252619) (lf 4094042157))) (node (node (lf 13490266249) (lf 4094124083) (lf 123709890928845) (lf 92368640737296)) (node (lf 4093861909) (lf 35738154827808) (lf 495453140528185382) (lf 123157382692916)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 811091) (lf 14362173526)) (node (lf 7449485359) (lf 12396644407632502292496) (lf 3260709) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fa3d1c3490881 0x107422147a58b3e 0x16ac2bd842a8f4f 0xb5c17081d88f53) (w 0xb862bd85be85af 0x1eae27e858104ed 0x9ca3d6c349088d 0x53c0e282cb02ce)) (q (w 0x17642ef85f90c1e 0x1ebe00685d70bba 0xea23d8c57d04e9 0x9d23d9c4ad0946) (w 0x107421647b5848a 0x12941ab84488f6f 0x36c19b84368f73 0xcde09580ee81b7))) (q (q (w 0xb7e16a82df03b1 0x6da3ddc12901dd 0x36421a47bd82b6 0x1f0620e84408f7f) (w 0x135a3e1c6790c81 0x4ac07447c58b96 0x1f2617681d88f8f 0x1bf43e5c5910e11)) (q (w 0x11042bd85ba8f9b 0x1f4619784328f9f 0x16fa3e9c35d0891 0x17c407147d5858a) (w 0x17c62f880e48faf 0x9ca3ecc23503b1 0x10e2101c2070406 0x8f4189432f865e)))) (q (q (q (w 0x1f7620a84dc8fb7 0x1be212dc24504b5 0x1de23efc75d01b2 0x19123f0c70901b2) (w 0x7141ca86130caa 0xf5c1ed87ce8fc7 0x4a4171831087af 0x7142f3861487b7)) (q (w 0x1f3e0c0827a8c2b 0x17da2f9c6750be5 0x7a40ec45f78bce 0x1b3c3ab801e8fcb) (w 0x1f9e0be827a8eaf 0x1fa637f81350de5 0x1fae3bd81350e55 0x56c3f6c23d0375))) (q (q (w 0x5040a181b68fdf 0x1fce20e842e8fe3 0x4623fac49f0fa5 0x12a422447f7895e) (w 0x1fee2d285be8ff3 0x10ba3fec12901cd 0x184c0e247ff8b06 0x4ac25784da8c27)) (q (w 0x114c1df83a89003 0xf9e26d84dd07ce 0x1a92401c23d0621 0x8f40dc48058b32) (w 0xdc27548078a52 0x11cc15685ae9013 0x203619a84369017 0x139a407c07b01d1))))) (q (q (q (q (w 0x47417f48118a76 0x205622d85ae9027 0xbf240bc59f0b5d 0xb141394819858a) (w 0x844106830a9037 0x207e1508816903b 0x182a410c24504ad 0xcd427548238cee)) (q (w 0x71441185ec904b 0xab412b4085810a 0x208e2be85ae8bdb 0x19aa413c4910881) (w 0x1534414c3950f86 0x20b62be87d49057 0xbfa417c4911036 0x9141394831853e))) (q (q (w 0x183c33a85dc9067 0x14ec2d64835801a 0x20e601581a0906f 0x132a41dc2bd04e5) (w 0x3ec08d483d88e6 0x20fe02c83708237 0x209a420c53b09c9 0xa441324843883a)) (q (w 0x211e0ad84e6908b 0x464089828d05dd 0x17962f385e49093 0x56c27385630375) (w 0x179e40885aa8ac7 0x167c425c53b0b55 0x1764316832a909b 0x21461ca863f109f)))) (q (q (q (w 0x20ca429c59f0b55 0x12242204855858a 0x11b4064842c90af 0x210642085aa90b3) (w 0xc8c275485b8b3e 0x217e1fd84ca90bb 0x9da430c2a105f5 0x17740064863848a)) (q (w 0x160c21645dd8bbe 0x219630a86728bbf 0x14fa433c3b50b55 0xe5431f85d90cc6) (w 0x5fe0bf81d890d3 0x98a41ac8350389 0x15f412c486b82be 0x21be122825890db))) (q (q (w 0x11ac26548718542 0x183e30781c490e7 0x16aa43ac58104e5 0xe5243bc42d0af6) (w 0xac40ec46438c86 0x21ee2bd85ae90f3 0x7bc132487d8856 0x2206191842e90ff)) (q (w 0x10aa441c57d0b7d 0x175c006488588d2 0x11b421645d98bb2 0x3442785d6910f) (w 0x213e23684c68baf 0xb32444c489098d 0xe5432086790c42 0x223620e84449117)))))) (q (q (q (q (q (w 0x8242a682c110c9 0x10d2447c5bb0b7e 0x1e02448c0bd08b6 0x160c13b4893905e) (w 0x12442634895888a 0x20de1508836912f 0x96244cc59f1015 0x69c273489b9046)) (q (w 0x22761568258834f 0xe2244fc583104d 0xcd421948a1866a 0x1b8c24886ee9147) (w 0x229e03c80aa914b 0x2ac05480710119 0xab406482589153 0x22b611382fe9157))) (q (q (w 0x193a457c05901cd 0x2623e1c3950f86 0x1fc07848b18426 0x21e615988789167) (w 0x99a45ac1ef056d 0x74415b48b782c2 0x14ec2d941d1838e 0x229e11f88a69173)) (q (w 0x72e15a81cb0575 0x135215ac4a909a9 0x11e42d742bb87be 0x1eda45ec2ad1177) (w 0x230606488bf88f2 0x230e222857f09f1 0x1e82462c4790859 0x13b2463c5af0b3e)))) (q (q (q (w 0x19e431748c98646 0x15242a587e28c5f 0x23362bf84fc9197 0x3ba467c16f09fd) (w 0x8c418848d1809a 0x235624484da91a7 0x1eca46bc59f0b75 0xb7a3d9c6f70e0a)) (q (w 0x236618783130472 0x136a46dc40509b5 0x129426d48dd8952 0x138421b48df880a) (w 0x3bc01680ea91c3 0x239606b843491c7 0x22d2473c45b0871 0x22d613382650512))) (q (q (w 0xb4c16c823903b1 0x1112474c30f0626 0x174c2b748eb919a 0x23be23c881691db) (w 0xb6016802f04c1 0x1d8e28685090ec5 0x23c604680a90101 0x23123f2c20f0fc9)) (q (w 0x36421b48f3817a 0xf261e4808c91eb 0x11222f2c5e50019 0x1841bb48f7893e) (w 0x23ee118887891f3 0xc4c18882d910f1 0x23fe1a4844491fb 0x13fa480c51b0b39))))) (q (q (q (q (w 0x58413049038692 0x241e04780aa920b 0x9ea43fc87f04cd 0x35445b4909857a) (w 0x242e1a4872e916f 0x243620a8517070d 0x243e09782df0621 0x2312402c26b1009)) (q (w 0xc421b49118192 0x245606b80f11227 0x16f248bc2db04f5 0xd7c48649198b3e) (w 0x23f447d88e886bf 0xacc11c831291f7 0x22c602888b091fb 0xd9a2acc5390ab1))) (q (q (w 0xc841b243678642 0xd8e190836286cb 0x61a1a0c31f0681 0x50c0c541878286) (w 0x6260a181888317 0x1f920b1c14102c5 0x14bc29f47e58282 0x5de09d81768a7f)) (q (w 0x5e20bdc13b02f5 0x4f412741798276 0xcb618b832c849f 0xd52195c3170655) (w 0xc641a943558632 0x153e298854e86a7 0x137a2a6c5310a99 0x4e40a744df8a66)))) (q (q (q (w 0x54609c8150829f 0xf5a1f3c31f07cd 0x14c446543d7892e 0x1ebe09c87ae9197) (w 0x322f1c5e30019 0x178400645db8bb6 0x178630581c4801b 0x712305c60d0389)) (q (w 0x186c12741c58c22 0x93e30e824e8c1b 0xe52308c63f0729 0x19141ca461b8c82) (w 0xe5632383948c3b 0x137a31fc65d09bd 0x196c26f46418cc2 0x191e32f84de8c8b))) (q (q (w 0x187a26fc65909bd 0x19dc31b461f8cee 0x178633b85e08c6f 0x137a308c6770c21) (w 0x19e42fd44df8cee 0x176e33c85da8bf7 0x186a305c6790c15 0x19e4322461b8cf2)) (q (w 0x17f633a85fc8c8b 0x18e2318c6750c61 0x19d431f46398cea 0x17fe33785fe8c7f) (w 0x3231dc66f0c75 0x19bc0e2400d8cde 0x18ce32a8632838b 0x194a326c6550c99))))))) (q (q (q (q (q (q (w 0x19542f146538caa 0x187632a861c8bc7 0x180a314c62b0c51 0x18ac30446038c56) (w 0x17ae31585ea8c13 0x7a315c753003d 0xc7c00f439f873e 0x1956356801e863f)) (q (w 0x7a32cc751003d 0xc8400f4315862a 0xe661cc801e8643 0x7a1d2c3a5003d) (w 0x1cec00f465b8dba 0x197e39f801e8cbb 0x7a330c725003d 0x1d0c00f466f8eb6))) (q (q (w 0x19de387801e8ceb 0x7a33cc74b003d 0x1bdc00f46ad8e8e 0x7e344801e8dbb) (w 0xea200ec01d0751 0x4c1d446898d62 0x6600c83a88027 0x18aa1d4c6cb0d11)) (q (w 0x4dc32a462b8d96 0x196636486588cab 0x190218ac6af0629 0x4fc3234641827e) (w 0x137e09f84de8c8f 0x18fa322c13f0c89 0x1a7432d463f827e 0x197635a865c8cb7)))) (q (q (q (w 0x198232fc6b90cbd 0x1b4c33746618d52 0x19d635e86748cdf 0x19e233bc6a50ced) (w 0x1b0435646798d8a 0x1aa635086dc8d13 0x158a00fc67d003d 0x1b41af45638a46)) (q (w 0x924123883486bf 0x97c12c814b0cfb 0x1ac628e88a08d5b 0x743ab46cb882a) (w 0x1b763cd80130032 0x147420a83390711 0x1c3e0ad82668def 0x1c962a0840f0ad9))) (q (q (w 0x1cee25084ab0031 0x10da39fc2b704c9 0x35c32d47438646 0x14a41c3474781a2) (w 0xd24380474b882a 0x1ffc12c47518df2 0x5ac0b888348ea7 0x228615e830a8eb7)) (q (w 0x67a3fdc48d0ff5 0x10c2486c13b0272 0x93413a491b876a 0x247e05e842e923b) (w 0x248616d82e30e41 0x232491c58304e9 0x5bc27e49258786 0x6400e8660924f))))) (q (q (q (q (w 0x5b413b49298026 0x4c00c866e9257 0x1a4483492d8f3e 0x24be22d842c80d3) (w 0x24c629785350b59 0x9f416781c50c49 0x24d629a85aa9267 0x112249bc24b0b09)) (q (w 0x168c2d74939896a 0x16f249ec29b1277 0x10aa49fc1fd03fe 0x185a4a0c31b062e) (w 0x1922115c22b0bc2 0x250e1fe86178c22 0x9e24a2c58109f9 0x9ca4a3c1fd03f6))) (q (q (w 0x14bc49a494983fa 0x4ec09c81a0926b 0x25360ef85b29297 0x13f24a7c2951275) (w 0xb3a4a8c045008e 0x15442ba4285850a 0x14d429885ba92a7 0x255e2d385be92ab)) (q (w 0x15442e149598582 0x145c20b857092b7 0x257e20b838292bb 0xdd24b0c2c105f5) (w 0xec18f496387e6 0x259e1fd837692cb 0x25324b4c0270341 0x904483494d83c2)))) (q (q (q (w 0x25960a08964920f 0x16f2494c7331251 0xefc241496b8b4e 0xec43d44483886e) (w 0x79c434496d875a 0x25c6339854c92df 0x25824b9c5a10b5d 0x8843094961852a)) (q (w 0x6433a49758436 0x25de3c0801d0026 0x205a168c62505a1 0x3fc22849798522) (w 0x25ee20f842a81ff 0x682416c82d04e9 0x19c42a6497d82de 0x25fe1a184488ce3))) (q (q (w 0x68a4c0c32306e5 0x644b2416982d2 0x261623984c69307 0x261e23982a70b5d) (w 0x2626249848d0c39 0x24b63cf801d1259 0x24a24c5c4b70eb1 0x132a4c6c4b1096a)) (q (w 0x8c40ec498f87f2 0x50413149918472 0x20b6162882c9327 0x10da4cac417070d) (w 0x5bc0cf499781a6 0x266e0f480a49333 0x1cf2052c08f0149 0x18cc333499d9282)))))) (q (q (q (q (q (w 0xa44cfc53f0656 0x6d24d0c42d03ce 0x5cc13949a38316 0x9da4d3c2c3134b) (w 0xf3427c49a982ea 0x19ac2a749ab87a2 0xc5c1b78738935b 0xa842d649af8632)) (q (w 0x121c1cd84809363 0x120619a88f48737 0x1784243c6630a7d 0x26d62e7859c9367) (w 0x213a4dbc3fb0991 0x23405649b98246 0x12b420084da9377 0x44c10a8098937b))) (q (q (w 0xe8425189bf822a 0x1d406a80f09383 0x271629d84e89387 0x3c24e3c5410aed) (w 0x49c07749c980e2 0xb5c18749cb80ca 0x141c37349cd91fa 0x17241ed49cf8dbe)) (q (w 0x274e2cb818893a3 0x23343d149d58426 0xaf413d8165119b 0x275e1a485070f4a) (w 0x27662a1815f09cd 0x1e8a4edc3491085 0xcd421c49dd883a 0x27860b2827a93bf)))) (q (q (q (w 0x22f21ebc3d707b9 0x122c26343dd8b3e 0x253417f49e388be 0x105426d49e5854a) (w 0x4ec09e827293cf 0x27ae2cf875893d3 0x27be26b89ed8b96 0x23ba4f8c16f04ed)) (q (w 0x11ac4a049f3854e 0x27de1f8837093eb 0xc524fcc42f0e79 0x27d439e49fb8172) (w 0x27fe122858493fb 0x167c500c31d0636 0x281641387589407 0x205a503c9f50e89))) (q (q (w 0x12444dc4a09854e 0x282e23c89409373 0x462506c5570b85 0x27ea10bc5c3042e) (w 0x283e21a89fb81ae 0x143402c87ef0db5 0xc641b783710a0a 0x282c39e4371862e)) (q (w 0x282e236899c8fdf 0x1bd2508c29f04b1 0x4b426a4a1390e2 0x1fbc22a8a0e942b) (w 0xbfc04d8084942f 0xa9c265810d13ca 0x1d3435584730246 0x1d22003c38d000e))))) (q (q (q (q (w 0x153c28080858b1e 0x1d6418e83910632 0xb0c07980068137 0x219404d438d857e) (w 0x26e3a686ab044a 0x209a1c8c15b04c1 0xbea355c31b0632 0x2196150874d8246)) (q (w 0x286609182a705f5 0x1d14391870d071a 0xaee25282ba871b 0x3a426a805913ed) (w 0xc5c18c812b0952 0xc5c18d891f0e72 0x4a4fbca0f0e7a 0x12a43dc84d50816))) (q (q (w 0x129420084d4941f 0x1d3c50783148803 0x7420582b4941f 0x27dc3a78401141e) (w 0xc6422244018256 0x1fcc39e49f78636 0x1d407480bd01ae 0x20fc0744a0f862e)) (q (w 0xc5c18c87f3017a 0x10e401880e8907f 0xfc441f873d13f6 0x20fe507873909aa) (w 0xdcc507c50d0db5 0x1104244883e9437 0x1d04095831b0632 0x100650b838d0802)))) (q (q (q (w 0xc5405c84350fdd 0x12ac2e144018802 0x4c18a483f8aaa 0x287e2028a1d803a) (w 0x2002510c74f077a 0x116c50448018b8e 0x288440087591447 0x1c8c50b838d0802)) (q (w 0x10060648a10871b 0xbc0784a17848a 0x3a402c83729443 0x289e1f28118944b) (w 0x39c02c80791435 0xdc41fd86870262 0x3aa1b8c3170632 0x27ee4fd8a1b8252))) (q (q (w 0xc5c18c850d06e5 0xf6a515c0611453 0x3b2516c5c9047a 0x282c3a24a2f80fe) (w 0x10ba505c73d026a 0x28c618b831b0192 0x28ce18e8319124d 0x1bd24f7c4a713dd)) (q (w 0x282c0754a359462 0x1cf448f838d13f6 0xe3418b831b13f6 0x27ee2078a1e871b) (w 0x170a505c4af0b85 0x53a25cc5550972 0x4d407545558bfa 0x28de093880e943f)))))))) (q (q (q (q (q (q (q (w 0x49c51cc07901cd 0x28f629186da9477 0x10da51fc2c505f5 0x10d2520c435077e) (w 0x217c34344838906 0x217e03a80710e72 0x1c442f81250d0d 0x290e11f80ac90bf)) (q (w 0xbf2522c50b1465 0x1d3c4fd4a47844e 0x29262cf87d493f7 0x28cc36d4a4b8eb2) (w 0x293e2548740949b 0x1d22528c47f0871 0x148c5264a538a22 0x14443a4870d0a0a))) (q (q (w 0x28ce5198a52949b 0x262e2448a491315 0x1d0435585c50eb1 0xf8420780188d57) (w 0x115e26b84dd08ae 0x25c146812b0231 0x11fc00c80fb095a 0x116c22a89410e7a)) (q (w 0x294e3a280150e9e 0x294c3a7812b08ad 0x167222bc7450b9a 0x115c1c64a538b9a) (w 0x295619a84e488af 0x1d62417c16f105d 0xc6c18c88270b0e 0x296611f857494af)))) (q (q (q (w 0x115c2c58a570e81 0x295e2488a4888af 0x296e12c80bd086d 0x2ac0f6828d0f91) (w 0x49c04780a70232 0xfc41fd80590d0e 0x1abc18c89af06e6 0x1f2639c83170e9e)) (q (w 0x12243e485070109 0x1ce418d83190882 0x21618d8319140a 0x214391806d0f75) (w 0x281615382fe935f 0x87c239893d000d 0x28dc08e8687140a 0x364509400781d2))) (q (q (w 0x27f400380bd1427 0xe344d7808501e6 0x1b438684570eaa 0x115c3aa838d010a) (w 0x12f417885d4800f 0xc6c48f80e8810b 0x36450d491f862e 0x297616f830a935f)) (q (w 0x280437a89af13f9 0x1d6404287230b3e 0x115c00387410b22 0x280c37a40078e1a) (w 0x27f42c88759135e 0x290422a8018810b 0x112406c87bf06c2 0x292450084890dea))))) (q (q (q (q (w 0x1d624d7c74f0b3e 0x21439189af0b22 0x216386838d13fa 0x1ac39c8a0f0f91) (w 0x91444e47c980da 0x2f406c86f5135f 0xa7c37a49fd81d2 0x9c40da82fb02b6)) (q (w 0x13e4280850502ca 0x89c36d85510e92 0x1a1c2a38a050432 0x43c09387230b86) (w 0xc744fe811d0252 0x1d643e489f70e7a 0xc642208489104e 0x115421a410f8636))) (q (q (w 0x116c08e84c6836b 0x1d044fa810e8a03 0x115c3aa838d010a 0x135a003c0070e1a) (w 0x21618d831910ae 0x1f4a087c0bd1019 0x284c39e47c98952 0xc5c05e87f310af)) (q (w 0x1b407487c90e82 0xe3400387450256 0x2f442b49fd8e1a 0x1b6a42bc0e9123e) (w 0x247e02c806b1452 0x1ce4095885790ae 0x1d54003874513fa 0x27f6386838d08ae)))) (q (q (q (w 0x247e48f813501dd 0x1ce4501c06d01dd 0xe0248fc135123e 0x279a507c40b0662) (w 0x247c3914a13894e 0x1d54003874513fa 0x1c8a003c38d08ae 0x12242e985c71496)) (q (w 0x27ea1c6c4d509ba 0x101425184578032 0x1d3c26e84d7081e 0x5843df8340923f) (w 0x103c2b084e709ca 0xe3648f838d082a 0xe322b0c0d913bd 0x13721c6c70d0256))) (q (q (w 0x27ee20a891f8256 0x1d2439c8a450db5 0x27f6287851d0a3e 0x2ea1c6c70d071a) (w 0x1fd400c4a45819e 0xb5414747b98f72 0x26441188879000e 0x2872118c6af0e9e)) (q (w 0xf141f682d58032 0x114c3a785770aea 0xe344fe84cd0462 0xc42118c5d30e1a) (w 0x84611781b30422 0x1b6c0ad87db10f2 0x106439c86871456 0x174c11884db082a)))))) (q (q (q (q (q (w 0x27f4095874f0d5e 0x47c17f42318e1a 0x10143a78456878b 0x116c23e899c88af) (w 0x115e1de8456899b 0x116c2e38a090eb1 0x11044c587408feb 0x136c244831b0632)) (q (w 0x1c8c26684570fea 0x4ac1c6870d0462 0xb563a782d48463 0x1ee21c6c0750ded) (w 0x1336036835d141e 0x1bde18b831906e5 0x3644fc47b980b2 0x28d439e47f5817a))) (q (q (w 0xb1417c498b8462 0x27e62208a4e933b 0xf8e1f083e30b85 0x4d404289ef0e81) (w 0x128c16a408593d6 0xeec09584d7095a 0xa7c12c80bd0872 0x280412280850e46)) (q (w 0x12244fc4085923e 0x26fa48fc31b0632 0x3a402583e50146 0x247c26a80a38226) (w 0xa7c12c80bd0256 0x1c04289ed0e46 0x1bd4500898b048a 0x136a042c70d0462)))) (q (q (q (w 0x12ac09584570b8e 0x11fc16a859f0eb2 0x262c500808508fa 0x21611886f50e1a) (w 0x1352118c33506fd 0x4d426d42d58256 0x115e12288aa87cb 0x2143aa8a330e19)) (q (w 0x2143aa8a3d0a0a 0x173404287550b3a 0x95a042c0850eaa 0xaf408a491f8542) (w 0x26fe0428a069317 0x1aaa4f5c45b0995 0x167404287450b16 0x2f443746ab949a))) (q (q (w 0x100c28e823093db 0x2194391423186ae 0x11042c8874090cb 0x21924f7c31b0632) (w 0x2143a282bd05c6 0x1ce4087825890cb 0x132c34383fb055a 0x219408a811d024e)) (q (w 0x1d1400389ef0912 0x1d64122845b010a 0x43e3868a010b3e 0xc541b888570e45) (w 0x1c34406833f0e72 0x1aac3aa80850e8a 0x23d40038a4501b2 0x1d14263811d06e3))))) (q (q (q (q (w 0x1f4c18a4857810a 0x1a1c1fd873901b6 0xdc408e84cb024e 0x2143a28007148a) (w 0x26a06dc8570912 0xbec17f82c304e2 0x1a1c391893d054e 0x27dc08e81270252)) (q (w 0xc640428745104e 0xc5204dc70d0636 0x12c391885f0176 0x45408980e905c6) (w 0x1d0441387590136 0x1c18d831901b6 0x122406c80850e8a 0x116c08786f510ae))) (q (q (w 0x1ac0398314800f 0x1c215873c8137 0x1e18b831b08b6 0x1cf406dc0d90e1d) (w 0x43e042874513ea 0x27d439c85610e79 0x1d1408786db0a1a 0x1c3558755010a)) (q (w 0x1f4e2c78758821f 0xfec343812706e1 0x1ce418c831706de 0x2143a280070ac2) (w 0x1586235842a86e3 0x43c4df83710e79 0xdc605e89ae821f 0x215e386810f0dea)))) (q (q (q (w 0x1cf442b800713bd 0x1e042874513ea 0xfec343812701d1 0x1ce437b836f00b2) (w 0x1d1418b8319000e 0x1f4a042c857010a 0x141c50087490b3e 0x1d54386810f0dea)) (q (w 0x1ce2042c0850d56 0x1c3a003c085000e 0x16640034085819e 0x1aae20a8388821f) (w 0x514274853b0b61 0x116c12c825f0afa 0x164c3ac470d853e 0x1c18d8319104e))) (q (q (w 0x43e3a2810f0e82 0x1b6c0368a290e71 0x43a04dc09b062a 0x1c3421947d3866e) (w 0x3ac05e842f0e7a 0xc6c08783170256 0xc5c18d87f48e1b 0x1b6c11386868feb)) (q (w 0x56c08e813305fe 0x99413380eb0522 0x43c38686f50fea 0x1cf4068809a8e1b) (w 0x3ac47180bd085e 0xc6c3868723026a 0x1f4c02c810f062e 0x43e068880c8137))))))) (q (q (q (q (q (q (w 0x1c04d858d0ea9 0x1a1a386c51d0137 0x16403080ef024e 0x141428f86db0dee) (w 0x26e38687390136 0x99a343c2dd04f5 0x4ac07546f781b2 0x209c09587448e1b)) (q (w 0x1ee4077831b0632 0x1d643a087490a0e 0x1ce42c985990b2e 0x16343aa809b066a) (w 0x3ba04dc7ef000e 0x7c40b1472380fe 0x4c00e865e8e73 0x197a3a4c7750032))) (q (q (w 0x20d23dcc0cf01aa 0x269c13b82bf0162 0x56c13147d384e6 0x8b611687d88fdf) (w 0xe241f4804f06cd 0x16541b143e986fe 0x112c1ca43638a06 0xb2c3f147d98772)) (q (w 0xec0b147f58592 0x13f41028176906b 0x32c2f2417789f2 0x11ac43e48578186) (w 0x34e06980ba90bf 0x1f62146c28d01f5 0x9642d680270bca 0x9623ecc2570b5e)))) (q (q (q (w 0xa34089467d8cfa 0x21960688436851b 0x1f424dfc2ab0b5d 0x7944d949df88fe) (w 0x26ce2d785ad0772 0x17f4070892b029d 0x17f6309860f0bc6 0xaac12b81e50b65)) (q (w 0x9dc024844493df 0xd2427e49f981c2 0x280640d86d093fb 0x27f2503c61b0fad) (w 0x23d24fec13f0276 0x1aea270c6f709c2 0x138435b841d0b32 0x167c09f813d0b0a))) (q (q (w 0x283e22d881689c3 0x138627085930da1 0x19540c0806b0f79 0x1c3c27080cf01aa) (w 0x33c06a86548f7b 0x205c22d87be943b 0x1b4447786b71453 0x28ae13282910b26)) (q (w 0x15a519c4150ae1 0x68427e80590686 0x35432a827b042a 0x4fc09c813b019e) (w 0x165c36185091456 0x1ef434d858d0d9a 0x19540c28a1c8cab 0x18e433641859456))))) (q (q (q (q (w 0x14242cb86c28cab 0x163436687bd0d36 0x106409980aa9457 0x36445f86b6946b) (w 0x21e41328a3d817a 0x1aec0c286c7026e 0x265433d41858b32 0xd0c0c286a7044e)) (q (w 0x1b0c4fe84fd0d66 0x4fc2cc85970d76 0x68402c890d09c2 0x1a6c51581390276) (w 0x4ec40d41858f7a 0x287407544e1827a 0x19ee19b806b0256 0x89c33985eb00c5))) (q (q (w 0xd3c0d0890d0a9e 0x14244fe84fb09fa 0x4e400580050276 0xdba002c1c1027e) (w 0x12242e1400b876a 0xf041a041c18a8e 0x1b0c4fe86b28bd7 0x144628285110a42)) (q (w 0x2802290c1350621 0x1a8c09e813b0b0e 0x1640d047bd830a 0x162c28886ba921b) (w 0x167c24885ba8a23 0x1ef44da86a6932b 0xfec41e45118a22 0x26d623587b68f7b)))) (q (q (q (w 0x27f605e80d90d6e 0x1b442c780050d85 0x1a8c28886cd09c2 0x1c3c34d4a01830a) (w 0x1afa4fec9fd1402 0x1b0a33dc9fd0cf6 0x1425785c712b6 0x13844f486d1057a)) (q (w 0x1444366867b0d36 0x27f435f81850d46 0x19ee28484fa800b 0x1a8c27085910da1) (w 0x1600286bb030a 0x3aa0c2ca1d0e1d 0x143538129147a 0xd8a270c5950d76))) (q (q (w 0x2972351c50307be 0xac43f746d18252 0x6ec035818493d3 0x56c4f4822d0a3e) (w 0x1435386c7026e 0x1a9c51e87fc826f 0x1640764005800a 0x138436185091296)) (q (w 0x22220c2c5110d9a 0x3bc22486bf023a 0x10c41b686b3099a 0x36450e86b708f2) (w 0x1435d8185017a 0x252c27e80590686 0x142409f86c70276 0x138436181370d36)))))) (q (q (q (q (q (w 0x234a002c5110d9a 0x273447e887905ae 0x4ee414854e826f 0x17b209fc06b01cd) (w 0x4f4002869f0272 0x4e619a83e8800b 0x4f6099841909b5 0x18fa0c2c31d0c8d)) (q (w 0xc7432043e9863a 0x137e18e84de899b 0x1ee218ec31d0c89 0x172409b44e181b2) (w 0x144623a896c826f 0x17b622e84690729 0x273a31fc01d1305 0x13342c246418ec6))) (q (q (w 0x37c13785e50c8b 0x110c3d2834b0692 0x1413580070882 0x1074215841d0652) (w 0x175e00285d68c8f 0x9ca34dc64d0ccd 0x13ea34fc27d04fe 0x1a9e0ff81fd10ea)) (q (w 0x4f2359c34909f1 0x6040db46b7894e 0x3c06e46bb80d6 0x193c24d40dd802a) (w 0x118c21546bf8c36 0x142f285d7072a 0x37c12682768d87 0x11d4433842a8d8f)))) (q (q (q (w 0x1f041e783748d9b 0x7740a847b9868a 0x222611183fe90eb 0x2722469c5f902a1) (w 0x33c075494b81aa 0x260e09a80f092db 0x7a4e4c473102d 0x1a5400c8013003a)) (q (w 0x273e15285ae939b 0x9d4139804501c9 0x2806027844893fb 0x28762d284950b75) (w 0xd4a3d8c7b10b79 0x24bc26a4a2b8c7a 0x125424b87e2925f 0xebc2634a3d800a))) (q (q (w 0x144474a458992 0x232e00288ca911f 0x1d6a356c0050d59 0x142ec475b800a) (w 0x36002800c8bb3 0x17922edc0050bb5 0x142ee45e5800a 0x178e00285e28bbb)) (q (w 0x1852309c0050c25 0x143074615800a 0x178600285e08c1f 0x712305c0050c15) (w 0x143f141c5800a 0x25d600289748fc7 0x24ca115c0050455 0x143e94933800a))))) (q (q (q (q (w 0x1fd600287f48fa7 0x1f6233ec0050cf9 0x144d947d9800a 0x215e00288569367) (w 0x184a002c0050bf9 0xd3427e45fd8bc6 0x15342ee866c9497 0x1e8c41383d50696)) (q (w 0x293e11287e2949b 0x15c252ec5590ae1 0x17a252fc1f303d2 0x178c30045e98bb2) (w 0x643444a61829e 0x298e3c5801d0026 0x25d2532c5e50729 0x299e17d82ff057e))) (q (q (w 0x1372534c1231309 0x50c0bf4a6b826a 0x29b650080e882ff 0x29be2ca83650891) (w 0x95c12c802714c1 0x167c12c870894c3 0x1102538c5af0afa 0x1f5a539c497068a)) (q (w 0x71416847d78bb6 0x123c245864285a3 0x29de0ff854c94eb 0x11e453cc0c91135) (w 0x29f61928a6494f7 0x22fc21580c70182 0x29fe1a58345083a 0xd04018803901e1)))) (q (q (q (w 0x2a0e11e86ea9503 0x14dc29c84150ad9 0x2a1e2cb871c950b 0x2a2629b851314a9) (w 0x1c74545c37101d5 0x96a546c30305b6 0x644547c0e7017a 0x139a548c0591066)) (q (w 0x3640754a938a2a 0x2a265448766952b 0x2a3438283031529 0x190c31c8352952f) (w 0x2a6e20e88f29533 0xc042ca82650f02 0x2a5c3ba8a8d0e0a 0x2a761f48642952f))) (q (q (w 0x241254fc2e30f3d 0x1840d2490581aa 0x36454d87749543 0x13d627a82729547) (w 0x191a552c16f04e5 0x3aa323c59f0922 0x2402553c3031546 0x5bc0d14aa9860a)) (q (w 0x1c7437586411557 0x1642cc806d00d6 0x25dc4b6862b01de 0x2414554879b154e) (w 0xe9c1d1839d0432 0x2a5c3c983010606 0xc0e1228aa48603 0xc061808a8d0e09))))))))) (q (q (q (q (q (q (q (q (w 0x2a0a482c34109d1 0x14dc52a4a838a12 0x2402546c76714ab 0x2a843b34a978b9e) (w 0xe8c12089cd0432 0x139c0a2839d074e 0x4844394aa18a6e 0xe741d18a6310e7)) (q (w 0x2a1452a8775074e 0x14e42b683f11542 0x9044e686eb0a6e 0x2a161ce83a70746) (w 0x6941bb81451191 0x4842654aa18a6e 0x1841fd8aa0954b 0x2a9e13d871c9543))) (q (q (w 0x1840d1816502de 0x864542851d0ece 0x9044e686eb0602 0x2a0c1ce83a70746) (w 0x1d9a180ca970f36 0x992542c3351542 0x1dd42358431017a 0x139c1918835150a)) (q (w 0x159c1848a6309ca 0x73410c83010ba6 0x9044e686eb0a6e 0x2a0c1ce83a70746) (w 0x282a180ca970f36 0x34431543098a72 0x260e06b8982939b 0x2952180c23d0601)))) (q (q (q (w 0x2a163ba8a838a4a 0x1e4a515c5e51455 0xd02550c3010a1e 0xe7413084ed0072) (w 0x20d42724aa98a6e 0x14dc0e6883589ce 0x2a865508251047a 0x1e4a556c0df0885)) (q (w 0x3543154aaf8b2e 0x14c08d4ab1819e 0x14408d4ab3802a 0x33c07d411b802a) (w 0x2ade06880ea956b 0x9943cf82911451 0x2a8438280d90b1e 0x23ba514c3010f26))) (q (q (w 0x2a6c1324ab98522 0x16543cf87811572 0x1e4c55087050b1e 0xc0651487750602) (w 0xbe2514c0d101d9 0x2aee1628aa1854e 0x1ccc10c85970e3a 0x10642b685c70f3e)) (q (w 0xc0412185390a6e 0x28122b6c1d3039a 0x8642b6878b0246 0x15b628783010e66) (w 0xbf2423c537108d 0x220c1394abd8246 0x2afe423856c9107 0x1ccc10c829f05f1))))) (q (q (q (q (w 0x163c3cf4ac18602 0x1c12562c2c51587 0x1ccc5628abf1582 0x2a1c2b685150602) (w 0x273606b89cc8adb 0x1a52543c07f066d 0xb1417e823f023e 0x2afe18087330432)) (q (w 0xbf2560c23f0d29 0xc043998219023e 0x2afc38e89091582 0x139c0a2891e958f) (w 0x1c744238705048a 0x14dc563879f0b26 0x1dd2563c3010e66 0x10fc13c4ac994f6))) (q (q (w 0x2b362c8879e9597 0x141c5464acf858a 0x2b4624b87d8951b 0x734569c2b704c5) (w 0x1ec1c34ad583ae 0x162c449878a95af 0xc04399859d0b9a 0x1bac2b6879302de)) (q (w 0x224c2c6871c9127 0x52c12b4893958e 0xaf45534ad98542 0x1ccc3d28a49154f) (w 0x288c26a4adb8602 0x106456d848915bb 0xc041218733024e 0x2b1c3c581d3039a)))) (q (q (q (w 0x5bc4a2881a95b7 0x29544dc877495bf 0x1e04180873315b6 0x2b862cc871c94ab) (w 0x1e4c375850915be 0x1ccc449879b0ada 0x295652a8301158e 0x105c52a834315ad)) (q (w 0x2b1c0e981cd0486 0x176c2f84a558602 0x17402f824d15af 0xb1455582791036) (w 0x10ec2cc871d02de 0x142452a87670e9e 0x2b1c2b687930dd6 0xc0439988930f36))) (q (q (w 0x2a9c1704ae38432 0x12441a487a315be 0x29543b38ae30f02 0x224c3cd850915b6) (w 0x15b43c983010e66 0x1e7a449cac70dd6 0x2a9e4498a558b26 0x17c256dc53709cd)) (q (w 0x93427e85db0692 0xaf413c82730b02 0x1c742b687930e9e 0x23361a488cc8be3) (w 0x5bc0cf814515b5 0x142410c8aa70e3a 0x2b1c2b687930dd6 0x18e2f48062954f)))))) (q (q (q (q (q (w 0x17a61a880e111d5 0x1e7c55385870f35 0x17c2f848939126 0x1c740b78aab00ba) (w 0x15b43c9821905d6 0x17c60b788cc85d7 0x164c24487810e3a 0x23ae29c85c30b22)) (q (w 0x14142b6879305d6 0x14743b342eb9126 0xbae44982eb154f 0x224c17585250dd5) (w 0xa7c37b8704958f 0x1f04138877505f2 0x1c741a488cd088e 0x16442c984890f02))) (q (q (w 0x1e4c10c85390b86 0x1f0618087330ada 0xaf417e81251581 0x86456387670f82) (w 0x6c428283010e66 0x159c44982eb0dd6 0x118c2d541b19126 0x159c44942eb8b42)) (q (w 0x2b0628f88928f83 0x2b1e29c82bd1415 0x25160b7894504e5 0x2b1c2b687930e3a) (w 0x16443c083490b26 0x14743b3856d0f26 0x224c2828ac10dd6 0x6c60d8878b0f82)))) (q (q (q (w 0x1f060d88abf0f3d 0xa44382814504c5 0x8644ce8303033e 0x1e7c16288930a0a) (w 0x5bc18087330362 0x15b43c987c10dd6 0x2afe24488828f83 0x1eda3e0c7c115c1)) (q (w 0x2f406c8775020e 0xbf417c829104ca 0x1e0418087330432 0x2b6e13d82bd0f82) (w 0x864150890905f1 0xc043998adb0e0a 0x2b7c56588829213 0x1bac565c16f058a))) (q (q (w 0x1414484871d1582 0x1ccc2b687931126 0x1e040d8879f0602 0x6ac0c441b18f82) (w 0x6b40d341ab809a 0xe020d3c1b10a6e 0x185433941ad866a 0x224e0a282568f83)) (q (w 0x7340c489cb0485 0x15b40d881d3034e 0x48c26341a78602 0x90e2cf85ac8363) (w 0x14dc29c81a70add 0x1c722b6c5cf0603 0x15b4399858d1492 0x1e7c2c587810922))))) (q (q (q (q (w 0x36439f456d8b0e 0x1e2a39fc1d7039a 0xc06180856d0b9a 0xc322b6c41d0855) (w 0x69c0eb81cd0572 0x1e8c2bf86b2839b 0xc0628d83009213 0xd92560c4910989)) (q (w 0x16643c04adb80a6 0x2b8e42386ea95c3 0x27224ebc49113ad 0x232c2dd4ae58522) (w 0x2b9e2cf84bf08be 0x9ca574c24704ad 0x15242dd4aeb8496 0x17843314aed8926))) (q (q (w 0x78429f893f15df 0x205c2d682ff0772 0x2bc64b0859f0a5a 0xffa579c75b09f9) (w 0x14742b846178c2e 0x2bde2ed861895eb 0x177257cc2c112d5 0xc2257dc60f02da)) (q (w 0x16aa184c5cb05c6 0x16b257ec5a10896 0x9ea57fc5a30532 0x56c2764b018306) (w 0x29562488a549607 0x2c0a234c4690995 0xaf417d4b038646 0xf3c1e9836e960b)))) (q (q (q (w 0xb1c1608612960f 0x280c55880ea9613 0xbea585c3490ece 0x1102586c695023e) (w 0x13f427f857f0b72 0x165c0b287931616 0x622585c2bd04f6 0x46c4588ab11476)) (q (w 0x74c13d81190b2e 0x46e1d383a303ae 0x6942d682210a7d 0x184402c82910cc6) (w 0x2a6c36680e704ca 0x1bac3a7852d083a 0x22c439f87749163 0x4ac3998ad5028a))) (q (q (w 0x1cfc0ad8ad48e7f 0x1e9424a84970b3e 0x1cfe570812b1616 0x68c07080230bb9) (w 0x81413c86c7033e 0x186c335854d14ee 0x22c63a7852d0c86 0x15c256ac41d0d99)) (q (w 0x12c04c84190a1e 0x74c29c80d901d2 0x21240d385370746 0x2b543ba812b03a6) (w 0x16d456587931162 0x167c2de83d90912 0x1c741628a49092a 0x262025c7330e7e))))))) (q (q (q (q (q (q (w 0x74c51d80e700d6 0x212408a8ab50746 0x74c0eb82ef074e 0x4ac02586eb0133) (w 0x1c7452484890b6a 0x1e4a025c7330e7e 0xd0c56f8ab58b2a 0x4ac04c84490dd6)) (q (w 0x1c7452484890b6a 0x12c3c087330e7e 0x12c5518a1e8097 0x238c500862a8e7f) (w 0x1e044b684a901de 0x12e02581350e7e 0x68c0a581470eb5 0x1cfe3a7852d034a))) (q (q (w 0x2aba564c0d11591 0x1cfe17c82c10e7e 0x12243d282f515e1 0x89c34a841909aa) (w 0x2b2407480590e7e 0x205c22d862b015e 0x12c382812b0542 0x51c356473f8dd6)) (q (w 0x1d3c29686ad84be 0xbe4163810515e3 0x10e2585c03d05fe 0x24fc5784b0f8062) (w 0x1cfc05e803d1616 0x167c37588e301d6 0x1c14150812b102e 0x1cfe3c587330096)))) (q (q (q (w 0x1ac564cac90c55 0x1cfc07788e301d6 0x1c1439982a10256 0xbea39fc78b0096) (w 0xb144378af1820a 0xa8440b873f0e3a 0x1e2c02587050e66 0xb6c2e981cc8e7f)) (q (w 0x234456441cd8096 0x234613d88e301d6 0x21bc564c0bd1435 0x73438e804b0e0a) (w 0x1cfc0258705055a 0x1ac558404b8f16 0x25120e6c0eb01de 0x2b1c2c787930692))) (q (q (w 0x1d9c37585c70e3a 0x1cc042862a8e7f 0x2aac3c9462b80d6 0x1ec34a858f044e) (w 0x1c7439980590e7e 0x164c55187c70dd6 0x1cfe3c5804b0f3e 0x4ac39f862b01e1)) (q (w 0xf6a315c78b1546 0x1e2c0d3862b0b96 0x2c32315c04b0f3e 0x171c2b98419158e) (w 0x14dc29c87330542 0x12c3cf878b034e 0x1e2c184862b0e0a 0x1e02184c04b0f3e))))) (q (q (q (q (w 0x1e7c184862b8b22 0x1434571404b8096 0xc2628283010f36 0x69c29b85391465) (w 0x1d9c02585050f16 0x1d9a39fc04b0612 0x14dc29c85071466 0x1e2c180879b034e)) (q (w 0x2b42519c04b0a0a 0x9d43d2804501be 0xb142cf82a110aa 0x1c74122874f0a5a) (w 0x1c1451987930b2e 0x14e4476473f8e7e 0x14143c581a70a6e 0x16543c0404b8096))) (q (q (w 0x1ccc51987930e7e 0x28cc3c98ac30096 0x132409286948097 0x1cfe02583f1082e) (w 0x14dc29c878b95ea 0x23b60258491034e 0x28ce17087a3155d 0x12ec08d8aaf857a)) (q (w 0x10ec1d383a3097a 0x2b0e025879f0922 0x1324563c3fb0d29 0x1d9c561811d024e) (w 0x12c3cf849111da 0x22c40918a449587 0x17043fd882707aa 0x1c7456582c505c2)))) (q (q (q (w 0x12c3cf84911586 0x2b944504ac38dd6 0x2b4602581a70f4a 0x124456187330252) (w 0x15c2561c04b0f3e 0x1e2c3b34ae38e7e 0x46c15e82e10f46 0x1e4c0d385370a72)) (q (w 0x12f425d84910b2e 0x1e7c21d83a70746 0x14a43b3411b8096 0x1a541f883fb0ae2) (w 0x46c08e81270992 0x12440d385370a72 0x46e561804b0f3e 0x291417e8a4f0d29))) (q (q (w 0x209c08e812707aa 0x17043fd8099040a 0x1c74162888305c2 0x14b417889590236) (w 0xe8c25e84bb0e9e 0x1e7c248843b074e 0x213a04ccac30096 0x1244568811b823a)) (q (w 0x1ccc06d87750096 0x2663cf8ac30132 0x223a25dc1230095 0x1f8c2d284230f46) (w 0xfcc14f82ff0442 0xb1c25d84c9148a 0x12444ac874f0a5a 0x1bac47687670096)))))) (q (q (q (q (q (w 0x1e2e3cf80990e0a 0x1e2c02584911465 0x1e2e3cf88ed0ece 0x1a54447c2271061) (w 0xdda519c11d024e 0x22c452683f7064e 0x209c47683d50ece 0xb842e087fb1522)) (q (w 0x215416280df02ce 0x1e2c38e8acb105a 0x12443a786eb1466 0x264382804b0f3e) (w 0x22c62bc84fa8f17 0x14dc29c852915c5 0x23343c948ed834e 0x2abc13d8b0102ca))) (q (q (w 0x12c24888ed0ece 0xa740a682569467 0x5e4302860b0bb6 0x1704413820509ee) (w 0xb1406f80e105c2 0x14b4122882d10aa 0x12c24889590e9e 0x20b4519871c905b)) (q (w 0x1c143cf878b031a 0x1444e9478b8132 0x74c16d811904f6 0x5bc36349d38252) (w 0x2342519c793000a 0xb6c0d3830b0522 0x167c4d948d18252 0xb2c185829104ae)))) (q (q (q (w 0x69c29682bd0592 0x234438e87a5048a 0x12c3cf84910252 0x1e2c39980990e0a) (w 0x12a3c5c5930133 0x7942fe48d194d2 0x2aac0cf85b30046 0x1d3c29682f50982)) (q (w 0x5bc16182bf0096 0x16ca2fecac50f26 0x187423784cb0762 0x17a436385fd14ce) (w 0x122c562879302de 0x1d3c29688d1091e 0x17f6025878b0e3a 0x17f4468c74d0095))) (q (q (w 0x14e44ae45fd8dd6 0x17f24aec1a70a6e 0xfec3b345fd854e 0x26ce02584c911da) (w 0x1f8a4c7c46f131d 0xbec0fe8225057e 0x1c743a7852d05fe 0xb0c17e4a4d8f16)) (q (w 0xa541528615043e 0x122c4c78395149a 0x28ec34a89b3091e 0x1ccc2fe8aa30976) (w 0x1c74025874f0a5a 0x274210fc7050f16 0x26410f85fd834e 0x26ce07085dc843f))))) (q (q (q (q (w 0x15bc3c988eb154d 0x14e417185c90b1e 0x26437581a70a6e 0xb0c5628a3291d7) (w 0x28ce3a7852d057e 0x28cc17c818f1065 0x91412b814b028e 0x1bac47587330542)) (q (w 0x23ae10f878b0e3a 0x18640ee81250451 0x9c42ed82f905f6 0x23340ba87ad01be) (w 0x1d9c2c78793134e 0x96412b802711da 0x1c7412280990e9e 0x23ac0c6821f0f16))) (q (q (w 0x186610f829f0096 0x26430c85fd0e65 0x18662aa860e8bfb 0x5d42f448ed8a5a) (w 0x27bc26082fe82eb 0xafc16188ed03ba 0x8a2260c04b048a 0x49407080df15ee)) (q (w 0x20cc13a81fb03ba 0x9c26082f905f6 0x9143a7825904ae 0x63410f878b0e3a) (w 0x12c39985fd11d6 0x87e10f8733053e 0x8a6100820909f5 0x87c17185c90b85)))) (q (q (q (w 0x14e404c85fd0912 0x22ba10fcae10133 0x11841ca44c1817a 0x17f60b88a4a88c3) (w 0x23423c5c51f0375 0x1c7404c8781159e 0x95a457c733043e 0x63e17c8833031e)) (q (w 0x23464fe800d0be9 0x95c02280b1004e 0x91443787b51066 0x23b6090804a91d7) (w 0x116c3df846b0ee9 0x12c4768a33898e 0xc2c5728acc91db 0x69c47686950262))) (q (q (w 0x23b604c87810096 0x12c40781210d29 0x1644c04a4b823a 0x8ac2608aaa9303) (w 0x1e7c3c982c90596 0x1bac29685910b2a 0x130604c8781023a 0xfec03088c906ed)) (q (w 0x14dc52587670982 0x130605e86eb0096 0x17243cf82c915cd 0x15c428785730f26) (w 0x69c3a785370a72 0x132452283f10096 0xbc402584c1098e 0x21bc12b8145028e)))))))) (q (q (q (q (q (q (q (w 0x1c744768705048a 0x1bac45782bd043e 0x1dd4581885e8983 0x1304025853701b6) (w 0x15ce08e80ea8a5b 0x4c451c48c9817a 0x28bc3b383fb0d2a 0x2f402588c90992)) (q (w 0x130410f871d10de 0x13062968705115e 0x1e7a296c8ed115d 0x130445782dd0f4a) (w 0x5bc55a452d8a5a 0x232604c8781115f 0x15f4522c46b0b5d 0x1304464804b04e6))) (q (q (w 0x3aa296c52d0e3a 0x12c06c87bf0a02 0x140429687748a03 0x46c02545018dd6) (w 0x140406d8775039a 0x14b610f871c8a03 0x1d3c2cc88eb0e39 0x1c1426080990f02)) (q (w 0x12ec42744c18a02 0x12ee02580d90eea 0x1a52280c84f0095 0x12c08e8125101e) (w 0x1c1425d804b1466 0x1c7446486ea91d7 0x28ce04c87810b32 0x68c02e805f15ad)))) (q (q (q (w 0x9cc126850105ee 0x13043a78a3304f2 0x166438e8acf0dd6 0x6c2280c0990f02) (w 0x14043ba87bf08b6 0x1c1402588eb0ece 0xa4425d83908363 0x6c638281b10982)) (q (w 0x1ccc0d8829f0981 0xaf43d28a9e8363 0x1c120d8c1b111da 0x6c626081b1055a) (w 0x1e4a25dc51d1049 0xd0c1ad858109fa 0x1e04457844904e6 0x13060d884890132))) (q (q (w 0x12a280c8c90341 0x87c38e8acf1432 0x22be39980990f02 0x2326200858310b1) (w 0x4740988ac70995 0x26431548eb8096 0x2ae4094830a8c57 0x18ae0d3862b0f3e)) (q (w 0x2342476cab104c9 0x10c42c184210652 0x11b404c874f085a 0x164280474f8096) (w 0xf43a780bd01ce 0x109c554814511da 0xaf4260876711d6 0x11b410f871d0c56))))) (q (q (q (q (w 0x2ae4566421f8096 0x1bac04c8781043e 0x12244e9421f915e 0x130422b871c8983) (w 0x6c4457821f0e0a 0x27344068364843f 0x75c0e982ef1566 0x12242cc83a70746)) (q (w 0x13060d880990f02 0x10dc074837b06c9 0x130409483a314da 0x1dd42c884490b2a) (w 0x2643c08489043e 0x14c08945018362 0x140406889cd01f6 0x16442ca84c10252))) (q (q (w 0x75c10f87750892 0x122404c8781074e 0x4a40e6821f8362 0x115c38241cd915e) (w 0xd920e6c52d039a 0xbba260c3a31506 0x13040358ab30f76 0x166422485910b2a)) (q (w 0x74c10f81cd0eea 0x2643c083a703ae 0x1c7204cc1b10912 0xbf439f8a55158a) (w 0x1a543c08125044e 0x1d9c2b8895d0b2a 0x1bac284850d0f26 0x14140d385370a72)))) (q (q (q (w 0x12c180879b0132 0x211c46487048363 0x6c402580990a0a 0x73606585dc8363) (w 0x17243cf846b1581 0x14e42b8856f07e2 0x26428281a70a6e 0x6c439987810096)) (q (w 0x1e6c2848ab483a7 0x1eea0ebc0990602 0x75c375821f80fe 0x1c141568a7883af) (w 0x11b40eb87670612 0x2640d8873303a6 0x143454441b18096 0x6c43ba8a8d0f26))) (q (q (w 0x26428283010f36 0x1bac0d88a8483a7 0x20b43cf41d783a6 0x1d9c18487050b1e) (w 0x74c2cb871d03ae 0x6c43ba8a8d0f26 0x1e6c3c080990a0a 0x1e454743098602)) (q (w 0x139c20d81450262 0x36c38281d70ae2 0xe7429c83090e66 0x12f40d385370746) (w 0x1bac2cb871d0096 0x1dd4546879303a6 0x1414180879b0362 0x2a343c985950132)))))) (q (q (q (q (q (w 0x26428281b10eea 0x68a025c3010f36 0x2661a980430092 0xbe206dc02b0349) (w 0x11120d3c2fd0206 0xd4422241b187a6 0xcac225897a83a7 0x16120ebc635072a)) (q (w 0xf5446b4301889a 0xe7624b84410613 0x2c2424b8a7712d5 0x118c4b943a38c1e) (w 0x6940fd817a874f 0x1240d0444d8342 0x14062d185ac8983 0x5440d181bd02f5))) (q (q (w 0x132a226c44d10ea 0xb142de452d875a 0x1814300844c8a6f 0x28aa29cc5db0bc6) (w 0x14c40b68395064a 0xb1456587b104f2 0x11141e989f7092a 0x21d40d0462b883a)) (q (w 0x28ac300816f1556 0x21d40d146958bc6 0xdb42eb46eb8342 0x164c3844705804a) (w 0x165c2c987968e3b 0x14d44d887308e67 0xa7c12f473f8a5e 0x93e2f1824e8e9f)))) (q (q (q (w 0x125c2cf8ad50729 0x8244454767892a 0x1e062c9878e8eeb 0x10541bf47938e2e) (w 0x27ea3cfc5170f37 0x1824226482d8b8e 0x211e26f84cd0bf2 0x1402445c151033d)) (q (w 0xd145324501852a 0xc07148af8652 0x26c2f688510bee 0x36a001c45d0766) (w 0x11dc53240db804a 0x25a222ec0c708ca 0x31c3eb44658042 0x8401381a48bdb))) (q (q (w 0x2c404d85ec9193 0x1e9c20e8441008e 0x14d429985848bdb 0x23b6192839491d7) (w 0x97a10ec21d0c1d 0x6924aec147053a 0x26c3eb496983c2 0x14e6014853892d7)) (q (w 0xdfe20a851d06fd 0x25ce02380cb0fad 0x1eba4abc2c912ad 0x3aa3d7c245028e) (w 0x9f42df49cd817a 0x118c32149d38b4e 0x88c10e49f788ea 0x88e14c8ae8843b))))) (q (q (q (q (w 0x14e24fdca350d01 0x25ca29cc34906da 0xbea4b9c09b0162 0x2c44b542938526) (w 0x17b62f688be9467 0xd241ca860902f5 0x614180417b868a 0x10b421783b3115e)) (q (w 0xd2420e824511d6 0x10bc1d985d68603 0x52c12d4a4b885a 0xc045254a4d8196) (w 0xc0652685e3083a 0x16ca476c8ed0855 0x1b0c2158a4b876a 0xc024fbc5dd13ee))) (q (q (w 0x38406f809b0192 0x293e2d08a7e8603 0x1a7c13982830219 0x18c04e821d0496) (w 0xedc515869502de 0x177421485d70716 0x168407f409d8136 0x3fe23c841d074e)) (q (w 0x27dc0b782af1115 0x175c04e838b0132 0x10ac49a80ff14fe 0x110418088bf08f2) (w 0x18042f2863d083a 0x38404d80df0bc6 0x16aa04ec5ed0f4e 0x31c04e421d8afa)))) (q (q (q (w 0xdd4195409d917e 0xc941a588ae8507 0xede02184c08603 0x1114022803f0341) (w 0xcc39c43b7876e 0x17b602c81a28983 0x18f60a382a904bd 0x9d40b785b70c89)) (q (w 0x25d40b445b784ee 0x214430e87e300ba 0x198c10d85e082d3 0xfc022853f0346) (w 0x5a60b483d3088a 0x16cc322c3b50a7d 0x16cc1da81688d2b 0x5a620e894f074e))) (q (q (w 0x17d41e980e30889 0x107442b800d072a 0x17d606180cb0136 0x1ce61a5805d06e5) (w 0x111447f836d0899 0xcac3198600889b 0xfc02283750dd6 0x41e983cf088a)) (q (w 0x1bac02284449117 0x2144300834b00ba 0x6000888b0c3a 0x1132457c05113a9) (w 0x113605886010c0e 0x10743eb85390889 0x175c29cc0290136 0x187422685388c0f))))))) (q (q (q (q (q (q (w 0x107401483250002 0xa404d88510136 0x99c0a283b6889b 0x70c47580b3049e) (w 0x11720e1c0bd0136 0x164c39b424f8182 0x1f5e28784e488bb 0x68248ec0df1239)) (q (w 0x1b1c2f2802b004a 0x27de2c7870093ab 0x10c3754a2b8e12 0x1112532c16d14ab) (w 0x176c070816d14aa 0x5bc1a94a558bf6 0x18b453289d50c6e 0xe4c0eb832b0c06))) (q (q (w 0x20ec2e141d7871e 0x233c27e85470b02 0x5b42f2463782de 0xb1448e862b04f2) (w 0xe8c29a85bc8c57 0x69c10d822114ee 0x18ac07085dd0bc6 0x10740148a550cd6)) (q (w 0xb1448e84970136 0x42c57843a39596 0xb5e02582d68217 0xf9a0ecc04b03b1) (w 0x12c16f43e78096 0x18ae025887885bf 0x23ea41dc04b11b1 0x12c3f248798096)))) (q (q (q (w 0x236602588e88fcb 0x4a474c04b121d 0x12c00c40138096 0x76025801c8033) (w 0x264239dc04b0e75 0x12c09b48fb8096 0x8b6025822c826f 0x18fa368c04b0da1)) (q (w 0x12c0bf463f8096 0x5fe14285848097 0x153c2c0820904e5 0xa160b788cf09fa) (w 0x1794091852d0729 0x2472296c0290136 0x17940b380b302fe 0x5fe314802913aa))) (q (q (w 0xe5453a83e90002 0xfa62458491091e 0xed42d981030995 0xfa42148629875a) (w 0x26c460809d083a 0x11321f4c429126a 0x230449a83e90c52 0x10a404e848b091e)) (q (w 0x243e0f2815087d3 0xfa620e83e90ac1 0x137c2c2827f0c19 0xe9c48785f90bfe) (w 0x24d4226844f15fa 0xedc00480290852 0x107404e88c11116 0x16141b6884684ff))))) (q (q (q (q (w 0x14e405880b3088a 0xdb601488c1083a 0x2cc31684df0b09 0x113c1b686c30656) (w 0x230404e841d089a 0x2ce13f80290136 0x6c20e1c1c30e05 0x27413f80b31466)) (q (w 0x107446080290386 0x6c601f86ea8167 0x21d404c8445008a 0xd4c2224099876e) (w 0x17ec31d80991466 0x214c24d864f0ca2 0xe2c1c78325076a 0x230404e841d0166))) (q (q (w 0x1b12059c0290852 0x2ca13fc6d30b1e 0x11e421540b387d2 0x2ce20e80b306db) (w 0x4222834b03ad 0x230404e841d01c2 0x163c39743b78136 0x14fa29cc73709bf)) (q (w 0x16ac1d385ff83ce 0x19a41ca809d089e 0xede04d83b70bca 0x1ee402c87fd0a71) (w 0xedc24b888b0bae 0x26c460841d0182 0x10a405980bd013a 0xede21489350052)))) (q (q (q (w 0xc7431d809902fd 0x193c32886570bf6 0xed442980290936 0xedc1c5838f064a) (w 0x26c460809d083a 0x26621480b307d2 0x16c2059c58f0f0d 0x14bc29a8703108a)) (q (w 0x107404c836c82ff 0xc762d189368133 0x15e42d585ff0b5d 0x179447f866312a2) (w 0x18a41ca88510c22 0x122c247809b0182 0x1584014846b013a 0x8640cf43b7883a))) (q (q (w 0xfa6130830b028a 0x2304235817f076d 0x1c2a1dbc099017a 0xa441d3444f88ba) (w 0xfa6094892107d2 0x1afc1f481710c0d 0x2f404d88c1013a 0x11e421580c70182)) (q (w 0x6c422243e9883a 0x17ec2ed835102e2 0x126c1c783e88363 0x31c0d8864f013a) (w 0x1074460809b0182 0x222c51984448363 0x113a1f4c38b07a6 0xfa41db80990362)))))) (q (q (q (q (q (w 0x230406384790856 0x1bc20d8c41d013a 0x6c646081b10e3a 0x125c2cf8ad50899) (w 0x11e421581b1092a 0x6c6460809d083a 0xa121f4c5d310f1 0x126a142c8cf07b2)) (q (w 0xa141e9834903ae 0x2954335864f076e 0x10ac04e85e50ece 0x230404d846508f2) (w 0x2640b786c70bd2 0x5fa04cc41d0362 0x2f4460809908f2 0x27840d04099917e))) (q (q (w 0x6c600986a882ff 0xb6c13d88af0231 0xa1609184ca83af 0xa9c29689e502d1) (w 0x123c04d80c10246 0x11ac49a809d0916 0x10742b080290132 0xed4000860682d3)) (q (w 0x70c21583a70b66 0x3040638479054e 0x26c460809d083a 0x9c40cf40018132) (w 0x17e44ba890f034e 0xf4c2ec85e3088a 0x193c2be849b13f2 0x29541d385af0b66)))) (q (q (q (w 0x31c23c893d054e 0x230404e841d0182 0x40b480990136 0x69e23c893482d3) (w 0xe8c1b6416982d2 0x27420e81690002 0x184a000c0991182 0x445f40998586)) (q (w 0x27606786608003 0x27e20b4c62b061d 0x14a435541c3848a 0x147c27543a380fe) (w 0x5f431543b782b6 0x7400c81b0889b 0xc4c11a82d688bb 0x150c2734235861e))) (q (q (w 0x14b609481368937 0x1b5229cc0010d3a 0x1bbc21685390192 0x298229cc001083a) (w 0x1ac0c5456193de 0x17a651685388b63 0x147c0ab854309d1 0x1c3c06487088bff)) (q (w 0x1edc29c80bd0bd2 0x1c3c06486f28a73 0xd0403981ba8bd3 0x1b6405e85e88c0f) (w 0x14e63db85390002 0x17a6009801d0cb5 0x462306c2ed03b1 0x251a04bc097051a))))) (q (q (q (q (w 0x247417e85dd01c2 0x2794309428d8586 0x30c12285608c53 0x18a22b0c2a10386) (w 0x224c2744629929e 0x19462d7853b0afa 0x1b5c146c28d0c51 0xede0148323076e)) (q (w 0xeda0bbc95102ed 0x130c53a861d0b26 0x122c2478001075a 0x107421589410f6e) (w 0x195e20b80ac876f 0xede29c83b70509 0x29d412b89ef0aa9 0x16cc2d783b50afa))) (q (q (w 0xbea2aac6d50542 0x18a631482ff03fa 0xa3437886c38542 0x107421580291282) (w 0x29d430e85930f6e 0x122c24783ad0986 0xa3620e842b1282 0x1bc4375c2a10b65)) (q (w 0xedc14682848ecf 0x15f412b428d8a72 0xa3438786ee876f 0x1ee63db80bd0002) (w 0x1b0c51d81250d31 0x155405e828d0e12 0x25043db80290f72 0x429c841d0856)))) (q (q (w 0x18741da86ea8aab 0x1ee414685550e12 0x123c245842b1282 0x1b5a146c539083a) (w 0x1edc05e80010e1e 0x178c2b986288aab 0x111405880e1054e 0x10ac01480bd07a6)) (w 0x361c7b7083a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,57180443811881),(1,17614238568164229386770481041924874246),(2,144294180267714720978730915843553859092484),(3,1491011),(5,4021858626415561875526),(6,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(22,103366240837765),(37,1040433780048076967),(49,21763099804354644795244548),(52,7674750854956036792455),(66,12148088979),(75,8191336267255999774855),(76,122105418783589787358388268),(77,67),(78,7084364957759631818816),(81,999914026980032660),(82,6493974569610130817159),(89,140202765762656),(105,117110136324243),(109,468412297619251205),(110,116560313360519),(127,423388398591057941),(133,51131653275669),(135,14295834771),(141,88517196365909),(155,1148524019999588512),(156,72241878047169870755922121),(157,311994441502525245713119985710),(158,140752589668497),(159,92919471177863),(167,1315075283132653572),(168,1315079681447600132),(177,810742502202318980),(180,77378373754332165749096608),(186,468430991934283783),(187,727940178971584252433408524311),(188,10847144907794660253702),(189,144294679154188313281223648958407906746374),(191,7010586963918794817544),(194,27112816739),(195,819750800968704134),(196,1035923583082487942),(197,1035927981531652230),(199,19647332235249081842548777),(211,876629),(213,1035925232752582793),(214,959381083329708168),(216,65894058146388948185825332),(218,120410818699412),(224,1153061705090981983),(225,391858251249393671),(226,1806001728584532012),(229,12886450356),(230,119989023840511190087385094),(232,12886450351),(233,463918595878076423),(235,999905232430629024),(236,102266259734690),(257,30239925592079),(264,77379812613877415105822880),(267,9445881505702812704928),(270,7248511027),(271,13490462889),(273,3959857188),(276,468430992672546863),(277,32038895664264827462058000),(278,869296994543542434),(280,118211795869897),(282,77380661164111952570761376),(289,8523710524),(295,32039965697034236815646726),(301,30240126828564),(319,10939777126),(321,802216580480057762345920823300),(322,53332488618049),(326,311992930271495285676127739989),(329,35738289135648),(346,1013430876867526816),(349,8302025743298712887456),(360,38085074311363111413989420),(362,123709958095056),(363,1148524020670759074),(367,106115691282594),(368,69825297276990),(373,7248502869),(384,2150158273491421285300415744196626),(385,463904850171043881),(388,69825297244231),(394,80273342496835),(398,53881573171255),(399,887298196832829572),(400,896305396087570564),(405,1459208065542299652),(406,1459212463857246212),(407,990909029768831124),(411,1843336),(416,954875284611965060),(425,12027736546106405347334),(426,12027736550504854511622),(431,127008694149255),(433,71939646596765414170345606),(434,1035941177416278150),(435,1035945575865442438),(438,5704925252),(440,9999671349),(447,123708548628676),(454,15101141125),(456,103366241099924),(458,15053020595190753755202),(460,923326993851793540),(461,15034196180),(462,69824827506767),(463,932334193106534532),(465,123708548612265),(466,986377388634980484),(467,6107603004),(468,119860593524899),(475,67623992074276),(482,35738154827793),(484,130303671771268),(491,38387453479846891496267846),(493,140754602696880),(494,8523522101),(497,1153061706366836926),(498,1153045214564843713),(499,9445746390018014355616),(500,8301904128514842706080),(512,46733606690866),(550,58337644489923968843964578),(551,105561572507702),(555,5704704053),(558,981897982156111924),(560,123314344747336098625716290),(562,468396903785209861),(564,436895898468458528),(576,14295834805),(577,123159933788308),(579,213312571277356),(589,15570673828),(604,140754602811582),(605,14295834788),(608,98967322140813),(614,27381252195),(623,140200618278976),(624,99515802632276),(634,4095641109555126394930),(640,7248289851),(648,5704917069),(656,1153045212618539184),(662,140200686035106),(667,572024230267854903),(668,4649047931519427584064),(671,200118431744044),(678,1648378493358686254),(679,1648386740299874350),(682,55012802982245254927392822),(684,1144045712428351662),(688,15287886731636642326800393180585197589),(689,1157562005579964552),(694,50583374045252),(697,1212449),(728,8486322024707429556361),(731,1010197458956893768208167018518),(747,22972247214609227875139588),(748,1751936540138848260),(749,1769950938648330244),(750,1787965337157812228),(751,50583239548948),(752,1751958533056086060),(753,1823994134176776196),(754,1842008532686258180),(755,127554355675228),(756,8043708269822064246824),(757,1067469673342738564),(758,617050326775963686),(760,31435871762645741338026025),(761,3252503),(762,17614197995917986568899581996653780998),(763,3350807),(765,3219749),(766,3837386691974174941191),(767,13154754729),(769,3350821),(771,574468258824028433212132106404),(772,3350823),(773,1769972931565568044),(774,1148522920823586978),(775,1783483730447679532),(776,14352044320389790793794),(777,1819512527466643500),(778,1842030525603495980),(779,262472305868950137102397882384),(780,32038674249289998237212676),(781,14499618272979467206722),(782,14942340130748496445506),(783,3187007),(788,14905446643699716423712),(789,869298644079460514),(791,3219781),(792,3252549),(793,3318085),(795,633902377325937933076073472041),(796,3252551),(797,3285319),(798,29140078370836),(799,981897982156251301),(800,1035937876733272169),(801,14610298737421724516418),(802,200118431686700),(803,38386973855493776128679991),(806,3318097),(808,8560172015657754787893),(809,3318111),(810,3006791),(811,7416383839136319111304),(812,80273342496875),(813,756685010740740136),(814,900800198816596040),(815,954843394345042004),(816,864771401797632064),(823,1143994578694602878),(824,1819515279198765102),(826,963850593599782998),(827,819735405523927094),(828,1035908187637710950),(829,4464607518428148080678),(830,2150098844208105591415719610859524),(835,140200686051494),(836,1008886589873487968),(842,1639360846528741420),(845,2990417),(847,33539064520742),(849,71939646596767063437787270),(851,3837386668333064380454),(852,810728206269186100),(853,1044958822098567304),(854,262463237818372264576912883718),(856,117111948648584),(857,4058752127208774099017),(859,1153061707440644241),(861,1044935730206638215),(863,311992929976338370547801489474),(865,2150170654403045254645339415650359),(867,47832447107091),(869,123709353959560),(870,67075914219597),(872,869298093988085922),(878,1117012568181407864),(885,59379802447925),(891,14295670948),(898,22972210321121080456060934),(902,1843348),(903,12148088980),(910,100617394569268),(913,13490266272),(914,1153052362061652173),(921,12281954406),(924,3837314620635906121735),(925,1148541615004549255),(927,12885778485),(929,14295400517),(931,959359089606967336),(932,981901280825409620),(933,1013420430365892744),(934,53330676531260),(935,35737684967444),(936,8486403092793753395252),(937,382843355748802580),(939,1116972980930379896),(941,2150190453584585897409895756611588),(945,1035937873579024425),(947,6715425550143005925430),(954,18445188599786478742658568088633950262),(960,123157584265312),(965,96768365985928),(969,123153758814262),(973,1044958822098583748),(975,1040455222471213252),(977,463922444504809545),(978,8523595838),(979,51682885672982),(980,59379802611780),(981,3837386676579804168214),(982,463922444504735766),(983,172881056005563541084963187352185109266436),(984,572017629976780822),(985,1013432525396541492),(986,34088551882774),(987,50583374045204),(989,1581192),(990,53331213156369),(991,14765695157),(992,1652879341253935148),(993,12950091770787864870978),(994,9408852909568585900192),(995,15100706952),(996,123709488177287),(997,118209580613684),(998,98964502921268),(999,104465886945415),(1000,120960574922953),(1001,144296838723723621971026709771024144056324),(1002,572024229194113079),(1003,15839584452),(1004,20272877106370138091793196425368715270),(1005,1153027620096778400),(1006,1153045214430568608),(1007,900801844728102964),(1008,1143996227424780340),(1009,262470492037476332793191841836),(1010,105015844151461),(1011,104465886994601),(1012,810736450055700532),(1013,963858837386477632),(1014,1044941227764777096),(1015,12617949353),(1016,127554691555464),(1017,47834460618772),(1018,2576128490155799620174094440783916),(1019,1148541612789596302),(1020,15101255878),(1021,69825498669118),(1023,46733808001044),(1024,17114603728),(1025,1153027620230996128),(1026,14429905059),(1027,905329639316308104),(1028,127556503380101),(1029,8188076085),(1030,14295834772),(1031,110511657222289),(1032,15570600045),(1033,88515048603696),(1034,14832058428),(1035,8523579452),(1036,571992890495336480),(1037,571992890495352870),(1038,869298093920936096),(1039,69825162911797),(1040,32989040255012),(1041,6174507059),(1042,127557644656804),(1043,572010484829143110),(1044,13540387581146570522690),(1045,274854729019115366590001463342),(1046,140202833838281),(1047,38387195238940657437827113),(1048,35737685065760),(1049,34088551882790),(1050,1062977067489263784),(1051,130300315705397),(1052,3837233538248413872133),(1053,1153027620096721056),(1054,6510215200),(1055,1153061707440578750),(1056,127556503158876),(1057,572010484829167686),(1060,76774980764688875326275726),(1061,15905800284),(1062,15905841244),(1063,53332622876704),(1064,262470492037476336092465086468),(1065,8523710556),(1066,571992890495377446),(1067,15089819494550180372486),(1068,53332018872373),(1069,127556503199836),(1070,15570600005),(1071,53332018757692),(1072,35738289086496),(1073,30240126844950),(1074,14295793811),(1075,67076383940677),(1076,32947139699609123953328172),(1077,12617949357),(1078,67623992074260),(1079,32989040254996),(1080,35737819324436),(1081,53332018855953),(1083,59379802611732),(1084,9445602261084834906272),(1085,6174695484),(1086,50583239688252),(1087,12148121748),(1088,108307600261140),(1089,572008833883758630),(1090,436895898602676292),(1091,53332018872340),(1092,831924723608170158329017245737),(1094,47834460635158),(1095,292763115588943889),(1096,14294949909),(1098,391851654179504150),(1099,572010485164728352),(1100,8523620405),(1101,50581561843732),(1102,3557179412),(1103,572010484829044787),(1104,869298093987987519),(1105,14765695177),(1106,9371909852130196578344),(1107,936841641964216462),(1108,62871669684270893737582734),(1109,5704687666),(1110,292766963879641105),(1112,554003234286264358),(1113,110512261300372),(1114,105565935542420),(1115,1482885),(1116,15905554492),(1117,8187977788),(1118,8187977781),(1119,5839167508),(1120,5839167541),(1121,4058752127208035762198),(1122,5704925204),(1123,1144050652847767612),(1124,468400752277233669),(1125,314470321470415540720478142508),(1126,3837386689776091471910),(1127,4058752127206894788649),(1128,212945636320753039272520499204),(1129,1747425245675167748),(1130,1153045213624926303),(1131,8523726942),(1132,9445602263833748193440),(1133,1153045214564835488),(1134,1153045214095081632),(1135,1153045214095073440),(1136,128107400175764),(1137,1310853),(1138,14765695109),(1139,117111142907997),(1140,9445746381770133438626),(1141,7181320242),(1142,8275485589386824681509549414883394),(1143,8523522108),(1144,283148828649031044570458329201318871220356),(1145,9999917138),(1146,14295793845),(1147,123709756727494),(1148,3837283095438514528273),(1149,106115355779234),(1150,1153027619627049120),(1151,463918595878494230),(1152,2097401),(1153,4058752127208035786790),(1154,71335183601388607151308932),(1155,7674714817361918099591),(1156,4058752127208505663561),(1157,8486367012868504215616),(1158,617050326306177060),(1159,1315111018065862660),(1160,5704925237),(1161,117107921592453),(1162,14295498885),(1163,12953510054),(1164,8523726910),(1165,490942942623146004),(1166,47832917008403),(1167,35737685082148),(1168,106115690905654),(1169,45633893752854),(1170,108313439215748),(1171,3837386691973973729321),(1172,981897982156210240),(1173,247725470047715335),(1174,1144034165945630846),(1175,68010268644528307246350356),(1176,876604),(1177,38085074315869460290191404),(1178,876636),(1180,14430101702),(1181,6174507067),(1182,753723),(1183,69827176046639),(1184,6174711875),(1185,262470492148165809933201719312),(1186,3837386676580274069545),(1188,247725470584791078),(1189,99516540919941),(1190,6174416941),(1191,6174548027),(1192,468430992672219143),(1193,9445881511203122577584),(1194,8523702366),(1195,69825297080375),(1196,69825297129531),(1197,1153061707843354814),(1198,292763115857453076),(1199,8560194582591139094664),(1200,69823350923296),(1201,3837359659931050491912),(1202,108312969494662),(1203,3837359656632179630088),(1204,4021858607171692167176),(1205,243207025469734916),(1206,12148015251),(1207,32947139699609123953328189),(1208,1837529677708247086),(1209,3136266277794537988117),(1210,14905446628855839596585),(1211,981902380337037398),(1212,12684615772),(1213,50583642480708),(1214,3837386668332527419400),(1215,14899929159),(1216,887284450118410310),(1217,1013427027099844741),(1218,6510329888),(1219,8188076097),(1220,122408425186410819356295234),(1221,122056529363007),(1222,1004420928095387712),(1223,53331481591825),(1225,12617949347),(1226,69826371133527),(1227,117111143178387),(1228,3837386668332997222436),(1229,52292129844532700460974216),(1230,571992890830938160),(1231,4021732521227411881988),(1232,269898736994379865885369737277),(1233,4706088535477877643381044008779910),(1234,463904850171019311),(1235,463906499438460975),(1236,463901001544548359),(1237,468430992672694351),(1238,1765480330611507246),(1239,3691421716),(1240,67077457584181),(1241,119989097627488584571437060),(1242,53332153114644),(1243,436900845800652817),(1244,572010484829167681),(1245,515044718053547161498277707908),(1246,1153045213558153376),(1247,67076383744045),(1248,8302021209458958532742),(1249,110513066606725),(1250,127556503502957),(1251,1153049061915992240),(1252,8523620412),(1253,1187975),(1254,1310741),(1255,67076383842349),(1256,17114341552),(1257,69825297096763),(1259,55313042265356193239851081),(1260,15570739373),(1261,4685936918815998386249),(1262,463922444504834121),(1263,123709353992393),(1264,12752183335),(1265,53332421566496),(1266,50581897322528),(1267,1153045214564786336),(1268,106115422920873),(1269,121502545084448),(1270,81917643251765),(1271,50581092057133),(1272,463901001544704022),(1273,8523522113),(1274,6510256195),(1275,140199812972596),(1276,391858251249369095),(1277,68008718973901035385815056),(1278,10256777048639016419346),(1279,549493036112338997),(1280,122060220211335),(1281,13490192519),(1282,4362469408),(1283,2150158270771006118239627001348102),(1284,8523579457),(1285,1153061708313141438),(1286,1153061707239112879),(1287,14832099388),(1288,35737685082132),(1289,9445881507353758081184),(1290,1013431976714698897),(1291,46733606707253),(1292,6510092350),(1293,1581204),(1294,69826371084375),(1295,15101075604),(1296,90720447922309),(1297,14832099393),(1298,5903624693511411515460),(1299,999914030134444192),(1300,14295392392),(1301,98964503052340),(1302,17114341545),(1303,13490266260),(1304,5704802357),(1306,1013406682913554568),(1307,13490094225),(1308,92919471177873),(1309,11342610577),(1310,2576128491667288936085707345477676),(1311,571992890830938144),(1312,14295867540),(1313,7674606730970861240456),(1314,67076719550524),(1315,292768063391268881),(1316,69825297129527),(1317,50582702825532),(1318,382836208453361669),(1319,304565289593016104762596712514),(1320,1013427027905642644),(1321,16712007905),(1323,572010484829003831),(1324,9445804950007913455761),(1325,959374476796403762),(1326,628944875140655635248625090734),(1327,1071984268623061157),(1328,163426221028544491710826299398),(1329,1008926177124515936),(1332,6510329921),(1333,1153045214430625985),(1335,999917328602300550),(1336,1144013267573112852),(1337,572004986935435337),(1338,119687567288493311217205314),(1339,1648378493358686257),(1341,5704745013),(1342,17614096571487847391846150224063021060),(1343,262471096943157547919076810818),(1344,954875284611965088),(1347,15101141161),(1349,10737868853),(1353,129757875609764),(1354,14295670944),(1355,2040001),(1356,2150187984958800258232302042628102),(1357,9999933525),(1358,32040297801484556246286402),(1360,4362584112),(1362,53332488618001),(1365,3837386668332997222408),(1366,423386199232012307),(1371,14295498899),(1372,12684615765),(1373,69823350890544),(1374,53330676531248),(1375,1004372540053184550),(1376,572010485164728400),(1380,1581077),(1381,38387232159450402621153321),(1385,864793395184631972),(1386,67076048461901),(1387,3173137230899041058820),(1388,292763116192997381),(1389,1035941177416278159),(1390,8302034746646522224705),(1391,38387232159441056772317225),(1394,12684615777),(1397,34088820334630),(1398,572024229798355023),(1399,1643872141999194156),(1401,144297005627753958997277645950011090026500),(1404,69826370871355),(1405,17613609726801645310645872814238875652),(1406,7248535643),(1407,7248240693),(1410,105007723020320),(1411,468426593351049284),(1412,14905541226988472623148),(1415,990909025943101573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a266c6150999 0x1b0c3dcc6bf054e 0x1c14685390aaa 0x1b0e15385b28aab) (w 0x1ff620e842b076a 0x13aa2aac5390aaa 0x145438c48458a2a 0xf4c1ec84e909f2)) (q (w 0x15e412b81450d7e 0x14ec2d783a70afa 0x1b5c37887670542 0xc8c003828d0002) (w 0x107429c85550856 0x10742b0842c8ecf 0x47c51c86808ac3 0x4ac15385e30c52))) (q (q (w 0xf4c22280b101c2 0x436a80bd083a 0x1d9c2b086ff0f72 0xa4003828d0002) (w 0x155420e842d0856 0x155629c87fd0a72 0x95c53081dd05f1 0x42c986ee8ac3)) (q (w 0x1edc05e870f0aaa 0x1d9e1db85ae8c53 0x18a62aa86290e39 0x180401f86330505) (w 0xf4c1e7814f088a 0x15f435f89ef04ae 0xed42d783a70bea 0xa431486eb0542)))) (q (q (q (w 0x10743db842b1282 0x9ac14685390002 0x1fc3a542838aaa 0x14e61a58444851b) (w 0x155609984191485 0x1bc210bc2ed042d 0x38429c42ed8192 0xa0e23c82828a73)) (q (w 0xc8c2fac15b1089 0x1afe2cb87508c53 0x1c9a3a5c5f9029d 0xb940ec47b98e46) (w 0x2a1c3b542e585d2 0x15cc26342e98f1e 0x15ce23587b7017a 0x85c0b447fd8506))) (q (q (w 0x4d42e584af05c6 0x1a7437286d90daa 0x27343db41698002 0x18a448542178252) (w 0x107421586298882 0x1cb409587b9108b 0x1ff40b48479042e 0x293c37c42178506)) (q (w 0x2f445985af0882 0x11e404d841d0f6e 0x1bfc2e582350522 0x85c3f486f30d42) (w 0x5a63fe828302d2 0x175a10bc5a108a1 0x3fc2d98a7f076a 0x10ac05880c7054e))))) (q (q (q (q (w 0x1104023809b085a 0x3fe23c87a7083a 0x8d620a85290ae9 0x230414180ff02d1) (w 0x5a600c85e881ff 0x19ba169c2d303b1 0x39c039806b010a 0xa0c2b9878f0256)) (q (w 0x2f400080ff0dde 0x1bbc2b982e88bd3 0xba607f82830002 0xba41a485f50f2d) (w 0x107421784410646 0x407f86ef0506 0x230438442838bd2 0x22fa07fc0ff0506))) (q (q (w 0x8040bc42839592 0x1b62174c6c7123a 0x6122f4c0010506 0x16ec140858509e6) (w 0x13cc54c41858b3e 0x1dd2140c3010b0a 0x11042dd83d5062e 0x9bc1404301883a)) (q (w 0x18740c2830101be 0x16ec18b804707aa 0x11d4231842f0882 0x167c3d287b70f4e) (w 0xe420c2c0ff083a 0x23b2137c0ff1572 0x9ba127c24f0bca 0x6ea137c8bf017a)))) (q (q (q (w 0x56c4f48525045a 0x9be13785e88503 0x93e06380c1049d 0x39c0be81830355) (w 0x60e16d827b0616 0x177419480c7085d 0x39c03986a9015e 0x10740c186f10a72)) (q (w 0x190c55c813f0136 0x125404d859f15aa 0x22cc37c86f3092e 0x3fc24887e90bd2) (w 0xb4a057ca9b04de 0x2f40c2413f85b2 0x6160578a1b0307 0x2bc09585730e59))) (q (q (w 0x824338426f830a 0x29cc46b861d0692 0x211456a84630882 0x26c20e859f0f4a) (w 0x3fc05788b30e4e 0xb4e0c2826f0bd2 0x10743dc8629085d 0x61413782d3017a)) (q (w 0x1fa20c2c0af0bd2 0x61405780eb0ae6 0x25c2057c0af0306 0x1240bcc1790c12) (w 0x1ec413c84f7040a 0x29f2024c41d088a 0x26e405741838652 0x8140bc418581fe)))))) (q (q (q (q (q (w 0x170444183d509ee 0x11040238001058a 0x5e607f87a7083a 0x6143728a9b0e19) (w 0x402441858002 0x12607f82c5092e 0x214a137c31710a1 0x199c21489cf0a7e)) (q (w 0xdb42cf8ad50c3a 0x26c24b8495083a 0x10ba169c0ff015e 0x247420e8183049e) (w 0x38405780ff058a 0x2a6c3878184849f 0xc0651786f8830b 0x1afa169c2d3117d))) (q (q (w 0x11040c286f106d2 0x1b5418082d3083a 0x107421780bd0002 0x2f45174301830a) (w 0x13de00086d509e7 0x1edc14680030dfd 0x165c380834f09ee 0xda43d380470686)) (q (w 0x1bc420e84410d7e 0xc040c280010daa 0x1054497400385a6 0x1be409588b3017a) (w 0x125c02486ff049e 0x5e42448491092a 0x61437a86d50006 0x3fc000841d015e)))) (q (q (q (w 0xe0f282568003 0x1262de8a7705f1 0x2057c93f05f1 0xebc1b740019182) (w 0x60d3800081ff 0xe020bcc85d06e5 0x225a0c2c40b0666 0x106426e41a788d6)) (q (w 0xa3625686dc849f 0xdba169c0f71381 0x11ac32343018762 0xebe035866e8703) (w 0x17aa205c5eb09cd 0xe627584e70072 0x7bc18944f784ce 0x15ce09788e903df))) (q (q (w 0x1c222b6c46b0ad9 0x8142de45e98b0e 0x150419884e88bd7 0x128425586dc8c13) (w 0xe4601c83908c53 0x2ba323c4971491 0x21b44d840af858e 0xf7c1b346718542)) (q (w 0x140a1c2c3850712 0x115c38f46bf8a8e 0x1d4e01587528eeb 0x207a3d8c5790d65) (w 0x8340c547b788d6 0x1ee614888a08317 0x14fa3fec2011265 0x101436e484595de))))) (q (q (q (q (w 0x214620784dc908f 0x6ca42ec40d0aed 0x1afa436c1410286 0xafc04c46bf8686) (w 0x1ebe0a587ae8133 0x23e20e9c0e103a5 0x1b404e487587f6 0x2764e180ef01d6)) (q (w 0x15d20c1c3170305 0x1fc3f845758aa6 0x2f444047f18d6a 0x1fc63f8869c9103) (w 0x1972445c0610345 0x224e00e80130032 0xe42450c9ff0e05 0x100c2ba439182b6))) (q (q (w 0x22be25180128aeb 0x1afa459c2e513c1 0x91c57946bf82ca 0x23e62c088ed8492) (w 0x139a173c2e70c19 0x1874584460d8a1e 0x24be16283029217 0x1f8a49bc24904b1)) (q (w 0x51c12b4941848e 0xce440480e8928f 0xbcc263433980ea 0x264602e81a29013) (w 0x24924dcc0650ead 0x8340d54925806a 0x83628e86088357 0x1552304c5c70d6d)))) (q (q (q (w 0xc5c2eb455580f2 0x1ade2848aaa8baf 0x1c12031c09b00c5 0x5416947058632) (w 0x15ce0a0857285a7 0x25a4e0c3191531 0x5cc3534015802a 0x2600482e8812f)) (q (w 0x1c120bdc34b02f5 0xab453d42e98086 0x561d080148697 0x5ea0ebc12903ad) (w 0x594466417b8632 0x1a9e2c687208633 0x1532146c4a30519 0x48c51f46558caa))) (q (q (w 0x273609380ea8e0b 0x128439d801d0361 0x14243c341b18956 0x14243cb473b8dca) (w 0x1afc2e049d58dde 0x170624888271106 0x110222cc0f908b1 0x101c26a44f189e2)) (q (w 0xde01b84388d7f 0x12b4441c0950231 0x28be289882493c3 0x1142107c20f03b1) (w 0x114624a84230b4a 0xa5e14b82a90c25 0xbfa154c24704b1 0x169614e825f03ba))))))) (q (q (q (q (q (q (w 0xb8624882e10b81 0xea400c801d063d 0xb8219fc33f0676 0x51c00245c1858a) (w 0x28ce1358007048a 0x20ca51cc4251559 0x1a22521c2cb02ce 0x29a527c0d101ae)) (q (w 0x80430a4a55811e 0x1b1c48e8a390b6e 0x9143d7842501be 0x78e12d886f03c6) (w 0x78c2dbc0e11255 0x18544b841e3848a 0x25c606285e29257 0x201a14bc297017e))) (q (q (w 0x15fc220480780fe 0x299e0a9826294cb 0x17b225cc2e30971 0x12b426d45ed8432) (w 0x8fc0dc4a6d880a 0x29e61fb861a94ef 0x8ce0e382331151 0x11c61fb84710995)) (q (w 0x15d232ac65506a5 0x4c418845758a2e 0x264e4c986a09153 0x1e7253ec9030ec1) (w 0x24c1194a7f92aa 0xa8c11082fe8467 0x16ec104854c8547 0x110c02389c08a9b)))) (q (q (q (w 0x176431649c18882 0x15fc0bb84469507 0x1ad2542c7a30692 0x21ba403c143100e) (w 0x1aa2083c107020a 0x14941c44a8981ae 0x26ca546c33500fe 0x8144d649b381be)) (q (w 0x9419649ad8c36 0x53a547c37506de 0x250412c4a91804e 0x2a661a184fe9283) (w 0x1c9a54fc5251049 0x1daa551c72f0a0e 0x1be2553c7970a0e 0x16f2554c7010a0e))) (q (q (w 0x25aa556c2c70a96 0x2abe3d187ad084a 0x23fa558c12f0db1 0x26cc4d449239246) (w 0xafc04c860f0bc6 0xebe06883ae9353 0x230e461827109fd 0x2ace37782c50dad)) (q (w 0x2ad638d85990efd 0x19ee29985310cf5 0x297a561c33f0865 0x71c1cb840d0ab2) (w 0x2b160b38afa94bf 0x26c2ee84670c85 0x128c23e84d4958f 0x1afe25686be9593))))) (q (q (q (q (w 0x289e2568a2709a9 0x29964d583cf14c9 0x23a4158c2b111f5 0x223a47ec8fd1076) (w 0x201435e488f823e 0xf7c00c8364900b 0x2b3e09a88dc959b 0x2b4615382af1265)) (q (w 0x149619a852509d1 0x56c45b86bb0cb9 0x28f235dc505010a 0x10ca570c2a5052a) (w 0x2b9e19f8ae388fe 0x26124a3c2ab128d 0x3d415b4ae98242 0x439540d381a6))) (q (q (w 0x2bc644c877895df 0x2bce21184950f45 0x5142be883709d1 0x20de150825f04b2) (w 0x29761cb83bb14b9 0x2bd62d7845b1145 0x2b4a436c23d10d9 0x2b4e0ea81410392)) (q (w 0xa842c382430da5 0x50428d84e70a76 0x1b3c56986a90cc2 0x2b4e00d8011002e) (w 0x9fa57bc46f0b55 0x16543624afb9232 0xfac07d81169603 0x4ac1b185030742)))) (q (q (q (w 0xb842a384890d82 0x7540a189190f4a 0xbbc162801b002e 0x163c2cb86d30cee) (w 0x7540e78b010d7a 0x5c00886c50cc2 0x112c22040fb8036 0xecc07f41178846)) (q (w 0xb142cb867681ff 0x3ec28786c4839f 0xbbe3e1849881f7 0xd8e0008a2f0cbd) (w 0x5c008801b039d 0x6c3308afb04fe 0x151c36280170022 0x1b140a08362839f))) (q (q (w 0xd8e008801b002e 0x1fcc36080bd0f8d 0x1ae4191837b1086 0x5042898a2f09d6) (w 0xd0c36285950d7a 0xd8e28283628743 0x50c1b183a10a05 0xd8e36285950d7a)) (q (w 0x73c1b1858f0cdd 0x4400d86c501f6 0x15f457a40fb802e 0x2f406c86a904b2) (w 0x203400b80110036 0x1414000865f054e 0x5c008801b0cc2 0x73c0a08824839f)))))) (q (q (q (q (q (w 0xe8628487f086c7 0x3ec1b186b90002 0x139a0e7c1cf06d2 0x16b429d83638282) (w 0x1eb2289c2a70b3e 0x26b427e46c584e2 0x168407f89ab0d66 0x16b42d9836f0af2)) (q (w 0xd8c275853b0646 0x1b2435781410a26 0x144e28382a70692 0x110410283d90275) (w 0x168407f86b309fa 0x16cc2bc857b0b3e 0xd2436486af0b5a 0x164c337413b8a0e))) (q (q (w 0x19dc17c8aaf0b72 0x196c0b7819500be 0xdcc02085130a3e 0x4ec29d84ed0646) (w 0x141c1a48141054e 0x73c32e866101f6 0x6c00b801115a6 0x122416a86c0832b)) (q (w 0x16bc220845b097e 0xfc427c85790afe 0x14ec276832306de 0x141c0a082a70276) (w 0x12fc30b42d58692 0x16bc2208061022e 0x147c2bc857f0cb6 0x299416a819509fa)))) (q (q (q (w 0xc8c1b783730762 0x50409d853b09da 0xa9c1a486c90d5e 0x73c32e85130a0e) (w 0x6c3308ad301f6 0x1bda07dc0170022 0x1644337413b8282 0x10d422d8817032b)) (q (w 0x197c153886f017a 0x19dc00b801b0022 0x5c00d80110b32 0x4400d86610cea) (w 0x1bdc35041cf802e 0x6c0a0865f039e 0x2b7a0e7c0170022 0x72415b42d58a12))) (q (q (w 0xe820e4c99303aa 0xbba0eac5050a0e 0x32c46842b78a92 0x73a1d0c2450186) (w 0x201433b82450802 0x6c33080fb0392 0x73207dc0170022 0xfdc3f141c98186)) (q (w 0x30c210842c839b 0x3ac05e889c839f 0x12ea27cc0fb0252 0x91427c44bb8282) (w 0x144e09089b689f3 0xd920eac1d50001 0x245c33b436587be 0x5c008801b09f2))))) (q (q (q (q (w 0x98a27cc0fb0286 0x50437b86b91572 0x21ec21646af8d42 0x19d435781948d93) (w 0x1a8437b86b903aa 0x6c008814109f2 0x2ae435c41d5802e 0x1abc2c3866e8d5f)) (q (w 0x264c00b80110036 0x1a840ea86cf0dee 0x19e40eac14109f2 0x6c00b801109f3) (w 0x1f0e1de84d68d5f 0x127c3e3c47d09ad 0x11fc23e83a88fe3 0x208e22d8822900b))) (q (q (w 0x1102412c0bd11cd 0x5244ec42315fa 0x1f1200ac4ad0256 0x15ec22247c5826a) (w 0x33c06a867491cf 0x26ae06c82649327 0x26b603580730ce9 0x100620080c90ffd)) (q (w 0x22b212ec5df04b9 0x104449645df824a 0xd240314411880e 0x1d6c27e81a306a2) (w 0x1d643ce86ef13aa 0x254447f43518f2e 0x1494530876b154e 0x14963cb818d0eb2)))) (q (q (q (w 0x1daa3ffc53b0c19 0x13f41a488ad901a 0x1ffc3cb89d50eb6 0x15e43ac879d0dde) (w 0x16cc0f281450b5e 0x15e42be85248eb7 0x7940a285af0af6 0x2fc3ad85b30a76)) (q (w 0x94453880bd018a 0x24f41a587790ece 0x1d6c5498473055a 0x14ec05e80c5017e) (w 0x1d9c2d98a71028a 0xd2c156893d0ef2 0x3b2292c25108e6 0x142c390816f121a))) (q (q (w 0x1e5c406876b0b1a 0x56c37781450b12 0x1d6e38487790fc2 0x1e823ffc15b0e11) (w 0xec01b475b8eb6 0x26de1568766921b 0x7ba517c14508e6 0x4d448a816303d2)) (q (w 0x28bc3c741ef8ba2 0x1a9a0f7c25103de 0x514076805912fa 0x174637785890f2e) (w 0x1d3a48ac1270d31 0x1742517c737017a 0x51451788ad0a16 0x1bbc0f785890f2e)))))))) (q (q (q (q (q (q (q (w 0x1746150882083df 0x3aa0f7c1ef0f41 0x28821d7c0ef075e 0x22b609583af01ae) (w 0x4741fd89eb0869 0xebc34c876b01a2 0xbc03c807f0cde 0x1d3c39b43af80d6)) (q (w 0x51407680bd0f76 0x7bc456878f075e 0xebe0ab82de83df 0x7be3bc81ef0eb5) (w 0xa843b3889104bd 0xcfc571892c8e9f 0x1c823adc4a5093e 0x5143f0825b0b32))) (q (q (w 0x1de44068a21817a 0x11f423f8acc945f 0x23c2538c4d709b6 0x56c0af80e90fca) (w 0x1c24095811901ea 0x290456681450e9e 0x2ec1f58a2f0b2a 0x11f419f83610cde)) (q (w 0xec3ad8449086a 0xee3bc8a21086e 0x288401d8a1f0e6d 0x132c1fd89148077) (w 0x10d422d80e9023a 0x1de45178a210ed6 0x18fa1b0c03b0f1e 0x15c422483ed08a6)))) (q (q (q (w 0xdcc10c83f10686 0x51437781a506ee 0xc8c4708a41086a 0x28843b5843709c6) (w 0xd8402c8779145e 0x1e44b3869889c7 0x1dac21b832309c6 0x1e3c3bc8a2f1442)) (q (w 0xee1b080590076 0x7bc01d8595154d 0x1274262403b945e 0x127623f885086c3) (w 0x237c24e87f11259 0x79c0f082fe89c7 0x1d3e14c8ac48c7f 0xff23adc5d10ffd))) (q (q (w 0x1f9626584c7079e 0x56413280d30cdd 0x1de438487e102a6 0xb4431f85ac81a7) (w 0x34c48f82470afa 0x7f417881450f3a 0xaf439087cf05fe 0x1d6a069c2a705f6)) (q (w 0x1f82069c0d3028a 0x54e0a280bd04be 0xe34365806d0cdd 0xec44a14159821e) (w 0x16cc53484cb091e 0xbfc2d782270b42 0xda40ac878f08e6 0xa9c37787590f3a))))) (q (q (q (q (w 0x253c1e787e282b3 0x132c23889e314d2 0xf3c22042d188e6 0x1b2e1d883ff079a) (w 0x5840af80591375 0x21141d583b506ee 0x1c244ba864d0d96 0x1d9c43d894f0b66)) (q (w 0x86428681450f3a 0x89c34c82210436 0x7c449246cb8dde 0x5ec2e8870883e3) (w 0x1640d083730f7e 0x10e419181f1015a 0x1b2c22d847b08ce 0xb443c781330832))) (q (q (w 0x86c110869902a6 0x143417f8219044e 0x34c37781590ed6 0x5143ac879d054e) (w 0x7bc3bc803b0f0a 0x11f420886ca81a7 0x3440d2843508b6 0x1943b5866f0a1a)) (q (w 0x51402c802f00f6 0x5663c782a70dde 0x29c0f480330119 0x24b420880950156) (w 0x266a019c47f08fa 0x19bc2608163011e 0x243407480d101b2 0x1a643c781590066)))) (q (q (q (w 0x7bc3bc811f0246 0x34c08e803b0f0a 0x48c456878e8067 0xce3bc80d30066) (w 0x8ac069c1210f79 0x1e1429287e082b3 0x1e3c07581ef0076 0xee01987370252)) (q (w 0x4d43bc8a950e11 0x5ee01987370076 0x5ec50f82ad02a5 0xce01987370076) (w 0x1ccc4ea834911d9 0x1c8450185970ed6 0x21bc31e814b0b02 0x1d643ce825f04b2))) (q (q (w 0x19bc15681350dde 0x1de405e87e101a2 0x54e1d6832c8077 0xee09a803b01d5) (w 0x89c0bdc2a70789 0xd420f7c6ef03d3 0x924390821b0b2e 0x1ab40a58581048e)) (q (w 0x964437803d03de 0x2574150866f04be 0x1c3405e87e101a2 0x1d643ce803b0e6e) (w 0x1c8201dc6ef0ef2 0x1f8414f859910de 0x1c3401d8785017a 0x4d42e984e283df)))))) (q (q (q (q (q (w 0xec3c281ef0e6e 0x1734480403b8ef2 0x1414191883683df 0x6ca0f8c0010fe6) (w 0xa9c51f4249847a 0xd462548a6e85a3 0x132a208c5c712a5 0x2172260c46b0a22)) (q (w 0xef422e44e38a8a 0x29421f0c45307c2 0x11f422e433b8676 0x15162a38a0a8a4b) (w 0xd52127c133049d 0x103c22e405d80ba 0x137424f8355880a 0x127429246cb89ae))) (q (q (w 0x136a365c6cb11be 0x7bc38343e387c6 0x2a5c38347338dfe 0x1bfc3f489e68eb7) (w 0x1c023dec4890922 0x1d6c00085090b2e 0xf5416586548fc3 0x110446b87a501c2)) (q (w 0x107417887bd0f4e 0x1f843788a2b0df2 0x1d6c000850d0a12 0x147420689c68cab) (w 0x67c0a2820c8f7b 0x1f323dec7bd0432 0xfd426246558caa 0x8c44ef852487eb)))) (q (q (q (w 0x2b9c22e45259146 0x1fc62ca8aa88fc3 0x15043eb45258a4a 0x228a41bc33f0fff) (w 0x105c340812113d6 0x142436a8a8d07e2 0x1fc63f885950e02 0x14963f885250dfd)) (q (w 0x214c0b1845b006d 0x1f5c275853b0a86 0x105455440378a1e 0x105c55286808fe3) (w 0x217622d885187e2 0x1c22456c58f1551 0x1fc422d858f1412 0x17fc15c47f18736))) (q (q (w 0xc4c54083110512 0x143437986d5047a 0x134426783bd0df2 0xe6c20a87f10736) (w 0x23b623e83548fe3 0x2b0438448f18fe2 0x1bfc22d83f1115a 0x1fc429286fd11e2)) (q (w 0x23c442e86fe8fe3 0x2b1413b47f18fe2 0x1bf242ec5830842 0x11f437d80010b2a) (w 0x1c22456c7f106aa 0x1bf426284910b1e 0x1bfc22d83f10b2a 0x216c38448ad915a))))) (q (q (q (q (w 0x116c1bc837d0b22 0x44a1bcc3e10892 0xf842248365011e 0x115408e8379115a) (w 0x132c1de840908ba 0x11221bec45b07e2 0x12f41be841b07be 0xdf61bc83bd07c2)) (q (w 0x1fe41b280dd0145 0x1b2c1aa845506f2 0x1bfc26784d107c2 0xa12051c8ad06fa) (w 0xc4206ec45b07e2 0xb8c2e485c30abe 0x132c06e811d0de6 0x116c1f888ed0dfe))) (q (q (w 0x1bf400086fb07c2 0x1bfa142c7f10146 0xa143848ac111da 0x28c37e80010df6) (w 0x28e22d83f10fe2 0x1d6c37980dd0e66 0x27142d940a38146 0xa163188a8e81bb)) (q (w 0x228a1aac4890891 0x12d422e43658146 0x49417e43798962 0xdf6014826e85fb) (w 0x11221dec42b085a 0x34435443df86f2 0x105c2948a5887c3 0xca4013842e8813)))) (q (q (q (w 0xc94442432982a2 0x11562a685be8837 0xfcc2dd83d506dd 0x19452a44cf8926) (w 0x124c1f984c489a3 0x157e03580ee8a9b 0x16ee26d80a309ad 0xef22afc1290abd)) (q (w 0x6b21dec41d0916 0x1be41ae806d06ca 0xd7606b8912835b 0xd7435480d10e19) (w 0x1b2e06b8b0e86cb 0x280447b84a50fc1 0x1aa21b2c365009e 0xdcc1ae832310ca))) (q (q (w 0xde41ef8a010686 0x23ec054435d80b2 0x34405d80f50222 0x1940388a6f0d52) (w 0x34c37986810252 0xd741cb83c7054e 0x14943508369102e 0x10ec3e680a308b6)) (q (w 0x2a608786a88147 0x28c37c81ad00ea 0x1d435480d1086a 0x144a05dc6f9035a) (w 0x272c027868106aa 0x1b2c21a80d10d52 0xd9437f80bb0146 0x28c2c587068147))))))) (q (q (q (q (q (q (w 0x2ee3dd86f28147 0x131434083f1120d 0x2a2423981ad01a6 0x1bcc09480e901a2) (w 0x122425486ff1492 0x164438486f10146 0x47c10c89fa821f 0xa9c37f82fb05f2)) (q (w 0x2392029c053130e 0x14c51486a91446 0x28c05d82c50b3e 0x11242c887090de2) (w 0xa9c4e44053821e 0x14e2cc80528147 0x274c3f182a50599 0x167c2df88d70412))) (q (q (w 0x127205dc61d0c4e 0x54c1b9410f8ba6 0x17244ad411186ea 0xd41e1834082a7) (w 0x6b61e68a64806b 0x7ae14481eb041d 0x11544e982090f81 0x167c24a8a1d0f4a)) (q (w 0xb3603c8a76841f 0x111c220857f02ed 0xd76153872882ef 0xd9609f862b10d5) (w 0x13b21bcc2a70d91 0x22ac37e4035806a 0x437e43cd8eda 0x118c10b43df8df6)))) (q (q (q (w 0x112c4154435883e 0x16fc2de81ff07b2 0x26c41dc893105f2 0x111e15088170b3e) (w 0x13b606880d7073d 0x144e23e847f02d1 0xe22292c12b1591 0xec43f1440d881a)) (q (w 0xbec2d986a183fa 0x1aa64f2894f05fe 0x10602180411129 0x1c3a365c57d1035) (w 0x1cce28c815b0072 0x16b402483b91051 0x16bc225859f102e 0x24643d283d90b3e))) (q (q (w 0x1f062c185388093 0x1223e6c50704fd 0x1bd438187e1854e 0xc023f8c6f1058a) (w 0x3fc2f18853064e 0xc062a588cb0c26 0xa9417c81e10b59 0x92c27a831c864f)) (q (w 0x248c24a8301087a 0x1c29887a5123a 0xc760ba834904d6 0x28e43d184230601) (w 0x5d418e82c90b72 0x9ac00385310692 0x214c1d8800a8603 0x19a429f400b81fe))))) (q (q (q (q (w 0x10f610488d6863b 0x84c0c344f58f4a 0x140c1f7859700a2 0x61e2e484b880a3) (w 0x299a109c2d90fcd 0x4b44f043ef8566 0xb3629382cc8973 0x24aa16cc2d906c9)) (q (w 0x142446743658a62 0x20a62e988fc8fcf 0xe821e0c3c114b9 0xc6c42e43a18136) (w 0x2ee4aa80ba8637 0x1caa354c9350d51 0x216e3c28715133a 0x1c6235dc6bb0df1))) (q (q (w 0xa0242ec7110a0e 0x228438d486580fe 0x1baa29ac5350a66 0xa8419184290ca2) (w 0x27a402582488ca3 0x1fca025c9d902b6 0x13ce1d1832309e6 0x21ae2e9813513cd)) (q (w 0x10ac216893506f9 0x221629d87d686fb 0x154c256835900a1 0xcc43ff4051882a) (w 0x154e23c837c86b3 0xe742cf8ad506d2 0x79c10747ff883a 0x1ffc1c983a705d6)))) (q (q (q (w 0xe4e277841d073a 0xe9c17589a112f5 0x1ffe20e838f08c6 0x1414028858f1259) (w 0xd641c984f30002 0xd661a5870880a3 0x4d443584530fb9 0x4ac51b82d288a7)) (q (w 0xb4e4888709019e 0x19ba279c5d308a5 0x10741c6835f05a6 0x1461c980510b1e) (w 0x167c56a839d0aa5 0x1c3c44084e885a7 0x14ec121439382b6 0xe4e3f783930522))) (q (q (w 0x2752278c4f111ad 0xdf4366859f1002 0x1aac03683670796 0x10ac19183a306fe) (w 0x107421d87ff08f2 0x14420a83690a0a 0x2b541be40518002 0x15dc207860686fb)) (q (w 0x8dc2a185ff02ae 0x171c282858f0c82 0x17fe3e686b48aa7 0x16d42ff82e70b85) (w 0x109c2a984af0b8e 0x96a2a9c00100a2 0x5140ad8aa90192 0x164c42e86410bff)))))) (q (q (q (q (q (w 0x181e00080510b1e 0xc42ae800f1345 0x181c27584e70682 0x163c32085930a0a) (w 0x155c0288001084e 0x4ac26c45538aa6 0x12bc2a985c7081e 0xefc2ff84e88aaf)) (q (w 0x21742a985410aae 0x14142c9858f0c82 0x16121dfc0510002 0x102a2a9c8eb153a) (w 0x1c42205c5f502b6 0x165c36b45578b2e 0x14fa2aec5570a1a 0x2b1c3348853137e))) (q (q (w 0x167c06580c310ae 0x17640f384868b0b 0x31c06088530b5e 0x60a243c59f08f2) (w 0x118c4468553016e 0x10743f9842d06d6 0xbb21b5c00115aa 0x2f407380730816)) (q (w 0x165c09588bf084e 0x157402880010a0a 0x107429c800100a2 0x1dac3ff82d285db) (w 0xefc20e82ed05a7 0x165c38d42ed80a2 0x1fcc18b836a8817 0xc5e20e839d0b3e)))) (q (q (q (w 0x7c2025c04b06b1 0x109c39987090192 0x1cdc000850d0dde 0xefc28286ef0096) (w 0x12e000850d00a2 0x14d40f8c487062d 0x26c27784270e66 0x9ac2cf8ad5083a)) (q (w 0xd6437481f086b3 0x4286809b09de 0x1bc20f8c59f15aa 0x16142ae85970e66) (w 0x109c0f8840b062e 0xe74000809b09de 0xbb42cf8ad5083a 0x1074169804b00a2))) (q (q (w 0x2aa2025c051077e 0x141432083930696 0xefc0288aa7083a 0x90a025c04b0002) (w 0x5240cf81e103be 0x90c0f288208293 0xabc12141df8556 0xb4e2cc867683e3)) (q (w 0xbb62d0844b0b5d 0x1caa18bc3f708d1 0xd6639a87290096 0xd921b5c949033d) (w 0x1314465820907a2 0x9821c9c7a511ae 0x11fc449426181aa 0x47c52343bf88fa))))) (q (q (q (q (w 0x12a43e188dc8817 0x3bc02783508897 0xc221a8c7f90256 0x41440b430987a6) (w 0xf3c46b44698206 0x82427f448787a2 0x128c3e344ff8402 0xf1e1e380ac8a6b)) (q (w 0x16f229cc2271031 0xf9c355455d8d96 0x14240b787aa8b0b 0x17fe23e88a28beb) (w 0x56c4f4822d0365 0x9be1d6826e8c0f 0x20ea1d6c9a71351 0x145c1b346cb8b9e))) (q (q (w 0x10601f804086cf 0xa5e410829704b5 0x1e2a28bc47d0f7d 0x10840c147338432) (w 0x1e2e218842d083e 0x1eae07784a91401 0xe543fa85f713f9 0x10862c1841f0842)) (q (w 0x131c24784c10779 0xef637e86fb0e06 0x279426583cf0d41 0xbfc2d982ed05f6) (w 0x253c153812314d2 0x1a8623986f50e06 0x1a1c2cb81ab07b5 0x2002343c5c90f76)))) (q (q (q (w 0x1a8437947c3882a 0x1f0c37f86f10d0e 0x1a8437f46878df2 0x1ac2350c6f90f86) (w 0x1f0c37f847310a2 0x1b405446b18df6 0x2a637d86f900ea 0x114426380fd102d)) (q (w 0x13d2228c49108be 0x21a42d544f58922 0x26cc2c986f08f8f 0xfdc1ba836f004a) (w 0x1c0c335866d0c36 0x1c24245848f0dea 0x191457b466d8922 0x1bc44d9866514ea))) (q (q (w 0xdd41b780250b26 0x1c041a486f50e06 0x1f1a332c4910e12 0x15e433283f7097e) (w 0x153c0de820509fa 0xd2437a87030cda 0x1c04245848f0922 0x19b60b584fc8ccb)) (q (w 0x2c2a487d5140d 0x108c2bd83490a0e 0x6c42dd47c7884a 0x1bf20d8c5c7093a) (w 0x116c42947cd8b22 0x20661a289628fe7 0x20f219ec33d0871 0x225c2f444398246))))))))) (q (q (q (q (q (q (q (q (w 0x166c3ad86f30246 0x1bfc2c586fd08e6 0xfcc26445e983de 0xe5429f82ea8993) (w 0x4bc3ee475b8cd2 0x29a4379483d8ba6 0x16d42e4865490a3 0x297c1d181628cab)) (q (w 0x14741068331071a 0x109c2cc83de8747 0x2206093872290af 0x69c446c5990df9) (w 0x220434081250e3a 0x142436a8a870dfe 0x17a438388571552 0x228a42bc5970e02))) (q (q (w 0x215c37d88819446 0x2a3c0bd83fe9127 0x7c4316864903c2 0x1d440058a3d0c22) (w 0xb1c44986f91552 0x235c50e85bd092e 0x1bf437a870315f2 0x1c1c37d80530b3e)) (q (w 0x165c42b84bd0bd2 0x15fc4a887c683e3 0x1bd438187ad0f46 0x2a3a1ffc5e90e0e) (w 0x116c09584d507e2 0x2b8430888170c5a 0x2c1ff8489092a 0x1c0c37c8aa90ea2)))) (q (q (q (w 0x1bf42f487070dea 0x152c42b86fb00a6 0xffe2cb87010a92 0x1e94244812b15b9) (w 0x7c444083fe8f8f 0x29a20f8c8570df6 0x14c37e83ff8922 0x1bfa42bc8570df6)) (q (w 0x38a0f8c85703e2 0x1e8c2fb8045084a 0xfdc2618395119a 0x130e0d6839481c7) (w 0xa9c2fbc6a90995 0x7c438e46a988e6 0x1a86350870883e3 0x11bc26283b10b55))) (q (q (w 0x1c76248871c90af 0x220623984c7111a 0x1eb40d6842301c5 0x1bd438184c50f46) (w 0x165c380850704d6 0x1c1c2cc86fd1102 0x166437e871d0bd2 0x105c03440e388e6)) (q (w 0x114405d40698482 0x121c2cf88570b5e 0x2ee262826b0dea 0x1c7405d86870e11) (w 0x2234071826b08e6 0xc440d5827a8177 0x174c09782db066e 0x7c4379859701c7))))) (q (q (q (q (w 0x1b3205dc0bb0dfe 0x142446584fd0afe 0xd0c1ad870102de 0x1fec48c85bf06aa) (w 0x1c1c05d86f10dea 0x1c020d5c59f0bd2 0x16e41a1835b0fce 0x1c1c05d86f106aa)) (q (w 0x121c1fe41f18bd2 0x215c42784c50242 0xb2c305864b03e2 0x1c0c37c893d0356) (w 0x167c2d785ab03ce 0x2ec37886fb08d6 0x108407e82168357 0x79c42b884f10d2))) (q (q (w 0x15342cf85af0b56 0x40c21841f188d6 0x11ac2608325042f 0x7c4246886906ab) (w 0x1bd438181ab0a9a 0x16ac0f386f10876 0x1954384859f0b5e 0x1bec37f846b0176)) (q (w 0x1ffc4e041ab8daa 0x14342cf839d0d9a 0xf7c20e84910a12 0x195438481ab0dfa) (w 0x1bec36a86ff0e06 0xef20d5c5e90e0e 0xf7c286846b0246 0x17a436a87070df6)))) (q (q (q (w 0xef616185e083e3 0x282437987cb03e1 0x6ac37986fb08d6 0x92c14341ab8dfe) (w 0x2a0a0f8c5a70592 0x2a3c020805f1472 0x1061a28819091e 0x1c043a885470fcd)) (q (w 0x1224171858f0b86 0x17a438380bb0de2 0x1d42143c5c90dfa 0x249c4fb43df8b1e) (w 0xa1c1ef84410afe 0x2ec36a86f106d2 0xa1e02986fd0e12 0x109c37c80a90d61))) (q (q (w 0x2a60d58709050e 0x1c1c38086650fcd 0x163c05d86f10bd2 0x1bf41ef86d50df2) (w 0xa1c2fa8a2a850f 0x14c37e83df14d2 0x1bc437f87070356 0x1c2405d85e90daa)) (q (w 0x1a82143c0a90de6 0x2a4379828706d2 0x2bb401b87008153 0x5242f242878b3e) (w 0x20ac1ca816f02ea 0x13d437a82870fea 0x215c3d28a39132a 0x114419a859f0922)))))) (q (q (q (q (q (w 0x2ec37880530dfa 0x1020a4c6d50e06 0x1be42f8882b07e6 0x265422888570292) (w 0x167c37e849109ea 0x1bd438180a900a6 0x2ec36a86ff0de2 0x28aa020c1ab084e)) (q (w 0x1c1c02086d50a12 0x1be419a80370bd2 0x104284850d0e02 0x17a438386d50356) (w 0x1704379821f006f 0x14c37e80bb0de2 0x10601b85290dfe 0x14a42af83350709))) (q (q (w 0x1bcc01b804100fe 0x1bfc02986fd14ae 0x10d2020c0bb0de2 0xf4416587e301fa) (w 0x255c46b87a5098a 0x1bd438184c710ae 0x2914235885303ce 0x2a605d86f10b3e)) (q (w 0x1fd426083b5042d 0x214c0f386f50e06 0x1bc42cf8a4508d6 0x2a4249848d0176) (w 0x132c08e87228153 0x1bcc11e857107e2 0x1a0207ec0370dfe 0x15bc204821905fa)))) (q (q (q (w 0x14a407e82f10baa 0x24642a388530a76 0x10437d846b0152 0x1bfc2f485b5006e) (w 0x1bd438188688083 0x16bc42981e70a9a 0x10437c83550b3e 0x14c2cf85af0df6)) (q (w 0x3f637f87fb0dfe 0x1bec07e80a90dfd 0x14c37d846d00a6 0x1b1446640a98dfe) (w 0x5262398ac081fb 0xfcc37f80a90dfa 0x215c4ca80fd1056 0x1c0c3d284510596))) (q (q (w 0x167c24886f90dea 0x2a437e80bb0de2 0x212a07ec6ff0082 0x151c415857108be) (w 0xb842cf82cb132a 0x1c0c1f883f707e6 0x295c379823d0dea 0x2a437e85070a0a)) (q (w 0x1be437f80bb0de2 0x1c1c07e8aa9006e 0x1bf40a480410bd2 0x200a020c6ff0152) (w 0x28b438440a98b92 0x214401bc0370082 0x1aa207ec6ff091e 0x1bd40918a690916))))) (q (q (q (q (w 0xdc37980fd0dfe 0x3f609186a8806f 0x1f32054c2e30151 0xde0208709006e) (w 0xda020c1f50791 0x129c2dd41498362 0x52437d804b0dfa 0xdc2e385e90e0e)) (q (w 0xda0a4c0370256 0x28fc37841ab8256 0xa9c0a487090176 0x2241f080e88363) (w 0x23c01b8ac908ba 0x22ec37d41f5812a 0x155403c88a703ea 0x6c408f86810832))) (q (q (w 0x1c2401b859f054e 0x6ae37981ab0292 0x16541a18adf0e01 0xdc05d86f10ff2) (w 0x1bf40a487090a1a 0x17a438386fb0096 0xb5438041b1806e 0x12a4224834306b6)) (q (w 0x2ec37885e90e0e 0x1bf40d886f9006e 0x1c2401b86fb0096 0x1b542f487070292) (w 0xdc20a87c68363 0x7d605d86f1058a 0x1be428683010fe1 0x167c193853703ea)))) (q (q (q (w 0x1b540d880530dfa 0x52438482c50356 0x1c1c05d86f30de2 0x25fc56f40538bd2) (w 0x12a437e40bb8a12 0x16ec08787b28293 0x14c17887e90ba6 0x5220d5c037097a)) (q (w 0x16ec0d586fb0096 0x1fa42f487070ba6 0xdc25e805305e2 0x14e1f58ada806f) (w 0x272c07580cf0ce9 0x474090868f1296 0x5263bd846d098e 0x173c18782b10621))) (q (q (w 0x4d435e88288357 0x147c4d681ba8363 0x7d611e808502b6 0x236a10bc16706d5) (w 0x4dc01b421f8956 0x11f425087c4850f 0xb564f480368563 0x25da170c3b310cd)) (q (w 0x25da17ec4a10956 0x135c26d847d080a 0x5bc2ae4355893a 0x1f042db435b858a) (w 0x16f41ec886886d7 0x11fc19e43858f4a 0xece3228430867b 0x267a1e4c2991275))))))) (q (q (q (q (q (q (w 0x27bc2d983d1876a 0x226c2bd80cb0856 0xf7e122846b148a 0x21dc218802b133d) (w 0x11fc19743e184b6 0x13043f2432f81b2 0x764171828e87d7 0x10262268606851f)) (q (w 0x2b3a21ac2ad0485 0x138a226c5d3082a 0xd2c3b6445d8472 0x1aac1b3818489c7) (w 0xccc1cb800f00ea 0x11fc41e400f889a 0x136c4de88ae830b 0xcce20a85d3025e))) (q (q (w 0xd9e3c2804b0ef1 0x1af2007c00f0665 0x1f72199c6b900a2 0x174c0978453090a) (w 0x25dc025874888a7 0xc843cf80e2890b 0xea400c801d063e 0x136026827a81c7)) (q (w 0x14a411a85750271 0xa441874139847a 0x167c3d282bd0b5e 0x1f7426d845b0912) (w 0x10542e9803b0252 0x174c0718139084e 0x17fc2298593082a 0xee2cc800f08a6)))) (q (q (q (w 0x147422e81630419 0x12c3b840e38ba6 0x164c2ac41398efa 0x8f42cb8213046a) (w 0x38a109c3970ba6 0xccc109812f10f2 0xec2cc81850ba6 0x4bc24e400f801e)) (q (w 0x159441a403b8ba6 0x1ad443c84dd0ad2 0x174c18882391006 0x164c3b5859f102a) (w 0x4bc46c829105b6 0x3e00786b50ba6 0x1aea071c26b0aad 0x420e864110b2))) (q (q (w 0x1d8407185990ebe 0x2b943b540e3801e 0x1d8401b81371356 0x1daa09bc6b50eba) (w 0x4a409b88990b26 0x38e007876101c6 0x90c09bc1e504bd 0x10243f741858556)) (q (w 0xff434d853e8427 0x215c1c942358762 0x205c157829b08a2 0x205a199c4730b3e) (w 0x8d21c9c7a50f72 0x13140f384870242 0x11cc263881710a6 0x12440fa81d6846b))))) (q (q (q (q (w 0xdc2cc82350912 0x4240876e83af 0x1b0443285970e76 0x7d42cc877a83eb) (w 0xdc071800f03ae 0x186c29e860a81c7 0x13f41ea854f0cd6 0x24f42bc85a109f6)) (q (w 0x1e5c23985b30b5e 0x164c3ce875913aa 0x18ac0fc859702fa 0xa443c081650286) (w 0x1b4c09f827a82fb 0x4fe159817d0b26 0x27520bec03304c5 0x165c28286d30426))) (q (q (w 0x42cc878483af 0x3c09f817d03ae 0x38e01b80e30b26 0x21f209fc34b0e25) (w 0xd2c394417d8ca2 0x7d62be89b083af 0x16120fcc3ed0a05 0xbb43544213882a)) (q (w 0xab423985b2846b 0xa4e15f82928753 0x11ac150817d1135 0x9cc02283a082fb) (w 0x63a13ac24504ea 0xe86150818f848a 0x1d3a132c265006d 0xf5613580070556)))) (q (q (q (w 0x32c1ea425784ae 0x49c26843d58186 0xe8616283a087db 0x217a079c0f30219) (w 0xa9c36c410d8522 0x1026153872a87fb 0x2ac05381ed0119 0x91412b8276814f)) (q (w 0xaac00185ac83db 0x205c08282588007 0x95e153824505a2 0xef2228c5870ddd) (w 0x127c0b443bd857e 0x1166258845888a7 0x14d40878a6d02d1 0xda22ec2f11562))) (q (q (w 0x16443774481952a 0x2fc4fc8a6089a3 0x27bc2d7886f0af6 0x11cc27ec245055a) (w 0x9a40af828e8a07 0x6d428180370c56 0x1b6c2e48a0d0906 0xb8c05e84bd0d3a)) (q (w 0xa3e2968036836b 0x6d634e81b5135e 0x131c08e84fd050d 0x134437181b50912) (w 0x1bbc34e86db08e6 0x1a741a5828e836b 0x6d637781b50dc2 0x1b5a1bec41d06f9)))))) (q (q (q (q (q (w 0x6d637781b50b26 0x136c26e84ab0a25 0x5a425084d68907 0x127424184050a26) (w 0x1b942e5845c8907 0x1b8a296c6ef036a 0x1b8402585378b22 0x1b9454b86ed0a5a)) (q (w 0x1b820dac6ef036a 0x174c371805108ba 0x1462268a970dda 0x196a296c3571271) (w 0xdc4e18a0312da 0x1b940da88990252 0x4371405180a2 0x25bc429453d8dc2))) (q (q (w 0x167c235800b148a 0x11522aac493091a 0xfcc25f861b0cd6 0x258431f8a3c88ab) (w 0x211225fc3b9023e 0x12fc4ac811f0c7e 0x26c405788170772 0x145c2cf80370542)) (q (w 0x5a433f86d90dde 0x103c20c85d30b8e 0x1ba436d84d509ae 0x155e372812b0a26) (w 0x21143df8003006d 0x15662cf8a730b06 0x186c41586051509 0x1ba436d84670abb)))) (q (q (q (w 0xa9c121455f8756 0x1e8c10745598ab2 0x157c2118817139e 0x1ba436d85590aba) (w 0xb1c16283ab0b3e 0x1e9408786d90582 0xe8a107c12b11ae 0x83c36f832f0b2e)) (q (w 0x1e9408786d91566 0x12bc25186ef02d2 0x4ac28985570912 0xff4477420f8dca) (w 0xcbe3a3870c858f 0xe8e54b81230db1 0x226a211c48f0991 0x292436b44c98542))) (q (q (w 0x7f42d289408aaf 0xa2acc2fb05fe 0x161c452455d8b06 0x162c23983a3098e) (w 0xcf606b833c8747 0xbfc4d881dd076d 0xe4214ec29d0c7e 0xa9c49443918a2a)) (q (w 0x98e1318036876f 0xda133c267006d 0x36401b42b38566 0x9a6134803681b3) (w 0xda067c0cf006d 0x94415c40d581aa 0x56e0ad80368573 0xda0afc15f006d))))) (q (q (q (q (w 0x9440b1416182c2 0x72e12881ca82c7 0xda2afc7bf006d 0xb401b45638ac6) (w 0x159647a8036805b 0xda2b7c87f006d 0x1c3c01b4575916a 0x138627080368b0b)) (q (w 0xda042c085006d 0x25b401b45a58dee 0x16e645b80368b4f 0xda140c281006d) (w 0xfa401b45bb8fde 0x13de27b803687d3 0xda04ec09d006d 0xfbc01b45c19356))) (q (q (w 0x1756414803687df 0xda09dc13b006d 0xb6401b45e9932e 0xf3612883cc85b3) (w 0xda28bc517006d 0x6c401b426184c2 0x5260a480368363 0xda0d5c1ab006d)) (q (w 0x94441a45f59326 0x17fe432803684a3 0x2b201bc391006d 0x14741c340ad8826) (w 0x163c3be4391882a 0x6c412283cc8827 0xf6417741b18e2a 0xbbe2cf85bd0f4a)))) (q (q (q (w 0x39a116c2d50459 0x97a1e6c3110bda 0xfa22dec0cb0ea6 0x1db409781b10696) (w 0x15a412841b18d7a 0xaf418888030472 0x4d41aa84890f4a 0xab4121853b0362)) (q (w 0x8e62e985930f0a 0x116c128c8170f09 0x4d41aa84dd05fa 0xab411c85d30362) (w 0xfa201dc1b10076 0xee35e803b026a 0x13a211cc2c90f5d 0xd562a085770776))) (q (q (w 0xf8a1ddc8990ef5 0xf8e25582dd0b96 0x140a01dc03b0ef5 0x11221f4c26b000e) (w 0x26442f144b7896e 0xab444d4503958a 0xedc2e98ace8ad3 0x1644496859f0b5e)) (q (w 0x11f423f84150462 0xada118c8a308b6 0x205c48c87a508ce 0xadc23d8816856f) (w 0x1fd448c42b7854e 0x15de0988286876f 0x11ac21882e107c1 0x246c1f042e18b3e)))))))) (q (q (q (q (q (q (q (w 0x4844c743e190ee 0x51e0a389688b97 0x16c60dd85b10365 0xcc42a0851d09c9) (w 0x181e1dc853e8bdb 0x1cac315c0d91435 0x192e0f787828c8b 0x158e04289ad0ac5)) (q (w 0x59409282cd0d1d 0x192c3bd885510c2 0x1e0c2b18783058a 0x149c2ce42cd8e56) (w 0x238413345638f06 0x158a328c0d90b3a 0x11ac37542cd859a 0x19561de874a8ac7))) (q (q (w 0x9d606582751042 0x1e0c16685870f09 0x1c542c68782859b 0x8442d842cd859a) (w 0x173c2938803075e 0xb342c486bd047a 0xb3409487830b1a 0x1a3c11388128423)) (q (w 0x84437182cd824e 0x846094872b0812 0xebe32584730ef5 0x99a293c5870f05) (w 0x149c12845b1828a 0x9461d782f10812 0x1e0c10886bd0d95 0xb7a1d7c2510e56)))) (q (q (q (w 0x1e0c10881ab0d7a 0x1cac1d782b30d7a 0x192c1dd41ab84a2 0x1e0c2c387850356) (w 0x1b8c28484128357 0x81410488328423 0x27bc2d1861884a3 0x2a43c243af8b5e)) (q (w 0x71431282ce8153 0x5bc05e83cc838b 0xa44108877d10de 0xb8c2e4830f0b1e) (w 0x2a43c281ab0dc6 0x2a63c286bd050e 0x191406c82cd01d5 0x1dea108c5c10522))) (q (q (w 0x39c347812b01a6 0x26b454f875f1476 0x844371815b010a 0x1fdc42d421181b2) (w 0x1a3c3bd87cf011e 0x47408f8123057a 0x1ccc17882ff05f2 0x26b40ad82a70bea)) (q (w 0x26b439942cd810a 0x39a1ddc15b010a 0xa9c16683bb1026 0x17d2166c085135a) (w 0x1ec05580e7011e 0x6821ddc127082e 0xf3607380590b62 0xf34209c9cb0be9))))) (q (q (q (q (w 0x163c286877d02de 0x1e1409383bb0ebe 0x86411382c50d1e 0xa9c0d582ff05f6) (w 0x1e121ddc2cd0dc6 0x1df417a858f0092 0xf340a2816f034a 0x1ec3af850d04ce)) (q (w 0x1d043bf80e700b2 0x47415382cd0dc6 0xbd61dd84130356 0xeec17a811f0d1d) (w 0xeee11383c485eb 0x17d42b788b30799 0xeec34786bd00ca 0x1c542cb877d0a12))) (q (q (w 0xa9c16686e305ea 0x1a3c09380ef0356 0xa9c16686e30776 0x17d403280ee859b) (w 0xb34395813101d6 0x214c4b785ae8263 0x123426583f90b3e 0x52423681210926)) (q (w 0x5263bd87410efe 0x1a3c10881b10eda 0xb3439580a90262 0x164c0a4878485eb) (w 0xb3439581b10eda 0x4c6098868f0422 0x4c438a812905e9 0x392098c2cd0e56)))) (q (q (q (w 0x206c13c8047049a 0x17cc0b78509128a 0x11e162860f06ca 0x3960df860715fd) (w 0x52609485b50151 0x524108c5930e29 0x4bc2ea41498e56 0x131c2478234859b)) (q (w 0x8d637186e507fa 0x15a217ac57d0b59 0x228c22d880d017a 0x1e3a19ac3350aca) (w 0x22643d043bb902e 0x48c36d8234879b 0x11cc11ac6e50db2 0x124419943f9897a))) (q (q (w 0x105e19a86408827 0x1b6422ec5d308b9 0x149c19986e48a4f 0xcce36d86d9036a) (w 0x289c10785970c81 0x2acc15e845b0256 0x1b942da87a5102e 0x171c0958482841f)) (q (w 0x29a4372820f0dde 0xcda107c333054e 0xcbe254832f1402 0x35c0328091014d) (w 0xe5c34e84ed0266 0x24609980eb080e 0x242a053c5c7107d 0x1bbc40b847b08ce)))))) (q (q (q (q (q (w 0xbec11282bd014e 0x1b641fe811f02f6 0x29e1e586db0dd2 0x10142e988d5041d) (w 0x4d4028832f0dc6 0x246048867f014e 0x144c29287d102d1 0x19fa053c4150122)) (q (w 0x90c0578419097e 0x12242d7812b09aa 0x167c1fe80a7041e 0xcbc37186db0dd2) (w 0x117436c80910a26 0xdbc1918432814f 0x1b9c20b834902d3 0x24428983f10b1e))) (q (q (w 0xcbc37180a70dde 0xcbc25784d2865f 0x171c04885130dbe 0x1bbc41680a70dde) (w 0x2460488513014e 0xfe2053c0430bc9 0x144107432f85e2 0x24437281b50922)) (q (w 0x1b9421d832f0db2 0x1bbc29b820f8122 0x262421e87fa865f 0x198c33388690bc2) (w 0xcce2d4853f0a9a 0xd0c02c874306e5 0x226419743cb81d2 0x1342197c0910dca)))) (q (q (q (w 0x11cc1fe8407902e 0x83c37180910dca 0x24619780d91436 0x29a2107c1e70665) (w 0x168426580fd079e 0x105e239832f8b5e 0x10f604881ef0dd9 0x1b9404883a30dd9)) (q (w 0x24742b04091887a 0x10f62c685568747 0x1b8c3d285991565 0x16d404886e10096) (w 0x20242df445d8dda 0x11743728a4508d6 0x10f404886e10b3e 0x237c2078452887b))) (q (q (w 0x174c09a8a6b09ae 0x13bc320853d081f 0x2a5c376809100a2 0x83a229c43d0db2) (w 0x11ac429885704fa 0x83e2cf87a5148a 0x1b7c229845d8dca 0x1ba421e86d900a2)) (q (w 0x10f604886e10db6 0x10f40da8a690db1 0x120e21e84d088a7 0x12c25fc5870dd9) (w 0x114c37284830dc6 0x244370843d0dde 0x12c2ca86e2887b 0x162437680910dc2))))) (q (q (q (q (w 0x1ba422e843d0dce 0x24437086df0db6 0x114c2c786ee88a7 0x1b92229c43d0dce) (w 0x1bb4371804b07f2 0x165404886e10b12 0x10f4373845300a2 0x10f61e7875a87f3)) (q (w 0xb1a0b0c16104c1 0x98604886e1081e 0x1e2c4348103062d 0x1554429834d03ce) (w 0x1234249846b148a 0x1b9218bc59f0a0e 0x162c376831704c2 0x24437086db0dd2))) (q (q (w 0x9862ca86e707f2 0xd3604884790dc1 0x49405e8a370cfd 0x193c24c84c10862) (w 0x182c1c5838f076a 0x253c21d86e9108a 0x24437080510db2 0x79c02886d9155a)) (q (w 0x167c1a685af10a6 0x1b9c13086df07f2 0x7ec45842618b2a 0x984268434d927e) (w 0x3f61c780fc84c3 0x124423581b50469 0x1b8c1fc804b0dca 0x8d604886e104c2)))) (q (q (q (w 0xb1c3774261897e 0x8d43768a9704c2 0x1b8211ac0910dc2 0x8d422d809106f2) (w 0x1b9c320822884c3 0x14ec37487d7108a 0x107c1918325070a 0xa6c46284310afe)) (q (w 0x6d42cf85af055e 0x1ba443b82610db2 0x1b7c11a845b0db6 0x24437081ef0dda) (w 0x2f450f83fc836b 0x8d422d8407036a 0x7bc376804b0dc6 0x1ed20dac0910dc2))) (q (q (w 0x9d2022c833008a 0xa84264824513de 0x53c301831c8453 0x15ec3b3841b0dd6) (w 0x132406582a1148a 0x9862be89ee829f 0x53e1508a45029e 0x15344e780fd0665)) (q (w 0x253c2cf881710a6 0x6d41cd823481fb 0x2441cd41b58122 0x114213ac4bd046a) (w 0x12c3768a97058e 0x9d437280910dc2 0x8d650782348123 0x8d4377812b1425))))))) (q (q (q (q (w 0x24437182750dca 0x1bba048c3fd036a 0xff411a80910b8e 0x6d402882750dca) (w 0x1c281861280a3 0x109447f409184d6 0x9ac00383ad04e2 0xb0c15f8090836b)) (q (w 0x8d61a486368123 0x20ca138c08f09c1 0xa1213ac2cb0bd6 0xf5a142c6430c2e) (w 0xa6e2438549092e 0x142163c8910b5d 0x10a415442cb8b76 0x104214ac295129e))) (q (q (w 0x84053431d8a1e 0x21da053c37706de 0x7c4002433388d6 0x21bc41080c50202) (w 0x167c40b81df04ea 0x111a002c2ad048a 0x11ac3894379858a 0x1c4c0258714870b)) (q (w 0x56c028438f8e2e 0xf5e0938882875b 0x1421fac49307e9 0x35450d41bb8376) (w 0x116c4bc87da87f3 0x122409e84d70102 0x3bc2e981350f4a 0x174c55c830f057a)))) (q (q (q (w 0x4d42d3865f06d2 0xb8c0a984f8861f 0x4d42d384a7050e 0xc3c226865c87fb) (w 0x4d42d383fd0cde 0xff62c28050861f 0x33c13244078a1a 0x18ac1fc830f0d12)) (q (w 0xa1c3c7440f8262 0x106e1488479102e 0xc3c3b786c1081e 0x4a4315813107f2) (w 0x103e2838944861f 0x14343c3803700a1 0xb6438b40378a0e 0x10a62c7878e85b3))) (q (q (w 0x5bc0cf814504c5 0x142223c5070432 0x106c1858447045a 0x166438b85950f0e) (w 0x1e345018761002e 0x762116c76f0b16 0xb5600b82d507de 0x10bc0d0847705d1)) (q (w 0x98c05e81450f16 0x2dc2c1878904ca 0x103c1a3827904e6 0xf416a805102de) (w 0x1e3415e8a030ec2 0xb78b16 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,67073766473773),(2,38387305874357557878235154),(3,1491011),(4,10847144930335655264275),(5,572014332448677958),(6,1805979735667294212),(7,1013416031312355400),(9,119860593524869),(10,15101190279),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(22,103363288014900),(25,139649050722388),(26,1062966073715097741),(27,4543784698247858677697200758792244),(28,1044951675205615765),(29,963876435411075158),(32,15905955972),(34,34088551882759),(35,1416262035217472893586792406134290453312667689),(36,38387305941911552959955004),(37,123703179010133),(38,104465886683271),(40,1376296),(41,126457260597391),(46,807167736395659413864101257225),(49,2656412220204165152772),(52,905329638712156295),(66,11342602292),(72,144297005019199964729108640402231269670916),(75,468430989786751023),(76,14905446628856175190060),(77,67),(78,905329088955678772),(81,8523620417),(82,6493974569610130817159),(83,1012666387158558897180176982034),(84,7896075746245157240887),(86,7563957791725995524232),(87,572024227247915055),(89,140202765762656),(91,167636340862740146517827734651963582535626290469724212),(93,549710361891531115279700910121),(103,10000425012),(105,6510157841),(106,10000310324),(108,14295408692),(109,468412297619251205),(110,1044942876696084540),(113,869295341517209652),(114,200117357862965),(121,698108523804098572),(125,1573027),(126,38387305919407849011167297),(127,468425493705203782),(131,51130982113313),(133,51131653275669),(134,103910359081028),(135,1013427027905618080),(136,97926828689894800309157892),(139,51133398310982),(141,88517196365909),(152,14362001460),(155,490925348289355796),(156,8486515701484524347494),(157,14295523380),(158,140752589668497),(159,116560446799925),(163,4021858611570007154696),(164,140202094542912),(167,29319845709410424907538472),(168,1315079681447600132),(169,1148544913472233662),(172,262472607473139170062973124652),(173,11342749748),(175,11611185204),(176,12617556020),(177,774711505958502453),(180,8117526716332806578246),(186,468430991934283783),(187,727940178971566247381821734952),(188,8560027897719624876040),(189,4362469393),(190,1044888445568688181),(191,7010586963918794817544),(193,262470492295739760873408970758),(194,69822545502228),(195,17114456257),(196,1035923583082487942),(197,1035927981732978822),(199,2398355985748178935849),(202,968354193227153534),(211,572010484829167648),(213,14362280022),(214,468430991934496847),(216,1013427578131193942),(218,144296839149674033711134568686998706774020),(221,1044931881580167208),(224,1153061705090981983),(225,391858251249393671),(226,38085074315869460088864812),(228,14647097636781151133702),(229,12886450229),(230,17614238560735380225243086713983975468),(231,50583239565331),(232,12886450351),(233,463918595878346759),(234,1335399),(235,116561117970485),(236,102266259734690),(239,69822679785517),(241,2576128489248662452534512252690452),(244,4362412049),(245,105016045478050),(246,262459913014059858620387049476),(247,2040033),(248,571990141984759834),(250,59377990410291),(252,8560329704324594188454),(257,30239925592079),(262,13758963876),(263,38387305919408949328158786),(264,140202094542902),(265,77379812758006898846072968),(267,3837170492802037260324),(270,7248511027),(271,1153061707440578720),(273,3959857188),(276,262471096795574577133821272104),(277,32038895664264827462058000),(278,4543792129515056627042088248934452),(280,123709488275657),(281,936860884424458385),(282,5192928275054083547768540939870249),(284,21103644531930654356122563617545666566),(289,8523710524),(292,1044941227764793508),(295,140752589652113),(296,61026586763311),(299,69823350890549),(301,30240126828564),(302,3394583748519789887508),(304,67626139557933),(305,12617809972),(306,12617678900),(307,11007066164),(308,103365100077108),(311,32039854998555396451901444),(312,671116068668473396),(314,572024226576769071),(319,10939777126),(320,7416460405278927552564),(321,12952723541),(322,144297005485757288962770558487691243569168),(323,1148524018724503604),(326,1117016417612955768),(327,140200685879348),(329,35738087776288),(330,382843905840209973),(331,32038969437732522441342982),(333,572013783364001862),(334,35737685041184),(337,35737148137504),(340,32989308690452),(344,1148541614736187585),(345,106115557072948),(346,1013430876867526816),(347,314468810313168049529332179006),(348,103916332482613),(349,8302025743298712887456),(355,117106176131093),(357,12616892456),(358,123708011462708),(360,69823350890528),(361,968354193227153462),(363,1148524020670759074),(364,67706967201908281382977588),(367,106115691282594),(368,314466089565883026525785522196),(370,105015642783906),(371,140200551743650),(373,7248502869),(374,6376087612),(375,314468810054886610900305330238),(378,7248248883),(382,9408852910117939150934),(384,314470321507367581710836752428),(385,463904850171043881),(388,8523472967),(391,869268401804722228),(394,80273342496835),(395,2576165633193603891836080160841794),(396,6161680951611394547785),(397,2150145892881106406623418683408388),(398,1148544913673683120),(399,887298196832829572),(400,896305396087570564),(403,67074571878445),(404,88254721147695765486141477),(405,1459208065542299652),(406,1459212463857246212),(407,3579082717753617383456),(409,59380138156052),(410,1745097),(411,1843336),(412,127556839014533),(413,123709353992340),(414,123709353992325),(415,119861063303365),(416,954875284611965060),(421,696373),(422,4685968447862754123823),(424,123709488218312),(425,12027736546106405347334),(426,1153049061714428068),(428,9150598488138068787264),(429,4685968447310448222249),(430,116561118134333),(431,127008694149255),(432,866596112242166784197556568142),(433,15839592611),(434,4095636594410358423596),(435,9371959417022582866041),(437,391853303446970375),(438,5704925252),(440,9999671349),(444,4685932398172464144437),(446,36875632104527553310081096),(447,123708548628676),(448,4685909891720541708343),(450,954863183070994486),(454,15101141125),(455,7896161326732369723446),(456,123708548628616),(457,7121235933955757949020),(458,15053020595190753755202),(460,923326993851793540),(461,15034196180),(462,69824827506767),(463,932334193106534532),(464,571992890495377449),(465,14456693254145746799237360753293197318),(466,986377388634980484),(467,6107603004),(468,7248551989),(470,11073388584),(471,2150163217090148449205513728860164),(473,13429720628603176452116),(475,2576138398512259912545276376047660),(477,1144037457097621564),(478,14352044306644888641580),(479,8302030245798761529416),(480,76775349870719781284741294),(482,35738154827793),(483,66800826302577616448790664),(484,6174498869),(485,7859209279696978903113),(486,1144050652847808565),(488,490931946432856068),(490,262468980252917933260457435157),(491,122059683774609),(493,140754602696880),(494,8523522101),(495,3579051195854425088053),(496,27808430121918414939586580),(497,9408852901320436670624),(498,1153045214564843713),(499,9445746390018014355616),(500,436896996302168104),(501,101553347930357050122698768),(502,114358941220999),(506,572010485164662801),(508,12953100340),(510,9932537896),(511,69825498636353),(512,46733808115765),(515,666599272351342644),(516,117660629778493),(517,35738288988177),(518,1044947826982289544),(519,36573806401422976568713257),(520,9408884439714115485872),(521,69825498636354),(523,436885452101222432),(528,21103644581454906052675932435790618668),(529,436896997912944672),(532,127008626425952),(538,8523710517),(540,6510215233),(542,1010191112096354316499278118956),(549,1153045214095057056),(551,105561572507702),(554,172883715272960446481429991568464832700482),(555,5704704053),(556,120960977658043),(560,123314344747336098625716290),(562,468396903785209861),(564,8523096085),(568,53331481927712),(576,14295498804),(578,68010121097625910757654649),(579,8523489359),(589,15570673828),(590,1153045213960839328),(603,17114521798),(604,123708951216273),(605,14295834787),(608,53332018831392),(609,8275485593014081778220100504617026),(612,50581897388052),(614,3911169165218134999084),(615,38387896246746154290192452),(623,140200618278976),(624,81922609545268),(625,117661971955765),(632,4685945929314257789010),(633,123709756612801),(634,69825498636335),(635,1044951675205615668),(638,3394592759017713868840),(639,468430990793498671),(640,7248289851),(641,4516045199707470388600080980147937699560570884),(648,5704917069),(651,123709756710964),(656,1153045212618539184),(658,123709756711120),(662,14430101705),(666,1153045214363558048),(668,4685765758937326682129),(671,200118431744044),(674,1153061707440439407),(678,572010485164662857),(679,1648386740299874350),(681,302088200514816231442559287346),(682,2576128494387741050678936466931778),(684,17614096554156082120668584334258864148),(686,67075779764269),(687,14765695028),(689,486442091774746677),(690,14295793716),(694,53332153114692),(695,11611045940),(697,1153045212618424485),(698,105565935271988),(699,1148524018724380724),(722,14295531572),(723,10738622516),(731,391843407506776071),(732,1089588),(734,46733271146501),(736,14295728180),(741,6510190609),(744,35737819324452),(747,2804229396311381688324),(748,1751936540138848260),(749,1769950938648330244),(750,1787965337157812228),(751,436884902009708561),(752,1751958533056086060),(753,1823994134176776196),(754,1842008532686258180),(755,127554355675228),(756,117111142899764),(758,1679561),(760,31435871762645741338026025),(762,963852242866847796),(763,240188176235980160128348815392),(765,3219749),(766,3837386691974174941191),(767,905329639316275252),(769,3350821),(772,140202833797265),(773,1769972931565568044),(774,15839584420),(775,1783483730447679532),(776,14352044320389790793794),(777,1819512527466643500),(778,1842030525603495980),(781,14499618272979467206722),(782,14942340130748496445506),(783,3187007),(788,9408956494009484279928),(789,14295769140),(791,3219781),(792,3252549),(793,3318085),(795,633902377325937933076073472041),(796,3252551),(797,3285319),(798,29140078370836),(799,59927746158624),(801,14610298737421724516418),(803,572004986733994039),(806,3318097),(808,140754200207412),(809,3318111),(810,262462935697606831461552660484),(811,7416383839136319111304),(812,80273342496875),(814,900800198816596040),(815,954843394345042004),(816,864771401797632064),(822,3837386691973973663785),(823,1143994578694602878),(824,59377990410260),(826,963850593599782998),(827,819735405523927094),(828,1035908187637710950),(829,544994385696464934),(830,2150098844208105591415719610859524),(836,1008886589873487968),(842,1639360846528741420),(847,33539064520742),(849,71939646596767063437787270),(851,139654687866934),(854,262463237818372264576912883718),(855,1884323),(857,4058752127208774099017),(859,4464575966839121977352),(863,1013430876330262673),(865,7248511041),(867,47832447107091),(868,50583239622676),(870,67075914219597),(872,869298093988085922),(878,1117012568181407864),(898,572010483352567863),(902,1843348),(914,1153052362061652173),(924,3837314620635906121735),(927,12885778485),(934,53330676531260),(939,1116972980930379896),(941,123314344693284656625762348),(945,1035937873579024425),(947,50581561843748),(954,1116992771199770677),(960,123157584265312),(969,123153758814262),(973,1044958822098583748),(977,463922444504809545),(979,51682885672982),(980,59379802611780),(981,123709487841415),(982,463922444504735766),(983,21103644531929143198848045331077283846),(984,4538394495273078022217),(987,572010484694786101),(989,1581192),(990,9445656314170799628326),(993,17114603721),(996,123709488177287),(1001,144296838723723621971026709771024144056324),(1002,572024229194113079),(1003,15839584452),(1004,20272877106370138091793196425368715270),(1006,1153045214430568608),(1007,900801844728102964),(1008,4685950432362250117182),(1009,262470492037476332793191841836),(1010,101553347930352102320373776),(1011,4464607518426269147177),(1013,963858837386477632),(1014,1044941227764777096),(1017,14832099436),(1020,15101255878),(1022,38085074315869460290175015),(1023,50033618231368),(1024,17114603728),(1026,1013431426489106595),(1027,106114214813768),(1029,8188076085),(1031,110511657222289),(1032,15570600045),(1035,8523579452),(1037,571992890495352870),(1038,869298093920936096),(1039,69825162911797),(1040,32989040255012),(1041,14831550515),(1042,117111142457365),(1043,572010484829143110),(1047,38387195238940657437827113),(1048,35737685065760),(1049,34088551882790),(1051,1040451374985887949),(1052,3837233538248413872133),(1053,1153027620096721056),(1056,127556503158876),(1057,572010484829167686),(1058,4021867631414518071340),(1059,9150598490336890814584),(1060,76774980764688875326275726),(1062,15905841244),(1065,8523710556),(1070,8486403093895547002934),(1071,53332018757692),(1072,35738289086496),(1073,30240126844950),(1076,32947139699609123953328172),(1077,123709957939393),(1078,127556302217379),(1079,32989040254996),(1080,35737819324436),(1081,53332018855953),(1082,3837359656632179826705),(1085,6174695484),(1086,50583239688252),(1090,15503753325),(1091,53332018872340),(1092,831924723608170158329017245737),(1093,3837251556495415623697),(1095,35737685008401),(1099,572010485164728352),(1100,8523620405),(1101,50581561843732),(1102,59379735519302),(1103,572010484829044787),(1108,1153027620231053457),(1116,15905554492),(1118,8187977781),(1119,5839167508),(1120,5839167541),(1121,33249297426088228964261943),(1123,1144050652847767612),(1124,468400752277233669),(1125,314470321470415540720478142508),(1126,3837386689776091471910),(1128,212945636320753039272520499204),(1129,1747425245675167748),(1131,8523726942),(1133,1153045214564835488),(1135,1153045214095073440),(1137,1310853),(1138,14765695109),(1139,67625804152854),(1140,9445746381770133438626),(1143,8523522108),(1145,9999917138),(1148,17614380569785721819540063253036343300),(1149,106115355779234),(1151,463918595878494230),(1153,4058752127208035786790),(1154,71335183601388607151308932),(1156,4058752127208505663561),(1159,1315111018065862660),(1160,5704925237),(1163,12953510054),(1164,8523726910),(1166,47832917008403),(1167,35737685082148),(1168,106115690905654),(1171,3837386691973973729321),(1175,4685936901221664596009),(1176,876604),(1177,38085074315869460290191404),(1178,876636),(1179,32988905766931),(1182,753723),(1186,3837386676580274069545),(1187,29140413947945),(1190,6174416941),(1191,6174548027),(1195,69825297080375),(1198,292763115857453076),(1199,8560194582591139094664),(1200,69823350923296),(1202,108312969494662),(1205,243207025469734916),(1208,14942159966418610831366),(1209,3136266277794537988117),(1210,14905446628855839596585),(1211,981902380337037398),(1214,3837386668332527419400),(1215,14899929159),(1216,887284450118410310),(1217,1013427027099844741),(1218,6510329888),(1221,122056529363007),(1222,1004420928095387712),(1228,3837386668332997222436),(1234,463904850171019311),(1235,463906499438460975),(1239,3691421716),(1241,14647106643980540108804),(1242,53332153114644),(1243,6174449700),(1244,9150242665829321703544),(1246,1153045213558153376),(1247,67076383744045),(1250,127556503502957),(1252,8523620412),(1253,1187975),(1254,1212561),(1256,17114341552),(1259,55313042265356193239851081),(1261,4685936918815998386249),(1262,463922444504834121),(1265,53332421566496),(1266,50581897322528),(1267,1153045214564786336),(1270,81917643251765),(1271,50581092057133),(1272,463901001544704022),(1273,8523522113),(1274,6510256195),(1279,549493036112338997),(1280,122060220211335),(1281,13490192519),(1282,4362469408),(1285,1153061708313141438),(1286,1153061707239112879),(1287,14832099388),(1288,35737685082132),(1290,1013431976714698897),(1291,46733606707253),(1292,6510092350),(1293,1581204),(1297,14832099393),(1298,5903624693511411515460),(1304,5704802357),(1305,17614035657403322253988199937570127876),(1306,1013406682913554568),(1309,11342610577),(1312,14295867540),(1313,571987392802971689),(1314,67076719550524),(1317,50582702825532),(1318,382836208453361669),(1319,1008923424519667808),(1321,16712007905),(1323,572010484829003831),(1325,959374476796403762),(1327,76775349870719781553152165),(1328,163426221028544491710826299398),(1329,1008926177124515936),(1332,6510329921),(1336,633894821650777291323883446432),(1340,973052910991602402545413726274),(1341,5704745013),(1342,554657587949583221822182842406),(1343,17046528094),(1349,10737868853),(1351,97926828689898649003040838),(1352,1315075283132653589),(1355,2040001),(1356,896276805966422054),(1357,9999933525),(1360,4362584112),(1361,8486403099393105141824),(1362,53332488618001),(1363,9371981927318366920809),(1365,3837386668332997222408),(1370,7181353014),(1371,14295498899),(1373,69823350890544),(1374,53330676531248),(1375,1004372540053184550),(1377,120960910532814),(1378,2150098843603716459575852614696964),(1379,32039965665507936691077124),(1381,38387232159450402621153321),(1384,567511831393312814),(1386,67076048461901),(1387,3173137230899041058820),(1388,292763116192997381),(1394,12684615777),(1395,1013429777221664973),(1396,6510329873),(1397,34088820334630),(1398,572024229798355023),(1399,963875880353570880),(1400,1144030860094898229),(1401,572013783632502857),(1407,7248240693),(1410,105007723020320),(1411,468426593351049284),(1412,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc13cc5950f0d 0x1e345018761006e 0x2de3b7822d0b16 0x164035897d00a1) (w 0xd0c20783ac85ab 0x98c0a282d500ae 0x207410a85950f0e 0xdc11682bd016e)) (q (w 0x162c3c68a030ec2 0x4a4116801705b2 0xde098862b061e 0xacc16b84790775) (w 0x4a411680370522 0x5c31581310ede 0x16543b14037861e 0xdc09a87aa80af))) (q (q (w 0x1a6201bc131061e 0x131c2628393013e 0x27e10c806508e6 0x138432e820f0cdd) (w 0x286c53f809b01aa 0x155204fc5a7013e 0x19bc32f865912fe 0xfe4244809b0cba)) (q (w 0x27c2448a010c56 0x34c34c409f8b4e 0x11cc40b80b78ed6 0xb601680710522) (w 0xa1a04fc129013d 0xa4413142158d6a 0x9cc0a2857d0b5e 0x1640fd81fd0342)))) (q (q (q (w 0xbc449e815883f7 0x8540fd894d126a 0x14404f84730252 0x172c1fa8420813f) (w 0x196400f894d110e 0x11cc05e84e10cde 0x16440948a1b0b4e 0x27c03a806d00f6)) (q (w 0x27e01b81310136 0x4a42d385950cf1 0x7ee03a815980da 0x51410ac0cf04cd) (w 0x44143802c845b 0xabc1b2402d8252 0x235c4ab8817090e 0x12dc24480b7098a))) (q (q (w 0x20402784730892 0x213433742b3805a 0x19e4239858f0c1a 0xb41598065045a) (w 0x1adc0a2816703f6 0x4c404f81a50346 0xb60288059006e 0x1504018862b0681)) (q (w 0x14143b1860d09d6 0x165410a86788063 0x1424018807500da 0x14240ac403180a2) (w 0x15c018802f00a2 0xb60288131005a 0x1c8440b829104c9 0x19dc1c28577019e))))) (q (q (q (q (w 0xbe352862b0102 0x1c4018c0d30d05 0xb4a017c711005e 0x16640174057819e) (w 0x16640188710805f 0x286a017c02f00ca 0xbc036807500ae 0x1eec01b8131005a)) (q (w 0x1fc4038280805b 0x147c3f6402f86d2 0xc6016815b005a 0x21432e80d3003d) (w 0x1cc0358037005e 0xb6016803100f2 0x20ea017c03503ed 0x1d5a018c6cf0252))) (q (q (w 0xba01aca030b4e 0xd416f815f0a86 0x1b3c0188307060a 0x2a92017c1610b82) (w 0x1da4120869707f6 0x4a40b080350616 0xbc2e0877708d6 0x1e82017c02d006e)) (q (w 0xb401b802f15ca 0xa3a017c1310b16 0x4c4017858b0d9e 0x9c0ce402d805a) (w 0xc60ea827e805f 0x1d8201ac13b0d71 0x15e3b78037866a 0x69a036c1d50599)))) (q (q (q (w 0xa1c34b87a10242 0x1e343ab812900d2 0x75450d80cf01aa 0x206016806d152e) (w 0x204042c5090001 0x1de2040c051005a 0x1dbc09482870826 0x364016809b0102)) (q (w 0x17fc03681d51436 0x272c346408183aa 0x1dbc270809f81a6 0x2043ef80d900da) (w 0x286c0168a9b1436 0x1e84553800080db 0x566141802c8103 0x1dba035c06b00a1))) (q (q (w 0xd4166409f813e 0x13843ef809f02b2 0x27e0ac8a1b01b2 0x1a343bc8121112d) (w 0x11cc0948069050e 0x1dc404f835f0ede 0xb40ac84e1006a 0xb60368a1b01b2)) (q (w 0x124401ac50b0be1 0x1b619a8a7c80d3 0x1c4204fc2c710dd 0x148c0284121866a) (w 0x56e0db805082b3 0x90c57f825503c5 0x163c306878f0a76 0x9ac00383490f0e)))))) (q (q (q (q (q (w 0x1e1a0afc1450f12 0x1e3c0a985c90c6e 0x24415e82390e5a 0x4440c881991066) (w 0x122406f85d90c5a 0x52c0af8441088a 0x14343c4826b000e 0x24612289470b6e)) (q (w 0x1c0a9c217052d 0x16dc286878904d6 0x8e42144161848a 0x4443c381911066) (w 0x17640af862d124e 0x52c048857f084a 0x1c00085b702c2 0x1434122878904d6))) (q (q (w 0x12d42588a628123 0x118c23a82ee82bf 0x1a5c025868c82c3 0x36408f81918d1e) (w 0x194026858d0aea 0xbc408e8a0306a2 0x12c0984015802a 0x5600a8336836f)) (q (w 0x16342fa804b0db9 0xe641cf82d3074a 0x9ac06a80cf09c2 0xb940bf40d581f6) (w 0x5fe133856f028a 0xbc400a80d50e19 0x164203817e802b 0x35602882f101f6)))) (q (q (q (w 0x1d8406a858d0f19 0x1a440738a3b00f6 0x35600a811d023e 0x16643b788bf0ef5) (w 0x5406a80bd01b2 0x165c3c340158246 0x5fe1a1894481ab 0xc7c0f1c5950d5d)) (q (w 0x8b628786ae83f7 0xd8c2ad86a30d5d 0x8b420a831f0286 0x8b418f4239863e) (w 0xf9c0fc880484cf 0x1abc09a84dd09b6 0x174c18f814304ce 0x7e618f80fb0472))) (q (q (w 0x8e636785890d5d 0x19d40fc865f0096 0x21b20fcc31f03f6 0x7ee35780fb0a32) (w 0x90c15382490cc1 0x25940a1850d00a2 0xd8c29d84bb0cba 0xc7c11c8505063e)) (q (w 0x9262cf85e68473 0x7e4344865f08d6 0x7ec028426792ca 0x141411c82668503) (w 0x1aba018c31f0062 0x11ac3d4853b0c1a 0x1a244b283230cbe 0x29a11cc31f03f2))))) (q (q (q (q (w 0x94c1ca8553016a 0x90c237845f08aa 0x167c267853b10a6 0x1abc09d827f0c1a) (w 0xc8c18a865903aa 0x8e425d865d12ca 0xc418f81f90d12 0x13d431c805c814f)) (q (w 0x1f8c321837706de 0x2bfc237845f08aa 0x614267853b10a6 0x9fc30680510b3e) (w 0x75435781fb0276 0xc8c18a8659014e 0x12ec32e803112ca 0x7e4344831f0472))) (q (q (w 0x17629480508063 0x57a053c4a705f9 0x32401640b58952 0x57e1cb88368277) (w 0x2112096c12d0d7d 0xb404e41f98a5e 0x7ee2978868813b 0x2ba0ffc1ff0699)) (q (w 0xd3c14d40af8b3e 0x94e0a58a328473 0x2b5a133c5070601 0x8dc02842838136) (w 0x5560aa8050846f 0x14211dc23b00a1 0x14ac028423d847a 0xa3e28f8050850f)))) (q (q (q (w 0x14214bc51500a1 0x8bc028423f847e 0x1e603c8050845f 0x14203ec07d00a1) (w 0x1cc028407f80fe 0x19e033805080e7 0x142037c06f00a1 0x55c02841af835e)) (q (w 0x5760ae805082af 0x14203bc07700a1 0x60402841a98352 0x6ce0d980508303) (w 0x622028c1b900a1 0x6340b14189831a 0x11e125804682c7 0x298c337846b01f9))) (q (q (w 0xc5432c87f90b22 0xe7c1d283990642 0x636429866e81fb 0x147432e80fd0cbd) (w 0x19bc18b820e81fb 0x19643fc859114c6 0xe941cc8321062a 0x115c32f41b9873e)) (q (w 0x3f4330802d0cee 0x51c12140fd8b32 0x226433741478556 0x1fe4344429b8b22) (w 0x3f42b283210536 0xa6c2b240fd8062 0x1fe453181b90cbe 0xe941cc83210062))))))) (q (q (q (q (q (q (w 0x11ac42041b9873e 0x3f43cd8a630b3e 0xe7c1d280310642 0x65419a865f0732) (w 0x165433c81b90cba 0x6561d684ea81fb 0x3f607e858b0ead 0x139427581f302c5)) (q (w 0x7ce11e80508373 0x1f602e807d12bd 0xa6e39383350e51 0x6ca159c28f09d5) (w 0x5040a186af052e 0x1a24439801e8287 0xe0c1bf807d07e2 0x1414283865d00fe))) (q (q (w 0x197c0a183210062 0x1f607e8674803f 0x7a0a1c1f5123d 0x14240be8661047a) (w 0x3f428e86750002 0x19d20fac3350cbe 0x7d407e83ad010a 0x163c33c83350cbe)) (q (w 0xc428284ea83eb 0x403e41f583ea 0xcd432f407d83ea 0xa84499407d80fa) (w 0x1b1c128848f0fb2 0xd418189470af2 0xd24493816f0fce 0x7d6122850702ea)))) (q (q (q (w 0xc4c18882890571 0x1a22163c1350ba6 0x198411e82c70752 0x5140ab853b0286) (w 0xc414782b309ca 0x3f411681b88287 0x8b633a81430062 0xace28683350cb9)) (q (w 0x96431e814b11f1 0x10dc15680bd04be 0x6e428786790692 0x196418a83350cba) (w 0x8b40a182b30062 0x6520a1c0310aca 0x8b60188195851e 0x19e429d858f0319))) (q (q (w 0x11ac282850909ca 0x121433a86890002 0xe941cf822d01fa 0xc401680fb0732) (w 0x1f207dc1430cbe 0x19d203ec66f04fe 0x3f40f6860f1366 0x51452180cb0186)) (q (w 0x13a433b82e10282 0xaac14c853b0b2e 0x197403e881710a6 0x1414284850d0cf2) (w 0x3ec0188659062a 0x1f60a1865f08d6 0x9fc28789c510a5 0x3f40a081d50d5e))))) (q (q (q (q (w 0x11ac03e80010cea 0xc60a1865f0062 0x12c33a81e301f9 0x50c32f80310d12) (w 0x163c1ee866e8063 0x198411e801f0cf2 0x19d4000850502fa 0x3ec0a1865f01fa)) (q (w 0x121200fc0310502 0xe7c00f868901fa 0xc41408399074a 0x564529401f8286) (w 0x19dc52b86748063 0x1a24337858d0b16 0x19842ce85cd0b8a 0x146c00f8757152e))) (q (q (w 0x17da00fc01f0eae 0x1f626583cf05da 0x1cba056c23f0159 0x762061c589152e) (w 0xe1a07dc237045e 0x260a07ec07f00ba 0x1ac00f414180e6 0x2a4412c414381de)) (q (w 0x182c14c82470446 0x16d43c9418d8bf6 0x78e14f8a7a83ab 0x14e22480530231) (w 0x10320f6ca5f02c5 0x2ea116c3310a3a 0x47407740bb957e 0x1e3a117c2c510c2)))) (q (q (q (w 0x163438b858705a2 0x293a123ca970e5a 0x97e07580ef00d6 0x91e12f811d048d) (w 0x56412fc3ad09ed 0x1dbc20e8911048e 0x62c0ad4247848e 0x15ac1c3418b8376)) (q (w 0x6ec2c6818b00aa 0x167403f858902b6 0x8bc3c74055850e 0x2a5c3968587075a) (w 0x1c5c123805500fe 0x102c34840558b1a 0x1c5c16280ef024e 0x1cb42c3858d0f1e))) (q (q (w 0x1e3a117c055152e 0x1a4411385871576 0x8bc2c6807b0e2e 0x8be02a8a970e5a) (w 0x74c06f818306d9 0x2bcc20e864711fe 0x49c29c86908307 0x1dbc06c80eb023a)) (q (w 0x1e242c687170306 0x1d8402a8a970e5a 0x1e3c2c48787045e 0x24bc3c341838b0e) (w 0x163438b41d38b12 0x1cb42c3878f03a6 0x15602a8183152e 0x25844a780e50029)))))) (q (q (q (q (q (w 0x25d40bd82848307 0x2c30e86670306 0x8e4000834915e6 0x2b2c38b87890e8a) (w 0x60e000876f006e 0x20c40e9c3ad0b49 0x47c3a281fb03c2 0x1dbc1538243050a)) (q (w 0xd24005823915e6 0x1e243a2818300ae 0x402b41838002 0x99c461891880af) (w 0x1c5c0ef80570692 0x1cb401680550f1a 0x6a40bc41e18306 0x293c0738059035e))) (q (q (w 0x4a416d827b0302 0x1cb4000876f0692 0x1eea0bcc1e10306 0x1cb40bc876100fe) (w 0x16408841798306 0x1cb4000812901ce 0x2bcc32186310306 0x8e402b83490016)) (q (w 0x1f8a088c7890e8a 0xdd40d2816b1112 0x52c02f82230342 0x1d143c486110c92) (w 0x17941568936834b 0x44405e8a4f007a 0x2bcc0058395034a 0x1e243a280570692)))) (q (q (q (w 0x5e411c80010ede 0xf60c1872d005a 0x1ffc11c847906f9 0x1d8419a876f0b3e) (w 0x1543c6803d0a0e 0x1f6202bc0d5007b 0x255c1648299123a 0x1c5a06ac2450b3e)) (q (w 0x1543c680570122 0x181400480048223 0x77c13a8111031a 0x1c5c2cf87890e8a) (w 0xcd43b0803d00ae 0xb1402440058ede 0x14016872d054e 0x1c5c01e87890e8a))) (q (q (w 0xa9c057400580ae 0x154c1ca824b0c2a 0xb143ea8327092a 0x1e243a2802d0e5a) (w 0xe742cf8ad5007a 0x15c38b8005083a 0x27fc06a84cc8013 0x240ef82750386)) (q (w 0x1d14002841d073a 0x1c5c01e859f0f12 0x1e4073400580ae 0x47c10d86910013) (w 0xf617d82f9023a 0x2f406c88bf0edd 0x356002878080af 0x35438b82c30079))))) (q (q (q (q (w 0xf602b82650522 0x9140c780450745 0xf415081d50586 0x143c787450e5a) (w 0x4460028428807b 0x1e1c000806d0edd 0x82410085050222 0x1d84283890280db)) (q (w 0x1e1c02a878d066a 0x51423c825c82f3 0xc340dd813b0522 0x17243b0823d00fe) (w 0x1dbc00085090a0e 0x1543c6878702f2 0xf401680050f1e 0x1b41048201057a))) (q (q (w 0x1b6002878f0b1e 0x1e1c01682451349 0x5e606a87168277 0x163c036803d0276) (w 0x96a01ec0050f1e 0xaa2036c02b0052 0xf4c221413b8532 0x2443b04183888a)) (q (w 0x24606a8717066a 0xb428480010ede 0x1543c681110f0e 0x172411e83da831b) (w 0x634002878f031f 0x174402b8406831b 0x6cc03f81450ec2 0x1cb402a878d00a2)))) (q (q (q (w 0x35438b8505031a 0x69613681b480af 0x51452785d107f9 0xa3c02881b300d6) (w 0x1cb402b80010ede 0x14606a8717031a 0x1cc0d48215003d 0x17441d6405780d6)) (q (w 0x63439681bb028a 0x2984112817a8353 0xa84122886301c2 0x6a403c80570d22) (w 0x1cb40b286c70e8a 0x1c5c028828f031a 0x5ec396405181aa 0x8fc10c8691031a))) (q (q (w 0x1e34048805180a2 0x2ca02bc76f00aa 0x15c00080918a12 0x1e3402880050f1e) (w 0x2443c7405780aa 0x1543c68051000a 0x33400685ee8123 0x5bc363846506d6)) (q (w 0x1d84088878703aa 0x143c78745066a 0x244000876f00a2 0x264575400d80ae) (w 0x110202bc22112ea 0x190c1968345160e 0x16cc2bd85a108f6 0x54448782a50b5a)))))))) (q (q (q (q (q (q (q (w 0x18d42fc8057033e 0x17942ec85e30bba 0x1d841b587890e8a 0x1b1c000876f066a) (w 0x2ca02bc18d0e5a 0x20e402b40cd8692 0xdcc2c7878702de 0x1d84066817900a2)) (q (w 0x244000876f066a 0x2ca066c0050f1e 0x33402f805702de 0x1dbc0bc83350ec2) (w 0x143c780910002 0xee40fc405780a2 0x2574338889b0276 0x14400680570542))) (q (q (w 0x360c6872d007a 0xda01ec0670149 0x7ca01bc7870a0e 0x146037805d0302) (w 0x18dc02bc4890069 0xcd43b5405f8692 0x6400e801e80cf 0x89c35b40138026)) (q (w 0xeb4274401980c2 0x1f2400f401d851e 0x4d4189406f871a 0x127415880128123) (w 0x128426c40a5826a 0x5c00f40b388fa 0x4a008c01b0022 0x127426b840508fa)))) (q (q (q (w 0x4a00bc13507ca 0x6e225853511be 0x5040a140cd825e 0x4a06ac135156e) (w 0x1832088c535095a 0x7a097c1570a86 0x53a0a0c06b00e6 0x2bbc3944143870a)) (q (w 0x596006877a829f 0x5e638980010e29 0x6ea0bdc46b0451 0xa3c1d6823f00f2) (w 0x11ac197418d8d06 0xb2a0d4c09b0542 0x11ac263807d0522 0x63203ec09b0352))) (q (q (w 0x50c388418d8b26 0x1f4092818d0b26 0x1cfc000817a80fb 0xc8c086407d80fa) (w 0xa3c1d684eb04d2 0x14ec191801c821b 0x43405e83330862 0x1f603e846b003b)) (q (w 0x1414235817d0039 0xa7432a401d80fa 0xd74197407d90c2 0x496091873d08e6) (w 0x164c385401d803a 0x50e00e872908ae 0xa3c1d680390219 0x7600e87290286))))) (q (q (q (q (w 0x65201cc07d0ba1 0xa9c23c887d0646 0x743b7872d0696 0xd2c2c881b6803b) (w 0x164c389407d803a 0xe408384fc821b 0xa842e8886f004e 0xe63b6873d0ee6)) (q (w 0x41e15e85451185 0x1e451a827101cd 0xbe408f82190d1a 0x41c1ae812b05f6) (w 0x141c2e3810d0072 0x1dc42c8876d0692 0xe600e807d0eba 0x742cd859106b1))) (q (q (w 0x241200ec18f0072 0x27bc1f040398a86 0x105415a407d848a 0x4360ee8654820f) (w 0x50e09d81f90ce1 0x10541c483230801 0x496092872882f7 0x720c6c34b0ede)) (q (w 0x6360c681958f86 0x16ca0d4c0010261 0x6a20d7c40908f2 0x221a0d4c18d0b22) (w 0x3720dac46b10f6 0xa4406ec87d0646 0xeb40b2847304c6 0x16440d4818d0a0a)))) (q (q (q (w 0x37623c80dc836f 0x6dc02583ad0812 0x6340d485050b22 0x6ec10c8a048353) (w 0x7403f805d075a 0x1ca43b78123031a 0x48c4f1401d8352 0x6a603f8336831b)) (q (w 0x6c200ec1950039 0x63c00e41958096 0x4d41098390803b 0x720dbc05d00fe) (w 0x72433e41c38b1e 0x7562d18a448393 0x9140a941dd8532 0x18e03181a282a7))) (q (q (w 0x158a0f0c2dd1151 0x1c620f9c9ef07a2 0x5e428482018b1e 0x16442c982098386) (w 0x896016870a8427 0x7e2114c5910ef5 0x158c42f8947076a 0x234a117c2a1048a)) (q (w 0x1a5442f4247877a 0x10f4265426d88d6 0x9b417984c1098e 0x1c1de86150cc6) (w 0x24d416182bf04d6 0x48c4f2427188d6 0x9c6109846b04e2 0x293401fc03f0505)))))) (q (q (q (q (q (w 0x95403e4275839e 0x68c0ce850d07be 0x251c562886304ea 0x293412281dd039e) (w 0x11ac49a826b000e 0x180c194821680fb 0x198c33483d10bc2 0x21ec464857d0b46)) (q (w 0x16bc42f826d0b66 0x85e23589350d92 0x95623583b30665 0x140c260805b0fc9) (w 0x95406081030bb2 0x1804301864d0cd2 0x67c0d181510bf2 0x24d413580070ffa))) (q (q (w 0x16e10b827d08d6 0x36e06d88c90861 0x2c612680b104ed 0x11ac06d807d00b5) (w 0x188406085da80b7 0x7940cf816d059e 0x9ac00386c90b66 0x6f40df846b01b6)) (q (w 0xe2c28883608183 0xabc06040db8656 0xa41e8405b80b6 0x11ac0da885f0b66) (w 0x40c05083ea8183 0x193433482550212 0x66c0a886010c06 0x10c2050c50d08d6)))) (q (q (q (w 0x426235833307a2 0x9dc21583d10439 0x424058803f0636 0x71410380a1033a) (w 0x1f423589350ffa 0x16c28680c104fa 0x198c0638254807f 0x940ce407d8bc2)) (q (w 0x8401740258056 0x1f40b380250862 0x24d4060827d007e 0x8602d850d08d6) (w 0xcac316861f059d 0x16d442f85b3076a 0x960e1850d08d6 0x189c317865301b5))) (q (q (w 0xbac3d482cf0c42 0x11ac2da802503ce 0x6fc0e1850d0876 0xa442f4025837a) (w 0xa43d4402b836a 0x9401581e70666 0x16d421d805b0042 0x11ac13882130386)) (q (w 0x175c08184c08043 0xf44363821d0b6e 0x24d42da80c10ffa 0xa4000850d08d6) (w 0x960e189b50ada 0x2b541a9857d0b6d 0x26cc1958183088a 0x1894311862f0c76))))) (q (q (q (q (w 0x6fc0de82cf0c42 0x14242868029004a 0x420e89b50ada 0x16d413880210292) (w 0x84c0e1826b000e 0x16b423a81f88043 0x84114402b8b5e 0x592010c021001a)) (q (w 0x1644108402f8b22 0x52201fc0210096 0x1f6025805b8b22 0x8c3e98871048d) (w 0x13ec0cf80430b02 0x4e435b816f0c6e 0x12bc50585470aa2 0x171c15e85910efe))) (q (q (w 0x1f40e1826b000e 0x8e010804b007e 0x14242c8858f0271 0x7940d7403f8386) (w 0x163c09c816f033e 0x16440ca8593071e 0x12f4025803f0046 0x2a84010c1c30042)) (q (w 0x7740e78ac48047 0x24d413580071066 0x8455e404388d6 0x286122894680fb) (w 0x2c62d781e70b55 0x8e000802300b5 0x30628485930e31 0x30406dc5970411)))) (q (q (q (w 0x3060e180230b22 0x1c64397834b01c5 0x38e0e1850d0a12 0x40e10e86cd03f1) (w 0x96a03ec07d005d 0x20cc0c9882107aa 0x1cbc01685090f22 0x70c01185090042)) (q (w 0x862c7807d0182 0x86010803f0045 0x7ec0cc834706e5 0x253c14a82230772) (w 0xe9c51882210a02 0x15e42fe40238542 0x8c307802b0392 0x16f451882210436))) (q (q (w 0xfcc3ad40238542 0xbdc26084cb0fca 0x1854326866304da 0x11ac4a786130bc2) (w 0x86c110802b93ea 0x5243bd803f844e 0x70c0008ab50b22 0x1e4401f407d8042)) (q (w 0x1f428480e30f0e 0x71203ec0210386 0x77402181fd045e 0x11ac4a68935149a) (w 0x89c10d802a8087 0xae235894d126a 0x40a060c1c30042 0x38e2be85830496))))))) (q (q (q (q (q (q (w 0x9cc0e2893303a9 0x24d40b7809701c6 0x1cba071c46b129a 0x10c06080e3005a) (w 0x8a40e180210b6a 0x9ca021c07d0002 0x9401483d1043a 0x960a489b50ada)) (q (w 0x11ac4a6803f0b22 0x14340cb802f0f22 0x70c03e80430a12 0x5242ca80298042) (w 0x40e180210056 0xa427782788057 0xae000802b0ef6 0x10e2c880db0051))) (q (q (w 0x253401f85950049 0xa42358043126a 0x8401581970a1a 0x4c2012c02f0386) (w 0x29a011c77f0046 0x1f744f3807b078e 0x86409980230ebe 0x64420c85c70096)) (q (w 0x840e182270b36 0xc7401285910272 0x16440c884190432 0x840e182270b36) (w 0x104409c4023804a 0x106401185050a12 0x166c11385910322 0x9401082190386)))) (q (q (q (w 0x86012804b00b6 0x843b782f10249 0xd243e1875c8047 0x12bc31b85910eda) (w 0x70c01185c70042 0x163c3b840238426 0x8e0108023004b 0x70c01185090049)) (q (w 0x126c0ec40238042 0x4540a980f9028a 0x4a400984b3141a 0xaf43de851d030e) (w 0x1dcc008802d0606 0x8c39485c90e7a 0x70c0b785090042 0x1db402f81750eba))) (q (q (w 0x14242c987130b22 0x8c39485c90ee2 0x862c780210386 0x105a011c633151d) (w 0x5740dd4025854e 0x92014c07700ba 0x7ec57f40258246 0x94393402b837e)) (q (w 0x7a01fc007005f 0x364520404381ae 0x17e236877880b7 0x1de1a5859115e1) (w 0x58a03dc1570375 0xcb4267407d83b6 0x199c0a581fb0c66 0x6fc57f80e50446))))) (q (q (q (q (w 0x30622f846f0b3e 0xd4206bc29709cd 0x112409581070576 0x162c3c6845b0952) (w 0x11ac39640db88e6 0x2b0a081c72901c7 0x7ea084c49f094a 0x10c42d5841f064a)) (q (w 0x440ec414b885a 0x576008883a82a3 0x23ea0b3c01111d1 0x44368416d8022) (w 0x61e00882e48307 0x7aa0c9c01105cd 0x4407d41958022 0x3ee1a587768023))) (q (q (w 0x502066c5d30199 0x1eec50d814181a2 0x6662c887a0832f 0x1c1207dc33501f5) (w 0x17403d419b853e 0x66444c878c80bb 0x6c3ba877680f7 0x1cd403d81350ba6)) (q (w 0x314468407b8b32 0x6620cec245017e 0x1ee03d80db103e 0x13a403983c10681) (w 0x7b206dc1570376 0x1474116820d00ea 0x100c1ab80fc80eb 0x5ac0ff81a281fb)))) (q (q (q (w 0x42423f801282af 0xaf40294109894a 0x68e2c687128333 0x71c11b854301b5) (w 0x6be1d0871881b7 0x285203dc58b00f5 0x14ec06b41b5851a 0x23043bb40d7828a)) (q (w 0x6fe12081e0837b 0x231a0e1c50b1199 0x1cd4239823d13a2 0x7264e487a0838f) (w 0xa2c3ca80570229 0xb8c0ae816d0b1e 0x4a40e485c913a2 0x15e03d87830ed2))) (q (q (w 0x15c38f85930391 0xab407d81c70e6a 0x10e068804280af 0x1c44dc40fb811e) (w 0xfec21c805682bb 0x224056416d8ed2 0x55445c81f68113 0x3e40a84087810e)) (q (w 0x46408a86dd0126 0x21c0c9812707ae 0x11cc03c81270112 0x20c0794087847e) (w 0xf6047803d0226 0x54436e808b0159 0x45404980f501ee 0x1e409383d70232)))))) (q (q (q (q (q (w 0x21c01e801f160a 0x49c0e58473047e 0xbc4244816d0d2e 0x15c14f8123079a) (w 0x73201ec05714d2 0xa4c16184cb128e 0x1da43cc875510c2 0x11cc02b82450246)) (q (w 0x1e0c38f848b091e 0x15c534803d00f6 0xf619a83cd0b26 0x15e4e5804301e1) (w 0x32c15081f310f9 0x2aa041c46b0992 0x21e09380e901f6 0x1ec3c1803d0379))) (q (q (w 0x22602180ea807b 0x1e451a80fb01d5 0x211a047c12b047e 0x171c400849d0a6a) (w 0x50407740938256 0x2b6095870d0157 0x230401e878d0eee 0xe2065c07b0f06)) (q (w 0x174c0db403986aa 0x43c146801681e3 0x4ac3c640f38ba6 0x27b407540f5807a) (w 0x3e62858aaa81ef 0x1dda07dc16309d1 0x1ec3c188c101e6 0x3ce01e878d01ea)))) (q (q (q (w 0x32c07981e90e69 0x3ea07ac69701e7 0x10404583c30ace 0x10c0ae83ed010e) (w 0xcf412780cb01a2 0xf43c68419036a 0x3d420c81b50676 0xab4507803d0f1a)) (q (w 0x1ec3c188c10eee 0x18a409e40418f42 0x6f409985c7093a 0x1e343c180f30d2e) (w 0xf603d8041007a 0x15a020c11f05a1 0x2a5c39b405780f2 0x15e02b8684810f))) (q (q (w 0xa6a045ca970e51 0x1c4a065c427152e 0x2a5c39340d183c6 0x3d624887ac81e7) (w 0x14d408888db0025 0xb040fc40fb893a 0xf40ac859c8227 0x2ba408e8056822b)) (q (w 0x124401e85cf130a 0x21c08a807b0356 0x6aa02bc03d0116 0xea208ac07b07fe) (w 0x56408a80331022 0x1c2a02bc057007a 0x30c54b858d006a 0x6ac01e80870922))))) (q (q (q (q (w 0x6aa08ac05700f6 0x25aa07ac07b01ea 0x5c40e1411995b2 0x124441384250232) (w 0x1ec0d58349105e 0x6ba07ac89f01ea 0x45402b85890b1a 0xd2407a4119807a)) (q (w 0x6ac08a80570232 0x25c404c40f580f6 0x20cc16180a10d5a 0x37c070816f0542) (w 0x1e7404d824513e2 0x6ac01e85890f2e 0x45402b80f500f6 0x161c01e80f50d4e))) (q (q (w 0x32c01e4057807a 0x15c24880668133 0x264534807b0356 0x295c0d1405780ae) (w 0x2a5c02b87790e52 0x161c03d81ab007a 0x4ac07d4057807a 0x15c0b2803d0b9a)) (q (w 0x161c3bc409980f6 0x1dc40d1808b125e 0x26401e80310b12 0x230403d805702ca) (w 0x1de2018c07b0356 0x20941e4403d8696 0xbd412c40578276 0x1f8c27f891880f7)))) (q (q (q (w 0x2bcc00581851196 0x4ec1a485070472 0x16443be40998062 0x5243c240cb8f2e) (w 0xc4010803c81c3 0x1c542c8872081eb 0x4560af801281f7 0x44a08cc34b0ee1)) (q (w 0x164439541138772 0x16443c7411f8e6e 0x4dc03d413b8ef6 0x15243ad407b8556) (w 0x8e413383b6826f 0x141c57983490016 0xf643d141418062 0x15e42bd8ac70d66))) (q (q (w 0x27bc001814d01fe 0x9140ba882101be 0xaac01885070692 0x1874584810a81bf) (w 0x2c57988170132 0xc428383490472 0x292c1b741498542 0x1c920a6c3f708de)) (q (w 0x157441341518a8e 0x11a404c41558b3e 0x37c47380028133 0xf22001c349048a) (w 0x306018850d0182 0xc8c184848706dd 0xee423387d703f6 0xab421a88170a76))))))))) (q (q (q (q (q (q (q (q (w 0x13d4060861281bf 0x306018850d0002 0xac03081570fc5 0xc4286800b050a) (w 0x8e4005861d0182 0xc4286800115e6 0x2274261402b8692 0xd2400081f9151e)) (q (w 0x532060c6150c6a 0x143404d80c1055a 0xf220abc3490062 0x7040e1415988e6) (w 0x6b4011415d9206 0x45c07281fb0cce 0x41e48aff01fe 0x8e1a480310a1a))) (q (q (w 0x51c0aa80610509 0x2bcc11c800b0056 0xd24018850d0002 0x16bc2a787b08057) (w 0x18541c580ff0ce6 0xc428680230182 0x1dba011c02b0692 0x8c43bc4037806e)) (q (w 0x3062c8876b0f1e 0x3963af85910ed5 0x118207fc0210ef1 0x9844df411788de) (w 0x1c541188712828f 0x57e0d8872a82ab 0x13c203dc07b0285 0x58e0008143883a)))) (q (q (q (w 0x28420b6c23d058d 0x114122809b033a 0x166438c8045858a 0x4bc0b641718196) (w 0x163c3c2412f8e56 0x165c38a812f06f2 0xae2097c09b0efa 0x24400d828901b6)) (q (w 0x174c09a80f10622 0x5c4397828f047a 0x4bc2ca812f0b22 0x2462ca80ca8037) (w 0x6c06dc27902c9 0x43c08880168037 0x27a087c1350ba6 0x2ac075409f855a))) (q (q (w 0x6c056800c8157 0xc42cb838e8223 0x1de404d8378825f 0x12c088812f0042) (w 0x6c21d800d0062 0xe403981ba825f 0x8f42e9857302ce 0x444097835901e2)) (q (w 0x3421d859b052e 0x4e201cc0310036 0xe4006843b015a 0x9201cc0310036) (w 0x4be01c81118136 0xab41d480d70ecd 0x35e277803908e6 0x1e603c823b0375))))) (q (q (q (q (w 0x843bc80830e6d 0x1e9a041c031048a 0x210c24889b512e6 0x94427f820a82cf) (w 0x9140b98203012e 0x178c0368a2482db 0x26c0e28613123a 0x3a44c0805680db)) (q (w 0xd240b6812b00da 0xdc439381750006 0x15e018873f1546 0x1f4c1d781a50215) (w 0x26c283800302ea 0x9c1508245134e 0x1b601885d110e2 0x171c10f83bf09ad))) (q (q (w 0x1b43b5812b095e 0x1cfc01c80d700ae 0x59202bc3e902ca 0x15c1f4806d81aa) (w 0x42e1b8870c80af 0x15c39581110ef6 0x5b409480a882db 0x444227833500ae)) (q (w 0x127410f801280af 0x2a62e3812b0a6a 0x15c0b6c0ad02c9 0x3b602180ec80af) (w 0xcc05b828f00f1 0x3540b28427031e 0x1dea02bc33500ae 0x15a03cc111015a)))) (q (q (q (w 0xc0a040ad9132 0x26c398870b0e4e 0x2de01c82570007 0x90c0a480990c7d) (w 0x2dc38d87110133 0x2b401c80030542 0x186a001c0570136 0x2c0bb860515e6)) (q (w 0x1c4446b83490a92 0xfa438c871b10ba 0x35c04d80310922 0xc02b806d0017) (w 0x4bc3974003866a 0x275c017406d81ae 0x1b40b6809b0062 0xbe19a800300ae))) (q (q (w 0x2ba402180090d25 0x35c48b81290302 0x24345406d8922 0x4a40c08ae90086) (w 0xc403689d7122e 0x14407640098922 0x3540b2800900fe 0xe0018057005e)) (q (w 0x1fac055400980f2 0xe0018009015a 0x1d72004c0810ef1 0x12c0ef87730282) (w 0x2c01c8165071e 0x7404d859b0012 0x2e01880d70006 0x8f4148805d0305)))))) (q (q (q (q (q (w 0x1c840b2808307be 0xc00e877906ce 0x1fc1b4803101ae 0x14644c802f8016) (w 0x5941c7825706b1 0xbc001859b00a2 0x3c40b2402f8062 0x2e017800b00a2)) (q (w 0x51406482ad04b9 0x5f439b823d0376 0x59403f850500be 0x1de41b380090002) (w 0x35c001801d0b36 0x59c3b840098062 0x1ca40a1814e803b 0x2914092402f8922))) (q (q (w 0x35c00e802f0542 0x167c005826b0006 0x2643ae402f8012 0x6a415087730136) (w 0xe40b2804b06b2 0xc018859b005e 0x7401c402f8012 0x2c135800301ae)) (q (w 0x195c346401d8012 0x2614574808d023a 0x1fc014805d0bda 0x124411e80030eba) (w 0x24018800b13ae 0x12440b1802f003a 0x1482004c01d0012 0x2c2e9823d05b6)))) (q (q (q (w 0x260048165005e 0x167c04d81610b5d 0x2e16282a10f6e 0xe004800309c5) (w 0xbfa004c111023d 0x1e74091874d021a 0xa7c410886f004e 0x10ec07d8591023e)) (q (w 0x4ac1e5401d8006 0x7409d80c10ff2 0xa7c43780bd084e 0xc21d80fb023e) (w 0x27a013c899003b 0x5a2014c70b0b3e 0x4ac15a834307e2 0x55422d87110ff2))) (q (q (w 0x95c1508717102e 0xa4001843b084e 0x47a00ec01d004e 0x9e3bc80fb142e) (w 0x740eb825701a1 0x164421d801d004e 0x1e24005401d8006 0x10ec01880d7006e)) (q (w 0x116c40f400b8006 0xc005812b020e 0x1d74047868a8017 0x2c3b084570082) (w 0x10ec0cd801b0a0e 0x2e00e80310006 0x1c4c0be817b0e2d 0x2c42e807f066a))))) (q (q (q (q (w 0x74282803101ae 0x141c22b829a8017 0xc4005872f0e16 0x1de2005c01d01ae) (w 0x47c5538335142e 0x35c00e800b01f6 0xc400185910876 0xc0cb80768017)) (q (w 0x4a4545401b8016 0x354005401d8016 0x2e00e801b0e2e 0x167c00588bd0e25) (w 0xc2c8801d0e42 0x1a62001c0030b32 0x21bc2ef80bd139a 0x226407d811f053e))) (q (q (w 0x2e00185910876 0x1c5c09d83a10e59 0x166400580030876 0x6e44780028017) (w 0x13c022804301a1 0x1fe421d833701d6 0x762cc800b0256 0xa7c2cc80f701f5)) (q (w 0x2c21d812b003a 0xc0c05c898a803b 0x238c397804f003e 0x1c2c2ca833701d6) (w 0x4ac3fc8003003a 0x2e2cc800b0952 0x1eea00ec5950e5d 0xce422481b906f6)))) (q (q (q (w 0x1d428e80130962 0x2c09485910006 0x7e2013c5950a5a 0x45c00988530756) (w 0x14c30a84b50962 0x2bb433d82bd0592 0x9c04d816f0606 0xc52180310142)) (q (w 0xa600581290b3e 0xeac21981f90fe5 0x12d425880b5067e 0xc0c15e82c900a6) (w 0xc52180a1004e 0xbe44c800b0252 0x226401780cd0f0d 0xa408c402f8016))) (q (q (w 0x1dbc1d581368053 0x122425480b511ae 0xaf416480530c2a 0x26c0b783030cf6) (w 0x290c01880a1004e 0x46400581290006 0x296a014c02f0052 0x12c407a833f055a)) (q (w 0x4a40138053096a 0x1e5c18182bd0016 0x91400185910052 0x164444c87208053) (w 0x174c538402f8052 0xbc38b87f90952 0x2c0948029004e 0xf2005c029027e))))))) (q (q (q (q (q (q (w 0x165400540279132 0x43c0b2400b8b32 0x7d4306872e8053 0x54c14d853b028a) (w 0x242db81110752 0x109c04d82451132 0x2601880030e7e 0x26c00480250e15)) (q (w 0x2408581648013 0x272c044402f8016 0x1c2c00d86830266 0x2c0048165005e) (w 0xbe44c80e08013 0x18a01bc2f10016 0x20cc29f81fd0b96 0x94c2f28ac50cd2))) (q (q (w 0x54c05f80c50792 0x26c4d784730752 0x91401b85b70142 0x10fc26240398006) (w 0x218c29f83b1029a 0xf242f28ac50cd2 0xab41d480bf018a 0x26c01c89af08e6)) (q (w 0xc12285b70142 0x163c3c84039806e 0x1e7419a87650d66 0x226401c85310a66) (w 0x292014c029006e 0xa40044037843e 0x22640b240298016 0x24087800b0073)))) (q (q (q (w 0x160c4a38156807b 0x1e8c0e1820502b2 0x1c5438d80031212 0x163c38c812102ca) (w 0xa401e87210016 0x1acc2c089468083 0x5ac0ac854702ae 0x1224490815d0b86)) (q (w 0x4842c787190082 0x172438a871b0006 0x594004803d0e42 0xda020c00b0052) (w 0x1c842e48041026a 0x260148009007a 0x2bc2014c00b09c6 0x840b280290002))) (q (q (w 0xde018800b0012 0x1224242815111ad 0x13cc43589bd0a3a 0xc401083670eba) (w 0x7c201ec5d30016 0x2fc40b87af0202 0x26c4d782ad02a6 0x43b982450b6e)) (q (w 0xd9c00181790052 0x2400580370042 0xcec4bb40098062 0x1ec0968525017a) (w 0x205c057845b08f6 0x6c3478419055a 0xa6005811102ca 0x4f405381330939))))) (q (q (q (q (w 0x1a3c01487850b8e 0x2c08881650036 0x1cac017803a8053 0xa6014800b0012) (w 0xab40148a7b0ed9 0x2cc00940298016 0xbe2e3821f093a 0x19a01bc3e30149)) (q (w 0x59400488990b26 0xcb439c403b8016 0x18c406280bf0bca 0x108c1ca86430ab2) (w 0xa7c091873f08e2 0x404d82f1031a 0xa400581650006 0x19b40ab40418076))) (q (q (w 0x183439780438692 0xf240a3873f0076 0x202c2bc83a90a76 0x59423989b7028a) (w 0x10401480030016 0x5740b581568083 0x18342e482dd0d26 0x226402080090d32)) (q (w 0xab4498803b01a6 0xea429d83c9028e 0x59423989b7028a 0x11601480030016) (w 0x10e00180430051 0x6fa027c60d0f2d 0x24022804f0b92 0xea429d88990082)))) (q (q (q (w 0x15e402189b7028a 0x11cc0a383c91016 0x59401d82ad1262 0x25840fc403b8016) (w 0x11ec03d81050546 0xc21a8817015e 0x2a40334041855a 0x3c14d80410087)) (q (w 0xc4014803b0002 0x2b9c00940458012 0x86c011804e80a3 0x61c17c81db0a86) (w 0x114004809b057a 0x10400080331262 0x12e40018029055a 0x1a6420c852500a2))) (q (q (w 0x6e01d80410036 0x8e0998419005d 0x6e01d80a90035 0x1cbc06f807d0c19) (w 0x14ec22d88e5021e 0x26c21a802b102e 0xab4498803b008a 0x14600d80290006)) (q (w 0xdcc2c1832314b5 0xa402283490f46 0x165c3cb4057855a 0x5c02c848900ae) (w 0x1cdc2e9813501de 0x6c01d800900a2 0x296c41184d2802f 0x15c19183f10912)))))) (q (q (q (q (q (w 0xd24030837306ea 0xec001872f0d0a 0x1161568029008a 0xde2e38135006d) (w 0x8c01b858f0089 0x2400d80170b8e 0x1043bc40178076 0xa400080170042)) (q (w 0x3c01c401b8062 0x6c0a780210ef2 0x400b80090016 0x1dc2007c0310052) (w 0xc04d802b0b2e 0x243b980210ef2 0xc40148001002e 0x163c0334001801e))) (q (q (w 0x143419a87631132 0x2600180310002 0x19c1d0810f0535 0x109c19a87630b1e) (w 0xc01880010a1a 0x26005800902ca 0x48419a85970ec5 0xc4000850d0012)) (q (w 0x8401340098006 0xf2007c0310012 0x57c1ac804b026a 0x5941c783670742) (w 0x1434005859b001e 0x2401080030002 0x165c09c40178062 0x4284800f02ca)))) (q (q (q (w 0x2c01880090006 0x5bc05d4001802e 0x8cc4244003858a 0xc6413d4009812a) (w 0x1e54285874d057a 0x4c2005c4910b2e 0x40e9400f8002 0x6e15e817e802f)) (q (w 0x165402984490e5e 0x21d4342898d024e 0x14342b2805b0646 0x28c39a829b0e56) (w 0x419a8017084e 0x9e511855e8047 0x6c02940298002 0x42439784490256))) (q (q (w 0x1cb428685950a2e 0xa439a829b0e56 0xcd400b84270046 0x1c209401b8002) (w 0x4ac240402384d6 0x6c01180050002 0x12b42518114800b 0x401680048037)) (q (w 0x8e135803e800b 0x9ac014c0070049 0x4016811f0057 0x12b400486988063) (w 0xb4135812b0152 0x428b8013080a 0x165405487848013 0xcec00480190196))))) (q (q (q (q (w 0x47c06c80310276 0x419a80e5005a 0xcd401680228013 0x2b440a640238002) (w 0x13fc2a7866b0c36 0x240c247848b128a 0x1c0b780350692 0x1cdc26f850d04d6)) (q (w 0x24016802b0e62 0x1400b80230002 0xaf425c86988047 0xd240958945005e) (w 0x66202850d0032 0x14ec26a845b0d85 0x1e5c027801b0256 0x4c20284270066))) (q (q (w 0x428b80d90676 0xcec00980190152 0x66000851701b2 0x163c2e382350e5d) (w 0xb400c87370956 0x145c06c833b0026 0x3402180010a1a 0x5c00280090046)) (q (w 0x662c881aa8013 0x6e030822701f1 0x153c3358a790995 0x142c13580071186) (w 0xb0c011c34913c6 0x11cc534848f0e9a 0x1cd43cc82a70246 0x1e52015c001005a)))) (q (q (q (w 0x1e843b4802b0b1e 0x24c19a843b02ca 0x5c00487a10032 0x9c07d4005800a) (w 0x3c2cc8001044a 0x940b24009800a 0x14112843b0136 0x80200cc0010012)) (q (w 0xc8c39083730692 0x7c22d85e9102e 0x16403280710abe 0x1a0c09980e90002) (w 0x143400c82a703d2 0x5c090822501b2 0x260008009000a 0x164c22d88170065))) (q (q (w 0x16942e082910abe 0x260048001084e 0x6cc0ad81950099 0x2c3b440198302) (w 0xa443d083fd066a 0x164c2cc87830b82 0x1c7c016873501b2 0x2e0008009000a)) (q (w 0x1664005870d02c9 0x24002871f01b2 0xd0c49340058002 0x6ac2c580048013) (w 0x1942005c0050b36 0xcc2d240258b9a 0x400284270b0e 0x7bc1ff8054804f)))))))) (q (q (q (q (q (q (w 0xae0058005004e 0x3cc00b8069004d 0xac061800b066a 0x940b24017800a) (w 0x5c21d8001000a 0x401582250016 0x42002c0050b1a 0x8340dd801308b2)) (q (w 0xa3c1d680fd00fe 0x1cc0c5400b8002 0x14244cc4011803e 0x141cd800a8027) (w 0x40c124400b897a 0x97a00bc4bd000a 0x2c0008005051e 0x4016811e8017))) (q (q (w 0x2e005800e804b 0x25c11585cb03f1 0x79c0a2819f0d3e 0x14240b78853002e) (w 0x1cc43978103148a 0x12f401685950e52 0x42cf80050a3a 0x11a42604027804a)) (q (w 0x2c4246814b03f6 0x40c107854d10a6 0x12f439487270e62 0x401680050b3e) (w 0x940058225004e 0xa40078001000e 0x9601687348017 0x2e00080290016)))) (q (q (q (w 0x26d421580c704dd 0x11ac265846b083a 0x29a4247812313c6 0x27742478022804f) (w 0xeb400b402388d6 0x1cdc21d814f0a0a 0x4002802d0042 0x1cbc1918884802f)) (q (w 0x5c284842b10a6 0x10740108737029e 0xb425e872901c6 0x2c00080050876) (w 0x401480250052 0x4c452b87788017 0x22c0d1858b0b0e 0x27200bc001000a))) (q (q (w 0x42488a570236 0x21c3ce8026804b 0x1a9a012c369004a 0x4c4012822507fe) (w 0x2c00b858b0b0e 0x295c07940258002 0x1412f40278702 0xa6000800b0a36)) (q (w 0x48c50c82c30045 0x1e743cb876b0052 0x5c2c38027010e 0x162c09880250b12) (w 0x1c82011c0010016 0x8c38c871113b6 0x162c0988587002e 0x400580250b12))))) (q (q (q (q (w 0x8fc1e2868c8017 0x1ac1ae81bb0432 0xeb414782150022 0x14016872909de) (w 0x2b2c15b40118002 0x3fc0088509058a 0x1ca40058773000e 0x460008005005a)) (q (w 0x44162835d0091 0x1ca40f7877701fe 0x143b9876f005a 0x46000800b000e) (w 0x99200bc00104c5 0x413440238002 0x9e00080ce804b 0x16e2014c0010add))) (q (q (w 0x41d6402b8002 0xb6000802c805f 0x85200ac0010029 0x416540318002) (w 0x600082248067 0x37201ac0030f19 0xbc00b8291005e 0x4ea00bc011051e)) (q (w 0xb4396858b006a 0x5c0058165001a 0x1a64095880e801b 0xe013800303d2) (w 0x15c41c385471531 0x4c0d0821900b2 0x14ec1488025028a 0x167c23c88530b5e)))) (q (q (q (w 0x5bc2848003023e 0x9c20a843b005a 0x4e4f987a08007 0x147403780030e6a) (w 0xe2c5802d0b22 0x16bc2bc80090ff1 0x262848479054e 0xd0c207812b0331)) (q (w 0x2439387f90952 0x1cd2004c02d09de 0xc004802d13e6 0x89c44540258b16) (w 0x943d086090d2e 0x2439a87690a16 0xb40b7858b0006 0x206c19380468007))) (q (q (w 0xb141ad854b0a92 0x12c1b383590b3e 0x5bc2cd80210cf6 0x7bc3e187a08013) (w 0x4f400d8190804b 0x1da43d085c7095e 0x27cc012800503de 0xc002802d0012)) (q (w 0x260088017001a 0xc00481ef06b1 0x44002802d001a 0x2c06d4003802e) (w 0x1e443f040098006 0xc0038595058a 0x4402580030122 0xb4001801d0012)))))) (q (q (q (q (w 0xd9c20488ee800f 0x1c002802d0042 0x1e00480110096 0x440f7858f0025) (w 0x240f780030f2a 0x1c0f78735000e 0x1c4a001c009005a 0x4001800513e6)) (q (w 0x7bc38f40018006 0x1c5c00087210042 0x600580050006 0x62001c0ff0eed) (w 0xc400f4007851e 0xbc003802f0056 0x2003c0010066 0x2143d040098b32))) (q (q (w 0x1c00085970f2e 0x3a005c0050006 0x884089400d8012 0x90c17d88170436) (w 0x1400182a705fe 0xe0008015000e 0x13413d81d10311 0x8c01480e7030e)) (q (w 0x69c0b2812b11e6 0x5417880070b2e 0x26000841d0012 0xc00485930015) (w 0x2001c00d0002 0x53a001c0030b1a 0xb439787350a12 0x42cb80050876)))) (q (w 0x3a001c003000e 0x163400080030b32 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h62 h64 h75 h76 h78 h79 h92 h108 h114 h120 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1140 21),Z2042,Z3495⟩,⟨Z190,(R u21 Z1458 21),(R (R Z2378 u78 78) u126 126),Z3901⟩,⟨(R u14 Z678 14),Z1634,(R (R Z2620 u59 59) u179 179),Z4043⟩,⟨Z970,(R Z1866 u108 108),(R u57 Z2927 57),Z4128⟩⟩,⟨⟨(R u1 Z37 1),Z1193,(R u57 Z2074 57),Z3608⟩,⟨(R Z374 u136 136),(R u62 Z1513 62),Z2411,Z3984⟩,⟨(R u14 Z792 14),(R u101 (R u65 Z1698 65) 101),(R u114 Z2687 114),Z4064⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R u62 (R u57 Z3111 57) 62),Z4166⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1228 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3663⟩,⟨(R u14 Z466 14),Z1557,Z2439,Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),Z1760,(R u120 (R u114 Z2791 114) 120),Z4083⟩,⟨(R u21 Z1049 21),(R u101 Z1937 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1049 21)⟩⟩,⟨⟨Z160,(R (R Z1335 u89 89) u92 92),(R u14 Z2333 14),Z3774⟩,⟨Z532,Z1588,(R u114 Z2583 114),Z4023⟩,⟨(R u114 Z929 114),Z1809,(R u120 Z2899 120),Z4105⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),Z3323,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u21 Z1144 21),(R u120 Z2047 120),Z3506⟩,⟨Z286,(R u85 Z1475 85),Z2382,Z3905⟩,⟨(R u14 Z688 14),Z1647,Z2656,Z4049⟩,⟨Z985,(R Z1870 u108 108),(R u123 (R u121 Z3027 121) 123),Z4135⟩⟩,⟨⟨(R u1 Z44 1),(R Z1205 u56 56),Z2135,Z3612⟩,⟨Z403,(R u14 Z1517 14),(R u79 Z2415 79),Z3988⟩,⟨(R u79 (R u76 Z809 76) 79),Z1727,(R u120 Z2692 120),Z4068⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),(R u62 Z3178 62),Z1018⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R (R (R Z2218 u75 75) u105 105) u108 108),Z3689⟩,⟨(R u14 Z478 14),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4007⟩,⟨Z895,Z1773,Z2823,Z4089⟩,⟨(R u85 Z1061 85),(R u101 Z1941 101),(R u120 Z3299 120),(R u85 Z1061 85)⟩⟩,⟨⟨Z174,(R (R Z1339 u89 89) u122 122),Z2340,Z3817⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u79 Z1596 79),(R u114 (R Z2590 u113 113) 114),Z4028⟩,⟨Z942,Z1818,(R u120 Z2904 120),Z4111⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),Z3351,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),Z2052,Z3522⟩,⟨Z333,Z1500,Z2388,Z3909⟩,⟨(R u79 Z765 79),(R Z1657 u92 92),(R u114 Z2675 114),Z4053⟩,⟨Z992,(R u37 Z1878 37),(R u123 (R u121 Z3037 121) 123),Z4148⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1217 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3635⟩,⟨(R u1 Z408 1),Z1527,(R u79 Z2421 79),Z3992⟩,⟨(R u76 Z820 76),(R u114 Z1750 114),(R u37 (R u21 Z2716 21) 37),Z4073⟩,⟨Z1028,(R u37 Z1908 37),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z1028⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R Z2299 u173 173),Z3754⟩,⟨(R u76 Z489 76),(R Z1579 u15 15),Z2476,Z4015⟩,⟨(R Z908 u50 50),Z1785,(R u120 Z2837 120),Z4093⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),Z3309,(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1358,(R u14 Z2344 14),Z3824⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1606,Z2600,Z4034⟩,⟨Z946,(R (R Z1840 u44 44) u164 164),(R u120 Z2908 120),Z4117⟩,⟨(R u85 Z1108 85),Z2011,Z3424,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R u120 Z2057 120),Z3546⟩,⟨(R Z349 u69 69),(R u62 Z1507 62),(R Z2404 u15 15),Z3917⟩,⟨(R u79 (R Z775 u75 75) 79),(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z4058⟩,⟨Z1001,(R u101 Z1890 101),(R u123 (R u121 Z3041 121) 123),Z4156⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1223 120),(R (R Z2169 u108 108) u122 122),Z3645⟩,⟨(R u65 Z437 65),(R (R Z1551 u78 78) u126 126),(R u79 Z2428 79),Z3996⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 Z1754 114),(R u101 (R u85 Z2742 85) 101),Z4079⟩,⟨(R Z1040 u92 92),(R u37 Z1913 37),Z3231,(R Z1040 u92 92)⟩⟩,⟨⟨Z141,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3765⟩,⟨(R u76 Z501 76),Z1584,Z2485,Z4019⟩,⟨Z923,Z1797,Z2858,Z4101⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),Z3318,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 (R u14 Z2348 14) 62),Z3868⟩,⟨(R u79 Z660 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4038⟩,⟨Z959,Z1845,(R u57 Z2923 57),Z4123⟩,⟨Z1129,Z2026,Z3488,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1141 21),(R u120 Z2043 120),Z3496⟩,⟨Z247,(R u21 Z1461 21),(R (R Z2379 u78 78) u126 126),Z3902⟩,⟨(R u14 Z683 14),Z1640,(R Z2643 u113 113),Z4044⟩,⟨Z971,Z1867,(R u57 Z2928 57),Z4130⟩⟩,⟨⟨(R u1 Z38 1),Z1194,(R u57 Z2076 57),Z3609⟩,⟨Z386,(R u14 Z1514 14),(R u79 Z2412 79),Z3985⟩,⟨(R u14 Z793 14),Z1712,(R u114 Z2688 114),Z4065⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1896 101),(R u62 (R u57 Z3112 57) 62),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),Z1229,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3665⟩,⟨Z469,Z1558,Z2444,Z4003⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u120 (R u114 Z2792 114) 120),Z4084⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),(R Z3261 u125 125),(R u21 Z1057 21)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u62 Z2335 62),Z3810⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1589 79),(R u114 Z2586 114),Z4024⟩,⟨Z930,Z1813,(R u120 Z2900 120),Z4107⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),Z3325,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R Z1154 u151 151),Z2048,Z3517⟩,⟨Z289,(R u85 Z1481 85),Z2383,Z3906⟩,⟨(R u14 Z690 14),(R Z1653 u92 92),Z2657,Z4050⟩,⟨Z988,(R u37 Z1873 37),(R u123 (R u121 Z3028 121) 123),Z4136⟩⟩,⟨⟨(R u1 Z45 1),(R Z1206 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3613⟩,⟨Z404,(R u62 Z1518 62),Z2416,Z3989⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1735 u50 50),Z2693,Z4069⟩,⟨Z1021,Z1905,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1021⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1248 57),(R u37 Z2278 37),Z3690⟩,⟨Z479,Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4008⟩,⟨Z897,Z1774,Z2824,Z4090⟩,⟨(R u85 Z1062 85),Z1958,Z3300,(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1341,(R u62 Z2341 62),Z3820⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R u79 Z1598 79),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z4029⟩,⟨Z943,Z1821,(R u120 Z2905 120),Z4113⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),Z3359,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),(R u120 Z2053 120),Z3524⟩,⟨(R u79 Z334 79),(R u14 Z1503 14),Z2390,Z3911⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1658 u92 92),(R u114 Z2676 114),Z4054⟩,⟨Z993,(R u37 Z1885 37),(R u123 (R u121 Z3038 121) 123),Z4149⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1218 120),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3639⟩,⟨(R u1 Z414 1),Z1537,(R u79 Z2424 79),Z3993⟩,⟨(R u76 Z821 76),Z1751,(R u37 (R u21 Z2719 21) 37),Z4074⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),Z1294,(R u101 Z2304 101),Z3755⟩,⟨Z495,Z1580,(R Z2482 u108 108),Z4016⟩,⟨Z920,Z1788,(R u120 Z2838 120),Z4094⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u120 Z3310 120),(R u85 Z1068 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 (R u14 Z2345 14) 62),Z3825⟩,⟨Z618,Z1609,Z2606,Z4035⟩,⟨Z954,(R (R Z1842 u44 44) u164 164),(R u120 Z2909 120),Z4118⟩,⟨(R u85 Z1109 85),Z2016,Z3425,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,Z2059,Z3559⟩,⟨Z369,(R u62 (R u14 Z1510 14) 62),(R Z2406 u15 15),Z3981⟩,⟨(R u79 (R Z776 u75 75) 79),(R u37 (R u1 Z1677 1) 37),(R u120 (R u114 Z2684 114) 120),Z4059⟩,⟨Z1005,(R u101 Z1891 101),Z3052,Z4157⟩⟩,⟨⟨(R u65 Z71 65),Z1225,Z2170,Z3647⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R (R Z1552 u78 78) u126 126),Z2429,Z3997⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 Z1755 114),Z2753,Z4080⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1041 u92 92)⟩⟩,⟨⟨Z147,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3767⟩,⟨Z505,(R u79 Z1585 79),(R Z2486 u108 108),Z4020⟩,⟨(R u114 Z924 114),Z1799,(R u120 Z2888 120),Z4102⟩,⟨Z1076,(R u37 Z1974 37),Z3319,Z1076⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1388 u75 75) u89 89) u92 92),(R u62 (R u14 Z2349 14) 62),Z3898⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4039⟩,⟨Z962,Z1848,(R u57 Z2924 57),Z4124⟩,⟨(R u21 Z1130 21),Z2029,Z3489,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1142 21),(R u120 Z2045 120),Z3500⟩,⟨(R Z270 u5 5),(R u21 Z1462 21),(R (R Z2380 u78 78) u126 126),Z3903⟩,⟨(R u14 Z684 14),Z1641,Z2647,Z4045⟩,⟨Z979,(R Z1868 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4132⟩⟩,⟨⟨(R u1 Z39 1),Z1196,(R u57 Z2080 57),Z3610⟩,⟨Z400,(R u62 Z1515 62),Z2413,Z3986⟩,⟨Z797,Z1723,(R u114 Z2689 114),Z4066⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1898 101),(R u57 Z3117 57),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3668⟩,⟨(R u14 Z476 14),Z1560,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4004⟩,⟨Z883,Z1770,(R u120 Z2795 120),Z4085⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u120 Z3295 120),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u14 Z2336 14),Z3813⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1591 79),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4025⟩,⟨Z936,Z1814,(R u120 Z2901 120),Z4108⟩,⟨(R u21 Z1083 21),(R u101 Z1988 101),Z3327,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),(R u120 Z2049 120),Z3519⟩,⟨(R (R Z298 u69 69) u78 78),(R u85 Z1487 85),Z2385,Z3907⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1654 u92 92),Z2667,Z4051⟩,⟨Z989,(R u37 Z1874 37),(R u123 (R u121 Z3029 121) 123),Z4138⟩⟩,⟨⟨(R u65 Z63 65),Z1213,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3632⟩,⟨Z405,(R u62 (R u14 Z1519 14) 62),(R u79 Z2417 79),Z3990⟩,⟨(R u79 Z812 79),(R Z1737 u50 50),Z2700,Z4070⟩,⟨Z1022,(R u37 Z1906 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1022⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),(R u37 Z2284 37),Z3694⟩,⟨(R Z483 u12 12),(R Z1574 u15 15),Z2463,Z4011⟩,⟨Z900,Z1775,(R Z2829 u56 56),Z4091⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u120 Z3307 120),(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z176 76),Z1352,(R u14 Z2342 14),Z3821⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u79 Z1599 79),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4031⟩,⟨Z944,Z1822,(R u120 Z2906 120),Z4114⟩,⟨(R u85 Z1105 85),(R u101 Z1998 101),Z3372,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),(R u120 Z2054 120),Z3525⟩,⟨(R u79 Z335 79),(R u62 Z1504 62),Z2394,Z3913⟩,⟨(R u79 (R Z773 u75 75) 79),Z1659,(R u114 Z2677 114),Z4055⟩,⟨Z995,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3039 121) 123),Z4151⟩⟩,⟨⟨(R u65 Z68 65),Z1219,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3641⟩,⟨(R u1 Z415 1),(R (R Z1549 u78 78) u126 126),(R u79 Z2426 79),Z3994⟩,⟨(R u76 Z822 76),(R u114 Z1752 114),(R u37 (R u21 Z2720 21) 37),Z4076⟩,⟨Z1038,(R u37 Z1911 37),Z3211,Z1038⟩⟩,⟨⟨(R u65 Z130 65),Z1305,(R u101 Z2311 101),Z3756⟩,⟨(R u76 Z499 76),(R u79 Z1582 79),(R Z2483 u108 108),Z4017⟩,⟨Z921,Z1791,(R u120 Z2840 120),Z4097⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R Z3313 u126 126),(R u85 Z1069 85)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2346 62),Z3854⟩,⟨(R u79 Z656 79),Z1614,Z2607,Z4036⟩,⟨Z956,(R (R Z1843 u44 44) u164 164),(R u120 Z2910 120),Z4119⟩,⟨(R u85 Z1112 85),Z2020,Z3427,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1188,(R u57 Z2067 57),Z3560⟩,⟨Z370,Z1511,(R Z2408 u15 15),Z3982⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R u120 (R u114 Z2685 114) 120),Z4060⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1892 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4160⟩⟩,⟨⟨Z88,(R u120 Z1226 120),Z2183,Z3651⟩,⟨Z459,Z1553,Z2435,Z3998⟩,⟨(R u21 (R u1 Z847 1) 21),Z1756,(R u62 Z2773 62),Z4081⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩⟩,⟨⟨Z151,(R (R Z1313 u58 58) u154 154),Z2330,Z3769⟩,⟨(R Z510 u78 78),Z1586,(R Z2487 u108 108),Z4021⟩,⟨(R u114 Z925 114),Z1800,(R u120 Z2889 120),Z4103⟩,⟨(R u21 Z1077 21),(R Z1983 u167 167),Z3321,(R u21 Z1077 21)⟩⟩,⟨⟨Z186,(R u21 Z1449 21),Z2356,Z3899⟩,⟨(R u14 Z674 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z4040⟩,⟨Z967,Z1850,(R u57 Z2925 57),Z4126⟩,⟨(R u21 Z1131 21),(R Z2034 u56 56),Z3491,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1143 21),Z2046,Z3505⟩,⟨Z285,(R Z1470 u157 157),(R (R Z2381 u78 78) u126 126),Z3904⟩,⟨(R u14 Z687 14),Z1642,Z2655,Z4047⟩,⟨Z983,(R Z1869 u108 108),(R u123 (R u121 Z3026 121) 123),Z4134⟩⟩,⟨⟨(R u1 Z43 1),Z1199,Z2117,Z3611⟩,⟨Z401,(R u62 (R u14 Z1516 14) 62),Z2414,Z3987⟩,⟨(R u79 (R u76 Z808 76) 79),Z1725,(R u120 Z2691 120),Z4067⟩,⟨Z1016,(R u101 Z1901 101),(R u57 Z3118 57),Z1016⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3670⟩,⟨(R u14 Z477 14),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4006⟩,⟨Z894,Z1771,Z2806,Z4086⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),(R u120 Z3298 120),(R u85 Z1060 85)⟩⟩,⟨⟨Z173,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u62 (R u14 Z2339 14) 62),Z3816⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u79 Z1595 79),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4027⟩,⟨Z941,Z1817,(R u120 Z2903 120),Z4109⟩,⟨(R u21 Z1085 21),(R u101 Z1995 101),Z3328,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),(R u120 Z2051 120),Z3521⟩,⟨(R u79 Z331 79),(R (R Z1496 u89 89) u125 125),Z2387,Z3908⟩,⟨(R u79 Z753 79),(R Z1655 u92 92),(R u120 (R u114 Z2674 114) 120),Z4052⟩,⟨Z990,(R u37 Z1875 37),(R u123 (R u121 Z3036 121) 123),Z4140⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1215 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3633⟩,⟨Z406,(R u62 (R u14 Z1520 14) 62),(R u79 Z2418 79),Z3991⟩,⟨(R u79 Z813 79),Z1749,(R u37 (R u21 Z2710 21) 37),Z4072⟩,⟨Z1025,(R u37 Z1907 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1025⟩⟩,⟨⟨(R u65 Z118 65),Z1256,(R u37 Z2290 37),Z3752⟩,⟨(R u76 Z488 76),(R Z1577 u15 15),Z2475,Z4012⟩,⟨(R Z906 u50 50),Z1782,(R Z2830 u56 56),Z4092⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),(R u120 Z3308 120),(R u85 Z1065 85)⟩⟩,⟨⟨Z177,Z1353,(R u62 Z2343 62),Z3823⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z1601,Z2594,Z4033⟩,⟨Z945,(R (R Z1839 u44 44) u164 164),(R u120 Z2907 120),Z4115⟩,⟨(R u85 Z1107 85),Z2009,Z3417,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1171 85),(R u120 Z2056 120),Z3545⟩,⟨(R u79 Z344 79),(R u14 Z1506 14),Z2399,Z3915⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2679 120),Z4056⟩,⟨Z996,(R u101 Z1889 101),(R u123 (R u121 Z3040 121) 123),Z4153⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1221 120),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3642⟩,⟨(R u1 Z420 1),(R (R Z1550 u78 78) u126 126),(R u79 Z2427 79),Z3995⟩,⟨Z830,Z1753,(R u101 (R u85 Z2736 85) 101),Z4078⟩,⟨(R Z1039 u92 92),(R u37 Z1912 37),Z3227,(R Z1039 u92 92)⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3757⟩,⟨(R u76 Z500 76),Z1583,(R Z2484 u108 108),Z4018⟩,⟨(R u114 Z922 114),Z1796,(R u120 Z2841 120),Z4098⟩,⟨(R u85 Z1073 85),(R u37 Z1971 37),Z3317,(R u85 Z1073 85)⟩⟩,⟨⟨Z183,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u14 Z2347 14),Z3866⟩,⟨(R u79 Z657 79),Z1620,Z2613,Z4037⟩,⟨Z957,(R (R Z1844 u44 44) u164 164),(R u120 Z2911 120),Z4121⟩,⟨Z1128,Z2022,Z3430,Z1128⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1190,(R u57 Z2070 57),Z3606⟩,⟨Z373,(R u14 Z1512 14),Z2409,Z3983⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1692 65) 101),(R u120 (R u114 Z2686 114) 120),Z4062⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1894 101),(R u62 (R u57 Z3106 57) 62),Z4161⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1227 120),Z2188,Z3661⟩,⟨(R u14 Z465 14),Z1554,Z2437,Z3999⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1758 114),(R (R Z2776 u50 50) u56 56),Z4082⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨Z157,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2332 62),Z3773⟩,⟨Z528,(R u79 Z1587 79),(R Z2511 u50 50),Z4022⟩,⟨(R u114 Z927 114),Z1801,(R u120 Z2895 120),Z4104⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),Z3322,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u21 Z1452 21),Z2366,Z3900⟩,⟨(R u14 Z677 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z4041⟩,⟨Z969,(R Z1865 u108 108),(R u57 Z2926 57),Z4127⟩,⟨(R u21 Z1133 21),(R Z2035 u56 56),Z3493,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
