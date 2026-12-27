import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2570471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683715) (lf 57349) (lf 57349)) (lf 1433647) (lf 16040845519) (lf 1859795)) (node (lf 1207006482650996740) (lf 4161159206) (lf 4501428942933745877018) (lf 141304291885248)) (node (lf 1237127) (lf 1144019871287689390) (lf 53332690051105) (lf 3211591)) (node (lf 125906229502117) (lf 14027366537) (lf 1941613) (lf 15033720928))) (node (node (node (lf 873787397950718084) (lf 14362214486) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 1008921229322190992) (lf 8389615675)) (node (lf 13892968591) (lf 12685107355) (lf 12839492374438441861196) (lf 3244301)) (node (lf 1269907) (lf 1153027620231151800) (lf 1876069) (lf 3277149)) (node (lf 8486285992611741450374) (lf 1695949) (lf 1067481769849749676) (lf 15436415078))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 106114751766697) (lf 51132995624981) (lf 68727664902204)) (node (lf 10403111059) (lf 12953559227) (lf 16980353237) (lf 3211553)) (node (lf 14966841495) (lf 11953868503918561476612) (lf 1099008066820014244) (lf 3285391)) (node (lf 483375) (lf 5167947789) (lf 131407143362735) (lf 12080513076))) (node (node (lf 9731907719) (lf 33538661834773) (lf 52232641372183) (lf 69826438225983)) (node (lf 1220741) (lf 1564735) (lf 123710025162959) (lf 3260715)) (node (lf 1466531) (lf 56630687883271) (lf 1108012517094375590) (lf 123154966773776)) (node (lf 4094009381) (lf 5436465223) (lf 811091) (lf 14228676692)))) (node (node (node (node (lf 548871) (lf 125358553464916) (lf 548871) (lf 548871)) (lf 4228243495) (lf 1712209) (lf 16980549861)) (node (lf 13758505101) (lf 106115288703145) (lf 14832853147) (lf 3187075)) (node (lf 14429642887) (lf 35738356162593) (lf 53332622934048) (lf 3162443)) (node (lf 8412490009117514285188) (lf 13289160840) (lf 68727060930637) (lf 1925283))) (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715618958) (lf 5704933395) (lf 114248139091603012690067514)) (node (lf 2951695242168969052172) (lf 1548349) (lf 15101305051) (lf 3277077)) (node (lf 14698111123) (lf 1597507) (lf 59930430971973) (lf 3244383)) (node (lf 101716705222823) (lf 1695939) (lf 62129856897103) (lf 16912810108))) (node (node (node (lf 9597689991) (lf 139653412798566) (lf 9597689991) (lf 9597689991)) (lf 864788446912544912) (lf 50583239802900) (lf 141304224653533)) (node (lf 7748434236364146507923) (lf 16980091067) (lf 53332690034775) (lf 3227941)) (node (lf 122058542629006) (lf 13758931077) (lf 57731273252903) (lf 3187075)) (node (lf 1532077) (lf 14027432133) (lf 1144045712696787118) (lf 13087801408))) (node (node (lf 11342520455) (lf 29140413874196) (lf 51682885550102) (lf 69826371108926)) (node (lf 14295408773) (lf 8523358271) (lf 15101321423) (lf 3178813)) (node (lf 55528894341157) (lf 15503843527) (lf 7047274597) (lf 139647641436176)) (node (lf 3984766962290204639244) (lf 7449731143) (lf 2023669) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 14227996756) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 62128917192721) (lf 16443547829)) (node (lf 918828891648401540) (lf 105565532881064) (lf 53332555817045) (lf 3260675)) (node (lf 101165137297544) (lf 35738289045536) (lf 140752589668572) (lf 3293515)) (node (lf 56628003266567) (lf 745549) (lf 68726792429613) (lf 12080971828))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (lf 35737416605713) (lf 14430150867) (lf 17114816731)) (node (lf 936845489248256140) (lf 35738221977645) (lf 123709890928845) (lf 3227927)) (node (lf 103364428988556) (lf 811075) (lf 486445941139456036) (lf 3162467)) (node (lf 101716705222793) (lf 1925339) (lf 69826438291535) (lf 13087703092))) (node (node (node (lf 10134610055) (lf 16913358972) (lf 10134610055) (lf 10134610055)) (lf 3557187603) (lf 121510330671253) (lf 9445872513900345000124)) (node (lf 1243022085866012676) (lf 12953559213) (lf 69825498701903) (lf 3211559)) (node (lf 158336117121040) (lf 125908377247941) (lf 61029808136231) (lf 3342715)) (node (lf 1925295) (lf 14832738501) (lf 508967238281003088) (lf 125357211287616))) (node (node (lf 1122437) (lf 9002857885867424759972) (lf 1108003719927611542) (lf 9445881521099197104318)) (node (lf 14295670933) (lf 11732696719620923932718) (lf 17114587355) (lf 3244351)) (node (lf 10773348927598900822020) (lf 15503777927) (lf 893035) (lf 12080930868)) (node (lf 15906250925) (lf 4058707078566841466894) (lf 2007219) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 125358687682646) (lf 1335431) (lf 1335431)) (lf 11879702671) (lf 14027448465) (lf 16577781975)) (node (lf 11745239183) (lf 8254890043) (lf 68725987057749) (lf 3350935)) (node (lf 12349259912) (lf 141300197744817) (lf 1859683) (lf 3162451)) (node (lf 127005338443943) (lf 876623) (lf 110016824868412175078228012) (lf 14228455508))) (node (node (node (lf 11074183301) (lf 15772450916) (lf 11074183301) (lf 11074183301)) (lf 11215908654132681342992) (lf 14430134419) (lf 68727732019261)) (node (lf 5570207763) (lf 11658630518499585720364) (lf 15101305037) (lf 3162395)) (node (lf 120958896734348) (lf 1859779) (lf 1099008066820260004) (lf 3178861)) (node (lf 828755251310133384) (lf 6241787981) (lf 110621361578709332567638062) (lf 125356405981236))) (node (node (node (lf 13355901063) (lf 17046683760) (lf 13355901063) (lf 13355901063)) (lf 12148170899) (lf 1098995421161226388) (lf 2089087)) (node (lf 14295408787) (lf 139100905971885) (lf 12913288357932669026382) (lf 3326247)) (node (lf 417827) (lf 8412670172895966150788) (lf 495453140528185382) (lf 9664225296)) (node (lf 1417261) (lf 14832738445) (lf 508966138500743216) (lf 12885819456))) (node (node (lf 11342585993) (lf 9002857885867424645268) (lf 6376104027) (lf 141304359002305)) (node (lf 5838659591) (lf 140200686117039) (lf 17114587343) (lf 3227973)) (node (lf 99517145063557) (lf 127008023044231) (lf 1941739) (lf 1335363)) (node (lf 12684992653) (lf 14027448463) (lf 2023603) (lf 917571))))) (node (node (node (node (node (lf 155653) (lf 17047249022) (lf 155653) (lf 155653)) (lf 3288719399) (lf 14966972559) (lf 1859763)) (node (lf 9731940485) (lf 4161159190) (lf 14967087323) (lf 141304291655872)) (node (lf 1761431) (lf 1581121) (lf 53332689952801) (lf 3227975)) (node (lf 125905692565637) (lf 13960265924) (lf 68727060930661) (lf 15302156388))) (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 1728595) (lf 8523833435)) (node (lf 927837190414786694) (lf 12819325083) (lf 12839492372788973043788) (lf 3211535)) (node (lf 1532059) (lf 1153027620231151792) (lf 59930162520133) (lf 3342685)) (node (lf 1035923583015338118) (lf 1679555) (lf 1135037413930401964) (lf 1376363))) (node (node (node (lf 2617434119) (lf 15772467302) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 46734814781461) (lf 68727664771132)) (node (lf 12013723795) (lf 139101174472891) (lf 16980353229) (lf 3244321)) (node (lf 104463940632718) (lf 11953940561512599404548) (lf 1892455) (lf 3342703)) (node (lf 10994736881380318609442) (lf 7315628109) (lf 140203773255855) (lf 138550545711156))) (node (node (lf 9731907719) (lf 33538661720085) (lf 51682885648454) (lf 69827176546398)) (node (lf 1482901) (lf 4362592315) (lf 140202833862871) (lf 3309867)) (node (lf 1859747) (lf 12027664488512300269574) (lf 1108016365720617126) (lf 15771762704)) (node (lf 3020201997) (lf 6376005711) (lf 811059) (lf 14362001475)))) (node (node (node (node (lf 548883) (lf 126458065109076) (lf 548883) (lf 548883)) (lf 3154436111) (lf 62128917192783) (lf 16980549845)) (node (lf 11610988677) (lf 12953526453) (lf 14967070875) (lf 3195139)) (node (lf 12416376981) (lf 35738221944865) (lf 53332622835744) (lf 3195211)) (node (lf 8412526040113556504708) (lf 13960265864) (lf 68727060930605) (lf 1335408))) (node (node (node (lf 9463472261) (lf 15033262176) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 6107619411) (lf 17114833147)) (node (lf 114910844559501) (lf 35738222026805) (lf 139103053766869) (lf 3293461)) (node (lf 10403094669) (lf 565315) (lf 57731139018789) (lf 3293535)) (node (lf 97318121824393) (lf 1794255) (lf 62129856897071) (lf 17047027838))) (node (node (node (lf 10134560903) (lf 917611) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 46734747664404) (lf 141304224653501)) (node (lf 1220629) (lf 106115557138605) (lf 69825498701915) (lf 3260709)) (node (lf 122058542596238) (lf 15369674949) (lf 61029808365639) (lf 3219847)) (node (lf 1925293) (lf 14832771277) (lf 62129856946281) (lf 116561118134336))) (node (node (lf 9731907717) (lf 32988905898004) (lf 1108007568553951430) (lf 9445881521099734106334)) (node (lf 14295670933) (lf 69823350956079) (lf 17114603743) (lf 3277117)) (node (lf 55528894275589) (lf 13893165191) (lf 7584161895) (lf 1376291)) (node (lf 11879686309) (lf 5302181903) (lf 2056437) (lf 15301640259)))) (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 4058562945784431820814) (lf 12396644407632502292496) (lf 16443416757)) (node (lf 1171471) (lf 1531963) (lf 68725987057755) (lf 3293443)) (node (lf 10067542152) (lf 35738154827808) (lf 1153045214564942032) (lf 3342667)) (node (lf 6912532487) (lf 876621) (lf 68726792233005) (lf 12886278208))) (node (node (node (lf 10000375941) (lf 139653010145376) (lf 10000375941) (lf 10000375941)) (lf 62126769446957) (lf 14698586323) (lf 17114816699)) (node (lf 936845489248239752) (lf 68723839311925) (lf 139103322218709) (lf 3277079)) (node (lf 120956615032972) (lf 1614019) (lf 468429893160960036) (lf 3228003)) (node (lf 6789194545579406164104) (lf 1053962173398220994) (lf 69826438291503) (lf 116560312827956))) (node (node (node (lf 11208351879) (lf 17046683755) (lf 11208351879) (lf 11208351879)) (lf 483379) (lf 1098999269653364932) (lf 9445872513899808129212)) (node (lf 1243039678052057092) (lf 139101174472877) (lf 69825364451415) (lf 3227943)) (node (lf 1335331) (lf 117111747289221) (lf 495453140528414790) (lf 10939924496)) (node (lf 1532067) (lf 15906480325) (lf 508967238281003056) (lf 126456722931776))) (node (node (lf 11342520453) (lf 9002857885867424759956) (lf 1108007568553853078) (lf 9445881518900173848766)) (node (lf 117110136283269) (lf 12953575611) (lf 140202699579599) (lf 3277119)) (node (lf 99517413531813) (lf 127008023109831) (lf 909419) (lf 12886237248)) (node (lf 12684992677) (lf 14027448519) (lf 2056439) (lf 876611)))) (node (node (node (node (lf 1597575) (lf 126458199326806) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 15101206733) (lf 2056315)) (node (lf 13892722831) (lf 4228341787) (lf 68725987057741) (lf 3178761)) (node (lf 12349243528) (lf 141300197728433) (lf 6913040483) (lf 3277139)) (node (lf 127004935774343) (lf 745539) (lf 139104127590605) (lf 14362673238))) (node (node (node (lf 13221666949) (lf 15301738596) (lf 13221666949) (lf 13221666949)) (lf 106114751783081) (lf 14698569875) (lf 68727731888189)) (node (lf 3025491222364862709779) (lf 11658900736126696767532) (lf 16980386013) (lf 3293467)) (node (lf 10403111055) (lf 1613893) (lf 1062975421309026468) (lf 3309933)) (node (lf 828759099802173576) (lf 7315529805) (lf 110621361574202983892762670) (lf 126455917625396))) (node (node (node (lf 13356032135) (lf 139654889193596) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 9003002017000365523092) (lf 69827243663455)) (node (lf 12147925139) (lf 16980091061) (lf 123710025195735) (lf 3162411)) (node (lf 811043) (lf 1630279) (lf 1108016365720846534) (lf 13087408144)) (node (lf 3288703013) (lf 15906480269) (lf 1007715) (lf 138551351017536))) (node (node (lf 1384585) (lf 4228276247) (lf 6241869907) (lf 141304358772929)) (node (lf 1252047976952643590) (lf 17114341567) (lf 9371954918371161194702) (lf 3260741)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 1958123) (lf 1597603)) (node (lf 15906349229) (lf 14966972615) (lf 2056419) (lf 1597552))))) (node (node (node (node (node (lf 548869) (lf 117661971955796) (lf 548869) (lf 548869)) (lf 4228259887) (lf 16040714383) (lf 1728691)) (node (lf 112709673787525) (lf 3355754518) (lf 14832853203) (lf 141304157438144)) (node (lf 14429642887) (lf 35738356260913) (lf 53332555735073) (lf 3293511)) (node (lf 125906229436549) (lf 114362498449544) (lf 62129722662989) (lf 15436374118))) (node (node (node (lf 2483200005) (lf 139652339056726) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 5839167571) (lf 8523833403)) (node (lf 1187857) (lf 12550824091) (lf 123709890978005) (lf 3178773)) (node (lf 1794203) (lf 1153027620231119024) (lf 59930162520101) (lf 3162463)) (node (lf 97318121824421) (lf 1794253) (lf 1957999) (lf 1925288))) (node (node (node (lf 4764917767) (lf 15435956326) (lf 4764917767) (lf 4764917767)) (lf 106114751766673) (lf 51132995510293) (lf 68726725247036)) (node (lf 14161207443) (lf 12685107381) (lf 9298167940976811344076) (lf 3326241)) (node (lf 122056126677134) (lf 14295867589) (lf 61029942616135) (lf 3252619)) (node (lf 1433773) (lf 6241755149) (lf 1144045712696983758) (lf 139650057355316))) (node (node (lf 11342520455) (lf 32988906012708) (lf 51682885648406) (lf 69827176546366)) (node (lf 1745045) (lf 69823350956091) (lf 15101321431) (lf 3326251)) (node (lf 1351717) (lf 12027736546106338197510) (lf 9076870067985174806694) (lf 9664593936)) (node (lf 7315234853) (lf 7449747535) (lf 679987) (lf 14362894422)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 62128917192781) (lf 16980549813)) (node (lf 13758472325) (lf 12416622761) (lf 9224371956933029675162) (lf 3227907)) (node (lf 12416376969) (lf 35738289143856) (lf 53332488618016) (lf 3244363)) (node (lf 1368103) (lf 13960249480) (lf 62129722466349) (lf 16912769148))) (node (node (node (lf 10000343173) (lf 15772418144) (lf 10000343173) (lf 10000343173)) (lf 62126769446959) (lf 5839151123) (lf 16980599003)) (node (lf 792713258540826760) (lf 68723839311931) (lf 14832853205) (lf 3326229)) (node (lf 12684845205) (lf 581699) (lf 59930162274341) (lf 3318163)) (node (lf 101716705222821) (lf 1925327) (lf 69826572574799) (lf 105565196386356))) (node (node (node (lf 11208302727) (lf 1925232) (lf 11208302727) (lf 11208302727)) (lf 434227) (lf 414377900465750036) (lf 9445872513900345131228)) (node (lf 46732801122323) (lf 12953559221) (lf 53332690001999) (lf 3309861)) (node (lf 53330676293649) (lf 14295801989) (lf 61029808365607) (lf 3277179)) (node (lf 1433763) (lf 15906513101) (lf 62129856946257) (lf 117660629778496))) (node (node (lf 9731907717) (lf 99517816152213) (lf 999917328870719638) (lf 9445881521099734106302)) (node (lf 12147925125) (lf 8523341883) (lf 140202699612375) (lf 3326269)) (node (lf 10773132750418740527108) (lf 15503909063) (lf 7584161893) (lf 1376419)) (node (lf 12685025453) (lf 7449862223) (lf 2007267) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 12396716465226540220432) (lf 17114783975)) (node (lf 1216014783430647814) (lf 4228358203) (lf 68725718605909) (lf 3318163)) (node (lf 12349259924) (lf 106115691421873) (lf 140752589668560) (lf 3178833)) (node (lf 10847144907794593103878) (lf 647235) (lf 110016382146554406048989228) (lf 1376323))) (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 62125695672337) (lf 14295916691) (lf 2072701)) (node (lf 1543675923) (lf 68723839311917) (lf 15101305045) (lf 3293463)) (node (lf 120958896783508) (lf 1630403) (lf 486445941139210276) (lf 3309923)) (node (lf 828759099802173604) (lf 1679437) (lf 69826438094895) (lf 117659824472116))) (node (node (node (lf 13355835527) (lf 17047576702) (lf 13355835527) (lf 13355835527)) (lf 417811) (lf 990909030104334484) (lf 9335178535360133824700)) (node (lf 1220755) (lf 16980123837) (lf 69825364418639) (lf 3260711)) (node (lf 303139) (lf 125907840311429) (lf 495453140528414758) (lf 11275468816)) (node (lf 1925307) (lf 13758931085) (lf 508967238280806448) (lf 12885778496))) (node (node (lf 11342585993) (lf 9002839869819446395028) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 1237015) (lf 140200686117051) (lf 14967038159) (lf 3350935)) (node (lf 95119098552453) (lf 118211393151111) (lf 876643) (lf 548899)) (node (lf 11611185293) (lf 14966989007) (lf 2023651) (lf 1925187)))) (node (node (node (node (lf 1335443) (lf 14362173526) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 14027432081) (lf 8523849851)) (node (lf 11745222791) (lf 8254906427) (lf 68725718556749) (lf 3211529)) (node (lf 155035032051730) (lf 869299194305118384) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 127005338427527) (lf 876635) (lf 139104127590573) (lf 15033761888))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 97318524493969) (lf 8043744303020015894674) (lf 68726792364093)) (node (lf 10134659219) (lf 11658900734477227950124) (lf 139103053717709) (lf 3326235)) (node (lf 14966546583) (lf 55531042086981) (lf 1099004218327990436) (lf 3342701)) (node (lf 828759099802157192) (lf 6241755205) (lf 140203773452495) (lf 12080472116))) (node (node (lf 7305658333200028598407) (lf 837768498751226002) (lf 1098999269653250196) (lf 69827243663423)) (node (lf 14295408787) (lf 16980091053) (lf 140202833862875) (lf 3195179)) (node (lf 1351843) (lf 56630687948871) (lf 1108016365720846502) (lf 116557896908816)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 1007699) (lf 139650862661696))) (node (node (lf 1155085) (lf 3422871575) (lf 8255152219) (lf 141304224555201)) (node (lf 1237139) (lf 17114325179) (lf 1843297) (lf 3293509)) (node (lf 125905424130181) (lf 14027382981) (lf 1925347) (lf 14228414548)) (node (lf 15906218125) (lf 16040714439) (lf 2056403) (lf 16912449603))))) (node (node (node (node (node (lf 155655) (lf 123159530176596) (lf 155655) (lf 155655)) (lf 7449485359) (lf 8781650092566125265038) (lf 9224480056518695862450)) (node (lf 11611021453) (lf 4161060886) (lf 16846135515) (lf 3162371)) (node (lf 14429642899) (lf 35738356260897) (lf 53332622934096) (lf 3342663)) (node (lf 6641602578041397330052) (lf 114362498449544) (lf 62129722662957) (lf 1335403))) (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 16040452239) (lf 6107603027) (lf 8255135803)) (node (lf 2951695233922430500872) (lf 9224227824150620029082) (lf 139103322218715) (lf 3227925)) (node (lf 14698111123) (lf 1153027620096901296) (lf 55531981545509) (lf 3211615)) (node (lf 92919941079177) (lf 1925325) (lf 69826572574823) (lf 1376368))) (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 106114751733905) (lf 50583239802948) (lf 141304224719069)) (node (lf 12013756563) (lf 139100906021045) (lf 1826911) (lf 3178789)) (node (lf 122058542629014) (lf 15369609413) (lf 61029942616103) (lf 3162491)) (node (lf 1417379) (lf 3984911095072614285324) (lf 1076488969238724782) (lf 12885450816))) (node (node (lf 1122439) (lf 32988906012692) (lf 47834259308566) (lf 69827176415294)) (node (lf 12147925125) (lf 4362592303) (lf 140202833862863) (lf 3211569)) (node (lf 29140078338053) (lf 14430101703) (lf 62129454243941) (lf 138548129792016)) (node (lf 7315365933) (lf 6375989319) (lf 67076786634802) (lf 15033172035)))) (node (node (node (node (lf 1106053) (lf 15772319828) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 53331750395921) (lf 16443547861)) (node (lf 13758734477) (lf 12953526441) (lf 1810525) (lf 3252619)) (node (lf 12416360585) (lf 35738289143840) (lf 123709958095056) (lf 3260747)) (node (lf 6912598055) (lf 647245) (lf 68726792429645) (lf 17046986878))) (node (node (node (lf 11074084997) (lf 15033303136) (lf 11074084997) (lf 11074084997)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 16980598971)) (node (lf 936828446616682632) (lf 68723570860085) (lf 16980353243) (lf 3211543)) (node (lf 12684845197) (lf 680003) (lf 486445941139456068) (lf 3342687)) (node (lf 97318121808009) (lf 1794243) (lf 69826572574767) (lf 12080144436))) (node (node (node (lf 13355786375) (lf 16912449643) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 50583239688212) (lf 9445872513900345131196)) (node (lf 46732801122309) (lf 139101174472885) (lf 69825498701911) (lf 3326245)) (node (lf 158333969637392) (lf 15369543813) (lf 56631493189671) (lf 3309947)) (node (lf 1532079) (lf 14027432077) (lf 62129856946225) (lf 123158187999296))) (node (node (lf 11342520453) (lf 6936804533563976614036) (lf 1108007568553951382) (lf 9445881521099733975230)) (node (lf 14295408773) (lf 8523341871) (lf 14967070935) (lf 3211583)) (node (lf 10773348923200854310916) (lf 14430036103) (lf 1925227) (lf 12080021539)) (node (lf 11879686285) (lf 7449731087) (lf 2007251) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 15101206735) (lf 17114783959)) (node (lf 9731956871) (lf 4094124083) (lf 53332555767885) (lf 3326211)) (node (lf 101165137297544) (lf 106115691389105) (lf 140752589652176) (lf 3342673)) (node (lf 96218610196615) (lf 745551) (lf 110016824881924623630434348) (lf 1597608))) (node (node (node (lf 13221601413) (lf 15301697636) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 14698602707) (lf 68727732019293)) (node (lf 3422724115) (lf 68723570810925) (lf 139103322218701) (lf 3326231)) (node (lf 120958896783500) (lf 1728707) (lf 1099008066820260036) (lf 3342691)) (node (lf 792726454291169416) (lf 5436448837) (lf 110620845065368920025317422) (lf 123157382692916))) (node (node (node (lf 11208417415) (lf 16912449648) (lf 11208417415) (lf 11208417415)) (lf 12550840499) (lf 1098999269653364884) (lf 9445872510601273245884)) (node (lf 12147925139) (lf 12685058221) (lf 12913153249393756520526) (lf 3309863)) (node (lf 319523) (lf 125908377182341) (lf 468430992672604198) (lf 98965710602256)) (node (lf 1053944579064430754) (lf 15906611405) (lf 508967238012370992) (lf 15772155968))) (node (node (lf 1187977) (lf 9002857884217955877012) (lf 1794139) (lf 141304359002337)) (node (lf 5838659603) (lf 12953575599) (lf 17114587351) (lf 3178821)) (node (lf 125905692598437) (lf 127007486173319) (lf 1007723) (lf 1597475)) (node (lf 15906218149) (lf 16040730831) (lf 2023635) (lf 1925315)))) (node (node (node (node (lf 1597587) (lf 15772336214) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 15101206673) (lf 8389615707)) (node (lf 13892706439) (lf 12819341499) (lf 12839366271999406669900) (lf 3178765)) (node (lf 155037179789339) (lf 9445602264933595545776) (lf 15504023779) (lf 3244381)) (node (lf 783718705347707014) (lf 12175328519692063703106) (lf 130307497500845) (lf 15302197348))) (node (node (node (lf 7231862348606289805445) (lf 139653278580836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783057) (lf 1744981) (lf 68727664902236)) (node (lf 10403094675) (lf 106115557187765) (lf 14832804045) (lf 3178785)) (node (lf 12819062927) (lf 55531042021381) (lf 9003074083391570215076) (lf 3211631)) (node (lf 483373) (lf 7315497029) (lf 140203773452463) (lf 15772057652))) (node (node (lf 145136138895364) (lf 1482805) (lf 1761367) (lf 69827243532351)) (node (lf 117110136283283) (lf 9298023808194401697964) (lf 15101321435) (lf 3244331)) (node (lf 1368227) (lf 56630151012359) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 7315267629) (lf 1695823) (lf 1007667) (lf 14227767363))) (node (node (lf 1206988890464952324) (lf 4228177943) (lf 8255168603) (lf 141304291885280)) (node (lf 14429642899) (lf 17114325167) (lf 53332690051153) (lf 3342661)) (node (lf 99517413499013) (lf 14027382921) (lf 2056427) (lf 14362632278)) (node (lf 8707709976289488437388) (lf 13893165199) (lf 2056371) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a314c5770c51 0x195242ec35d099a 0x17c413c485f8982 0x3b40bc826f84de) (w 0x218e30e866690c3 0x111a432c42508c9 0x75a433c63f0bba 0x199a17ac2f505f2)) (q (w 0xf5404848698bba 0x195c2f5865290d7 0x195e14582728ca7 0x13cc235486d859a) (w 0x17b42a0486f8c2e 0x1b1c0b7453b8a76 0x150600686870d12 0x1992438c2270145))) (q (q (w 0x17f433548738b4e 0x177c14148758bee 0xeca43cc66710ef 0x119243dc4e909be) (w 0x17bc22a487d8bca 0x17f422b445588ba 0x21fe305864d08bb 0x1122440c24d0505)) (q (w 0x185c2374883884a 0x4c2443c103110b 0x82444c12101b6 0x11ca445c0fd0202) (w 0xd9c236c46d0bee 0xd3422c488d89c2 0x68a448c0f3111f 0x1d0436a421d843a)))) (q (q (q (w 0xa3414587928dab 0xbcc17b81d69127 0xbde28d855285e7 0x225631586790ca1) (w 0x1c2a44bc0eb08ad 0xbec0a148998e96 0x227631586509137 0x227e167860d1129)) (q (w 0x13ac450c67b0a21 0x229617f81d69147 0x172453c56b0bad 0xdb42b048a986de) (w 0x22b61b684709157 0x11ba457c61d0cc5 0x177433148b189ca 0x114a45ac4631167))) (q (q (w 0x109422548b7868a 0x9040b981bc9173 0x22f630e86649177 0x11ca45fc62b0c9d) (w 0x11ce30b84f706de 0x75a44bc613112d 0x5740b9817b1072 0x230e1b7846c9183)) (q (w 0x1874462c2e90ccd 0x23260cb81d6918f 0x209a44ec6771139 0x9040eb48cb8ad2) (w 0x233e1268268919b 0x82e107820b0501 0x1952468c34508a9 0x1ad2469c48f0b02))))) (q (q (q (q (w 0x63414046958d2a 0x1eb414787908d6b 0x1cb438848d59126 0x235e0e1839f0dc6) (w 0x22d246cc25904e5 0x821f7c3eb07de 0x5cc13748b586de 0x237617d832491b7)) (q (w 0x1b960e186990dc9 0x118a46fc0e50225 0xbec0a548e190d2 0x5cc17a831e91c7) (w 0x1834328431f859e 0x18bc0eb48e585b6 0x221e27b888691cf 0x1eca358c7450d61))) (q (q (w 0x19a2474c0e301ca 0x3d408c48eb8b4e 0xe241e4838a91db 0x1ade34c86b691df) (w 0x1942478c1eb03ad 0x23d623888f38bde 0x32247bc36f08e1 0xcd445a48f98242)) (q (w 0x5740af81b8916b 0x23f626d88c291f7 0x11b247fc2e90621 0x240e1b7890189ca) (w 0x1232482c6230ccd 0x179422549078c5a 0x1b8e37181c29213 0x2392485c19b0375)))) (q (q (q (w 0xf441d948e58976 0x145428b83fb0906 0x10ec093848c87f7 0x24362d28668824f) (w 0x46a471c4eb11c5 0x1f94445490f81c6 0x222a488c1030efe 0xc9a445c7e10efa)) (q (w 0x12fc468491385aa 0x245e03b8112922b 0x190a48cc35708b1 0x131c462491b8c3a) (w 0x247e1748280923b 0x2b2490c0e10235 0x1d2436d49238256 0x249606981c30d4a))) (q (q (w 0x1cfa493c34b0a79 0x24a62db839f1132 0x1a32495c62b0cd5 0x3436f892d8e8a) (w 0x14f40fb85a2925f 0xb640eb49318a6e 0x24b438642c7858e 0x992496c39f001a)) (q (w 0x1d143864933849a 0x24de2ed8530926b 0x123249cc4cf08c5 0x14da49dc125095e) (w 0x166c29c493d8b36 0x96c3178606927f 0x250e2f182809283 0x75a4a2c24d0501)))))) (q (q (q (q (q (w 0x4e44a3c2c905ba 0x252e0bd85389293 0x52c0a282a30601 0x1a5e34c8696929b) (w 0x14ba34cc2590191 0x14da4a7c4470bc2 0x23624a8c4470676 0x186c33348d981b6)) (q (w 0x187431f495385c2 0x255e174894492ab 0x9a24acc62d0c0d 0x1094231495b82ca) (w 0x257e31981d692bb 0x19024b0c58b0c81 0xb4417949638b9e 0x1f024b2c327064a))) (q (q (w 0x1a3400649678b06 0x1794224468d8d1e 0x48c0a3468f84d2 0x25ae372874292d3) (w 0x75a4b6c3bf0c7d 0x259c3dc496f8332 0x24be49781c292cf 0x70a4b8c5df04cd)) (q (w 0x177431f46df8dbe 0x176c29749738892 0x1c36386839e92eb 0x75a4bbc2bf03ad) (w 0x190a162c2d7058a 0x123216bc4470bba 0x25e631884f1024a 0x10e44a0497b886e)))) (q (q (q (w 0x31e063825c9283 0x4e212ec5df1189 0x48c153497d8106 0x26062ce853892ff) (w 0x324c1c5df0ccd 0x51a343c6890d0e 0xaa418e46898242 0x257e2bf895e930b)) (q (w 0x181a4c3c4f10ce9 0xcec223443b8876 0x262e315866c9313 0xa124c6c4251271) (w 0xd5c29e498f849a 0x264e2f284669323 0x2c24cac1210269 0x1d2435c40b1810e))) (q (q (w 0x265e1ab84548d73 0x26663cd84cf0f55 0x4424cdc06b015d 0x130422b499d81ea) (w 0x26860658448933f 0x11ba4d1c5830c7d 0xadc32049a58862 0x226439349a78b16)) (q (w 0x20c4cd4899873e 0xa8615082de9337 0x46a10fc21f0145 0xb2c4bb49a980f6) (w 0x26ae272850e92ef 0x119c4d6c5e10aa5 0x17fc0f58270935f 0x5224d8c1f10c9e))))) (q (q (q (q (w 0x169c33149b38142 0x26de0438138936b 0x11aa4dcc5bf03ad 0x136c23549bb89c2) (w 0x7ac13749bd886e 0x21444bb49bf864e 0x32c13949c1859e 0xb0416881d69387)) (q (w 0x271e275866e938b 0x17224e4c16504dd 0x16cc46b43fd87fa 0x17842ab49cb8b62) (w 0x273e2ed8552939b 0x12dc4e8c41b0a2d 0x1ec43df887a93a7 0x2756038892090f7))) (q (q (w 0x4524ebc5830c81 0x11524ecc119005a 0x38c13749db891e 0x27364e6846693bb) (w 0x277e016802f04dd 0x202a4f0c1230269 0x206a4f1c8110b4e 0x23c24f2c80b084a)) (q (w 0x13c2b048f1842e 0x9e412b88f093cf 0x116213cc32704e6 0x180c13848f181d6) (w 0x18542b049e98bda 0x17b4301827493d7 0x27be30c856493db 0x23c6309843111e1)))) (q (q (q (w 0x157234bc6970019 0x138c23649f18c2a 0x27d630c856093e7 0x27de308818504e9) (w 0xe2a4fcc51b0aa9 0x169c2e949fb86e2 0x272615489c893fb 0x155a4ffc5a50ce9)) (q (w 0x26c2034a018a36 0x280e1798324880f 0x257a502c4b308ad 0xb0c0eb4a078436) (w 0xb843374a0985a6 0x282e2ef861b0506 0xd0c1cf89350df1 0x28362c18589126b))) (q (q (w 0x257c0eb82fd0cdd 0x17fc2bc864e941f 0xb3c190827304f2 0x19c42f9867284f3) (w 0xd40fa81888ce3 0x21c620288708ce7 0x87a435c03710d5 0x574339421f80a6)) (q (w 0x17162bd85c48ce7 0x171a1bdc33506f5 0xcdc21e45c78af6 0xd661998358887b) (w 0x68a0cfc15f033d 0x57c0d041a382be 0x17262bd85c88343 0x168a2d0c5790b41))))))) (q (q (q (q (q (q (w 0x5740c445a38af2 0x61e0ae81868313 0x8720c5c15d0315 0xa94063421d82be) (w 0xa962bd83fc818f 0x16621fec0e310d9 0x15c42cb45998ae2 0x16562b885948b2f)) (q (w 0x10ba0cac1570329 0xcac1a1442f865e 0xd8e19683628687 0x5b21b2c32d06c9) (w 0x15cc2dc416d82aa 0xd0619583408b73 0x16da2ddc5730b75 0x15d428e45b78ae6))) (q (q (w 0x5be0aa816e8a3b 0x11ca0b8c15502e1 0x1a448544738212 0x22ee14488ba90db) (w 0x249a485c609127d 0x18244c049278c1e 0x26063078990927f 0xfea16cc2d91361)) (q (w 0x13541f743fb8666 0x26462b88a0c87df 0xc7a4d8c5731395 0x5542a0431f82ba) (w 0x1a4e349800c8a83 0x32345c68b0019 0x1b6c0e1400d8d22 0x1b6e36e81c28d23)))) (q (q (q (w 0xe7a0e1c6e10385 0x1c2c1cf46dd8e12 0x1c26387839e8dc3 0xe7a385c711073d) (w 0x1c6c217439f8e26 0x10be38c842e8e1f 0x1472388c7330a39 0x1cd428e47138e6e)) (q (w 0x1476398851c8e33 0x18a238dc74d0c51 0x1d3c31447318ea2 0x18a63a386288e67) (w 0x1a42392c7490e49 0x1d2436e46918e92 0x10be3a4842e8dbb 0x18a228ec7490a39))) (q (q (w 0x1d2c34546298e92 0x1b6e3a586da8d17 0x1a9a370c74b0dc1 0x1d1436446a78e8a) (w 0x1b4e3a286d28d93 0x1c0a37cc7450df1 0x1d1438847038e8a 0x1b2e3a086ca8e23)) (q (w 0x3237dc7410df5 0x1d040e1400d8e82 0x1c263a087088387 0x1aea355c72d0d55) (w 0x1cb437e46bb8e5a 0x1c1639687048dfb 0x1a4a395c72d0e55 0x1cb438546938e5a))))) (q (q (q (q (w 0x1b3e37a86ce8e17 0x1b6235ec6f50d79 0x1bd435646d98dea 0x1bb637a86ec8d5b) (w 0x82362c6f50d89 0xea401046f58fee 0xcde19b80208753 0x82199c3330041)) (q (w 0xca4010472d8eee 0xcd619a80208653 0x8219cc3390041 0xebc01043a38746) (w 0x1cd63cb8020875f 0x8239bc7ed0041 0x1f2401047418fc2 0x1d1e3ff80208e8b))) (q (q (w 0x823a4c8030041 0x1f94010474b8ff6 0x1d3e3f880208e9b 0x823a8c7e90041) (w 0x1d6c01047778f62 0x7e00f83b28043 0xeca3adc77b0765 0x6c1d94015802a)) (q (w 0xece3c4875a8037 0x31a37ac7890de9 0x54c39640c782c2 0xca63bc832882a7) (w 0x1c4a19cc1630671 0x56c38c471382b6 0x14760ad851c8e33 0x1cd20adc15b0e21)))) (q (q (q (w 0x1e0c39b47118eda 0x1cd63be87408e5b 0x1d1a39bc7730e89 0x1e3c3a447418f1a) (w 0x1d1e3c5874a8e8b 0x1d3a3a4c77f0e99 0x1e043a8474b8f0a 0x1d3e3b887768e9b)) (q (w 0xb62010c7530041 0xcac4c842d98c1a 0xc7e144831e8ea3 0x1d4e32285810a7d) (w 0x115422c848f0c02 0xd3419b475b8c1e 0x12cc22b8455086a 0x93c49747778c16))) (q (q (w 0x139c00d477b84a2 0x7ec328479789ba 0xf4c2fe87b18b42 0x21fc305845708aa) (w 0x7ac0c543d38966 0x1f260cd886d0372 0x9d23f0c24d04cd 0x1c423f2c17b04b2)) (q (w 0x1eea3f4c0d901d2 0xc423f6c7c10b4e 0x5e413a47f1846e 0x1f042b687b88fef) (w 0x20fc2b688588ff7 0x200e2b688568fff 0x15b4408487f907a 0x15b442249919012)))))) (q (q (q (q (q (w 0x1ec432649cb8ad2 0x225c21a83328f63 0x7b45034a0d88aa 0xbe41924a078ce2) (w 0x284601c827085f3 0x19ce13786730271 0x284e29885db0c7d 0x24b621484271259)) (q (w 0x99a0fbc1f70b41 0x7c447349099212 0x190a473c6530ca2 0x18ac3374a1592e2) (w 0x91411f81d6942f 0x9162658904847f 0x2416205840d073d 0x11c250cc5850ba1))) (q (q (w 0x234c2ec4a1b8bfa 0x95c4bf48d38a1a 0x15c42b985d2943b 0x13bc21b893a943f) (w 0x41c064493b8c5a 0x36c09082590872 0x1c2c39d85989443 0x289612a82829447)) (q (w 0x111a513c0cb0895 0x185c50b4a298922 0xaf40e186ea9457 0x13dc17d8a2a945b) (w 0xdac1c24a2b8cf2 0x131c07a8878945f 0x21ba43cc46b08e2 0x12f445b4a3186ce)))) (q (q (q (w 0x146c2d38552916f 0x6c00f87369467 0x177c1404a35802a 0x28e633c8a16946f) (w 0x174251dc40d0a19 0x4244614a3d87da 0x29062c1852e947f 0xcac19887eb0ffa)) (q (w 0x15dc320884e9487 0x18744eb4a458ae2 0xae637482b8948f 0x284a374c2990d22) (w 0x2412524c5830932 0x1b7415c4a4b8c3e 0xbc40e186f2949b 0x15dc3744a4f852a))) (q (q (w 0x18fa374c6450c7e 0x10c444b4a518aee 0x295612985e694a7 0x190a52bc4f508d9) (w 0x184c4484a598c42 0x81410386649123 0xcbc195844694b7 0x814103866894bb)) (q (w 0x1b7439c859694bf 0x28dc52d4a618ae2 0x14c251bc2050406 0x8841634a638aea) (w 0xa1a532c15f0af6 0x2942533c2050406 0x146c2f34a518ae2 0x29ae0ee864494d3))))) (q (q (q (q (w 0x163c536c33d129d 0x29c61568a5894df 0x14c2539c0450aad 0xcf44964a758a36) (w 0x29de52e8449089e 0x29e61f383ed0aa5 0x27d2539c04314e5 0x146c29749f586da)) (q (w 0xef41e1853494f7 0x11ec05c842e94fb 0x10c422b442f8882 0x15dc2b986628883) (w 0xb94312866694ff 0x1f5444f88529503 0x19e43ec4a83909e 0x14ba542c85710b2))) (q (q (w 0xdb42ad4a878786 0x2a2e28d8a729513 0x1902531c57114c5 0x179a546c59103ba) (w 0x190231bc6370a4a 0xf41994a8f92ea 0x29ae0ef8a6a9523 0x22b2549c6850cdd)) (q (w 0x1e344e04a958862 0x57454849c1859e 0x2a5e263846c9523 0x2a5a51ac7d71469) (w 0x13443334a9786b6 0x15c42ba852e9533 0x2a7631286649537 0xcd24d2c9a50fbd)))) (q (q (q (w 0xeec4334a9f803e 0x1cec2ca4aa1876e 0x1d0c2db4aa38e16 0x2a9e15a892e954b) (w 0x7c00a801b0e91 0x17ec33a4aa9903e 0x2ab654088d69557 0xa0a557c427088d)) (q (w 0x14a431f425d84ba 0x6c5484ab1888e 0x1344265870a9567 0x1344265870c956b) (w 0x28a62138a28956f 0x176255cc4f71001 0x12642844abb8b06 0x103e207850c957b))) (q (q (w 0x2afe2bf866b10a9 0x2b060b0815d04e1 0x9d255fc57b157d 0x18042b04ac38bfe) (w 0xb341374ac588ea 0x2b261668ac0958f 0x2a7e1b3836f153d 0x213400f801b0e8d)) (q (w 0x2b3621888909597 0xe22567c36d08d9 0x972568c8ef06b2 0x8840cf425d85d2) (w 0xe0a569c5610ab6 0xe0a56ac38b0062 0x28441394ad786b2 0x2b6611285c69423)))))))) (q (q (q (q (q (q (q (w 0x2b256dc439066d 0xfdc2e44add812e 0x63c4b585b895bf 0x25ae52e87de8b73) (w 0x6da570c4f70ce9 0x29e42854ae382ca 0xd0c37e873a94f3 0x79c01385958b2a)) (q (w 0xcf4433473b8892 0x63c14048678b1e 0x64c1424ae585ce 0x154c0c9836295cf) (w 0xf941f0855295d3 0x6ea53cca7915d7 0x64c2ab4aed831a 0x13b4235455786be))) (q (q (w 0x2bc60bc81bc95df 0x652579c2b30c81 0x38c1394af581f2 0x2be620b851495ef) (w 0x88c0514afb89d2 0x137c57ec147028a 0x19c3884aff8756 0x45408c80d71603)) (q (w 0x1c4073811a9607 0xbd416589be960b 0x183413c49bf8cf6 0x3f4080871084f3) (w 0x10f621e8606960f 0x2a3a584c4b308a9 0x40c4584b0b8b06 0x2c362c0853a9163)))) (q (q (q (w 0x2c2a4f3c04d13cd 0x15b43d34b0b8566 0x19e44c54b0f8f3e 0x2c4e20885d89623) (w 0x1c4258ac067066d 0x40408c4b1784b2 0x2c6e07e87109633 0x9ca58ec4c7147d)) (q (w 0x12c08d4b1f8c22 0x18745584b21822a 0x2c8e4f6853c9563 0x2c9634386f70685) (w 0x1e84593c56b0f4d 0x35407087109653 0x2cb628f85389657 0x2cbe16a84c11129))) (q (q (w 0x114a1f7c3ef07e1 0x86c4e243f18862 0x259417d83210ce2 0x2cce1a584529663) (w 0x2cd628d85670a61 0x2cde15a8a6b0625 0x290e3f5856d1485 0x19f4400861d0ff9)) (q (w 0x115a59cc5110cf6 0x297259dc4530076 0x2fc1944b3d8932 0xc344b18664967f) (w 0x2d0612685e692c7 0x52a5a1c331065e 0x2cfa5a2c671044e 0xa3c3ca4b3f81d2))))) (q (q (q (q (w 0xcbc59c85e6968f 0xd3422a4b398662 0x2cfc22b4b4981de 0x2d360e1871a9697) (w 0xcc4195856d0a5d 0x2d4620f850e969f 0x1e525a9c583169d 0x1dc3ac4b55851a)) (q (w 0x14343fc84110226 0x2d66035811296af 0x2d5e5ab814d0eb2 0x123c3fc89971485) (w 0x3d4090832916ae 0xcbc196863508ce 0x2644a44a43967e 0x25263fa87790106))) (q (q (w 0x18ac33a85f708ad 0x25244384b578c16 0x52c07a846696b7 0x13041948b5716b6) (w 0xb84197832d0242 0x2d5e1748801167e 0x156a5a5c60b1695 0x2d6e30a85bd06d2)) (q (w 0x1f7c5218b570ff9 0xb6c4be83289487 0x5343ac81210982 0x2d76263846296af) (w 0x290e197832d1486 0x1fe411982b10625 0x1c6c35281c301a2 0x140413d85e70c52)))) (q (q (q (w 0x22e44b5895d08ce 0xb8c521843f167a 0xcbc19682e705d2 0x2c00287f30eea) (w 0x18a61cd83310656 0x5417f80a10295 0x4e4045808d03ae 0x48c09082a90652)) (q (w 0x200426380f5061e 0x2574233848f0a02 0x22e4065896b1272 0x1fd43bc832d0fbe) (w 0x286314832b065e 0x1fe45a789970fd5 0x195421a83370b02 0x18ac30587791696))) (q (q (w 0x2cfc18782a90982 0xa340bd826e932f 0xcbc19689389487 0x20044cb80a09697) (w 0x251a5afc6291696 0x2b409c8291047a 0x1ac4a480830222 0x1304440832901ea)) (q (w 0x2d5c3ac87af0242 0x1fd43bc8b5f029a 0x1f1c0508b3f0c52 0x80c4924949824a) (w 0x99c310850114d6 0x25142f3830f061a 0x1dd4197824d0566 0xcc400580050fe6)))))) (q (q (q (q (q (w 0x1ac5aa8110800b 0x5343ac81210652 0xa344304925967e 0xaa409083290f2a) (w 0x143d78925061e 0x1ff4233846301ea 0x18a4050843f1292 0x1f1c092832f065a)) (q (w 0x1e5452187ea8143 0x19543fc8581169e 0x2d32314c62b0c1a 0x251415585e70406) (w 0x32c31487af049a 0x1f7c4b5844b091e 0x1dd41978659132e 0xe6c198832b0fe6))) (q (q (w 0xc4418781dd0552 0x1ac436f439b8ffa 0x1dd444082ab01f6 0x2600580090fe6) (w 0x243f987751459 0xc3c18881dd146e 0x18a614c8a548017 0x9da358c331065e)) (q (w 0x23c4510824b1522 0x1f7c47485e70c26 0x2459e861d0f5e 0xcc41978a370016) (w 0xc440ee82a90fc6 0x221a004c30f0d62 0x1ac63ef800b8862 0x24400839b167a)))) (q (q (q (w 0x3845ac40098fc6 0x1d6409083290737 0x44a492c103029a 0x32c21c833700e2) (w 0x1de44d2844b110e 0x185c081832b065e 0x2417488011572 0x1f8c3e387e7124a)) (q (w 0x52004c7e70142 0x1394446850f0836 0x105c28740a18206 0x284194492589c2) (w 0x186454440a18fea 0x265e03d87949293 0x28405f80c10226 0xcbc19684668143))) (q (q (w 0x3a445c87de934b 0xcac03881130196 0x29560378794945b 0x1f8c4d280f51459) (w 0x28609280090142 0x28605081210651 0xca2516c1a50ab9 0x282548c01f002a)) (q (w 0x2972004c009096a 0x2d5e3ef8b4f891e 0x1162004c0a10012 0x12d43ef40a18696) (w 0x30408a4b4f969e 0xca452a811a96b3 0x2d5c59f8a5596b2 0x2d6630e85e696af))))) (q (q (q (q (w 0x2d5e0048b4716ad 0x4525afc2d50ca5 0x1ec08b4b61851e 0x3045b0879496c7) (w 0x2cfc22a834d0652 0x22b630c88ac967f 0x289c0048b4714a9 0xcac1978b3f0fbe)) (q (w 0x1e52004cb570012 0x2d4c3fc4a5582f6 0x2d1e2758670967f 0x2b5a42fc60b10bd) (w 0xb4c3274ad795aa 0x2d5e2ce86090c56 0x23925b2c6c902dd 0x147c49348e58c56))) (q (q (w 0x2da61a5853a96cf 0x44a5b5c60b1409 0x2db607081390056 0x11625b7c0750221) (w 0x20025b8c45707a2 0x2dce26384eb118e 0x10245bac48f0a1d 0x2de627287e296ef)) (q (w 0x2dee235805908dd 0x17225bec37508d9 0x15842ad819d0802 0x2e06080814a96ff) (w 0x2b663358ad90cdd 0x231a5c1c34b0a6d 0x32c3ad4b85899e 0x1d6e132826702ca)))) (q (q (q (w 0x237a5c3c0cb04cd 0x1f7c5c4c9a501ea 0x19e43fe8067167a 0x2e2e3e38b4b1002) (w 0x8dc0a580970eb1 0x2e36187831305c2 0x25c04388a50295 0x52a452c7f50ef2)) (q (w 0xc4405482e10126 0x1f44528759046e 0x1fe45c682a90272 0x13fc28080cb0246) (w 0x1f7c4b5844b091e 0x118c07a84c71712 0xcac197832d134a 0x245c58b4b1002))) (q (q (w 0x28203ec00900ce 0x13d400d40938c1e 0x2a630588b68143 0xd141c148a58862) (w 0x182c072899e916f 0x44a5a5c431133f 0x2e26195832f144e 0x2e360828b8b80ce)) (q (w 0x2294236848b0141 0x2e343ef80a186de 0x452245c1050fea 0xc725c6c28b01d6) (w 0x122c33f4b8f85e6 0x282245c7e309fa 0x2ae423640a1820a 0x122c32c810506de))))))) (q (q (q (q (q (q (w 0x1f6004807d0fc6 0x44c16a804f11e9 0x2974225848f0196 0xcbc59e87fd0c56) (w 0x1ac430b81050656 0x187405087fc8917 0x1fd45c687af1686 0x2862458801020a)) (q (w 0x32c245c0670225 0xcbc05087df0896 0x6a050c1050656 0x225c1ba8b710912) (w 0x1ebc23680eb0c26 0x18744638b43098e 0xdd621881050fea 0xdd61ba8b4b0ff9))) (q (q (w 0x1f1c1ba800b1001 0x19414843758142 0xb6c5c481150d63 0xcac22580cb0012) (w 0x15a43f748f5865e 0x11c43f583790a5e 0xcc419585e90c12 0x2dec48e88009573)) (q (w 0x19442f9861b0c56 0x247632985811572 0x23d448e85fd11e5 0x29742478009020a) (w 0x1f7c59e87fd0f8e 0x1f400480a106ea 0x269407a8b8a80fb 0x1943ca40a18fc6)))) (q (q (q (w 0x1f7c08088de86eb 0x2403e80a106ea 0x28627a8a3e80fb 0xdc428f819b13d5) (w 0x237e33e851086eb 0x1f7a479c1051205 0x23d606588b901ca 0x240e47987e30656)) (q (w 0x240c48ec1010225 0x2403e87e700ce 0x1f64d287e28013 0x442481c0f5020a) (w 0x106c2874ab98202 0x106c1a383849713 0x2e3607a81469717 0x11525c8c17b04e9))) (q (q (w 0x2e560758b938696 0xd3408b80591419 0x10e40644a0d81d6 0x2e5e07f80d704b2) (w 0x23f644688fd0035 0x2a425ccc43508ad 0x2df2548c7f50036 0x2e2c47e4b7d820a)) (q (w 0x23f6033810506de 0x240c5c5c0cb0225 0x19c195832f0896 0x2a4420b8a2e9207) (w 0x2e5425284b10696 0x240e03389030fbe 0x14ec517c1fd0b45 0x2e7620b838c9737))))) (q (q (q (q (w 0x2e6c2fd84a70919 0x39c0c2803f0a7a 0x2e5c21b84db0652 0x2e7454886110012) (w 0x295429e4b9b9206 0xe245cd837b0a3e 0x2e6e4818b9d0c22 0x2e6c5cec41b0719)) (q (w 0x29545aa82749737 0xd3c19480d704b2 0x240e48186111736 0x240a52ac4350125) (w 0x147c29e4903932e 0x105c274850e932f 0x1ddc1a2801b16ab 0x2d4c3fe84b31612))) (q (q (w 0x1fe43fa87790866 0x2d4c3fe4b9b8fd6 0x1fac3fc8b9b140a 0x136c4834a058c26) (w 0x240c0758a04920f 0xcac197844a940b 0x28160658a050fbe 0x1ff425d82db0269)) (q (w 0x240c3f58a0516a6 0x1f2481c7f90012 0x289a03ec10301ea 0x28163ef832b065e) (w 0x118c54884db0fc5 0x145c26383cf07ea 0x289e197832d0a22 0x244015807d0225)))) (q (q (q (w 0x136c2708a9080fb 0x143c26384630fc6 0xcbc196807d083e 0x2e6e174830c80fb) (w 0x1d6427582371002 0x1f41e780890a1e 0x4cc09a81f90552 0x2814004896b091e)) (q (w 0x19ec51343cf8ff2 0x1ff45a1861d1002 0x2409a813305aa 0x1f1c4818a050f5e) (w 0x2cba1e7cb4f079e 0x118c5bc47598c16 0xcbc1968b39098e 0x1f24b5c4b5049a))) (q (q (w 0x4d409982dd07aa 0x12d400480e508aa 0x7e4435407d879e 0x107c22a81350266) (w 0x2dcc133850f0196 0x1f1c03e87fd0566 0x1ebc126800912d6 0x1f61e784b51206)) (q (w 0xb7626e86310919 0xf3e1fa83f70ce1 0xf56198832f16b1 0xf3422985fd0c99) (w 0xe12481c60b0792 0xad44b0496b80e2 0x934174828292c3 0x289e0fd85a2940b)))))) (q (q (q (q (q (w 0x22b2597c4a90919 0x59429d4b398872 0x41407f8328969f 0x3241b7832896b3) (w 0x2dce0048b5908e2 0x28042a981690b71 0xf542f385330c42 0xcbc1ca832d0ad2)) (q (w 0xcc419587f30eea 0x1f1a1cac24d16a6 0x2c3f14005800a 0x2cfc3fe43d588c6) (w 0xcb41ea45b98982 0x3a448c43d5865e 0x10c430b846f16b2 0xbec00247758c1e))) (q (q (w 0x51c03e87e705c2 0x1f8c4d280f5000b 0x241ea84c70eea 0x2d0c30e8801087e) (w 0x16e43f584c10ffa 0x16e6081811287ab 0x16e401880670651 0x118c3f18b9711e2)) (q (w 0x3ac004832f065a 0x2d6446183288eeb 0x242188b971122 0x1a62448c775098e) (w 0x1240388329086a 0x269407a81450226 0x3ac00488910fc6 0xf543d78775098e)))) (q (q (q (w 0x19403783288093 0x12422387de87ab 0x126195832f091e 0x18440de87e507a9) (w 0x2a4234cc28d02f6 0x10cc2ad838b07ee 0x28341a285f70c02 0x1fbc03d8455112e)) (q (w 0xa3402487790ad2 0x2324194477581d6 0xf544c082570372 0x1f944f6827503da) (w 0x1fac0bd8a430d32 0x1f7c07586130eea 0x1fd43bc828d167a 0x1e543fe807d0fce))) (q (q (w 0x1a660248b9487ab 0x1f9a3bac499088d 0x225a3f2c07d167a 0x12414682750c0a) (w 0x14cc0b2861301d6 0x1a643f5832b0662 0xf543ca87e50fbe 0x17c45b943d58ffa)) (q (w 0x12422a8457069a 0x23dc19446998862 0x1a6407480d916b2 0x1ff459e87df0862) (w 0x1faa194c07d0fce 0x114c3f7834b072a 0x10c419485e90c32 0x1ebc59e87df0092))))) (q (q (q (q (w 0x1f43f387fd07aa 0x3d426380048653 0x187440089a508c6 0x2cf419487e31686) (w 0xcb43fe83d50f5e 0x1f43f38009065e 0x251c47a8134800b 0x1fd43bc814705fe)) (q (w 0x1402480090656 0x269407a89391002 0x1f9c1968463098e 0x16e2004c32f00fa) (w 0x1f7c22580cb00f6 0xcac19787951696 0x1600487e3000a 0x11ba004c34b07e1))) (q (q (w 0x11ba024c43709de 0x32c4ad407d886e 0xe5606c8a548653 0xc321eac0670231) (w 0x1ec08c43f185c2 0x1a6603d838c8b73 0x1f96075861304e9 0x19523f5c22b0619)) (q (w 0x138c33547ef891e 0x7d60fa81869123 0x1cd244bc87d0509 0x203c00d8015003e) (w 0x232617e8a1c9187 0x11b4237837915b5 0x38439a48f18c32 0x2d449748f581aa)))) (q (q (q (w 0xa04572828505c6 0x246610d85c891ef 0x24be0bd825704e1 0x119a466c23b1199) (w 0x18542ad495b884a 0xf0c23c839e934b 0x287630c8a94941b 0x295617682ef11ad)) (q (w 0x101a01ec03d030d 0x33c34b44078832 0x126416b4a91819a 0x129c21b8906952b) (w 0x17dc33b89c6920f 0x106c00d4adb8bfa 0xa7c0eb4b3d882e 0x213400a8aca853f))) (q (q (w 0x9434b8a0c9597 0x99432182670c82 0xd401581b2967f 0x1dee3bd82668057) (w 0x2bba004c60f0011 0x442577c617086e 0x11143f04b4380ee 0x2d665b286de96a7)) (q (w 0x2a445b2c47f0e61 0x153c2f3826710ca 0x7943224b73884a 0xe7c371849d16f3) (w 0x33c0668a910d26 0xf9c5b9826704ca 0x256c2a785e708fe 0x2d325b9c865084a))))))))) (q (q (q (q (q (q (q (q (w 0x11fc5b982b10566 0x256c212854f0bce 0x10142e34b4d90ca 0x2de41324b73844e) (w 0x73c16f4b79856e 0x11c2334b95838a 0xd925cbc0f9050a 0xd6c2344b9f87c2)) (q (w 0x2e8e06588829743 0x3ce30980f30fed 0x54a3fbc2e10621 0x11920a9c0d701ce) (w 0x111a5d2c675098e 0x11923f7c4250fde 0x181413a48b39166 0x1940a98114974f))) (q (q (w 0x193a0a9c0f511da 0x24fa476c4b70b42 0xaa432a4ba98302 0xc4c2478bab8b02) (w 0x10440a6850d0bb2 0x147c5444bad846e 0x19d42fe84749513 0x18742678662975f)) (q (w 0x2ece24c88829763 0x54a5dac28d16dd 0x55c142876b051a 0xafc497415382b2) (w 0x26a215fc2890c22 0xd2c22d4bb7851e 0xdc42b0445b8c1e 0xf3429b4bb98336)))) (q (q (q (w 0x262624789889777 0x18241ed81fd0b41 0x2ef632886530272 0xc8251dc4971475) (w 0x13ac2884bbf851e 0x2f0e03d81129783 0x179a5e2c3f50a2d 0xd6c1c44bc78c46)) (q (w 0x2f2e19d83889793 0x5640ab80f50509 0xa3c037811a82af 0x2ce607f8b3882b3) (w 0x2f0a447c431111d 0x233c0ab8bcd8196 0x1dac0a9876f02aa 0x556198871882a7))) (q (q (w 0x1c4a0abc33102b5 0xcc428e415b8662 0x14761ed8a2e8663 0x2802389c67916ad) (w 0x15a44fc47198ad2 0x1dbe2b48a8a8ed7 0x240a500c60f1665 0x15c450649038796)) (q (w 0x24be308892e941b 0x29d2517c5671465 0x12744334a338ad2 0xc7e33c831e90cf) (w 0x288a3e4c00f0f91 0x15b45204a238ae2 0x29d630a8a929483 0x157e2af85f50ac5))))) (q (q (q (q (w 0x29ba2b1c0690f91 0x127455047c9893a 0xe2401d8ad094df 0x124424b839e9527) (w 0x2ace00f8ab29543 0x2c92599c16b04d1 0x19dc4954b2582a6 0xa5414b82809257)) (q (w 0x8144a1855496af 0x19e45af4943840e 0x2f461468af6979f 0x2f4e370872709b1) (w 0x2c941cf8495088d 0xa125eac1530d2e 0x111a5ebc0f704aa 0x2a9a5ecc49d12da))) (q (q (w 0x11242238643004e 0x8342dd4aa782a6 0x1a1c35280d097b7 0xa345b14bdd82a6) (w 0x3fc06b811497bf 0xa2c075811097c3 0x2f962df867497c7 0x1d3249bc93713ad)) (q (w 0x46a5f3c10101fa 0x1ec0dd4be9835e 0x2fa6075828b17d2 0x2fae14580eb158d) (w 0xa2c07581a70235 0x69e5f58be917d6 0x18542b2857b1371 0x5400f80209373)))) (q (q (q (w 0x1442010c7630036 0x3e45ee4bc5978a 0x12ec32a4be981ee 0x80c10685d697d7) (w 0x271e17d89c697db 0x26ca5f7c2b50c85 0x7e414f49b385fe 0x51409981350446)) (q (w 0x10c07d41f9828e 0x11b2111c2830502 0x11b214fc05700b6 0x23c25f8c04b009e) (w 0x7400884e5020e 0xefc2c388d68023 0x2fce0a985330a62 0x26f630c836d1379))) (q (q (w 0x2fd631184d30cc5 0xd925fbc8770cc9 0x123c2244bf98e0e 0x135446b4bfb8a1e) (w 0x14225fec15309a6 0x253a5ffc50b0772 0x54c4d8494f8ad2 0x1a1e0a986869363)) (q (w 0x1a2a006c1530019 0x54c496468b82a6 0x1a5e0a98696925b 0x1a4a346c1530d19) (w 0x54c371469382a6 0x1b960a986e48dc7 0x1a4236fc1530dbd 0x54c36d469182a6)))))) (q (q (q (q (q (w 0x70e0a981c28db7 0x1ba253bc15314ed 0x54c55646e982a6 0x235e0a988d6955b) (w 0x2d32527c153149d 0x54c47b4b4d82a6 0x29560a98a5491ef 0x2cfa3bdc1530ef5)) (q (w 0x54c5484b3f82a6 0x54e0a98b589523 0x6525acc0dd0e21 0x1c82600c6930dae) (w 0x1a4c3714c038e12 0x301e363816e980b 0x165a604ca91073d 0x13543344c0b877e))) (q (q (w 0x303e0328118981b 0x7c00a801b0e99 0x1a5c1cf4c11905a 0x187c2c788d69827) (w 0x305632186450c42 0x7f60fe81fb0271 0x157c4b7c15f12dd 0xa7c5f888a8982f)) (q (w 0x1c7424f429f820a 0x942a048a98dba 0x14ea60cc26504ce 0x8344a24c1b8306) (w 0x125452a88d7117a 0x307615b82af093a 0x16b433183e30ba1 0x66c1bc8560983f)))) (q (q (q (w 0x2d45ee4c218c32 0x1334264870c9847 0x2524441881e984b 0x2132613c57d0af6) (w 0x2440984c298ada 0x45437a80770182 0x32c4ea8b210236 0x2152615c3a70396)) (q (w 0x2144263886305f6 0x309c24786530a22 0x30ac18c82e10af2 0x193a616c317062a) (w 0x30be2bc857f0c12 0x2142618c4990891 0x15e424784990ca6 0x30b46088c2b184e))) (q (q (w 0xc5c1d883ad074e 0x2e0a613c3150632 0x2e0e2be85790c1e 0x3d4615c0e50229) (w 0xc5c170824d0506 0x20e2613cc27101e 0x28b2614cc291706 0x156a516c57d0af6)) (q (w 0x15f42bd855d00b6 0x2afa616c5f900b7 0x15ec2ae4abf898e 0x6944ee4c338afa) (w 0x16c0e88c33033e 0x309c3df8317062a 0x1c3438183649867 0x30cc2f48af6986b))))) (q (q (q (q (w 0x309c3df8315062e 0x652616cc2d15ef 0x67c2ae4c33841a 0x1bd4073826f145a) (w 0x2bdc2fc8259185a 0x7442bd8c270f7e 0x67e18a83170afa 0x2bde2f485f91421)) (q (w 0x39c13781790f49 0x30b62fc83fc984f 0x9bc08d81af0311 0xc5461381cb01c6) (w 0x30c37a4189862e 0x38c590811504e6 0xc5461381890c22 0x3d444040c3862e))) (q (q (w 0x1e9403281190313 0x30c3df831705c2 0x3d406a8114862b 0xc5c170824d0506) (w 0xc5437a80c30f7e 0x46405e811a8187 0x46c01c81b8817b 0x7440d1831700de)) (q (w 0x1e940cf80c3001e 0x67e2b5884c8187 0x2d1a18ac61d10e5 0x162c46b43178af6) (w 0x309e06c86f4968f 0x30de03880e90235 0x193a61cc28f0f49 0x19e458885e905aa)))) (q (q (q (w 0x15fc2bd80c30af2 0x20b433d83169877 0x21442c185d90822 0x91c010822b1876) (w 0x21341d383b1075a 0xc5e061819f0f4a 0x252a616c5e91859 0x203a4a5c57d0af2)) (q (w 0x176261dc8651706 0x304460c84110b16 0x3e45df84eb0552 0x1efc1268c3b01ee) (w 0x185c263881f1296 0xe9c33686710bd2 0x20e43fa83b1075a 0x1efa4a5c57f0af6))) (q (q (w 0x235c0d382531832 0x1264249863d101e 0x30ec28380f701f2 0x304441c87f50ade) (w 0x30f61d883a7075a 0x1efc61fc2af0fc1 0x1940888bd10196 0xeb40e8814b0146)) (q (w 0x1efc15782649883 0x1bd40118af702de 0x94c62080fd0202 0x235c36485e90bf2) (w 0x131c2648c250cea 0x162c2d585a9187a 0x15bc2ec88a70b12 0x10442bf857b0fea))))))) (q (q (q (q (q (q (w 0x844a5867b1822 0x2bde1d383b1075a 0x15ec2bf861715c1 0x30f457b881e987b) (w 0x84115894b0636 0xe9c1d883ad048e 0x67c61c87a5109a 0x30ba010c3170186)) (q (w 0x84428867905aa 0x1f82010c3171072 0x26a218bc9a90196 0xec37a43a781d6) (w 0x2f408c838d00b2 0x102403d89a90716 0x215442685a7114e 0x8461c87a50456))) (q (q (w 0xee34b8bf88043 0x28b242fc85f10a1 0x15e429d85370bd2 0x32c08d494b8afa) (w 0x1ec4a5833b0896 0x210c5c1880f051e 0xf429b494b8042 0x1094407403d8a72)) (q (w 0x25245c1894b103e 0x84421857d0af6 0x62c01c89a89297 0xa3c12f81cb0372) (w 0x38437a4af780f6 0x3d40a18111017e 0x2bdc0c6824d050a 0x252c03d85630146)))) (q (q (q (w 0x30c0e88247051e 0x97c1d680211086 0x10b42f3494b8f4a 0x2fe6070811095ef) (w 0x2c42617c0f708c9 0x39c37a4c398c2a 0xdc44d48c3d81ae 0x16402a814a9883)) (q (w 0x35c07e81149887 0x15c029814a988b 0x2c14622833480a7 0x1efa622c28b0f12) (w 0x310a622cc451296 0xd6c061895d098e 0x210c6228379103e 0x2f8c3df40c38042))) (q (q (w 0x311402c804f1296 0x156a061c0c3101e 0x15ec4a587bf185a 0x30c01088430afa) (w 0x181c309880e8043 0x15f42bf8423084a 0x16402a894c8187 0x11a21bcc1d100ab)) (q (w 0x35419a494b899e 0x144a5f1c11301c2 0x8ac47f4c2d896a 0x19d247fc0210fae) (w 0x23fc42a86150fee 0x1f5c2bd822b0afe 0x38c5da47f78042 0x251414387bf01ea))))) (q (q (q (q (w 0x19d42ae82e1031a 0x15f42bd857f0c2a 0x133c4a4881e91ff 0x5343b188ff10aa) (w 0x1f5c2be857b0fee 0x1fde41687a50042 0x74441c88c10a71 0x23062be857903aa)) (q (w 0x207c4a580f517c5 0x157c30c835b06f2 0x1d8c03a87890aba 0x21541748311029a) (w 0x20b4115857d0af6 0xde63d280210fae 0x6344a4c9830501 0x1fdc42a82e906f2))) (q (q (w 0x1efa1bcc0210fae 0xc344a282a913ba 0x1574170818d0352 0xde430a8675145a) (w 0x8ac2be857b0afe 0xde63d280210fae 0xc341548c3d04dd 0x15fc30a867505c2)) (q (w 0x843eb822b0af6 0x1e940d281a90336 0x2fc07683348fef 0x9c42f481470ab6) (w 0xaa412580f504de 0xba45cd891f050e 0x6943fb88550602 0x15ec0c6819b0352)))) (q (q (q (w 0x15f40ea81d10f12 0x843eb87a50456 0x157c1468c4084e3 0x9c63d2857b04e2) (w 0x21442ae85e917d5 0x251415482b3031a 0x15e42bd857f061a 0x843eb822b0afa)) (q (w 0x215430a86748fef 0x15ec2bf82e105d2 0x9c43fb87be9297 0x843eb894b06f2) (w 0x215417488e084e3 0xba44a443798c2a 0x23862bd855e8fef 0x6344d287f710a9))) (q (q (w 0x1f5c2be857b11c2 0x1fde13884c70042 0x203c08b80e9184d 0x131c44b895d01ea) (w 0x6a40d5881f06b6 0x9c41b68371031a 0x1572470c7a50fee 0xdb440f88e106f2)) (q (w 0x9c426387f706b6 0x843eb857d0af6 0x2bac57288d684e3 0x176c31183bb03ce) (w 0x27f42eb8a9d0bbe 0x15bc2b585a710e6 0x9c4421822b0fea 0x213401087d705d2)))))) (q (q (q (q (q (w 0x843eb822b1736 0x1fde1548bd086f3 0x59451985831099 0x9c4421807b0372) (w 0x23862f488c1051a 0x44408080fd0de9 0x1f9407580f3035e 0x13245f940f3851a)) (q (w 0x6e4416884d02ca 0xd74338807b0cee 0x2144432895b098e 0x1fd42b7857b11c2) (w 0xa3417382e30a36 0x15a417080f3101e 0x1f5c46082711086 0x185c40f85f90042))) (q (q (w 0x3ce2f4837910aa 0x238603d80e30221 0x3ce14680f301ea 0x8ac07987f70619) (w 0x843eb85e90bf2 0xaa4159885e81e7 0x305242fc5790afe 0x11fc38d84d90a02)) (q (w 0x119c23285e706ba 0xa140c9868d085a 0x70c36f851b0fea 0x28b62b786db0e4e) (w 0x28b407c827f11ed 0x99c171816902d6 0x15bc186831304ca 0x934572822b0fea)))) (q (q (q (w 0x843eb82711086 0x9c066868c945b 0x123c5cb8883088e 0x21444078655084a) (w 0xacc155885f0dbe 0x15fc51682a90562 0x2b943fa85790ade 0x1f5c1388843049a)) (q (w 0x123c2234bd18042 0x21443f7880e984f 0x99415482b310be 0x14e429b81650676) (w 0x1efc1268bd11072 0x215430b881f01e6 0x15e42bf85e906f2 0x3ce01087d70afa))) (q (q (w 0x109429b89890ca9 0x217c428880f0c12 0x15e42bf82a90566 0x59449943798afa) (w 0x44c02c837a8fdf 0x21ac05580750716 0xb5c065848f0272 0x203c42882df1172)) (q (w 0x14ec30786090676 0x117c1bc87ef0a72 0x15e41d681d50396 0x1f5c138825f0afa) (w 0x138c34049898042 0x21ac055850f0a2e 0x123c065882d0272 0xb7c16b8909152a))))) (q (q (q (q (w 0x182419d880f10a2 0x1fbc29c853b0c1e 0x15f42bc81d50396 0x1bd23f7c25f0042) (w 0x32c08b810501fe 0x5f419d848f089e 0x14dc32a81ad035e 0x214440786090a72)) (q (w 0x1fbc15482b310be 0x15e42bf8989103e 0x1fbe01087d70afa 0x16a42d5847f17e5) (w 0x10242a98507109a 0x1ec1c4838d06b6 0x98413184430bce 0x210c28d87f50ade))) (q (q (w 0x217c40782ab04e2 0x2fac4168655091e 0xaa42bc82b310a2 0xcec01087d70afe) (w 0x10242ec884c84c3 0x14b434c84438456 0x15a419d82610d1e 0x217c40782711086)) (q (w 0xacc4288655091e 0x1f5c2bf82a90af2 0x98c22742618042 0x195424782610a66) (w 0x146c2b485790afe 0xaa413888431072 0x217c40782b310a2 0x2152130c0210fae)))) (q (q (q (w 0x29e41838a99110e 0x9c442180210fae 0x16ac0c889f89313 0x15bc46b892d14c2) (w 0x21ca0c8c4270fea 0x2154426869105d6 0x20b425086770e3a 0xf0c32981911312)) (q (w 0x113c2ee8427091e 0x14bc131816b0896 0x15a42bc856f0a66 0xaa413888430a36) (w 0xacc42882ab0562 0x843eb885f101e 0x107c03c838c8323 0x840e881cb0492))) (q (q (w 0x2fcc248868e9313 0x4e42d485ab0196 0x110c05588a70a5a 0x92403c838d0812) (w 0x15bc0e881cb109a 0x15a4010822b0fea 0xcec13888430a36 0x141c5178abe8157)) (q (w 0xe341c4840906b6 0x191c426824900f2 0x7440e580ab091e 0xcec01082711086) (w 0x64419d8989105a 0x214440782610bde 0xaa415982ab10be 0x20e401087d701e6)))))))) (q (q (q (q (q (q (q (w 0x2b8442a40ab8fde 0xb842bd857f05d2 0x15fc27186748323 0x2e6c42a42618af6) (w 0x2ac0c8830c8887 0x843eb80f30456 0x8417487d68157 0x1a3e0678b328c8f)) (q (w 0x2b9436f89898d1a 0x2e943b780f7049a 0x1fd42b7857b0afe 0x9c442180210fae) (w 0x3dc4c449f9884a 0x2b941418b970dbe 0x217c4078425049a 0x15bc18682b10556))) (q (q (w 0x9c4421822b0fea 0x203a4c4c0210fae 0xac4155885f13f2 0x191c42a80210fae) (w 0x20e440f898905c2 0x28b405580f30fde 0x2ac40f89890c8e 0x1bd2055c7ef1072)) (q (w 0x6e408080fd02f2 0x1d8c0718075176a 0x8ac1468313029a 0x13ac41680210fae) (w 0x3cc2bd857f0cea 0x8ac1f880ab0f7e 0x8ac22180210fae 0x23021f8c0210fae)))) (q (q (q (w 0x2ff2221c8390c22 0xba446288bd0b66 0x1f5c3fa856f0c3a 0x191e13888430042) (w 0x1c6638c8461050d 0xd7424c849509b1 0x95413e8467154e 0x1f5c3fa856f0bce)) (q (w 0x210c0c9818f0042 0xcfc0b6427d84e2 0x18e431d894f0a62 0x1b6c364872704fa) (w 0x15bc38c818f0dbe 0x9c442185690a36 0x843eb82ad056a 0x18e614688e084fb))) (q (q (w 0x9f4232871981ea 0x2af4416427d8f7e 0xc1c33a84c709d6 0x15ec2bf827d05c2) (w 0x191c42a80210fae 0x203c15a82ad0f92 0x183430980c310a2 0x1efc01087d70be2)) (q (w 0x30e13888430ad2 0x1efc0b2828d0371 0x13ac285882c84fb 0xc1c42a8675098e) (w 0x15ec2bf82e105d2 0x44413681b88c8f 0x92c14180f5051a 0x110c1f880c30fee))))) (q (q (q (q (w 0x3cc05587bf103e 0xd6c215846284db 0x19d41c3870b098e 0x1b8c42a840915d6) (w 0xb8417182e90c8e 0xcec1df81e704da 0x15fc13e85330a62 0x146c3fa856f0af6)) (q (w 0x30c3fb824b15ca 0x210c221856907e2 0x3cc05587bf04e2 0x9b640f80210fae) (w 0x6c44ef80690de9 0xaa43fb825904da 0x207c22183f10186 0x30e05587bf01e6))) (q (q (w 0xa3407181030221 0x9b606180ab0f7e 0x64418682a913b9 0x30c13681b1035e) (w 0x8ac07980ab0f7e 0x2152010c0210fae 0x2ae0c882e90c2e 0x15ec2bf86171121)) (q (w 0x3ce27f85d88187 0x64615582b10dc9 0xcc09a41af9542 0xe437a4033826e) (w 0x9b61598b9a8363 0x9f61b080f91399 0x1bd2010c0210f49 0x125431f43f181aa)))) (q (q (q (w 0x3d45c544438c3e 0x191e21288650892 0xc423f7c10308d9 0x6ac0d047f78456) (w 0x1b943a1404d809a 0x46402b81a28343 0x6a40e88271009a 0x235a010c0210f4a)) (q (w 0x1874320404d8b56 0x6ae10488d68353 0x255a138c2e90629 0x15f42bd855d031a) (w 0x224624989b08b57 0x1d8a460c4cf0a0d 0x92c14048e180ea 0x161c2c288d6929f))) (q (q (w 0x40c4ec88f09313 0x277e1548266939b 0x27e626885b10cc5 0x26aa3b7c76f0d25) (w 0x1a4439c4a2d896a 0x110630584408e73 0x2faa172c2e51539 0x15e42bf860d05b6)) (q (w 0x982553c7bf1533 0x11e431f42618c2e 0x124c4824abd8c3e 0x190255fc5090a16) (w 0x2a9a575c621055e 0x19dc0614aa78562 0x2f460ee88d69717 0x174261ec61d1369)))))) (q (q (q (q (q (w 0x31162eb8c4183be 0x1952623c33b1171 0x1c842504c4985aa 0x31361de8c4b8e12) (w 0x1b4214dc29b023d 0xee42e84c4f8db6 0x652628c5890c7e 0x314e2d78c4f989e)) (q (w 0x214262ac9cf10e5 0x10945ec4a999532 0x44403280a297b3 0xa341d681d1176a) (w 0x2ed60e8894d01c6 0x63403781790365 0x3f408082870dea 0x1e941468bb501ea))) (q (q (w 0x131c17486590042 0x315e54c87d7118e 0x8417082cd0639 0xa2c08a4c598516) (w 0x27244eb4c5b81c6 0x21343fa856f17e6 0x94c10689f71072 0xa1c37a824b0bc6)) (q (w 0x3d407e81010506 0xfb426980e318b6 0x187462c88630cca 0x27de54c8c570516) (w 0x4644ec8bf10de9 0x2f8427281031533 0x315c14589f7103e 0x12ec06a899493ef)))) (q (q (q (w 0x23840894c578552 0x1f845cd80cb046e 0x934174828301ea 0x179c31184a091c3) (w 0x1a1c29383bd0e3a 0x2ccc46788831172 0x19448e88390196 0x2db45f586f50c12)) (q (w 0x315c40784250976 0x15fc47082a910be 0x213442887f50af2 0xa0c07b80f901ea) (w 0x27dc3df824d05d2 0x315e3eb87a5105a 0x28bc629cc530cd1 0x11bc41c835b098e))) (q (q (w 0x17a42f7860910f2 0xaa455382ab17d6 0x15e42b7857f11c2 0xba4141804301ea) (w 0x27dc3df8957049a 0x207c42687d70f4a 0x21e6416885118ae 0x22a2470c0910271)) (q (w 0x11e450680431522 0x1f84141866507da 0x9341748957118e 0xacc320891b0786) (w 0x15bc3eb88790c3a 0x20b44fb87bf0fea 0x19f425d8b5e90f3 0x1bd22bcc579154f))))) (q (q (q (q (w 0x2c8408d80fd00de 0x32c3d2828f16c2 0x2d7e4fb87bf0fc2 0x21ac37a80611239) (w 0x4d409c8121006e 0x72c25a80e508aa 0x19941068bfc806f 0xc741708863128a)) (q (w 0x203c5ec87a5051e 0xaa415b82af006e 0x843fa856f16be 0x1efc2bc88510c3a) (w 0x35454c457993ee 0x40c3d2828f022a 0x21e42bc881f09ca 0xa344d44579905a))) (q (q (w 0x27de07187a510f3 0x5425afc67b11b9 0xc34187884d046e 0x15ec2bf867505c2) (w 0x2f025f5c82d09d6 0x17625e0c6770976 0x7945bc81db16ee 0x1b7c31089d696ef)) (q (w 0x1fd42b78b771832 0x2b944268b7784ca 0x1b0c5f586151086 0x10940668b970d1a) (w 0x1f8413280250fea 0x2144159824d09d6 0x27dc3df87d71782 0x2fae416857910aa)))) (q (q (q (w 0x80c021868d16ed 0x1fd418689450506 0x1f841268265004a 0xdc4074b778566) (w 0x72c5e082df17d6 0x15e442a882d03aa 0xa3c46e403793ee 0x8401b867b0f4a)) (q (w 0xde2bc8855105a 0x10e454c828d0f49 0x2a662718103110e 0xacc3f080cd16ed) (w 0x21442718a990f7e 0x1f5c13082e11716 0x19ec005880f109a 0x215401b881f0186))) (q (q (w 0x67c01bc82d0af2 0x30640ed82648187 0xa0c1bc80f71736 0x2e0c4078425172e) (w 0x9343fa856d1072 0xdc17489f70f7e 0x6c40de4037909a 0x1ec4d4886d017a)) (q (w 0xa3c06188430042 0x18642d541b18f4a 0x30c4218037103e 0x6c43eb89f70f7e) (w 0x13ac4a58944806f 0x1f5c4fb87bf105a 0x18542ae818d0362 0x210c2be803710aa))))))) (q (q (q (q (q (q (w 0x2ed201bc57b0186 0x13ec181825d01ea 0x117c1d883ad09fa 0x1e9401b8855099e) (w 0x6c638c88648187 0x30c3eb81a7101e 0xdc42a84cf0f4a 0x69e2ed85548187)) (q (w 0x992130c5a7136a 0x1b6c34582b102ce 0x8342a881950da2 0x3e443486691272) (w 0x9744ab82e901ee 0x2a043fa856f049a 0x21540b3c037099e 0x19fa12ec0c30f7e))) (q (q (w 0x8418e832505aa 0xec6147803709fa 0xec41708aed1289 0x1efc03d828f0042) (w 0x9743eb87a50186 0x9760378bf88187 0x63413f8ba11371 0x15f40ea87890396)) (q (w 0x40457886f483ab 0x15e64fb87be8763 0x103a1d8c0fd0761 0x8442eb440f8936) (w 0x1e2607c868c8b57 0x34a416cbd7112e 0x190a4dcc0370932 0x1a944dc85071496)))) (q (q (q (w 0x225c07c86870d2e 0xdc3fa856f17ae 0x27de17186de9373 0x1a4c41c81690dc5) (w 0x210c21683611876 0x9fc0ea846508d2 0x9406187f50ade 0x15e4126826704ca)) (q (w 0x24145928a2883ab 0x1a942ec80d3081a 0x1a5c11981e502d2 0x20b407c86df0d0e) (w 0xb9c0ea8bd7112e 0x943fa856f05c6 0x93401b826704ca 0xcf41e341d58af2))) (q (q (w 0x1c3455089050b0a 0x10942f3885d0c4e 0x65403f80d30a36 0x1b4434f86a50dc6) (w 0x1a1c34b86930d1a 0x3e407b8c190d16 0xa0c1198237045a 0x15bc0ea830d128a)) (q (w 0x99c13280250fea 0x21342bc824d006e 0x1a4c067844880ff 0x217437286e31542) (w 0xdc3fa856f15ca 0x210a0eac425049a 0xd6c07b81d5134a 0x10944ae8865172e))))) (q (q (q (q (w 0x217c15882ab101e 0x30c2be857b00fe 0x237203fc579049a 0x844dc88510cf2) (w 0x63403d81b2878f 0xa3c0618021078e 0x5943d2807f0fae 0x9341338265004a)) (q (w 0xa3c42689850af2 0x8403f87d705f6 0x5ba03fc7a50186 0x1b2438d842d14d2) (w 0x1b8c36f81c30d26 0x17621e3c7f50ade 0x8cc0f283130a06 0x9f60c9827c8d3f))) (q (q (w 0x210c3428635078e 0xb8c173894b0ce2 0x196427e857b05c2 0x9426484c70186) (w 0x994426869f04ce 0x15e403f87d7049a 0x29b406943c7806e 0x306461286a50b0a)) (q (w 0x3e407b868d0d0e 0xf1c18782830a02 0x1fd42b7884d0d3e 0x99401287d700fe) (w 0x15e4126803704ce 0x1b2460a816e878f 0x15bc46b86df0936 0x235a34fc0370fea)))) (q (q (q (w 0x15bc17383071476 0x210a38dc0370fea 0x63407b81d513e2 0x15ec38d89450506) (w 0x1324266824d0afa 0x203c15582b1006e 0x10945cb884d10be 0x1f5c1e3885f101e)) (q (w 0x1fc2bc824d0186 0x5bc3678a0c83ab 0x1fd44eb86410c86 0x8241088554878f) (w 0xf1c2ed86210d3e 0x214442684c9099a 0x185442186710cf2 0x15ec2bf84c70cea))) (q (q (w 0xaa41338265004a 0xbec010807f063a 0x1e940ea828f0186 0x1b3e2bc824d006e) (w 0x7940ed80f316f1 0xa040c7869e81e7 0x3cc1e386cf0c42 0x210c1338265004a)) (q (w 0x1854154884d10a2 0x19c433a831d0cf2 0x13240ea82fb051e 0x1e9403f84c7099a) (w 0x15fc0618579049a 0x1fe01b80210af6 0x1aca061c0e9022d 0x2b8a079c223001a)))))) (q (q (q (q (q (w 0x2ac4a288cf031a 0x1bd403287d70042 0x207c06580e101aa 0x1bc088411780fe) (w 0x1e9414785b883ab 0xfc607083f0878f 0x2f0a2bcc6390f49 0x1e942bc87bf022e)) (q (w 0x1fc40f8103078e 0x14ac1bc883880ff 0x1efc12688cf04ce 0x1fc06580e30896) (w 0x15ac4214117884a 0x118c1ad884d134a 0x15e603f857d0af6 0x5940c5837904c9))) (q (q (w 0x51c47f821d036e 0x72c37a812115fa 0x21541268021075a 0x62e3d287bf02ce) (w 0x23fc0cfc19f1085 0x30120e5c7a500fe 0x3dc11882030556 0x22041408311061e)) (q (w 0x28c0a6814b05c2 0x62c01181cb0ec6 0x1fd42b783ad03a2 0x2154212824d172e) (w 0x1ec01b87bf02ce 0x10942bc84c70f4a 0x2f7c3df816710aa 0x62e3d2881f022e)))) (q (q (q (w 0x62c0cf861500b5 0x2f7c3df816710aa 0x207c3d2807f022e 0x233c0328ae280b7) (w 0x45e01080cb07e2 0x2f0a0b3c0cf0d19 0x2ac4a2818d022e 0x1e9402d86390f7e)) (q (w 0x16c1e387d680b7 0x8414683b080b7 0x210a055c7a500b6 0xa1417182e7169a) (w 0x93444089a5172e 0xd6c23284cf10aa 0x15f42b7857b12b6 0x109402d80f50fea))) (q (q (w 0x1ec0554037806e 0xde3d280370f7e 0xdc3eb828f0761 0x2ae02d80210f4a) (w 0x634055898f0f7d 0x16c07a80210376 0x1e9401b87d7051e 0x207a010c7a500f6)) (q (w 0x8602d80210206 0x1fc0108c29101d 0xfb41f185d68043 0x16e0228c22806f) (w 0x111a03fc677142d 0x16242ec40ab964a 0x2a1c223411794de 0xfa4457418b867a))))) (q (q (w 0x72e26a8463033f 0x118a0e8c3970941 0x187c321421d973e 0x12443864231892a) (w 0x118c5ff850907c2 0x19021bcc4250a16 0xcf422343978b22 0x1401d43ad873e)) (w 0xf1e37782f08763 0x1f8c6210c81 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,125908847091925),(5,17114521813),(6,1805979735667294212),(8,127008694263955),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,235),(21,6789194545579405975685),(25,120958896783493),(27,508963938873499696),(29,30830486412040401280090116),(30,73753182891143742128226472),(36,135254628819094),(38,18777597050402363529304283675741339692),(41,122058542735495),(42,9371945897976021762183),(45,2619734924631008780292),(62,1108007568822427798),(63,9408979023552627589310),(73,125908377288852),(80,14430101639),(84,139102516822221),(85,2028468767025094827514121668313092),(88,936845491127328910),(94,12349235336),(97,959367885767114885),(99,12081062043),(121,25994340371182922812669956),(139,4612194982365590298672),(147,1126021967399051411),(169,32040223829836485148057604),(170,222108194734179),(171,218259904036963),(172,106114214690949),(173,224307217989731),(179,119989023840511190087385094),(182,1315079681447600132),(183,1315106069726666756),(184,1315106070263537668),(195,810742502202318980),(196,10133946421),(197,3837377684775725842509),(200,15089914069593136472110),(202,1324114368627269638),(207,572025878461669447),(208,1652879341253935148),(209,126455515504774),(211,554003234286264358),(212,69827377856572),(213,2150158270771006118244577152696359),(215,17614238568164229386743457245607403566),(216,815244447595552853),(225,1806001728584532012),(229,572025877991931983),(232,12839492374438441771084),(234,828755250236260485),(250,810740302977540228),(251,130307430383781),(252,70730351792705522560581780),(254,130306893258900),(261,3355828239),(270,98531217857769513719308294),(271,113260906021007),(273,1252047979570151442),(280,68725584339004),(287,8633945523490613641361),(290,69825498669118),(302,101166412382341),(304,4685981958661636603942),(310,572025876515299376),(311,846777897163456660),(312,572025879736934465),(316,77380587377133459514605716),(318,57181517570055),(333,155037179830299),(335,122060220252295),(336,9298023808193998979227),(338,139654017376430),(348,14314961665113761153068),(351,1031430430090764457),(354,1053946228801650850),(355,9335106447525834768546),(363,563000536661000252),(364,9445872477612233072813),(366,9408852908469007302810),(370,69826370871355),(377,1053948428495978658),(378,9408893426020367302818),(379,495453140528439366),(380,9445881489759491457199),(394,572025879736934462),(395,101166411644981),(399,631425893227580086235621040293),(404,90719708946482),(408,213861857525859),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(416,1459212463857246212),(417,1459221259950268420),(428,1026937276964839556),(433,1468220762757849094),(434,1468229558850871302),(442,1148544913941799047),(444,980480551227332701892322541600),(445,1035945575865442438),(458,15369674899),(459,563017030409093165),(461,10067517573),(463,15053020595190753755202),(465,923326993851793540),(467,117110337872041),(468,932334193106534532),(470,8275485592106981585138407568949314),(471,986377388634980484),(472,3763487110841554223108),(473,119860593524899),(483,14462814842529937571886),(487,1153061706366836926),(489,9445872501804441968788),(490,12349259911),(503,38387453479846891496267846),(504,68726724984891),(509,9445786931761113522373),(510,134153372082354),(515,1071978770998018193),(519,563003284902903825),(535,1751951388109856789),(541,75566940623001157109170323),(542,5071211541165059919798140304507026),(544,1139531666433941652),(545,68726725238869),(554,120960574849172),(557,1031445275242807444),(558,1130537661654278292),(566,122060220711062),(569,17114521735),(581,10067542151),(654,16913375373),(669,129757741613220),(672,30225580658762184805892100),(683,468430992672677895),(687,130857387475110),(689,8523422683936004055175),(714,33853944789819434383802372),(715,13429788193594314162220),(716,13429788191944442740780),(720,130307430383788),(721,138554371571884),(725,4169432579004298559535),(731,13503521126143398363182),(732,12349415574),(733,13503584176538181550126),(738,139654017630414),(739,131407076245678),(740,139654017433774),(788,53881573187643),(795,37782953708079925550268453),(796,12148088982),(803,612541232543621205),(809,1153060608667254972),(811,9002880406064584867988),(824,1153061708313116862),(825,68916889132204192324452500),(835,1751936540138848260),(836,122058542596243),(837,1769950938648330244),(838,1787965337157812228),(839,454910295165779973),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(843,1842008532686258180),(844,13960249513),(851,3252501),(853,3318037),(854,3350805),(856,864792845361422471),(858,11207688242),(859,3350807),(860,3186971),(861,3318043),(862,3350811),(866,3350817),(868,3252517),(869,3285285),(873,3252519),(874,3285287),(876,3350823),(877,1769972931565568044),(878,14352044320389790793794),(879,1783483730447679532),(880,14499618272979467206722),(881,1819512527466643500),(882,1842030525603495980),(884,37782916774043436552929324),(886,3350845),(892,3252549),(893,3285317),(894,3318085),(897,3252551),(898,3318087),(900,14794766178158820032578),(901,14942340130748496445506),(902,14610298737421724516418),(903,14757800630218742456338),(904,92368775725188),(905,1148557008569901229),(908,12148088855),(914,3187039),(917,3318111),(918,1026900988382969956),(920,15053110685878018850874),(921,14905536733288342437946),(922,954843394345042004),(923,864771401797632064),(924,1643872141999194156),(925,2271899776764091374508365482336317),(928,1134987379439861884),(930,1143994578694602878),(931,80273342496880),(932,963850593599782998),(933,1035908187637710950),(934,1008886589873487968),(935,810728206269186100),(936,37783101318059662709923844),(937,604183958513249628683049336892),(940,140204712829121),(941,69218862368687170989236274),(949,60480052568102),(951,122407539720160235898421252),(954,563003285440184388),(955,9335065928322052685958),(957,2150098844208105591415719610859524),(964,14647106643978392584196),(971,9408893443614701092999),(984,77380587633871626778149068),(996,563007134804648013),(1008,4026966036),(1010,959367887847833764),(1012,117109263868038),(1013,97311141642300),(1014,1035926878865449012),(1015,14899929286),(1016,508942496181780497),(1019,97311141642272),(1021,125356406022196),(1023,139653278580841),(1025,138546787459173),(1070,463924093772251215),(1072,846777897163497605),(1073,69827377741886),(1074,51682885672982),(1075,68726255427661),(1076,69825297276990),(1077,108313439240333),(1078,1040432680804884615),(1079,1148536116574019782),(1080,131401304367238),(1081,572024230469492798),(1082,1153061708313116883),(1083,8254898198),(1084,12148088980),(1085,1013432525396541492),(1086,51682885394454),(1087,138553766936681),(1088,4161183766),(1089,50583374045204),(1090,1148539965200285846),(1091,17114521810),(1092,103366240919692),(1093,116558367064148),(1094,123709488226454),(1095,1098996520873787525),(1096,21104030009139818081447655068085469228),(1097,12416622656),(1098,9408979022452780179644),(1099,51682885287958),(1100,12950091770787864870978),(1101,1148524018187550862),(1102,9408979022453115945148),(1103,1148557007965921461),(1104,1148541614937571521),(1105,140202833838273),(1106,139102651064525),(1107,508967237945262128),(1108,262472305979671137239970709570),(1109,1108012517094514854),(1110,127008023134358),(1111,69827377872990),(1112,135255031472338),(1113,572017632124526614),(1114,968383332164452484),(1115,117111948681414),(1116,47834460618772),(1117,869294245496037512),(1118,69827377872958),(1119,9445881522748867313852),(1120,572010485164728400),(1121,981901280825409620),(1122,69827176415297),(1123,69827377741889),(1124,1148555356550946997),(1125,1026943867390058592),(1126,8633945523490613698722),(1127,3557064724),(1128,120960574922900),(1129,42041906573270440252408935167459459104),(1130,12415664180),(1131,262470492037476332793191841836),(1132,1098981675520925843),(1133,6936804533563641110676),(1134,1153061705292906672),(1135,1139534415682830529),(1136,66498447197157975984832644),(1137,1148541612990840974),(1138,1153061709319774389),(1139,5192923329947815094563755007525026),(1140,9999908916),(1141,572019281996005438),(1142,5192923331761572794916313897599148),(1143,13758939272),(1144,8523395679379461947524),(1145,15101255815),(1146,116558232862804),(1147,17614360195767043513140630773060124676),(1148,945853788350218387),(1149,101166412488840),(1150,1053968221987332231),(1152,123709488152726),(1153,1153060607123661005),(1154,123314603042287727034376258),(1155,1139534415481462938),(1156,382843355748802580),(1157,1139536614974398628),(1158,131400163115070),(1159,12349513864),(1160,10134519894),(1161,1153060605781278896),(1162,14295867540),(1163,10067542161),(1164,139654017433777),(1165,69827377725500),(1166,9933226119),(1167,69823350849574),(1168,12349145221),(1169,6493952053811352813704),(1170,123709823836367),(1171,125909249728676),(1172,2271904730338006202848682145497134),(1173,9408979023553500029150),(1174,262468981064678267941168398340),(1175,8449455565305607004329),(1176,76171329700797830322028740),(1177,4026966052),(1178,262473514794756239832709087236),(1179,37783101313563761207377956),(1180,572010484829143110),(1181,16980336855),(1182,9335151505515361181892),(1183,1139536614974136484),(1184,76473634987712128721838227),(1185,468430989384081446),(1186,4161183782),(1187,1139539361270186146),(1188,69825297104934),(1190,9371945894126522908814),(1191,12012994598),(1192,73753182891143736221933650),(1193,138001528119390),(1194,69827377856604),(1195,69823350874150),(1196,76473634987712128990462130),(1197,47834460635158),(1198,51682885673030),(1199,1148555905367113890),(1200,563017031214440493),(1201,38388007008284184993579068),(1202,9445786914167316676770),(1203,1026919679476473908),(1204,122058542899350),(1205,114362498449541),(1206,563017029805252677),(1207,8634116660276118233255),(1208,67623992074260),(1209,563009333223923732),(1210,554002134774620228),(1211,8633945525140149616802),(1212,140202498285778),(1213,140202498285783),(1214,990895282047819909),(1215,1126004373065261234),(1216,1031448573777313925),(1217,69825297104947),(1218,869299194036617277),(1219,9408965512754617868478),(1220,2292182188181463838263381710028846),(1221,9445881522749001547966),(1222,572010484829167686),(1223,3557081110),(1224,125358553505876),(1225,47833453846550),(1226,120958896734355),(1227,1099005318040944804),(1228,1144031964371361887),(1229,114358941237381),(1230,101165002981399),(1231,16980287698),(1232,81919790981202),(1233,563017031214735452),(1234,1148548762367180998),(1235,563017031214342189),(1236,12349415572),(1237,123709823836368),(1238,495453140528291910),(1239,4058752127208035762198),(1240,314470321470415540720478142508),(1241,1148539964663128218),(1242,572024230469492830),(1243,990895283725566097),(1245,9076811512392852299974),(1246,127008694296791),(1247,5172593872878760172899240877768852),(1248,869298644079460476),(1249,9002857885867424759829),(1250,1053948428361777314),(1251,9445881521099733999809),(1252,828761847171096613),(1253,15435898981),(1254,1040453574143180962),(1255,554003234286264390),(1256,140752589652173),(1257,140754468741325),(1258,1507461),(1259,563017031214735420),(1260,12349259909),(1261,117111142907997),(1262,103366442524836),(1263,103907406004244),(1264,120958897053844),(1265,1035944471051493460),(1266,1035945576267300947),(1267,1108012517093875847),(1268,1022420481855627428),(1269,1148544913740710054),(1270,1022418282630906004),(1271,8781690634858913120422),(1272,1148548762367180966),(1273,1148541614467629206),(1274,127008761372838),(1275,14610298723676822290476),(1276,572024229798355023),(1277,127007552766087),(1278,4685981960860727042096),(1279,9408965512753543889007),(1280,125908847075538),(1281,77379886400858658216181922),(1282,69823350874134),(1283,633902378396380561943999946914),(1284,9335106449725394895010),(1285,9445881518899099295766),(1286,15053034108739421585474),(1287,633902378211967181993612247202),(1288,9002857885867424759941),(1289,4612172464368527310884),(1290,563000534983155732),(1291,9445881522749001416894),(1292,4169459613798752714829),(1293,1130538760830238870),(1294,127008023158934),(1295,62129588469808),(1296,14429888659),(1297,307042076661112988414421516332),(1298,4160929811),(1299,138554371571901),(1300,53332421550148),(1301,140204712845505),(1302,123709488275664),(1303,572019281996062790),(1304,140202162667727),(1305,59380540940324),(1306,981897982156210240),(1307,8523227183),(1308,9408979023552426025150),(1309,508960089911697440),(1310,4169450606599095320655),(1311,14899929223),(1312,563012082607079492),(1313,1031427680908943508),(1314,16912310332),(1315,572025879736918076),(1316,37783101295547713162223652),(1318,17614096554156082120664081284723015724),(1319,38085074315869460290191404),(1320,8389484636),(1321,120960709206197),(1322,314468809833471633322033012780),(1323,118211393142934),(1324,68725651243067),(1325,69827176046639),(1326,6174711875),(1327,69825296998447),(1328,307042983687519092713074475052),(1329,58830852235300),(1330,1139542110049312935),(1331,3288719382),(1332,549495786166698034),(1333,68725651152941),(1335,68725181653069),(1336,68725651284027),(1337,468430992672219143),(1338,631425591586592153365460287678),(1339,262473817100029646078455365636),(1340,3837386691975785865248),(1341,486445941273698372),(1342,468429892825489444),(1343,8523702366),(1344,69825297129531),(1345,8117382613242311696448),(1346,1157494381789184064),(1348,1108016365720871127),(1349,468430992873545735),(1350,563017030409003053),(1351,4612172464368527114300),(1352,15089819494550180372486),(1353,1026937276561793160),(1354,563003285440069692),(1355,118207567093831),(1357,58830852235332),(1358,69826370846779),(1359,70730204196258027511496836),(1360,123314344747336099095494722),(1361,2271899778577775274351287710793772),(1362,15053047628335000698926),(1363,139104060448961),(1364,981902380337037398),(1365,9408947493957323702462),(1366,21103644601263457654040081686669410348),(1367,50583642480708),(1368,38388006931716396070641746),(1369,8634058124478226407589),(1370,122408425186410819356295234),(1371,119688342092277903713206338),(1372,101165002981511),(1373,4612194982366664065072),(1374,68726725271643),(1375,1010196855158174857030877593632),(1376,1098981675520925859),(1377,9261364504478491115668),(1378,74357461301979076122427542),(1379,869295895300309140),(1380,1098984424299995299),(1381,119860593524848),(1382,118211795656837),(1383,127008492937366),(1384,1026937276561686660),(1385,9076838540037124849798),(1386,13960265861),(1387,1026937277233332422),(1388,77380661420849021262217422),(1389,1148557008301613246),(1390,792713258406576263),(1391,139654017458350),(1392,9408965512754617835710),(1394,56629211316271),(1395,56628204453895),(1396,807170154911494033511581073447),(1397,68726724976693),(1399,140202431144134),(1401,563017030878896181),(1402,10847144930335051276311),(1403,549493036447842323),(1404,140752589668559),(1405,17181712591),(1406,8191282194922742087814),(1407,8302021206160155213958),(1408,92368775749764),(1409,828761848514003076),(1410,12349513861),(1411,11275526276),(1412,1139534415078654100),(1413,37783101295547711215902773),(1414,125907236061293),(1415,15302197353),(1416,9408979023553499766974),(1417,4169450606599229276177),(1418,950348591616041092),(1419,815249950120132740),(1420,12349145223),(1421,92369111269508),(1422,14429511775),(1423,8449455563656138211476),(1424,12349243527),(1425,73752924488084832814137492),(1426,30225949706249592599789572),(1427,11275149415),(1428,15436415081),(1429,11275509894),(1430,1099008066954502308),(1431,9224385468831423414426),(1432,77380661348778230601416866),(1433,454892702778163205),(1434,508966138433806372),(1435,563000535318634528),(1436,15503909011),(1437,1098999269653364869),(1438,1053966022494265479),(1439,170161456337575601869779096912309474443270),(1440,67076786634805),(1441,101165137297553),(1442,9445881505702812704918),(1443,20771479616327491572077834781940203566),(1444,14765695109),(1445,16980304085),(1446,94294077224445336403391048912892987858681093609930758),(1447,129757741613093),(1448,123709958094993),(1449,418881499220639797),(1450,15101296847),(1451,4094124070),(1452,959359089606967428),(1453,140203236540623),(1454,122601385640006),(1455,1148541612991119536),(1456,106114214707348),(1457,101166412382356),(1458,15053110685878018891834),(1459,127008962683044),(1460,129757741752484),(1461,1139534415078768788),(1462,120958896750725),(1463,828755250236260497),(1464,1098995421161300116),(1465,16040902799),(1466,123709957996637),(1468,563000534513369133),(1469,1108007568553951367),(1470,122060220784775),(1471,76775866384068991396659335),(1472,122058542530695),(1474,572025878663061569),(1475,81917643235378),(1476,123709958095053),(1478,122058542628887),(1479,70729281737446155435212962),(1480,73752924434039987816964244),(1481,125908847075476),(1482,1135012671898681519),(1483,47834259144711),(1484,1098999269652856979),(1485,69823350931504),(1486,123708817047688),(1487,1468229559052197894),(1489,81919790997589),(1490,631424986976139899957829845014),(1491,9002961468658854166676),(1492,1139536614974202029),(1493,9335178535359059173437),(1494,626473226744648405331644784657),(1495,631423777755100336306609701014),(1496,572025879535558743),(1497,563003285574426644),(1499,12953395348),(1500,1108012517094137991),(1501,9003042556543770403012),(1502,9445872513898734125204),(1503,1153027620231151785),(1504,17114833121),(1505,11342626964),(1506,140752589652175),(1507,572011034853392434),(1508,13154451527),(1509,13288669253),(1510,11342626837),(1511,1148557009039884481),(1512,2150158270771006118243477641109550),(1513,311992929976338370547801489474),(1514,170158797759864816824706172686144343425028),(1515,5838782483),(1516,563017029469773901),(1517,13503584176538181550119),(1518,2435204416456364179460),(1519,99517144940692),(1520,118209849499795),(1521,896305396356022406),(1522,77078245480481981489201327),(1523,123155436830816),(1524,3210030734989714432004),(1526,508963937866604583),(1527,563017029805154349),(1528,122060220211335),(1529,153825244228829027910474014717492913881124),(1530,69826371084375),(1531,69826370846742),(1533,8302034746641488691220),(1534,2576128491667288936085707345477676),(1536,30830043577577798159613956),(1537,12876304794493026664514),(1538,262463237744553761983627837444),(1539,1747451633954234372),(1540,2150158272886700134584118252052486),(1541,13429788193594314104876),(1542,572017631654699070),(1543,101166412382343),(1544,1008926177124515936),(1545,262470492037476332790507159556),(1547,71939720383737310022566057),(1548,247607957346947703477347958790),(1549,1062975419295572101),(1550,2576175536713549185944262510354485),(1551,4686022496006420889679),(1552,1040455773166313607),(1553,2435204417556077133828),(1554,119687567288493311217205314),(1555,121501739794500),(1557,14295695510),(1558,1153045214564884688),(1559,51682885648403),(1560,563003285440184340),(1561,1324119320187691014),(1562,262474119257666047147430658054),(1563,14295695493),(1564,9408979019154983493822),(1566,572025879736934494),(1567,68723436593172),(1568,4169459613797343174701),(1569,122059146903687),(1570,508967238012370989),(1571,108307734503444),(1572,9335178535360133824705),(1573,307041169819187842248950251586),(1574,307041169819187842248950194242),(1575,32040297616812779986280454),(1576,4612235519711716900941),(1577,21103786607844871526273775366998122502),(1578,38387564232378275183771710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570471,get4 s2570471 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570471 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212a2b7c54d0bcd 0xba433245798ba2 0x15f61de8b248af7 0xba45fb8551050d) (w 0x1a2c01d872709b2 0x70c375457f87ce 0x2f641cf41c38576 0x1a7e26984d50c3a)) (q (w 0x1ace158816904d5 0x23921cbc2b5072d 0xb3433946cf8cee 0x157a339c28b01c6) (w 0x1c140aa46eb921a 0x1c6e15683f08deb 0x1c9e167867d064d 0xa2c3938b5f10b5))) (q (q (w 0x1e9628f89ea8ec7 0x1efe32889530641 0x1f5e2bb85750bcd 0x1fd61f083e90ba1) (w 0x199c1f48623073d 0xbbc36f480f8cd2 0x17240fc863056e 0xa54333482d812e)) (q (w 0x1bec1a148398c4a 0x1bee1de84a10e42 0xcc2421c70b02a9 0xd0c49a86f706ba) (w 0xef437d863b0bce 0x1bee0aa85e68def 0x1c32426c3c30b31 0x1f3a386c49d092a)))) (q (q (q (w 0xe3c0e848518976 0x11242be844a83a3 0xe3c0e880aa8afb 0x11f414c87308157) (w 0x1a5c39180aa90ab 0x25610780948157 0x83e140829d0bcd 0x18fa42fca830f79)) (q (w 0x9c02d48e58bbe 0x1094432844708c6 0xa2c137405b800a 0x2436047813891ff) (w 0x7d24a5c3bf0bb1 0x252c1cf41f5806a 0x19f4419494b920a 0x26e625d851092a7))) (q (q (w 0x27ae33c86770f9d 0x254e4f589530fb9 0x1bea4f5c0f70175 0x289232dc65b0b4e) (w 0x9c01d46fb81ee 0xa2c4df8320944b 0x16740c34a4b8042 0xbd601082f494db)) (q (w 0xfea0ebc02103ad 0x8417943fb8042 0xc7e010831e85e7 0x251a4b2c02112c9) (w 0x8416249478042 0x24c60108930858b 0x27124bbc02112ed 0x8450149c58042))))) (q (q (q (q (w 0x28260108a089407 0x283a163c021058d 0x8400a4a0f8042 0x239e01088e6802b) (w 0x6a11fc021047d 0x8400f401b8042 0x1e5e0108796803f 0x2a7a4dfc021137d)) (q (w 0x8447e4a838042 0x2a1e0108b3091fb 0x2cf2466c0211199 0x840fc4a998042) (w 0x2a7e0108b8e83f3 0x305a559c0211565 0x844b74ae38042 0x83e129820e8043))) (q (q (w 0x25be013800517b9 0x25da576c0fd0e81 0xa2c52583250436 0x1449a4a4b8cf6) (w 0x19c2598c02715e3 0x8ac18e4a4b9496 0x2d7e33d8a86967b 0x2f4a5bbc0150e9d)) (q (w 0x5441894b8387ce 0x2e3e17386e29717 0x272650989c90c89 0x168215cc6910571) (w 0x4e432a83db03fa 0xaf60f382bc87b7 0xb6c315860d07b5 0x7c00d874a87b7)))) (q (q (q (w 0x38c1ed45a1802a 0x19140f0816c9743 0x27020b6c5831492 0x20ba4e0c3210476) (w 0xd6c2334bb58cf6 0x2fe6131864497d7 0x30225ffc6c902d9 0x2ffc3d34c09972e)) (q (w 0x1dd419f833d184a 0x97c00284250f52 0x164431086e497ff 0x25dc32286430402) (w 0x1d1c0bc826f0552 0x1e2c5ef80fd0202 0x10943ba833d073e 0x30564498857000a))) (q (q (w 0x4043a08179158d 0x1b240b68bdf01fa 0x111c19f833d184a 0x1421280cb182a) (w 0x2ffc26484cd04be 0x292a563c8831126 0x1db43ce89bf0cf6 0x1e2c17d8a4a937f)) (q (w 0x2722525cbb5105e 0x19ec4e049c98b06 0x2724418876305f6 0x2b1c5d189bf1496) (w 0x2e5a3b1c4c71126 0x272634689c1849a 0xcf40668a4b984a 0x2a143ba87c1067e)))))) (q (q (q (q (q (w 0x2a1a563c005084a 0x2a1e2638ac70f16 0x160c5248bf902d9 0x29264e08a9082db) (w 0xe7c364816d0f86 0x111c19f833d184a 0x1d8c0028425150e 0x30223b1c4c9099a)) (q (w 0x23543d4824d0f92 0x142128763051e 0x1d8e44184c9099a 0x2a1e3b68b5f0f39) (w 0x2af45e983e31479 0x26a45434a3d8b06 0x2a1e0658763098e 0x1ea43e48a3d0f4d))) (q (q (w 0x220a563c005051e 0x1d8e3b18ac7150e 0x3094364816d0fb1 0x1dd45d9833f067a) (w 0x5b63ed8005084a 0x143e48a3d0fb1 0x5b63b187db02da 0xcfe14780cb1351)) (q (w 0x5b43ee88830f56 0x10944d089be82db 0xc9c16582f48ec7 0xbd419042cb864a) (w 0xb2c11d824112ee 0xcac51d89348597 0x29ac10386e88f93 0x24d43a881170ba2)))) (q (q (q (w 0x1f2428180270656 0x5ec3088b228dd3 0x53c11786e292ef 0x2dda4dfc6c3055e) (w 0x174a543c01f0036 0x2b1e11581ad161a 0xc84193824105e9 0x132437487a6961b)) (q (w 0x97c4498763099a 0x11242238027098e 0x45c49a46e9884a 0x30623b1c027000a) (w 0x27043468693137e 0x1f243b18a6b049a 0x9c00284cd0992 0x109422480cd088e))) (q (q (w 0x8ac08b8b24937f 0x306417d82a90646 0x19ec12689c116f2 0x3343d389bf0f3a) (w 0x111c01386e90f22 0x10943d587a90892 0x2e9208bc00502da 0x3d408085f910e2)) (q (w 0x48c0a38149054e 0x91c12088cd12be 0xbec147831d0476 0x26fe117814e8dd3) (w 0xefc1cf88d70d8a 0x190c3228a6b0c42 0x9c3e480050ec6 0x252a591c425088e))))) (q (q (q (q (w 0x9945488c1903b6 0x334212824d1382 0x2ed617d832096bf 0x45e0658bb7022d) (w 0x1d4e4f682a90ea5 0x9ba08bc1171105 0x224c0bd86110ea6 0xbf45c68a668ea7)) (q (w 0x53c0eb80a70246 0x143402f82010416 0xabc1db83c10dbe 0x30641cf86c30d36) (w 0x2de4548868d0d0e 0x1f1c212824d1382 0x1eb406680270ee6 0x1f44065833b0ea6))) (q (q (w 0x26fc36f4b8d8f26 0xabc4e489bf8d86 0x1f643e487631646 0x1eb40668b8d03b2) (w 0x1dd419d80270ea6 0x131c21284cd0992 0x1f443ed87930f8e 0xe4426c47638196)) (q (w 0x9c59289c9871e 0x2704548872f019a 0xcec3a987ad084a 0x10940658763088e) (w 0x1f443ed87930f8e 0x220c08b87dd02da 0x270454883ac822f 0x1834564827882db)))) (q (q (q (w 0xbcc466831c875b 0x1e4446a83ac8ea7 0xcf41b0839f1522 0x169422387a105ee) (w 0xbec51c86710c2a 0x19e400284c7084a 0xeb606584c9099a 0x9cc18f82571199)) (q (w 0x18341678ac104de 0x2c3416188cc863f 0x19e43b8876391ba 0xc7c0b68a39851e) (w 0x109406583ad051e 0x13242668117000a 0x7c388416d9106 0x105c54c83ad802a))) (q (q (w 0x237c4e98515094e 0x23341924ac98f3a 0x19e43b1432585ea 0x2b2419f84488ec7) (w 0x45c33c842502da 0x224c13c416d898e 0x24141df85d084f3 0x1a3434b87a7184a)) (q (w 0x9e43c880cd1382 0x112422380cb004e 0x1db417d86710b4a 0x131c33c8005084a) (w 0xbec5df42798992 0x9e419fc67905aa 0x12ec44a4279822e 0x1e74564c60905aa))))))) (q (q (q (q (q (q (w 0x2b243c14b238f3e 0x2c8c14787630f02 0x5b608b816d04f2 0x96408081790e89) (w 0x9661398bdf04de 0xa3c30682cf1746 0xcf452542798f56 0x33c0028425088e)) (q (w 0x5dc0de4a4b819a 0x29a54fc28f153e 0x91c1418769012a 0x2a7c1db80f50456) (w 0xf0402f807b0222 0x1a2c1cf869b0d46 0x9344e08a910d0e 0xb54525883f088e))) (q (q (w 0x109406580cf019a 0x1eac147878f000a 0x9e43e284c9099a 0xa8c46640959106) (w 0x12ec4898321026a 0xa3c3c780cb05aa 0x23b213cc83312a6 0x233447382bf0c5e)) (q (w 0xb3c393823b05b2 0x9e422442a38c1a 0x10940b687ab012a 0x29940d94095822e) (w 0x17e417f8ba50436 0x5e41378275058e 0x3f4080873700de 0x1dcc3068bdf01ea)))) (q (q (q (w 0x6e20b6c7dd0c56 0xa1439b818d02fa 0x44407a80fd0202 0xe7c19e87d100f6) (w 0x9344e08a91088e 0x1094065816d0f5a 0x5b644187930f8e 0x26fc5ab854d0c51)) (q (w 0x53c0ee822f0b76 0x14345af894b0ba2 0x1afc3a1868d150a 0xcf406780cd0d0e) (w 0x2a441cf83bf076e 0x109422389c10892 0x9e617f81d68367 0x26fc338859d0526))) (q (q (w 0xaa40ee85a5117e 0x2d7c4a587c90ba2 0x1f4430481b30fb2 0xe7c19e83b7077e) (w 0x33c0668a910d1a 0x23544e08449088e 0x109426684c902da 0x1f1c08b8635098e)) (q (w 0x5b604a87dd0ee6 0x19320d9c62b1779 0x25e42f48a35079a 0xbfc56d8a17079e) (w 0x144c0d989470c56 0x1f3c22480cb10a2 0x1dcc3ee816d12a6 0x131c2128117012a))))) (q (q (q (q (w 0x45e2128a48812b 0xc4434680f914cd 0x1b8a0b6c2e70df6 0x5b40eeca71166e) (w 0x342289c7a905b3 0xe1c1ad8467016a 0x9c19d842500f6 0x1a9c12f80270a26)) (q (w 0x1ccc2c886448c53 0x153c3718b310bce 0xb9c1718307032a 0x1c12a86fb17ae) (w 0x1c2c35386d301a2 0x9c26484cd184a 0x1afe041803e8d47 0x2de4364852d02dd))) (q (q (w 0xefc2ef8c2504ca 0x1e4415986450c86 0x7743e147278f52 0x9c52e811702da) (w 0x5b64418425088e 0x140c612839f0e16 0x297426484cd076e 0x119a0eec425088e)) (q (w 0x45c3b4cbe90d46 0x1324266839f10a3 0x1094223802714ba 0x244e159864491db) (w 0x2f64322830710ed 0x29743e18be912a7 0x109422383bf004e 0x1c2c3b48512946b)))) (q (q (q (w 0x9c26484cd184a 0xc1c5f488768a27 0xefc5ec850d0c8a 0x144e3d48513076e) (w 0x9c52e825f051a 0x5b2524c425088e 0x30941cf870b10a2 0x9c52484c9099a)) (q (w 0x10942238a5d1106 0x2974289416d812a 0x220c2128447004e 0x10243144513812a) (w 0x10942238a5d0a1a 0x309438587691106 0x9c52e84c9099a 0x2544418425088e))) (q (q (w 0xefc4a9462984be 0x20f23b4c425088e 0x3d43b4885192ee 0xcf41db850d17be) (w 0xcec44180cb0c52 0x144c2128095088e 0x177c132451384be 0xb9c1718b4c8c53)) (q (w 0x119c4408285144a 0x1d9c5b780f512a7 0x3344e0824d1226 0x53447683bf146a) (w 0x32c26681dd0a1a 0x220c01385130e4e 0x254212844714ba 0x254524888283bb)))))) (q (q (q (q (q (w 0x33421289528a27 0xc2c5af4727849a 0x215c185c1171296 0xefc2868a351226) (w 0x144c0b6833d076e 0x111c52e84c9099a 0x77404a8883084a 0xf9c5f4846682db)) (q (w 0x111c013825f03bb 0xa1a289c883084a 0x1a94023869105ce 0x56a476c0d117ba) (w 0x148c2a7894b8dca 0x1bec5eb85e705ce 0x2fa423388ed016e 0x2f4c23f8abd17de))) (q (q (w 0x254538851312a7 0x9c12f800502da 0x144e4418425088e 0x32c28989a90f51) (w 0x1cac16c49779106 0x2fa426c87690e52 0x111c1c8838f004e 0x1442882d9884a)) (q (w 0xcf419d80cb04be 0x1ea2394c425088e 0x97c002872905b2 0x220c0b6809512ee) (w 0x25416c85128e53 0x220c12f800502da 0x144c14687a88a27 0x14b460c45138e52)))) (q (q (q (w 0x244c1598b7904ca 0x112406689c1049a 0x772394c425088e 0x5b43948953084a) (w 0x11242238027000a 0x77604a8a71084a 0x7741df891305b1 0x111c224800502da)) (q (w 0xc320eec425012a 0xb661328c1903b6 0x119c395c0f51785 0x2f4c428c3e70ed3) (w 0x1cbc4e487a9084a 0x25de2a7819492a7 0x1184141828505ce 0xaac15886e2944b))) (q (q (w 0x179c5128768946b 0x1b5c4a98a4988fe 0x45c4e0824d0d26 0x7743d487c3019a) (w 0x9c065800502da 0x2542898449088e 0x1ec1c4416d884a 0x144e314864283bb)) (q (w 0x289417187330bcd 0x1c05b86fb08ce 0x2de00280d117d2 0x9c12f816d0c6a) (w 0x1324266870b1106 0xcf461286d30d4e 0x142128095088e 0xa1c023896e8e67))))) (q (q (q (q (w 0xefc2ec83090df6 0x1e9c3e485030d46 0x1412f8be908ce 0x111c01384c9099a) (w 0x1ccc04a8883084a 0x1f2616d8a428d47 0x143418485d91076 0x1bec49a83b7077e)) (q (w 0x111c01380050196 0x7a24a9c4251106 0x23b428682a90612 0xefc1e0817104e6) (w 0x92c1298287076e 0x2e5c02389350d96 0x254c068896f0d52 0x183412f8be908ce))) (q (q (w 0x111c01380cb000a 0x1a8c1468883084a 0x25426684c90e66 0x146c299417182da) (w 0x19c45b9814a8d47 0x283c0eb861505fa 0x1b2e17f8b448d53 0x21e43d586cf0f39)) (q (w 0x10940b884490196 0x2f24233417182da 0xbfc5f246cf81ea 0x45c05b47338c2a) (w 0x1c2c1cf86a70da6 0x13242668425184a 0x1434185883a91db 0x23b419e83b70f72)))) (q (q (q (w 0x111c01380050c6a 0x132426684250892 0x24d604a816d02e2 0x2d0c4e080f50e4d) (w 0x109414887910eaa 0x53406580050606 0xa1c0238bdc92a7 0x1f042ec83090df6)) (q (w 0xcd24b7cbe908ce 0x26c1c3899b06d6 0x4840928acb0832 0x26c5654a258f16) (w 0x28940fc8145095e 0x3d43c5876500f6 0x25bc4e0830b0e4e 0xefc286814d12a6))) (q (q (w 0x131c47683b5076e 0xcec06580050c6a 0x10942248447004e 0x5b40b884c9099a) (w 0xc2e49a8521012a 0x1edc393c6771371 0x1c9e393879c926b 0x21464288a4917a5)) (q (w 0x148c0ca820f0dbd 0x174417b822d0466 0xf9c1f183ed006e 0x251410685d292a7) (w 0xac436f82e7045a 0x148c29382650556 0x254c5e9847f0bce 0x21443934953849a)))))))) (q (q (q (q (q (q (q (w 0x2724065816d098e 0x1a4c36b81170e5e 0x1422380271382 0x9342128449019a) (w 0x131c49a830b012a 0x5b6185816d02e2 0x214603d86cf1785 0x2162354c6cb0d51)) (q (w 0x1a4c36b868d12a6 0x11240668447004e 0x1cbc18589c9164a 0x1f1408b89c1019a) (w 0x1124223802702da 0x5c404a8425000a 0xb3405b87da812b 0x4043a0802310c2))) (q (q (w 0x1ea41468bdf01fa 0x290c5d0416d8196 0x5c644f82db0f26 0x26438882ff1701) (w 0x4843aa802303ae 0x1db45d680b70246 0x4d4521859d0f4e 0x18ac16d83db0caa)) (q (w 0x131c06581710c1a 0x1264247842502da 0x1b6424b84790e16 0x2540028aa10d5a) (w 0x87c01540b7899a 0xbfc4d981490432 0xfc162812f0106 0x4c037817910c2)))) (q (q (q (w 0x2f7c07e81010e82 0xae3d4828d01c6 0x8a2097c0e302e1 0x26412982e30d6a) (w 0x1d5437285a505fe 0x17440eb822b045a 0x48c4698bad0466 0x7f4521876d0f4e)) (q (w 0x195409a83db0b02 0x183431582db01c6 0x112c19d802b025e 0x10940028aa1016e) (w 0x1264266848f098e 0xae04a850109fe 0x26a205bc67b0595 0x21e43d4416d81c6))) (q (q (w 0x1c9c3e483da82e3 0xef422580cb02e2 0x131c2128bd3093a 0x1404a8479091e) (w 0x2f7c3ce41718056 0x2a6403887108433 0x484092850f0226 0x131c3b6821f83f2)) (q (w 0xf9c4ad80f5091e 0x3d4071821910f2 0x2540b883e712b6 0x160c29a402b8056) (w 0x86607a895a82e3 0x2c3416082d10649 0x2e0c23342298cf6 0xb2e4d487908583))))) (q (q (q (q (w 0x38406a81010e9d 0x3843a780650232 0x1e4416582d181aa 0x3d416042cb8056) (w 0x12743d78479084a 0x1e42160c0950932 0xac160830b9786 0x25c4918144864b)) (q (w 0x1ee456382370eae 0x2f4c51e83ed006e 0xcec3e087af098e 0x384087844b0e9e) (w 0xb0419280cb01aa 0x126424e82cb11aa 0x1e4404a8479084a 0xb8c15e42c18056))) (q (q (w 0x8dc3f883130bb2 0x251c11e80ac857b 0x20c09981390276 0x1d5c15e87c08277) (w 0x1d3c037813b8276 0x1dc424780fd0202 0x2a84376850109fe 0x28e43d687af099a)) (q (w 0x1edc16087c30f22 0x1e445b180950056 0x1fdc05642cb8056 0x5140a5812b05c2) (w 0x1f0415e8757012e 0x3843a780650202 0x140427f84c701aa 0x1ebc2668aa10dda)))) (q (q (q (w 0x1f0c3c88a390f5a 0x4ae04a802b0582 0x3f4080813b0e9d 0x13fc3b8848f021a) (w 0x133455086ed0a02 0x1e4451c87ad0f5e 0xb2c04a82c10f86 0x4ee01587b70256)) (q (w 0x251c0d680990159 0x1d5c0418139007e 0x112c19d87c1057a 0x1094011806f11da) (w 0x140427f8771091e 0x133455086ed092e 0x1e4451c87ad0f5e 0xb2c04a82c10f86))) (q (q (w 0x6b601587b70256 0x75a165c02b0f81 0x52c17f8947136e 0xb2c15e8757012e) (w 0x48c09081ad0e9e 0x1eb4095813b03f2 0x14045508a390dda 0x131c3db84cd09fe)) (q (w 0x1e443d78095091e 0xac16087c30ee2 0x19dc4a381b28257 0x4ac33b85108277) (w 0x123c26382c10f86 0x1d32015c02b012a 0x2f4a095c0d501c2 0x126423c849d0fce)))))) (q (q (q (q (q (w 0x7543a641ad812a 0x2714090812d013a 0x3d417d81470296 0x6b41f384670dd2) (w 0x1e742638425051e 0x4b604a84990f02 0x2c2c01b823302dd 0x33c34386c7105e)) (q (w 0x3dc3f08b5304ca 0xacc3f389c1049a 0x10941f384670932 0x126409687cf035a) (w 0x27aa096c02b012a 0xa434686fb0536 0x93408b82690896 0x6b635e84251382))) (q (q (w 0x125c0028c251542 0xac04a8479099a 0x21c09181d68367 0x7564a38139026a) (w 0xef43978a910895 0xa6e23c8bd309b2 0x74439181ad0e3d 0x10944e084790536)) (q (w 0xaf614787628537 0x4b40d980050535 0x1e4a096c02b012a 0x131c04a848f1142) (w 0x28f459241b3825a 0x233c22587d90052 0x2f0c08c80cb051e 0x3dc00284fd00f6)))) (q (q (q (w 0x2f4c1f3846701ea 0x10944e084fd08f2 0x2540158005093a 0x4520d9c1b3025a) (w 0x18dc54742c18522 0xb065e182c08597 0x119c3f080f50196 0x6cc1f383030566)) (q (w 0x25423c849d17a6 0x109409684fd04be 0x179a0d9c02b000a 0x6cc14d432592ee) (w 0x1409684fd012a 0x3d42dc402b8056 0x2f4c1f38467025b 0x11e421287dd051e))) (q (q (w 0x25424c849d0f56 0x5b20d9c02b1002 0xac3d586ad851a 0xf9c06587688d6b) (w 0x1f141598bd30fc2 0x126424e81b30d6a 0x1eac04a8479084a 0x9620d9c02b1002)) (q (w 0xa3430682db01c6 0x2a8461281ad0f8a 0x25423c84cd092e 0x6cc42d88010f56) (w 0xa6c3e241ad8056 0x20040d981ad0d6a 0x1122015c0950056 0xe1a02dc42500b6))))) (q (q (q (q (w 0x102419d835b00f6 0x6b60658b62812b 0x10443d341b39106 0x1b0c2848507029e) (w 0x112422380270d1a 0x1e9a12cc005084a 0x2c442d2829b8ba6 0x22542c0822b0bd2)) (q (w 0x19e416a8bcf0646 0x96424784990f52 0x219407b80f905f6 0x6ca12cc02b0f26) (w 0x6ce147886501ea 0x1a5c29388550bcd 0x112c014857d0d6b 0x32c35ec8cf0fc2))) (q (q (w 0x934002807b0222 0x3e419f86390f86 0x109443280f501ee 0x9640d98499051e) (w 0x25428341b38056 0x256212844708c6 0x25219fc12503f1 0x99204ac2590056)) (q (w 0x6545ab820f0a4a 0x8d411789bf109a 0x1b442eb85d1029e 0x21741f4850b0d86) (w 0x2a84482868d0d16 0x1408b80cf0e7a 0x9344e084990922 0x1094231886501ee)))) (q (q (q (w 0x8be12686bc841f 0x3dc117820f0fb1 0x1eb421289c110ca 0x123c24c87db025e) (w 0x6cc00280950056 0x99c59986b4812b 0x7a2097c44b04d2 0xac42c381690466)) (q (w 0x2042f386270dbe 0x1a8420a8ae50a36 0x1c5c01d839f049a 0xedc1f0868d164a) (w 0x53405a80271522 0x220c283844700b6 0x118c02280050a12 0x1f0a040c865084a))) (q (q (w 0x6ce07a87a90c72 0x1c440a584f90035 0xbfc3aa80830132 0x48409281d7175a) (w 0x166c0fe87a70246 0x2e8432a81350272 0x1e4430682db01c6 0x1f020f4c62b0eda)) (q (w 0x12640d981e90c72 0x219407a8081091e 0xa02107c0950056 0x142c2eb818d0612) (w 0x18541f083e90ac2 0x146428d87bb186a 0x8d61ad85330bc6 0x17212cc0990285))))))) (q (q (q (q (q (q (w 0x195204ec197013a 0x2744a381d703fa 0x1dc409181210e9e 0x251c17f8258832f) (w 0x2eb43ab8197026a 0x1ec11a87b90c12 0x11145ee80250046 0x1141ad80050196)) (q (w 0x125c248842508c6 0x18e43b8862b01ee 0x126407a81b303d2 0x65e4328081091e) (w 0x65c225833b03b9 0x1094231835b041e 0x123c24c81b303d2 0xac43280f50102))) (q (q (w 0x6544a24197812a 0x6ce2eb822d0612 0x21741f083e910ae 0x1a2c55083790da2) (w 0x8bc0678a910d1a 0x2194022849901ee 0x2040cb842508c6 0x7a6002802b012a)) (q (w 0x1a343aa814d06f1 0xa4406580cf1686 0x3d418180f7045e 0x2194022825f0932) (w 0x2040cb842508c6 0x83e002802b012a 0x2cc09c823d128d 0xcfa11ac41d0112)))) (q (q (q (w 0x1d9411a8acb09e2 0x53403d80f50f16 0x1a34550837907be 0x8bc06580cf1522) (w 0x11424c848f01ee 0x65c212846310ca 0x1401580950102 0x6ca0f4c20f03d2)) (q (w 0xde4368885d07d2 0x1a343458aa1120a 0x3dc11780cf1522 0x11424c849103d2) (w 0x65c212846310ca 0x1401580950102 0x25601588648103 0x21920cbc1650a61))) (q (q (w 0x4840fc41b381ea 0x83e31c879c83d3 0x8be07a80e30229 0x1db407184eb043d) (w 0x3d4107822f051a 0x83e02d848f10ca 0x1bc03281210e9d 0x7e63b8811103f2)) (q (w 0x3540708c0f0e9d 0x2f2c22541f983f2 0x7e418580cb021e 0x83c3c887b709d6) (w 0x118c1ad805b091e 0x16e212886501ea 0x7e627884f91821 0x16e015808100b5))))) (q (q (q (q (w 0x9a409780290af9 0x179c29386f6841f 0x118c014863b092a 0x233c13384490896) (w 0x2d8c41880cb043f 0xa3c0d9824d0ec6 0x1e743f384250f9e 0x14b42be422f8f02)) (q (w 0x177c12880290c82 0x1094133826b0896 0x76c0538b8a846b 0xfac60c805f03c6) (w 0x2d4c38682cb07c2 0x1b04126872904ca 0x33c345868d0d3a 0xacc11a80b503c7))) (q (q (w 0x96602287e7084a 0x83e225820f0891 0xe7c2f386270dc5 0xb2e1ae851b15ca) (w 0x179c13282990dc5 0x175c291852d045a 0xec5cf83e90fea 0x1c1c349824d0596)) (q (w 0xac40b482648617 0xcfc185882e867f 0x2a441268425067a 0x3042185c7e7019e) (w 0x8cc47b437989e2 0x20bc2e885d90aa2 0x2ac1db83bf0076 0x1f9c212830b164a)))) (q (q (q (w 0xb2a055c0cf049a 0x109419f851b0316 0xaac37142cb849a 0x11f42f3430b9832) (w 0x174c1dc854b0942 0x8cc13281e50bb2 0xb2c417830b0562 0x111c0e8803b15ca)) (q (w 0x1a4c12684250156 0x1f9c5488723019e 0x96412680f7041e 0x8bc4328463008a) (w 0x20401584250fce 0x1b2c09d40ab80b6 0x12e400d413b8976 0x8fc0f780a30272))) (q (q (w 0x48c092832303ae 0x51c3388405138a 0x13ac17d88e30d96 0x2f0c3b687930cf6) (w 0x32c015886501ea 0x93410f41d18156 0x16c040802b084a 0x83a10fc1d1000a)) (q (w 0x9344e0886501ee 0xac21281d1043e 0x5420e8c00500b6 0x3340f1421f814e) (w 0x1421282b3046a 0x13ac09d41e3808a 0x4ee3b687a90cee 0x16ec5ed82e71289)))))) (q (q (q (q (q (w 0x32c5e1813a845f 0x109423181e301ea 0x2ac0e8802b10ca 0xeb2055c08100b6) (w 0xac42a0413b8036 0x233c133812f0052 0x1124225824d01ee 0x118c02281e30156)) (q (w 0x16c00281d110ca 0x16e01584250102 0x2063d587190129 0x1f74147812d10c9) (w 0x25602d87ab0056 0x1eaa040c05b0101 0x219406580f51786 0xc42055c05b0056))) (q (q (w 0x75a097c2e7045a 0x83a0e8c94713c2 0x93407b82670566 0x109423180451002) (w 0x16c04087c510ca 0xae055802b012a 0x4545828b211635 0x2c5a02dc7910196)) (q (w 0x4441fe807100ce 0x1ea407a860d01c6 0x2062678bb310ca 0x9bc09c81810121) (w 0x106c07182cd0ce6 0x11242478bfb16a2 0x2c0a04acb05084a 0x254263886501ea)))) (q (q (q (w 0x16c040879d160a 0x8240ca405b8f22 0x2565eb86fb0103 0xac3c988d500b5) (w 0x524028814680b7 0x2ae091875280a3 0x14605582f300a1 0x2420f1c0ab0269)) (q (w 0x4c418e83d9048e 0x78e05582f303c6 0xc92107c67d0545 0xa0c142865f05de) (w 0xafc46681bc846b 0x5b402d425982f6 0x19455c416d91aa 0x7a607e81e88547))) (q (q (w 0xb2e02d88d51351 0x2efc193824105e5 0xb0c4668a02864b 0x19f4161c32505a6) (w 0x5b416882ca875b 0xd9202dc8d500b6 0x5b60ca86d70e0a 0xa1c2a8820d008e)) (q (w 0x1354212846717ee 0x7a2165c02b05d2 0x1db444182d1891e 0x9c168844687d7) (w 0xb463b6842507d6 0x8c168848b0e21 0x131c3ca869f0d2e 0x12ec0f442d18056))))) (q (q (q (q (w 0x44c038871107d7 0xb443d4876d0916 0xac267879d098e 0xb2c07a80f901c6) (w 0xac02d82e90df6 0x1544106816c85a3 0xba4334894907d2 0x21942128463008a)) (q (w 0x16c168816d8056 0x10562d7866485a3 0x7a2000c00101a1 0x3d45ef40d1803a) (w 0x16c38c82ca83d3 0x146c0c542d185a2 0x16c168816c8317 0x1c8431a84a085a3))) (q (q (w 0xef428887090d02 0x32c441844b091e 0xb2c3db80f51786 0x131c26784d309aa) (w 0xb443d7879102da 0x1964212805b0606 0x296c186405b8056 0x13542698c4c8597)) (q (w 0xb4601584cf0656 0x1c3223ec5af0ba5 0x111c06680cf0d1a 0x153c1b244a18896) (w 0x1b5c32f87050bce 0x118411a82850506 0x87c188423589aa 0x87e1748a370416)))) (q (q (q (w 0x62c16c82b10615 0x1b4402f821f032a 0xee41e286c30d36 0x1a34343868b0d26) (w 0x112c25080cf1896 0x9341748957000a 0xb4460e8b528317 0x135426980050316)) (q (w 0x270411a846701ee 0x109402d802b049a 0x187460e8b3e8317 0x304a10fc005049a) (w 0x112c13483bd0052 0x119c07a80f7179a 0x93426984d5046a 0xac00284251382))) (q (q (w 0x30cc33442d180b6 0x2f34225430b928a 0x1b7c177880e878b 0xa40f086970d1a) (w 0x2d4c13485239072 0x3dc1e28445077a 0xb444ae886501ea 0x1421289c1049a)) (q (w 0x1282168c05b0056 0x148a1e2c8af07d2 0x112c1348267077a 0x1742250c005049a) (w 0x8d43b445238cb6 0x2704065802b049a 0x16c21282d10892 0x246c176881e8a4b))))))))) (q (q (q (q (q (q (q (q (w 0x146c5e3452790c6 0xedc5cf8343073e 0x2f322a0c50707c2 0x1124292886501ea) (w 0x1ea2168c42505a2 0x119c46f80f7043e 0x123c0c582350f26 0x16c21289c1049a)) (q (w 0x133c3ce84d5098e 0x1e9a0c5c2d10056 0xcf41db83bf0a46 0x33c08b8693073e) (w 0x62c2238449019a 0x270412684d309aa 0x16c0158005084a 0x2db4388418b85a2))) (q (q (w 0xb5409a81210916 0x32c22283c50f52 0x10944e0848f0942 0x219407b80f512ba) (w 0x140c5816d0f26 0x87e168805b0056 0x274c5b681fd11c1 0x245c553867d0976)) (q (w 0x15043ce423585aa 0x1c1c29387a9046a 0x33c08b868d0dfe 0x87c22384490196) (w 0x21943c980f501ee 0xb440c5895d02da 0x1421289c1049a 0x287a015c05b0056)))) (q (q (q (w 0x291442582a9167a 0x20ac3ea8289041e 0x199426782e105d2 0x15cc2bb87870cc6) (w 0xac3de802b0f46 0x20dc0658b1e80b7 0x21420b6ca9b0896 0x5b419d842501c6)) (q (w 0x1e8c2b886410552 0x15dc2f3824b0f7a 0x5b60158575084a 0x112c41b80cb1721) (w 0x65c592418b9536 0x65e065802704ea 0x104c26c87250e29 0x287c2e8823709fe))) (q (q (w 0xe4c1cc85711096 0x220c107c573073a 0x213c306818b032e 0x1fcc1c9857102da) (w 0x92c02d87bd0f46 0x15d42bb85e704aa 0x212a0b6c4250056 0x15c43208305143e)) (q (w 0x270a0c5c02b0aee 0x83c3998449058e 0x62c427862b0c1a 0xd840238841050e) (w 0x1e1c0b680f908ce 0x92c263805b10a6 0x10942ba85770bce 0x20aa0b6c02b0f7a))))) (q (q (q (q (w 0x15c431f8499016e 0xc7a05bc5770f0e 0x217c427848f1342 0x10940b687d5016e) (w 0x16c42987bd0f46 0xa343de405b8056 0x6c4015805b0f46 0x16e01587a30f7a)) (q (w 0x15d42bb84251681 0x1572015c05b0056 0x147401f405b854a 0xd3c0be80b78a76) (w 0x62e0f382b882db 0x131c4ff41978422 0x83e0bb893e8363 0xb3443088db03c5))) (q (q (w 0x75c4af88c8843f 0x4a60948afe846b 0x87a152c1fb0a71 0xb6c4ee421f81c6) (w 0xc7e2d389ce85a3 0x75a168c17b05a1 0x24fc0eb43618b3a 0xe661b88a928727)) (q (w 0xb1c49789e90725 0x1ec0dc81bd042a 0x25d44d1439382f6 0x8d61628234873b) (w 0x1ec432683cd0a2d 0x104e48c855a878b 0x136633285a50ab9 0xea23eca5b08f9)))) (q (q (q (w 0xd641c3403b808e 0x86c48c8adf0742 0x66c43683710abe 0x5cc0eb435980d2) (w 0xe1e139826f04ae 0x1d3a291c589168d 0x12e400f452581fa 0x83433245278952)) (q (w 0x16f430a892a8a83 0xb2e17582ca8a97 0x2bb22a7c35b08c5 0xfcc1bd45758202) (w 0x157a2f1c389071a 0x2dcc33a46278b4a 0xd3c29d46398296 0xa4484464d82fa))) (q (q (w 0x17a42fa853c8cb7 0x99429689128ce7 0x93424c82b3152a 0xa141f3803a8d3b) (w 0xee212846710ca 0x6e40d1c2150345 0x6341424215837a 0x1a8655084468d3f)) (q (w 0x146120831b00a1 0x90418d80ab026d 0x127424a88d6826f 0xa141048a4e8637) (w 0x1af617e89688d6b 0xc9a10ec21d0a0d 0x64c60246c1938a 0x189e1ad86268dd3)))))) (q (q (q (q (q (w 0x175a37bc4971361 0xa422547158822 0x4da2bec2690afa 0x13ec1d284af0122) (w 0x14405581430806 0x2a7c12082470632 0x852028c25d05aa 0x1fc2055c53d0a3e)) (q (w 0x1ae43634137829a 0xaac0b78491023e 0xc07b80bb0562 0x15f413382690892) (w 0x5ba05dc425049a 0x85613382690562 0xc66121823d03ad 0x263433485510615))) (q (q (w 0x8dc589430b92ae 0x13ee1718b8e874b 0x18542df82ff1315 0x12ec4a3889c8d73) (w 0x1bc1a780aa8e2f 0x7840e140ab82fa 0x1cda38fc2950e33 0x265a390c0fd0202)) (q (w 0x322391c1650676 0x48421e47258bf2 0xbcc190443d818e 0x85e10b88e68e4f) (w 0xbd2394c3690ac1 0x100450b47138e26 0x1e42397c62b0cda 0x25fc0eb4741859e)))) (q (q (q (w 0x1d9616187a08ea7 0x14dc01a86490271 0x18241a780e10a7a 0x1da60338110806b) (w 0x182429b8a6d0a79 0xd3c0c2853c8f63 0x1fc602b85608f93 0x112410e8a910e0d)) (q (w 0x17b4209421d884a 0x186c32883230bd2 0xfa4606866305c2 0x125c2488c3507be) (w 0xd6c022821d091e 0x1094267893910ca 0x129c32843e98cb2 0x274c57d813b0c5a))) (q (q (w 0xfa458786090f3a 0xfa616a802b000a 0xa3c03d88fb0585 0x6ea1f4c3e90827) (w 0xb0a383c8fb119a 0x1e143d082c3851e 0x4ea1f4c3e90fe7 0x1ec23fbc4af0986)) (q (w 0x6c00f80150666 0x1c4c50b872f0906 0x225445f83d70eda 0x182428f87ab0c2a) (w 0x16fc61c43d7961e 0x1eac3b687131412 0x209a1ebc3d7161e 0x23ea389c82f0ada))))) (q (q (q (q (w 0x16fc2ae472f80f6 0x97c20983d69003 0xf5e01583e90fe6 0xa2c28f8ba90e4d) (w 0x1e441458ac1161e 0xf5c0158b0f0c12 0x6d21f4c3d70e82 0x5ec10788cd0042)) (q (w 0x1cba15fc51f057e 0x104c1f44727851e 0x1eec145876487d3 0xf5e1eb83e90f0a) (w 0xf7c09a81250275 0x1ec461a80cb068e 0x123c24b84910afa 0x219410e80f7006a))) (q (q (w 0x133c49c824d1382 0x1eac33e84250f3a 0x97c58785210cf2 0x3d43b4871087d3) (w 0x133c43280e311b2 0x1e443e4828b0f3a 0x1eac33e851f07d2 0xfa658786090cf2)) (q (w 0xb4c167864b0079 0x18243d0851f07d2 0xf5c0158005161e 0xd3c0be8996859f) (w 0x35407e8b6285a7 0x1d1c0d9825c87d3 0x20bc267828f07d2 0x3dc0d684a084bb)))) (q (q (q (w 0x24e4432821d01ea 0x133c212824d172e 0x9742b68827035b 0x14212ec28f0ac6) (w 0x78c09580518202 0x19e433e845f035a 0x6cc5b143e9851e 0xb4c1f441b381aa)) (q (w 0x147c107860900f6 0x1d3a12ec67d04ba 0x19e422f81b300a2 0x1edc267807b051e) (w 0x1fec30482d30cfa 0x3543a241b384ba 0x19e433e81e300a2 0xb4c03d845f051e))) (q (q (w 0x1ffc28f820f0c12 0x1cb20d9c6790366 0xd6406b87470ada 0x1c1a12eca1104e6) (w 0x97412b82738042 0x183415f807b1176 0x1421f828f0366 0xb3c39383d70cf2)) (q (w 0x6b43dd41b38056 0xa3c03d883504b2 0x144e588291092 0xb540d941ad8e4e) (w 0x19f401582cf035a 0x1e8a0d6c3d70cf2 0x6ce0d687870586 0x20ac42984cf14fd))))))) (q (q (q (q (q (q (w 0x6b40d9867d0cf2 0xa3c03d8272835b 0x97620987a68367 0x9043a380d503c5) (w 0x117c54f80510156 0xa3c33e878b0cf2 0x1e9c41d807b0c12 0xac2b5856904ba)) (q (w 0x1582028c2d5035a 0x8fc048405b80b6 0x6b62b487a08157 0xac467852b1171) (w 0x20ec2b58834847f 0x22e439188ce84bb 0xb4c3908bcd04e7 0x15ac3e887d30c12))) (q (q (w 0x1e4c3d687d90ada 0x200215fc0510056 0xb0e30a81d70042 0xe4a167c3471279) (w 0xd663c987731126 0x1f42034c0690731 0xafc3ec856d06b2 0x1952028c0510056)) (q (w 0x189a15fc62d095e 0xbf413c4359831a 0xe4e0c6855e84f3 0xd821ccc4bb1139) (w 0x13c409d43618c5e 0x19441b0865287af 0xfa625d8361928e 0xf72026c5a90099)))) (q (q (q (w 0xd1c261841d0112 0x3844be44138b36 0x44c01c853c8943 0xe622b1c071069e) (w 0x39447a43998c12 0x18be30c8a888c4f 0x271a31dc63b10a9 0x18443e446538cf6)) (q (w 0xcbe197892c8e0f 0x2c92391c56b13f9 0xa341d3432b8656 0x1d0630c8ac4874f) (w 0x27aa3b2c0051845 0xa2412c476984aa 0x4a600b812884b3 0xe1a0b6c07302d9))) (q (q (w 0x18241b043879582 0xfa630483e886c3 0x30d23e4c4e51399 0x741f547f3865a) (w 0x148e2b8852287d7 0x87a400c5711311 0x15cc026421f8516 0x203e0c78942809b)) (q (w 0x1b3a04ac0070129 0x298c5f9410d821a 0x207e1978bd48d9f 0x15fa01dc0050075) (w 0xb6c46c432d865a 0x10b43b4457f8c1a 0xeb614783ac8ed3 0xc92068c0d501a1))))) (q (q (q (q (w 0x3541f54325851e 0x10f6092843c87d7 0x20de31684a70789 0xe2c2af83f90b91) (w 0xdc40cd805d013a 0x106c20b8014813b 0x13e42de8406909b 0x6860d085ba880f)) (q (w 0x101a2ddc125028d 0x7c5bb440786d2 0x19a2428c4dd0f2e 0xb1c1c3485385d2) (w 0x21566008956870f 0x19a20d6c1ad0f3d 0x133c49c894906b2 0x131c2a789a490bf))) (q (q (w 0x109411a87330b7e 0xc0c1488ba90eda 0x2c3c59387a10a3e 0x14401587ab0c56) (w 0x2d4409e89168a9f 0x12ec09a81390122 0x144209ec0e305b6 0x2542399c4a709be)) (q (w 0x1926304848f0c92 0x217c09ec13d0f39 0x1c1c5d4854f05d2 0x1e8428f82cf0522) (w 0x10945878b270c12 0x153e02883030056 0x872430c2e910bd 0x283c1b084c7091e)))) (q (q (q (w 0x1854587876d0d72 0x8760158b270f42 0xd40658c470f61 0x874324864b026a) (w 0x10944e080050b3a 0x1854304862b087a 0x2c3c59387a10a3e 0x10fc22f802b0f22)) (q (w 0x2acc0f982be806b 0xd429b8539007a 0x147c5ad8609059e 0xac5878b270f42) (w 0x1db435c8716806b 0x2c9c3d08b0f0c12 0xd43ce86770056 0xf62128860806b))) (q (q (w 0x3d42be80cb0229 0x93450289c10df6 0xd43d5800505d2 0x153c02884250f22) (w 0xd60158b0f0a42 0x269410ec3710669 0x1db42bf82350b7e 0x147c3838ba90a9e)) (q (w 0x2c9c3d087ab161e 0x1e8215fc02b006a 0xafc0158b27007a 0x2ea4383813d00a2) (w 0x1e8428f82cf006a 0xac5878b270c12 0x3d41ad895a806b 0x4f64658828807b)))))) (q (q (q (q (q (w 0x2d0215fc8610f6d 0x151423143618c76 0x9344e082d88a8b 0x18341c3454f85d2) (w 0x1e0c2b48784870f 0x7c00a83388aff 0x272c12e43398036 0x183601e838884bb)) (q (w 0x109411f89c10175 0xe2407b8bea8177 0x8fc4e0833b0afa 0x1fec12684251172) (w 0xac002803500f6 0x256c19d8bc8847f 0xa34096863b9172 0x4b601a807b047e))) (q (q (w 0x8fe3c5856d0f05 0x934324c72b0075 0x1fec06680cf0d73 0xac12e8543006a) (w 0x256a38bc12d0196 0x86c571835b03d2 0x7140e781990376 0x8fc38b828d070e)) (q (w 0x97403d812d0196 0x1eea096c0350056 0x20ba0e2c7c10ad6 0x9ca0e7c8290ad6) (w 0xa9a0f4c12d0c12 0xb243a782a784b6 0xb0c1ba843d05fa 0xafc3e2862b0c2a)))) (q (q (q (w 0x265c0ae817d03d2 0x10fc22f88b90676 0x83c0288609084a 0xb2609680350a3e) (w 0x6fe0df82ab1831 0xe442488343155d 0x2d040df82fd8e62 0x270408b86ff02b6)) (q (w 0x3340678861049a 0x4b429084250c6a 0xb242a18051000a 0x96c21d801e8593) (w 0xb3c5ad83750e9e 0x18ac30a82c305a6 0x10943b882bf0f8a 0x147c10780510c12))) (q (q (w 0x175215fc12d006a 0x16041cf8447076e 0x19443278c0d091e 0x188c15485af045a) (w 0x1a0c174854f10aa 0x20bc30483031066 0x2d0430d89c11056 0x144096852102b6)) (q (w 0xde435e4387884a 0x3d41c382c316b6 0x334067803b059e 0x1e04139824d022e) (w 0x147c10782bf0592 0x4b430480350a86 0x14645a0403b800a 0x5941c8853d0e62))))) (q (q (q (q (w 0x153c132833b0656 0x2b945508a35088e 0x9340df842510ba 0x33406786930a42) (w 0x133c18542738176 0x56c5a082fd05d2 0x1a2c37f86d104e6 0x3340678117037e)) (q (w 0x1f5c4e085210176 0x7140e78425049a 0xac31a80050076 0xee096860900a2) (w 0x32c01a85430d71 0x2ee0f480cf019a 0x107c3a78129003d 0xe341b8836901ea))) (q (q (w 0xcec03d81dd0c76 0x1492094c2d31172 0x32c5e1815b8202 0x2ec16982cf0252) (w 0x4b430480350a3e 0x1bf427d40bb8076 0xac41de86fb0686 0x1f84224857d0052)) (q (w 0x1f5c4e088b9119e 0x2812094c425049a 0x21645e181bf81ea 0x19242b58bc10196) (w 0x4a406580cd019e 0xac05d81c5049a 0xec0968521006a 0xb4201dc051000a)))) (q (q (q (w 0xec0968035051a 0x9ac0b5877a806b 0xe4584403b8d66 0x147c1a589270f62) (w 0x12ac25e813a80a3 0x4a604d814a8177 0x4b625384b71185 0x7a61908217064d)) (q (w 0x85e28f817d1301 0x120201dca350075 0x9ce269842b0c46 0x22ca127c24f04cd) (w 0x3743a742bf86b2 0xb2606e89948587 0x217a168ca8118a5 0x11a217ec4cf10d2))) (q (q (w 0xc2e07c8285008e 0xc9e5028af512ad 0x17cc2fd861b09b1 0xde61fb856486b3) (w 0xecc00d801f0665 0x7a1a8c35706a2 0x12f45434387824e 0x8b4600443b8956)) (q (w 0x28145cd895701f2 0x12062158464845b 0xc9e36f86d3064d 0x1a1c25ec6a501a5) (w 0x9413244d9800a 0x10b4617451989b2 0x364074874c8a4b 0x2be04b80ae8a9f)))))))) (q (q (q (q (q (q (w 0xa4431dc0e51785 0x1c42324cc2b0606 0x272327c737051e 0x364074864f021e) (w 0x6c0288836821f 0x19f428b8bc51206 0x182c327810f0522 0x14607480d90966)) (q (w 0x237c15484c70f7d 0x1d1439b87e10cfa 0x1e4c33e81e8821f 0x46403287e10552) (w 0x182c028810f0032 0x36406586490966 0x2f141a8405181d2 0xc439b867d07a6))) (q (q (w 0x10d458484b30226 0x44c0338b6b0866 0x1463248051021f 0x7a6028803511d1) (w 0xc418186b10e9d 0x10d40898115021e 0x1440f48b6b1612 0x14650287448063)) (q (w 0x14400a83f70ab5 0x131c1ad850f0792 0x3d4259846508ce 0x180421185f71612) (w 0x3945b58433086a 0xf241fb801a80a3 0xc40808050821f 0x5044ef832080a3)))) (q (q (q (w 0x1cdc33e88df049a 0x364074810b0202 0xde20a0c4b30196 0x9341428015031a) (w 0x237c28787210792 0x119423384c706b6 0x17dc58484b301ea 0x2dac21986010846)) (q (w 0x14601880510282 0x3f40808b490e9d 0xc601880510966 0x1f8413280250459) (w 0x14650280f7049a 0x14415483590ca1 0xba4341818d0982 0x142a1830312ae))) (q (q (w 0x146419882f0c16 0x4043ce828f181d 0x2d843ce41418a9e 0x5643ce41e98282) (w 0x5040f480fd0e9a 0xa3c15141e98f9e 0x5040f4879d045b 0xc43db80510f9e)) (q (w 0x1460e480908063 0x1f82048c6e51549 0x1cd20a0c24d0a32 0x3d45b68bc300d2) (w 0x19404e40698552 0xc9c10081d10c4e 0xfac034851f041e 0x20343cc82d1098e))))) (q (q (q (q (w 0xaac4ab80f50efa 0x50440384bb0562 0xba437d8a0501f2 0xd44088543102a) (w 0x1a601a80310f66 0x27601a877d0759 0x1e620a0c6091659 0x201c03487cb013a)) (q (w 0x114a034c0350062 0x27630584ab0866 0x181a0e4c0d90e8d 0x5840b183b30866) (w 0xa8e34f856083d3 0x114a075c0eb0cad 0x240c1d9801b0666 0x20dc2fe80e901b2))) (q (q (w 0x182c1e283d30a2e 0xddc2b240d98966 0x3620cec5c1033a 0xcda06cc4b3178a) (w 0x139c2a542d18766 0xd6617686e2864f 0x235a1bbc4f907ad 0x10d458a4379841a)) (q (w 0xeb65a484570226 0x115408080fd0665 0x3941e9cb49075a 0x39426083d287af) (w 0x1e0c255c60b07d7 0x152e2e186708a33 0x1304305876d07ad 0x159629284d887af)))) (q (q (q (w 0x13ea0cec19d0035 0xc3e189830f0466 0x29f4251cc030945 0x16a41ae82f68b83) (w 0x198c10885b68c93 0x119402287f28b6f 0x39422a464f88c6 0x107420c813a8ca3)) (q (w 0xd2c26086508caf 0x182c3c583ea8d07 0x1a7e0728b9287d7 0x12aa0e4c0e90391) (w 0x23a44d446b18ee6 0x1194211899e8d67 0xf5c03d811301ea 0xd2c1c646b981ca))) (q (q (w 0x1e2238bc07b0dff 0xb8c627472181ee 0x1cae440828505ce 0x15e62b885730af1) (w 0xa8e1ad84610545 0xb3a3b9c7590d61 0x1b6404a477b8c02 0x8bc39f87430d16)) (q (w 0x5ac2f0851b1382 0xef41e185c10a5e 0xf0c2e885190946 0x18d42bc83eb0946) (w 0x13342678005006a 0x14343b986b90992 0x8be286848f0d3e 0x128e3858a35061d)))))) (q (q (q (q (w 0x4bc25187870955 0x8bc00283eb081a 0x1dcc35c84c9099a 0xb8c40085d8845f) (w 0x1a4a251c30905ce 0x44c065803b1666 0x1bec5f680f501f2 0x146425189450506)) (q (w 0x15e4126800500f6 0x8bc281868307d6 0x1ae426484cd07ae 0x1dc4255403b8ee6) (w 0xd447489a9051a 0x12aa01dc03b07ae 0x133c01d822f8f1e 0x1c1436b403b8d72))) (q (q (w 0xd2c10e838887d7 0x87610b807b072a 0x128e3e9856b0fb1 0x14da28cc23f0955) (w 0x8722bcc3cd0792 0xbf210ecb6702ba 0x15a43e845c185d2 0x1dec05446838fa6)) (q (w 0xe241f9837b0036 0x182c03d8717013a 0x1ae612e837b8696 0xec35c821d0a31) (w 0x249a01dc45f07ae 0x1f4228cc15d02c6 0xf1235cc7d90ada 0x12cc305862b0cee)))) (q (q (q (w 0x1b5e2198978878b 0x13e1c6804f0705 0x153e08d8b190a9d 0x1ec01d87cf051e) (w 0x19f406c46d987ae 0x12aa06cc6d90d62 0x2fda358c03b0f02 0x1c8457346d988c2)) (q (w 0xb8c27d86df0d26 0x281407a863a8e0b 0x1b64475422f845e 0xe9c3e2463b945e) (w 0x18ea38bc2e90db3 0x1b641d387c10fda 0xf5c1e2822f0e2e 0x154a117c6b101b2))) (w 0x199433485db08c2 0x20fc2d382e917ee 0x1ac411783c51076 0x6cc25d01b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1243022085866012679),(2,67),(4,125908847091925),(5,17114521813),(6,1805979735667294212),(8,127008694263955),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,1040433780048076967),(21,6980034645),(24,76776124638478873618284631),(25,120958896783493),(26,16979255381),(27,508963938873499696),(29,139102515896407),(30,109411541114965),(36,135254628819094),(38,279808000370424893023302664236),(39,13960249479),(40,918837137985609860),(41,122058542735495),(42,9371945897976021762183),(45,9372054001961546399910),(52,9372085527155850346583),(62,1108007568822427798),(63,9408979023552627589310),(64,1324114369768120326),(72,277332120402588641210264829996),(73,125908377288852),(74,161635055099923),(78,139102919499972),(80,14430101639),(84,139102516822221),(85,505137873562217585139392815236),(87,936828446482432135),(88,936845491127328910),(91,76170776127303093832450181),(93,1139532216055480488),(94,12349235336),(97,959367885767114885),(99,12081062043),(104,14899970195),(108,9335088454569948930135),(117,9002970480806381134002),(121,25994340371182922812669956),(134,882807241924337746),(135,1076480171736342663),(139,15089828512195668254741),(147,1126021967399051411),(148,999912929481638033),(149,123155302629472),(150,9335065932723455115348),(151,62126769430560),(155,508960088569397265),(157,119860593524904),(158,1035953273654026336),(160,1139540463600836772),(169,32040223829836485148057604),(170,222108194734179),(171,218259904036963),(172,106114214690949),(173,98966181019700),(179,119989023840511190087385094),(182,1135033011521355909),(183,1315106069726666756),(184,4612194982366663966756),(195,810742502202318980),(196,10133946421),(197,32947139582506186584784942),(200,15089914069593136472110),(202,1324114368627269638),(203,274855635860936928313903366196),(206,74357461319995124302078087),(207,572025878461669447),(208,311994441502579288907440308268),(209,126455716831366),(211,554003234286264358),(212,69827377856572),(213,2150158270771006118244577152696359),(214,126459139391593),(215,17614238568164229386743457245607403566),(216,9408965512751395758175),(217,1040437629278322857),(223,83021651255349),(225,37480611406061045989883948),(226,126455917649972),(228,117107988676720),(229,572025877991931983),(231,126458870440032),(232,9335043388884110295188),(234,9335043388883439091857),(235,102266259734690),(238,13289160873),(241,477901681466855204862901256324),(244,75566940622994009411387555),(250,98967322140813),(251,130307430383781),(252,1148541065248735328),(254,130306893258900),(261,3355828239),(263,1139536614974136489),(266,88255274473445787856699396),(267,1040457422299537541),(268,83018967064646),(270,127008962683049),(271,106115020169378),(273,1252047979570151442),(276,9408852893623251181730),(278,106114214690951),(280,68725584339004),(282,1148517422460141730),(287,15302156393),(290,69825498669118),(295,32989308690452),(300,8449478080004202184840),(302,15436906601),(304,4685981958661636603942),(310,572025876515299376),(311,846777897163456660),(312,572025879736934465),(313,572007736318550042),(316,140200551743650),(318,57181517570055),(333,756665217786380336),(335,122060220252295),(336,9298023808193998979227),(337,74357461319927496484380722),(338,9003042556542427963556),(339,9224227824150619832467),(348,32038895677780574549164076),(350,1148557006153785506),(351,69820151979125755559075862),(352,105565197090964),(353,7859123705255805616180),(354,103915996954786),(355,1139514621721690274),(356,120960574783635),(357,572024227247915055),(359,1139544861513105613),(360,65894242622850078675615876),(361,1099005318040723589),(363,563000536661000252),(364,2028404388097684947838993942331398),(366,9408852908469007302810),(370,69826370871355),(377,106115691282594),(378,1148524020670759074),(379,495453140528439366),(380,9445881489759491457199),(382,1040401339421220926),(389,51682885386247),(391,14905478176593689411616),(394,572025879736934462),(395,101166411644981),(396,837766848812695697),(397,2535563671855448907461402672087084),(399,4686026999605779816518),(402,1153027620096778402),(403,1148557008704381135),(404,90719708946482),(405,3689691126247949647876),(406,1947346557761475254684861759275012),(407,32039670540121858879045636),(408,213861857525859),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124809201172684),(415,454899300049502253),(416,1459212463857246212),(417,1459221259950268420),(424,1031444175731146949),(428,14905541226988338266156),(432,123315082621602646903463989),(433,1468220762757849094),(434,1468229558850871302),(442,1148544913941799047),(443,140202699489448),(444,2251609936497372893390938084573223),(445,9335088455119772754089),(451,9224371956932157210771),(457,130857387474983),(458,15369674899),(459,563017030409134125),(460,1148557008570163388),(461,10067517573),(462,37783101313563761207640132),(463,15053020595190753755202),(465,923326993851793540),(466,4169450606599229415441),(468,932334193106534532),(470,9003002016997143920788),(471,986377388634980484),(472,3763487110841554223108),(473,119860593524899),(482,1148557008503054549),(483,14462814842529937571886),(487,1153061706366836926),(489,1098999269652971668),(490,12349259911),(491,16980287656),(493,9408979013656687059092),(500,9445872502354197463202),(501,2679079),(503,38387453479846891496267846),(504,68726724984891),(509,1153045213625245893),(510,134153372082354),(515,140203236384913),(519,563003284902903825),(521,139103590523025),(522,572024230469156911),(535,1751951388109856789),(541,9335047913926496256052),(542,619044377583625476291826188443),(544,1139531666433941652),(545,68726725238869),(554,120960574849172),(557,1031445275242807444),(558,1130537661654278292),(566,122060220711062),(569,17114521735),(574,4686022496006420889647),(576,51683154124822),(581,10067542151),(592,120958896709765),(593,126456722956352),(597,16980287650),(606,1747442836317552644),(620,378313914779222020),(637,1819512527936544812),(649,563000534983155748),(652,15369674915),(654,16913375373),(657,309519165997544756919495245870),(658,6308945939),(659,123709890871443),(669,129757741613220),(672,572024227046481959),(674,4095650118955552137298),(677,9445881505703953678511),(679,1008923426868494432),(683,468430992672677895),(687,130857387475110),(689,1099004218327613573),(690,3468379745205874638852),(695,4501505510174120886311),(698,138548599619708),(700,1099004218328096973),(701,69827176546369),(702,2028451434957260068077355105665030),(703,126459139350633),(714,33853944789819434383802372),(715,13429788193594314162220),(716,13429788191944442740780),(720,1035947774888738918),(721,138554371571884),(725,4169432579004298559535),(731,906210496653181138927253831743),(732,12349415574),(733,122060489080982),(736,1040401339421220929),(738,139654017630414),(739,131407076245678),(740,139654017433774),(753,1035945575193837702),(774,882788549220032597),(787,10000318548),(788,67623992074276),(791,130857387729111),(795,37782953708079925550268453),(796,77078245480481431733387414),(803,612541232543621205),(804,4169432591651232735311),(806,129757741392005),(807,262474119405294048980687765580),(808,14765695172),(809,1148555360443572417),(811,119860794556561),(813,3136216737647807332357),(824,1153061708313116862),(825,135805055565988),(833,1035953271506542656),(835,1751936540138848260),(836,122058542596243),(837,1769950938648330244),(838,1787965337157812228),(839,454910295165779973),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(843,1842008532686258180),(844,13960249513),(846,4612140935321771057205),(847,15369732309),(848,1010191112170141293344006373442),(849,468430992873914404),(851,3252501),(852,9445881505701604638870),(853,3318037),(854,1482921),(856,139103255044183),(857,101166411841588),(858,311992928795602618697516417046),(859,3350807),(860,125357211328576),(861,3318043),(862,140202632241302),(863,7231862348606625349765),(864,9445602261634255274146),(866,3350817),(868,3252517),(869,1153061707238989974),(871,18777455061154226417482989511427604516),(873,3252519),(874,3285287),(875,140202498285781),(877,1769972931565568044),(878,14352044320389790793794),(879,1783483730447679532),(880,14499618272979467206722),(881,1819512527466643500),(882,1842030525603495980),(884,2150190453584585906418744278794244),(885,8523287566048020906046),(886,3350845),(890,179776997064803),(891,21103746035596512793178755023663218732),(892,3252549),(893,5838979091),(894,3318085),(895,125908377272456),(897,3252551),(898,144296839149656702550584550842952958754820),(899,125909249466501),(900,14794766178158820032578),(901,14942340130748496445506),(902,119688268305299409180672066),(903,14757800630218742456338),(904,92368775725188),(905,125359358812256),(906,4169459613798484017169),(908,37480611406061045989883941),(909,68726725025851),(911,37480611406062145702838309),(912,1787976885251268612),(913,572019282331623472),(914,9113637413006729183379),(915,12953395363),(916,1108012517094449318),(917,262474118335216239175805353990),(918,1026900988382969956),(919,12349415587),(920,15053110685878018850874),(921,140754468741339),(922,954843394345042004),(923,864771401797632064),(924,1643872141999194156),(925,2271899776764091374508365482336317),(928,8523395679381877997718),(930,1143994578694602878),(931,80273342496880),(932,963850593599782998),(933,1035908187637710950),(934,1008886589873487968),(935,810728206269186100),(936,37783101318059662709923844),(937,75564874335436931207626914),(940,140204712829121),(941,69218862368687170989236274),(945,9408978994412817555618),(946,234199826416320516),(948,47830500802579),(949,60480052568102),(951,122407539720160235898421252),(954,563003285440184388),(955,9335065928322052685958),(971,1148541615004549255),(978,1148544913942036646),(996,1040455223410622626),(1003,7181320242),(1008,4026966036),(1010,959367887847833764),(1012,117109263868038),(1013,97311141642300),(1014,1035926878865449012),(1015,14899929286),(1016,9076838540037124710535),(1017,32040297760945562395926534),(1018,508966138500735047),(1019,139103053660328),(1021,125356406022196),(1023,139653278580841),(1024,279807395833728110513388732462),(1025,138546787459173),(1031,57181517258799),(1039,20771337617170997999964174930765987844),(1046,7305658333200229924999),(1052,69825297096763),(1057,262474119626695511910847709250),(1062,123709689569413),(1064,77077323039681759478710324),(1065,69826371108929),(1070,463924093772251215),(1073,69827377741886),(1074,51682885672982),(1075,68726255427661),(1077,108313439240333),(1079,1148536116574019782),(1080,131401304367238),(1081,572024230469492798),(1082,1153061708313116883),(1083,8254898198),(1085,1013432525396541492),(1086,51682885394454),(1087,138553766936681),(1088,4161183766),(1090,1148539965200285846),(1091,17114521810),(1092,103366240919692),(1093,116558367064148),(1094,123709488226454),(1095,1098996520873787525),(1096,21104030009139818081447655068085469228),(1099,51682885287958),(1100,12950091770787864870978),(1101,1148524018187550862),(1104,1148541614937571521),(1105,140202833838273),(1106,139102651064525),(1107,508967237945262128),(1108,262472305979671137239970709570),(1109,1108012517094514854),(1110,127008023134358),(1111,69827377872990),(1112,135255031472338),(1113,572017632124526614),(1114,968383332164452484),(1115,117111948681414),(1116,47834460618772),(1118,69827377872958),(1120,572010485164728400),(1121,981901280825409620),(1122,69827176415297),(1123,69827377741889),(1126,869296994543542434),(1127,3557064724),(1128,120960574922900),(1130,12415664180),(1131,262470492037476332793191841836),(1134,1153061705292906672),(1135,1139534415682830529),(1138,68726725247027),(1140,9999908916),(1141,572019281996005438),(1143,13758939272),(1144,8523395679379461947524),(1145,15101255815),(1148,945853788350218387),(1150,125909182636167),(1151,869298094323564692),(1152,123709488152726),(1154,123314603042287727034376258),(1155,1139534415481462938),(1157,1139536614974398628),(1158,990904630581239956),(1159,12349513864),(1160,10134519894),(1161,563009333223759925),(1162,14295867540),(1163,10067542161),(1165,69827377725500),(1166,9933226119),(1167,69823350849574),(1168,12349145221),(1170,123709823836367),(1171,125909249728676),(1172,2271904730338006202848682145497134),(1173,9408979023553500029150),(1175,8449455565305607004329),(1176,9298258017367942070468),(1177,4026966052),(1179,37783101313563761207377956),(1181,16980336855),(1184,76473634987712128721838227),(1186,4161183782),(1187,139100905914530),(1188,69825297104934),(1189,32040297805993102333558828),(1190,9371945894126522908814),(1191,12012994598),(1194,69827377856604),(1195,69823350874150),(1196,76473634987712128990462130),(1197,47834460635158),(1198,51682885673030),(1199,1148555905367113890),(1200,563017031214440493),(1201,38388007008284184993579068),(1202,1153027619828400290),(1203,1026919679476473908),(1205,114362498449541),(1206,563017029805252677),(1208,67623992074260),(1209,563009333223923732),(1212,140202498285778),(1213,140202498285783),(1215,1126004373065261234),(1216,1031448573777313925),(1217,69825297104947),(1218,869299194036617277),(1219,9408965512754617868478),(1222,572010484829167686),(1223,3557081110),(1224,125358553505876),(1225,47833453846550),(1227,1099005318040944804),(1228,1144031964371361887),(1229,114358941237381),(1230,101165002981399),(1231,16980287698),(1232,81919790981202),(1233,563017031214735452),(1235,563017031214342189),(1236,12349415572),(1237,123709823836368),(1238,495453140528291910),(1239,4058752127208035762198),(1240,314470321470415540720478142508),(1242,572024230469492830),(1243,990895283725566097),(1245,9076811512392852299974),(1246,127008694296791),(1247,980482667179423296885994389537),(1248,47834259169287),(1250,106115557081250),(1256,140752589652173),(1257,140754468741325),(1258,1507461),(1259,563017031214735420),(1260,12349259909),(1261,117111142907997),(1264,120958897053844),(1265,1035944471051493460),(1266,1035945576267300947),(1267,1108012517093875847),(1270,1022418282630906004),(1271,8781690634858913120422),(1272,1148548762367180966),(1273,1148541614467629206),(1274,127008761372838),(1275,14610298723676822290476),(1276,572024229798355023),(1277,127007552766087),(1280,125908847075538),(1282,69823350874134),(1283,633902378396380561943999946914),(1285,9445881518899099295766),(1286,15053034108739421585474),(1287,77380661402821424854696098),(1289,4612172464368527310884),(1290,563000534983155732),(1292,4169459613798752714829),(1293,1130538760830238870),(1294,127008023158934),(1296,14429888659),(1297,307042076661112988414421516332),(1299,138554371571901),(1300,53332421550148),(1301,140204712845505),(1302,123709488275664),(1303,572019281996062790),(1304,140202162667727),(1305,59380540940324),(1306,14905446628856040955950),(1307,8523227183),(1309,508960089911697440),(1311,14899929223),(1312,563012082607079492),(1314,16912310332),(1315,572025879736918076),(1318,17614096554156082120664081284723015724),(1319,38085074315869460290191404),(1320,8389484636),(1321,120960709206197),(1322,314468809833471633322033012780),(1323,118211393142934),(1324,68725651243067),(1325,69827176046639),(1327,69825296998447),(1328,307042983687519092713074475052),(1331,3288719382),(1332,549495786166698034),(1333,68725651152941),(1335,68725181653069),(1336,68725651284027),(1337,468430992672219143),(1338,631425591586592153365460287678),(1339,262473817100029646078455365636),(1340,3837386691975785865248),(1341,486445941273698372),(1343,8523702366),(1344,69825297129531),(1345,8043748802220791185540),(1347,981897982156111924),(1349,468430992873545735),(1350,563017030409003053),(1351,4612172464368527114300),(1352,15089819494550180372486),(1353,1026937276561793160),(1354,563003285440069692),(1355,118207567093831),(1356,123709689569415),(1358,69826370846779),(1360,123314344747336099095494722),(1361,2271899778577775274351287710793772),(1363,139104060448961),(1364,981902380337037398),(1365,9408947493957323702462),(1366,21103644601263457654040081686669410348),(1367,50583642480708),(1368,38388006931716396070641746),(1370,122408425186410819356295234),(1371,119688342092277903713206338),(1373,4612194982366664065072),(1374,68726725271643),(1375,1010196855158174857030877593632),(1377,9261364504478491115668),(1381,119860593524848),(1382,118211795656837),(1383,127008492937366),(1384,1026937276561686660),(1385,9076838540037124849798),(1386,13960265861),(1387,1026937277233332422),(1388,77380661420849021262217422),(1390,792713258406576263),(1392,9408965512754617835710),(1394,56629211316271),(1395,56628204453895),(1396,807170154911494033511581073447),(1397,68726724976693),(1399,140202431144134),(1400,32040223973969267557703684),(1401,563017030878896181),(1403,549493036447842323),(1404,140752589668559),(1405,17181712591),(1406,8191282194922742087814),(1407,8302021206160155213958),(1408,92368775749764),(1410,12349513861),(1411,11275526276),(1412,1139534415078654100),(1413,37783101295547711215902773),(1415,15302197353),(1417,4169450606599229276177),(1418,950348591616041092),(1420,12349145223),(1422,14429511775),(1424,12349243527),(1427,11275149415),(1428,15436415081),(1429,11275509894),(1430,1099008066954502308),(1431,9224385468831423414426),(1432,32040223973969267557703701),(1433,454892702778163205),(1434,508966138433806372),(1436,15503909011),(1437,1098999269653364869),(1439,170161456337575601869779096912309474443270),(1440,67076786634805),(1444,14765695109),(1445,16980304085),(1447,129757741613093),(1448,123709958094993),(1450,15101296847),(1451,4094124070),(1452,959359089606967428),(1453,140203236540623),(1454,122601385640006),(1456,106114214707348),(1457,101166412382356),(1458,15053110685878018891834),(1459,127008962683044),(1460,129757741752484),(1461,1139534415078768788),(1464,1098995421161300116),(1466,123709957996637),(1468,563000534513369133),(1469,1108007568553951367),(1470,122060220784775),(1471,76775866384068991396659335),(1474,572025878663061569),(1475,81917643235378),(1476,123709958095053),(1481,125908847075476),(1482,1135012671898681519),(1483,47834259144711),(1484,1098999269652856979),(1485,69823350931504),(1486,123708817047688),(1489,81919790997589),(1491,9002961468658854166676),(1493,9335178535359059173437),(1494,626473226744648405331644784657),(1495,631423777755100336306609701014),(1496,572025879535558743),(1497,563003285574426644),(1498,1153061705292939448),(1499,12953395348),(1500,1108012517094137991),(1501,9003042556543770403012),(1504,17114833121),(1505,11342626964),(1506,140752589652175),(1512,2150158270771006118243477641109550),(1515,5838782483),(1516,563017029469773901),(1520,118209849499795),(1521,896305396356022406),(1523,123155436830816),(1524,3210030734989714432004),(1526,508963937866604583),(1528,122060220211335),(1530,69826371084375),(1531,69826370846742),(1534,2576128491667288936085707345477676),(1536,30830043577577798159613956),(1539,1747451633954234372),(1541,13429788193594314104876),(1544,1008926177124515936),(1548,247607957346947703477347958790),(1549,1062975419295572101),(1550,2576175536713549185944262510354485),(1551,4686022496006420889679),(1552,1040455773166313607),(1554,119687567288493311217205314),(1555,121501739794500),(1558,1153045214564884688),(1560,563003285440184340),(1563,14295695493),(1566,572025879736934494),(1567,68723436593172),(1568,4169459613797343174701),(1569,122059146903687),(1570,508967238012370989),(1571,108307734503444),(1572,9335178535360133824705),(1575,32040297616812779986280454),(1576,4612235519711716900941),(1578,38387564232378275183771710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570471 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c06c845f06f5 0x26bc13f855881b3 0x3643c284aa845f 0x17e43018ad281b3) (w 0xec1e2803086f7 0x2ee2018c6b101b2 0x9da01dc6010bee 0xb1a0fbc65503ee)) (q (w 0xd140fb8777033a 0x17f430286010866 0x182c5b58b090bee 0x364078876d0966) (w 0x7a20cec6b10062 0xd143bb815f0e52 0x17dc2fe86010076 0x3c43058b6b1612))) (q (q (w 0x1ac406c8031033a 0x6760308adc8063 0xf5a0f4c0b509b1 0xc601880d9043a) (w 0x199a06cc2e90f55 0x9920fbc62505da 0x1b440b586db0556 0x3e419f81951802)) (q (w 0x9344a286fb0506 0xb1e24484c4832b 0x30a1d3c4e308d5 0x126432140c380e2) (w 0x1ef457987d487af 0x180e2f7846a8957 0x143a31dc58115e5 0x25fa32ac4df094a)))) (q (q (q (w 0x24c2358c5f30bf2 0x144236cc5e90bea 0x8dc2ec4717894e 0x1cfe2b588108e53) (w 0x1ed23b9c6170ca5 0x1e623bbc7b3006a 0xd439a477b8062 0xd9c23547898062)) (q (w 0x1ec601a879a8f1f 0x2be23c7c4e10f1d 0x274c09d87bf89c2 0x1ec63d88798906f) (w 0x20fe55480351185 0x24aa42ac60108d5 0x136c38b485f8c2e 0x180e2f4860290c3))) (q (q (w 0x77433e8861106d 0x7c1d983331506 0x21844e980150036 0xe9a41bc67d0f7e) (w 0x17cc50d43a78c2e 0x13442d6866890c3 0x1b5e25686d690d3 0x21b62c585831831)) (q (w 0x1fe30b84e300fd 0x21e61a884b108a5 0x11aa441c493073d 0x11aa449c5f90c0a) (w 0x2c3a44ac335066e 0xac3e6489d868e 0x1b9439e8598913f 0x22ee2068a188b33))))) (q (q (q (q (w 0x14ea45fc9c50641 0x99c0b285df0c76 0x201a31dc2b304d6 0x992464c0350062) (w 0x58c2b048cb8566 0x1dfc30c836d02be 0x13cc2768a8691a7 0x1ed4018877691b3)) (q (w 0x58c0af89ee8eef 0x2386488811891b7 0x1c42471c2b30619 0x239e00c8013003a) (w 0x1dc4474861304ed 0x5740b082a90566 0x6400e80130e6a 0x23d6005874491db))) (q (q (w 0x1c4226bc89909ad 0x138c42f4899851a 0x3d41748bf690bf 0x102434c876c91ef) (w 0x160c54785d10676 0x23b45b3872d0e8e 0x74469802b0e6a 0x1a660ae80190026)) (q (w 0x7439a8b67047d 0x1a640ae80190026 0x8ac471874e847f 0x1ec39781b7051a) (w 0x64009801d0eda 0x245a34cc15f02ba 0x93413380f50196 0x9243a784670566)))) (q (q (q (w 0x15840db828d06b6 0x1db430a807b0e5e 0x109434c82e90e8a 0x5740e388d3047e) (w 0x1cdc0e6816302be 0x1e1400c8013003a 0x1e244fa8748838f 0x57c2d281c70f1a)) (q (w 0x64009801d02c6 0xdb446d41c78f0a 0x8ac136874e847f 0x1ec39781b7051a) (w 0x1e243c6815f02ba 0x1c44009801d0032 0x7400c823f0efe 0x191211fc7850026))) (q (q (w 0x1d12124c455091e 0x1e140e3823f13e2 0x7439b816302be 0x1f920e3c0190026) (w 0x5860ae81611132 0x117c2f1807b0e21 0x7400c81c70a86 0x160c3a3423f8026)) (q (w 0x15fc11f833b14f6 0x1e243c681c70a86 0x58c0ae89270e5a 0x8fe00c8013003a) (w 0xac136c56b0e8d 0x740e3823f0efa 0x92211fc0190026 0x1c22124c33b0a5a)))))) (q (q (q (q (q (w 0x2e4387800d0aae 0x1e1c3bc863708f6 0x246c47a400d8a36 0x924547858f001a) (w 0x1cd4126893302d6 0x4c3a4856911da 0x1f840658019003a 0x2d2c3c6400d91da)) (q (w 0x1cd439b81c7001a 0x6400e80130e92 0x344938782801b 0x7439a816302ba) (w 0x1dc2006c0190026 0x7439a800d02c2 0x1cba006c0190026 0x5863b8876d051a))) (q (q (w 0x58e27684f30765 0xd0a23dc4b91711 0x1bf4372873114d2 0xaac15880290922) (w 0x112c2248a350566 0x1e044678ae50fc2 0x108c5e180cb08f6 0xed41268787110a)) (q (w 0x33c07945578cb2 0x71a079c24d019a 0x40c473800d0aae 0x5840e9830109ee) (w 0x1cdc11f8749039a 0x74e00c8013003a 0x64009801d04d9 0x154c1f388d684db)))) (q (q (q (w 0x169c47585db0c46 0x1e1c3bc82e910e6 0x185c3158ae08aaf 0x1e2c2e385570e8a) (w 0xacc15582b10f1a 0xe842a181cd0fc2 0x9341368ae5076a 0x73600e80190026)) (q (w 0x239c00989111785 0x5840e981cd0196 0x1cdc0e3823f0e92 0x73600c8013003a) (w 0x185c1ff8405175d 0x74c03e83b283a7 0x58e30b81630296 0x2e6c17087451222))) (q (q (w 0x740098749061a 0x74c0a5426d8032 0xba40b1874483a7 0x64009801d05c2) (w 0x1db403d81b682c7 0x9b4115815f02ba 0x7439b823f039a 0xeca0aec0190026)) (q (w 0x12ec492815f9276 0x59e066816684db 0x574159815f0f19 0x8fc3a481cd02c2) (w 0x64009801d0e6e 0xc53b821482bf 0x25140c9822301e6 0x1b7c3648a350d2a))))) (q (q (q (q (w 0x1e1c37287791542 0x934572815f07be 0x1e341368781038e 0x57415582b10566) (w 0x343a481cd02c2 0x4c00e8737047e 0x24440b1400d8032 0x8fc3a481cd001a)) (q (w 0x64009801d0e6e 0x5762148448801b 0xffc0a2415f819a 0x320a2c46d15fa) (w 0x4c00e87110e4e 0x12c44e8400d8032 0x19ec27185148027 0x761768a9c8033))) (q (q (w 0x11520b0cae90aa9 0x12942884163896a 0x7362228644838f 0x8fe30e82e912c5) (w 0x1d12136c1031201 0x11d21d9c61705d2 0x18fa1ffc91109ee 0xcd41ff45578b12)) (q (w 0x3430b845f066e 0xcd4081847087ff 0x1d2a2bfc00d066e 0x131c2bf861911d6) (w 0x11b22bfc3ff0e8a 0x21cc2ef828301ea 0x1d142bf800d066a 0x225430c874b07fe)))) (q (q (q (w 0x11c21ffc00d0afe 0xcd41ff83b31222 0xece22f800d066e 0xefc0b085e1088d) (w 0xcd4199838887ff 0x156c11085c88aff 0x21c098455b8ac2 0x1a6606589da8b8f)) (q (w 0x269c15b81690c51 0xcd419981dc8e13 0x2dea0eec711001a 0x136c5bd433589c2) (w 0x1c9e2ee84668e1f 0x24c238bc6770e2d 0x772396c3831776 0x2a6400f872f802a))) (q (q (w 0x18c05747358836 0x1cde24c885a815f 0x126c2864747806a 0x1de62ef89d68e97) (w 0x523bec7f115a5 0x26ea3c1c4bf095a 0x17221b9c61906e6 0x77c1894227844e)) (q (w 0x934465478583ce 0x4cc15081388f0f 0xe601c81588543 0x1f235ac6b50505) (w 0x3940b1478989b6 0x1e2e25a850e82c7 0x184c21a80df08ad 0x1264537850c81bf))))))) (q (q (q (q (q (q (w 0x1fc607f84708fcb 0x21ce54183670029 0x22ac3a789410041 0xb4c6108619041e) (w 0x1e440e286090a3e 0xf2c54340218ff6 0x44a107c48307ea 0x1ec3c842d381c2)) (q (w 0x2adc31189b48907 0x1c0e38087030dc2 0x23c408481071129 0x19a42808310912b) (w 0x232e5f883369133 0x19c46dc0d503b9 0x239e08c89d9022a 0xd6c1b68a2f0f75))) (q (q (w 0xbe617c86c091db 0x2a1a360c70302c1 0x221243cc60f10f2 0xe0422a488591b2) (w 0x1ddc10787ee91e3 0x12bc54348f587e6 0x1d9247ac3cb11ea 0x118c4328027008a)) (q (w 0x40c45681c491f7 0x123c20488c10f6a 0xf2c26284850f6e 0xdb40e2490191ea) (w 0x23d41e584c515de 0x1432481c9010f8a 0x27141534909829a 0x6640d982f503ba)))) (q (q (q (w 0x6f40dd817702fa 0xdd403c8247051e 0x4c4513853a8367 0x21c0bb80cb0676) (w 0x8945078449088e 0x6cc3428a750cd6 0x1e440e287fb0c2a 0x240c3da84250842)) (q (w 0x121c24489010f8a 0x123c3b884c50756 0x1ecc47a83cb041e 0x105c2548a868367) (w 0x2a1a0d9c1b30796 0x2a1a153c417137a 0x147c49842f5882e 0xdd63fd834b0c1e))) (q (q (w 0x23d41e581b3038a 0x160429b89668367 0x1f142f485f512aa 0x1214081888500fa) (w 0x123c3b8887306fa 0x23d43e183cb041e 0x21ba242c20f0fde 0x23544ea448790ea)) (q (w 0xfe417d814b02b6 0xf2c10784ad150e 0x12143da802b0f66 0x2a1a107c7ad0366) (w 0x24243ab86d70832 0xac3d983cb0812 0x123c0d984850f6a 0x12d43db420f841e))))) (q (q (q (q (w 0xac3d9820f07f3 0x83e0d984850f6a 0x83c3e288c107f1 0x12143da802b0f66) (w 0x6ce24784090366 0x83e1fb83f3090d 0xfe620f87290ead 0x1ce2242c5a718a9)) (q (w 0x121e53085970b6a 0x121c43485af1001 0x121e297853303ca 0x1dda297ca7315cd) (w 0x13d454345339276 0x41c3a7459789de 0x8601087768b6b 0x19ae2d2862f0fd9))) (q (q (w 0x21cc3bb85970fdd 0x1ce63bb87710e53 0x166c16785fb1891 0x14cc39c459b8c12) (w 0x12bc299c7ad0b36 0x18c08381dc8b37 0x1ddc1c58ad508da 0x1ddc261872880c7)) (q (w 0x2cc422447298ee2 0x166c3944739888e 0x40c48b45338a66 0x104c439846c8b37) (w 0x1d5c27b893b0206 0x18ac3048771175a 0x19ac3e2885f0f6e 0x14cc01087770b4a)))) (q (q (q (w 0x28c421d47298f82 0x263bb84310012 0x1d5c2578413150d 0x14cc3158609175a) (w 0x1ddc51880210f82 0x18e20c80628877 0x232a3f7c4130ead 0x2364439838500da)) (q (w 0x10e4223833b0fde 0x6cc257843b0846 0x1ecc3bb8771091e 0x18ac3048bad0eae) (w 0x843e085330012 0x1dc44bd88728013 0x2a1a004c7770012 0x23640048aef00c6))) (q (q (w 0x18245d687570eee 0x843e085330c56 0x18245d687570826 0x843e085330c56) (w 0x19dc11283e88013 0x243db885f00fe 0x1582004c7770ee2 0x18641b6851f0442)) (q (w 0x11b2031c5c50b92 0xba4242406d91ee 0x1b41ad836d0f76 0x243e28853098e) (w 0x1ddc3e085330e52 0x1b43bb40098042 0x1ee43bb88ed098e 0x2522004c8530012)))))) (q (q (q (q (q (w 0x1fb41b685a50726 0x8617487770012 0x1ddc0048acf0fd9 0xa1a010c021098e) (w 0xba401080f50726 0x243f6836d0b4a 0x40c3bb40098eee 0x1b60388b148043)) (q (w 0x11b421c836f17c6 0x1ddc30b877108de 0x8600487c50042 0x8400484f70f89) (w 0x23542dc40098eee 0x243bb81030f22 0x28fc2da40098f82 0x16dc333402188da))) (q (q (w 0x18fc0cb88ae80ff 0x1874431891b052a 0xa3c0ad85b8832f 0x6cc2884225801e) (w 0x132439c43938a2a 0x12fc22943e9884a 0x11b42f48597068a 0x424218836f08e2)) (q (w 0x11c633d83928877 0x44a28ac0090f85 0x120c21f853391d2 0x186423744838206) (w 0x10ec07782c28b6f 0x171625f859681df 0x16d22e4c4b1150d 0x23442cb41098212)))) (q (q (q (w 0x122439245978b8a 0x84084887308de 0x1dc421d834d0e9e 0x422010c5970862) (w 0x115c2f4846f069a 0x862cb84310042 0xde20cbc8c7032d 0x22f4141828704a6)) (q (w 0x13440cb84cb14aa 0x3d40f3858f032e 0x1f0c3dc891b12aa 0x182c307848f08de) (w 0x8422c84550bd2 0x10c43de87af0f6e 0xeba010c4b50b2e 0x21cc1a6848d0182))) (q (q (w 0x180c2378b7b0862 0x115c22a85e90bd6 0x165c21887710042 0x11541a981088043) (w 0x2dc42cb85e908de 0x8425f84310042 0x5d401f402181de 0x25c04c874f03ae)) (q (w 0xc6405980ad0792 0x2243b881330246 0x5d63188ad881df 0x4620cbc4a50b91) (w 0x107405743198206 0xd4c04283dc86f3 0x14e40fd8276810b 0x25620c0c6110302))))) (q (q (q (q (w 0x3b401f4353886e 0x1e6c015879887bb 0x1ecc01587b48877 0xfb423c89288b2f) (w 0x199c33282070b9e 0xf0c31a8a45061a 0xacc48d861d15e6 0x1294258813a840f)) (q (w 0x62e14a818a8b6b 0xfae1b283eb0101 0x1ee43e08a410f85 0xa0c04082848b8b) (w 0x172621c874e8103 0xad418681df0c81 0x218c10888ae856b 0x4b6259812c8b9f))) (q (q (w 0x1c5a0fcc4eb03f1 0x1824167464189ba 0x3ae30980ea859f 0x1fc2387c4370e1d) (w 0x13cc10747178872 0x74e27c81d2841f 0x22522ccc5710b31 0x106c15347258c32)) (q (w 0x62e2b8818a854f 0x2421f5c04707d5 0x3435440918ae6 0x3ce00280f28d53) (w 0xe22394c07b0715 0x32c0ee8059188e 0x46405e811b01c2 0x77239cc07b051e)))) (q (q (q (w 0x2d7428747ef8202 0x149c01e811306fe 0xda41b881dd01aa 0xac2128b2906b6) (w 0x17dc47c403d8e72 0x35407e837b15a6 0x2ca4587851f002e 0x32c48e437b8056)) (q (w 0x19c1c4833b1172 0x1ce401e837b03ba 0xd3c3068112807b 0x2c3c01e807101c2) (w 0x211a01ec02b0e72 0x311c31d437b8ad6 0x1a9c00380008c1b 0x127424a870d0fe6))) (q (q (w 0xf9c396833b088e 0xd44ad886506b6 0x309a000c005084a 0x18ee3b280d1004e) (w 0x1eaa386c3bf0655 0x18ec26384eb118e 0x3d407c848b03ba 0x1e8c21280cb0002)) (q (w 0x1e4c01a87a9164e 0x147c3838611007a 0xac5948b0f0f22 0xd6c263895c8003) (w 0xcec498872d08f6 0x1e4430880011172 0x2c3c594851f006a 0x16045a740018056)))))))) (q (q (q (q (q (q (q (w 0xcec22289130a26 0x7cc09c44458566 0xa820fac1f50542 0xa820fec51d03fa) (w 0x1df4089448b90d6 0x7721c0c38106fa 0x2d6c3cb84dd003e 0xe0428b850f0d02)) (q (w 0x14e444e834f0bd2 0x123c0fa81fd0a76 0x18340658445088e 0x147c3c9800104be) (w 0x10945878b290f52 0x601a803d0056 0x7d62f583870fdd 0x33406789c10659))) (q (q (w 0xac25181c5065b 0x2cb21c0c865084a 0x7d60b6817703ea 0x7d435c832d0ff5) (w 0x107c0fe848b0702 0x23bc2478479082e 0x131c45c84470e52 0x256c432833b06b6)) (q (w 0x26a45e180f5021a 0xf4015842509fa 0x4356807b006a 0xcb61bd885683eb) (w 0x128c0e2825d0c1a 0x77419d838906e2 0x32c06a80e11172 0xf401586ad03ea)))) (q (q (q (w 0x6000807b006a 0x2cc201ec33b0219 0x7d6223844914a2 0x2aba1bdc5710955) (w 0x125411884430e76 0x22ba1c0c4250722 0x14a455744ab8a8a 0xac24a84430702)) (q (w 0x494090872e8703 0x47608e827289bb 0x9ce3eb88430bcd 0x93408b8c1d04cd) (w 0x24ca08bc4250396 0x147615b81a903ca 0x1c74291849f12a9 0x22a44aa449f8dba))) (q (q (w 0x4e40f9803e8a8b 0xfe1e583c90542 0x7ce3e580010f99 0xa0a306c61d1345) (w 0x22aa14bc297052a 0xb1a31dc6190a3e 0x4e4098834d0692 0x3b6076808307ba)) (q (w 0x2f12163c08906f1 0x3745cc43498d02 0xd4018880a87bb 0x1ae620b85a08d5b) (w 0x1394356c6ad1035 0x24ec35c850e8dbb 0x168235cc6ad0976 0x1ab435c84e109b6))))) (q (q (q (q (w 0x1ae436e847a8d73 0x67e1f3819e8d73 0x22ba2abc3bd0aad 0xc4a1f2c3e507c6) (w 0x162452646dd8566 0x190c31f829703ce 0x1c763bd87a88e0f 0x71a394c4f10b75)) (q (w 0x1c416941c789be 0x1cb606a813480e3 0xe0e1c183d115ad 0x2cba1e8c47b10e5) (w 0x12945004739824a 0xa745b2473b8866 0x44c03a87a88ecb 0x2194065899c8ef7))) (q (q (w 0x1f0c19282a90fc2 0x133c3c6828f04b2 0x21fc000883110b6 0xc9601587a900f6) (w 0xcb419285c10fb5 0x216c01580011062 0x2f5a192c0010cfe 0x27040dc857d031a)) (q (w 0x15b4467807b02ca 0xac21287fd10ae 0x38c3e1478d849a 0x14923c6c0cb0f1a) (w 0x1b2424b8687184a 0xa410a84490d8e 0x22e412689c10a56 0xa343ed87c3119e)))) (q (q (q (w 0x213c065878d051e 0x441884250ffa 0x14ac2be478d8056 0xac21288cf1172) (w 0x1dec3b3457d849a 0x5bc0ed8313029a 0x1ff434386c70fb6 0x1e923b3c7c304c6)) (q (w 0x2b944a28847031a 0x24cc1588a3509f6 0x1a4c401883d0ece 0xd6c07a857d019e) (w 0x213c23188650a4a 0x1e34192802b0ffa 0x441884251382 0x1f0c126828f0fb6))) (q (q (w 0x2b940aa457d851a 0x1b7c223833d1682 0x1a4c550839f0e62 0x2a4415582b10d1a) (w 0x233c49980cd019e 0x55612687fd109e 0x1124223803d0ecd 0x1ff442786971542)) (q (w 0x133426481550f1a 0xa343e189c10afa 0xc9432c828f0fb6 0xf621280011062) (w 0x1a3606780291171 0x1bec4ad854907d5 0x3de01580f717ae 0xf434b852b0d41)))))) (q (q (q (q (q (w 0x13240aa868d01ee 0x1f0c4e0857d099a 0x213c147828d0fb6 0x441884250ffa) (w 0xf619286590056 0x2d8a07bc87f0055 0x15d201ec03d0f1a 0x1e3407b803d02da)) (q (w 0x3de0be81bc807b 0x1c1201ec03d0f51 0x1df423a415595ca 0xc9621b861909de) (w 0x2e9a295c5eb1585 0x4141ea45758bde 0xdae1b5838a87ab 0x23822bec56914f5))) (q (q (w 0x1d2403387cd0516 0x88a06bc0d701ce 0x10a41cf8a550d6e 0x1d2a073c5e5084e) (w 0x1334264839f120a 0x56c2994427957e 0x1ecc2478b490d1b 0x46a350c79100f6)) (q (w 0x133c2e746b781ca 0x141c0d885d68b9f 0x178419d85c48363 0x23a432786511726) (w 0x1f0c3de848f0926 0x17163e0840b081a 0x18fc2ee861f0c9d 0x1764206840b0b8a)))) (q (q (q (w 0xac3e187c10f7a 0x1edc23887ac8b8b 0x2f402c81dc88e3 0xa0a02cc11913aa) (w 0x1cc1c6461f9326 0xf3429d4705869e 0xdbc03b8be28e63 0xeac262474988da)) (q (w 0x62c321474b8742 0x1a120c5c61d12aa 0x1fb45d847678c56 0xd340d983848ef7) (w 0xd342f1478d9692 0x141c1dd863e8bc7 0x30c16147978936 0x1cc07b40c396c6))) (q (q (w 0x3de173869080e7 0x56a161c0270685 0x1ec08c81bd0072 0x17043d68791051e) (w 0xe63db80210f6a 0x1ee43fd85830b89 0x133c01c821d0456 0x1f0c3bd85430f82)) (q (w 0x843da87b70012 0x2ac437a40398f22 0x3e413d83650bce 0x12ac23281cb10c6) (w 0xac21284cf131a 0xe43d984990c3a 0x46600487c30f6e 0x126417482ef0315))))) (q (q (q (q (w 0x183433587b884f7 0x1f041b2c0090f86 0x4643da827b117a 0x1f0c01c87b30932) (w 0x15ba01cc7b70012 0x1334283411981ce 0x1edc3e0827b8816 0x15bc24c86b28adf)) (q (w 0x1ddc3e18791051e 0x4ca2e0c7b708be 0x1d404480ef0242 0x53436b8757150e) (w 0x126428587b311d2 0x1f042b7840b091e 0xf7c01c87c50f22 0x133422f87770f86))) (q (q (w 0x1d62e087ad0f6e 0x1f0c3db84990d41 0x2192077c45f0eee 0x148a2b7c7af17d2) (w 0x10ac141863f05ce 0x170653885e50bba 0x119c1ad878d0d19 0x1ddc3e187af0b82)) (q (w 0x14ca2e0c7b308be 0x282a299c5c101ea 0x131c1f4855717d2 0x15b401386150ade) (w 0x10942248447038a 0x1ef403d85330056 0xe43e287910f5e 0x1a143e080ef00ea)))) (q (q (q (w 0x117c3bb87c30606 0x2e8c3d940758f6e 0x235407780c30222 0x1ec03a87ad044a) (w 0x32c0b640c38f22 0x165c21284490ff6 0x117c3bb87910f66 0x3a44d440ef81de)) (q (w 0x2354061815b01de 0x2f0a03ac79100ea 0x221c08184231342 0x126401c87c50f22) (w 0x1ecc3db80090f86 0xe603a87b50906 0x1d608182fb03a5 0x2142061c6310ee5))) (q (q (w 0xe433d88a1178a 0x1fec2c183f881df 0x10cc22b860f0f72 0x10243e087770f86) (w 0x1ed400087b30366 0x3bc3d682f50072 0x43d984550792 0x23a40d980390f6a)) (q (w 0x3be01c87b50002 0x1e2a0adc2250f21 0x43d981b389d6 0x1f1407780390f6a) (w 0xa4403782d281df 0x74e3e481030e4a 0x89607782a70071 0x14fa169c41f0071))))))) (q (q (q (q (q (q (w 0xf2413c879102ee 0x17bc3008a870c72 0x1ee41f9807d0bfa 0x160c13681031162) (w 0x1d5c11b85d90b02 0x13f43b8847105a6 0x3bc30b803909c6 0x8940e284090f8a)) (q (w 0xeac0ba42258f82 0x3bc11289aa82eb 0x21cc13642258072 0x8943b884b90952) (w 0x3be28a80ef0072 0xe41538b7506c9 0x1fea112c0ef0f82 0x892169c0ef0cd6))) (q (q (w 0x22da112c03909ca 0x2d8217ac0390836 0xd9607a879111d2 0xed424f842b08ca) (w 0x1ef4263887b03ee 0x16b42d784fd0f5e 0x8943da80390002 0xf2607785150f82)) (q (w 0x1d3c07481590f21 0x43d9815b072a 0x3a611287b50072 0x2a3415c8365052d) (w 0x123c28784090bb2 0x1ee452385831346 0x18743de83c901d2 0x3bc2d787ad0a2a)))) (q (q (q (w 0x8943da80010f82 0xbd41ba40e98072 0x43d980e902b3 0x18d401c82250f6a) (w 0x18d40ac40e98a2a 0x17243c741598a2a 0x3084153855b0e0a 0x1ecc00087b50c32)) (q (w 0x1e443fd851f02b2 0x56607786590072 0x1dc41538ad50e49 0x131c21f85970072) (w 0x14540778159115e 0x162c2a2415b81d2 0x1ed45fe8bf509aa 0x56c010c7b30042))) (q (q (w 0x314417682ef115e 0x1ef40748159117a 0x1f0401c84fd0f5e 0x3a607785150c3a) (w 0x13f43d787bd0041 0x187462880218072 0x22bc45e82ef05da 0x3bc3f687c1038a)) (q (w 0x10fc136859682b3 0xe407481c502b2 0x131c1c940e98a2a 0xc0c174868110c6) (w 0xe428a863501d2 0x1152074c0ef0cb2 0x65c287837d11d2 0xe400080e906d2))))) (q (q (q (q (w 0x218c26387b50b2e 0x566074836d01de 0x1ed4000836508d1 0x3a41ad803906da) (w 0x56417487ad0cc2 0x10d43a7415981de 0x1ecc10b873b10f2 0xda41b887b50002)) (q (w 0x1e443fd82d302b7 0x566074803902b2 0x1e443fd836d02b5 0x22ba0adc0e90072) (w 0x8607787c10042 0x8421f836d0b2d 0x22f462882ed05de 0x1f04077861d02b2))) (q (q (w 0x8628a815b01d2 0x1b6443981090f11 0x2420d837d0c9a 0x1604332822f0f6a) (w 0x154c2e887b90bb6 0xe43b88791145e 0x1eec074835b0f82 0x840e280ef0fda)) (q (w 0x123c0c541098812 0x42400489ab0f86 0x15ec01c8559031e 0x176c332822f0f6a) (w 0x1fb4074835b0aa6 0x3bc01081c50f76 0x8618180d68013 0xe64e987331551)))) (q (q (q (w 0x25b206bc3e70aa5 0x1dfc4e240e9877a 0x1c3c19a801a81df 0x197c37287648213) (w 0xb9c4fb4159853a 0x1b2435580d30df6 0x56e012816f0d9a 0x25fa0c5c30b0ac9)) (q (w 0x1054551419784b6 0x218c33283ed11ae 0x85e18f89b4838b 0x89626781cb0c9d) (w 0x772117c0671631 0x8be11780fd81fa 0x96e411803d1025 0x7720bac4ed02e9))) (q (q (w 0x137c39c429d91e6 0x84a15cc5eb054f 0x82c2d9818f101e 0x28dc10942d385de) (w 0xbbc10585b3031e 0xc401a88108427 0x13b409388b485eb 0x12d428841278c62)) (q (w 0xa5c1048718863f 0x1e9a19ac2850506 0x2d843d343659786 0xe4e1df859486eb) (w 0x2de428986450a5a 0x28542ee80cf088e 0xef6126849907ae 0x3941e4cbb70f4d)))))) (q (q (q (q (q (w 0x14b4020832a87d3 0x77421483bf0052 0x233c6188973089e 0x126406580d501c2) (w 0xfa440883c907f3 0x27e408c43c990ae 0x1c6414c8b57003a 0x1e9a08cc1e10426)) (q (w 0xec3d34299857a 0x211459c88ad03ba 0xa1410486e88077 0x11ba15ec24d1102) (w 0xcf4263883b0ce6 0x113c41c84230676 0x84c24b87190892 0x59441087f90232))) (q (q (w 0x93419a80f504c6 0x3d4038803b1096 0x2084126884b066a 0x44c03381dc8077) (w 0xec3f0411980e2 0x40c1b280cb119e 0xee17a88210c6a 0xec42c800d0531)) (q (w 0x223c0ee403b8606 0xa6608280ff0392 0x2eac3f0433586ea 0xd2c228883b0afa) (w 0x32c422860b0676 0xe141fa8aca86cb 0x11b44308365013a 0xcd40e4806706de)))) (q (q (q (w 0x182c4528299143a 0xbd4410803b1022 0x185c276807c8077 0xee01d83c880fb) (w 0xdfc02c828f0f4d 0x27626d84a90a1e 0x27443984e508f5 0x2b2a04ec82f001a)) (q (w 0x24545aa837d0caa 0x204407284b502c6 0x20bc04e88210002 0x123406087ee813b) (w 0xf4c47885eb0226 0x2d24219800d01ca 0x58e26f84a50a1e 0xa66000826d1041))) (q (q (w 0xa620b1c1631022 0x2d5214cc82f013a 0x19c0e44335896a 0x12c41a2838508aa) (w 0x204419a8acb0836 0x20bc04e81630532 0x12c4468403b8076 0x2f841ea81dc813b)) (q (w 0x41c4464163960a 0x2d8411680fc8393 0x1e9a0bcc8ff02f2 0xec004800d043e) (w 0x58e14581628077 0xaa10fc07b04b1 0xbd442b422d9652 0xc8c0f780aa84b3))))) (q (q (q (q (w 0x27c0a584f90cfe 0x2ae1d0800d03ba 0x50e0a384030285 0x20520f7c25115ed) (w 0x230a128c8250002 0x202a145caa90002 0x24214cc81b0002 0x2bac46b42f5833e)) (q (w 0xb601683a886cb 0x22421bac8c9102d 0xd5400a43a98936 0xf262ef8af286ab) (w 0xf565a483dd03b9 0x24da1e4c3c904cd 0x130c46143e98b06 0x3d404043f5895e))) (q (q (w 0xd45d9803c8807 0x107e25d8516882b 0xe72215c4c90901 0xacc3f0439d8b06) (w 0x109e372842688df 0x34a238c2a9061d 0x43c1c54481812a 0x652241c3890abe)) (q (w 0x13dc39241958406 0x3e40128692892f 0x994133833f09f6 0x144a2828517ae) (w 0x269c1b2449f849a 0x3ce02180f286cb 0xba4502895704d2 0xacc48d44ed849a)))) (q (q (q (w 0xa0c07982808a27 0x6343a040f3849a 0x1456502895701ea 0x52c007839b10e1) (w 0x20fa0a5c103092e 0x5400d801f0766 0x295a1cdc4b70966 0x126430643b38206)) (q (w 0x2a3c12483e8892f 0x279c4fd42498b06 0x26417f814887d3 0x8d416285c68133) (w 0x12ce06d81210132 0x26409880870469 0x15164268ad48a67 0x155e1b889e70711))) (q (q (w 0x120a00ac01505a1 0x1cba025c04b00ae 0x149c25480578036 0x7c02b42d18972) (w 0x21543be846c80af 0x1f2c01a87cc8907 0x5600d80148a4f 0x6e25784c300ad)) (q (w 0x634627820100b5 0xfa4569405b8a86 0x123405f83328adf 0x99a199c4531676) (w 0x1320e6ca8f039a 0xee62e985d90772 0xf72246c90f0011 0x1de40e643dd896a))))))))) (q (q (q (q (q (q (q (q (w 0x2d5402b41cd8b06 0x9c4408459588f6 0x15c54c836a84e3 0x161c0b48b3486d7) (w 0x16ce21287748b2f 0x1e6207bc2e301ed 0x170624784990d3e 0x4ea0f8c1f11835)) (q (w 0x145c288841b09b6 0xb3400445118f7e 0xd461a884528b8b 0x1ec2197c52f065d) (w 0x2452229c7591456 0x41c34445c781ca 0x18e22e4c2fb09ee 0x185c3b686750296))) (q (q (w 0x1eac27b82fb0206 0x3cc1008a4e8297 0x5940c188cf03ae 0x160438883550a7e) (w 0x2462181e70f3e 0x11d41eb89a30c7e 0x17f42ff861b07fa 0x12640a585eb0bf6)) (q (w 0x17243cc85bb0d7a 0x2c27b80750206 0xc0c3b687a305f6 0x185c22f84530f52) (w 0x116a03ac7ab0f4e 0x275c004879f01e2 0x190c24787a710da 0x52e3ca829707e2)))) (q (q (q (w 0x1b8436a835d0101 0x52c17886ef0de6 0x8242ee84230f2e 0x21f42328799008e) (w 0x21942158469112e 0x149418187a30f2a 0x114c3d480750f36 0x4840a1414b8f56)) (q (w 0x1c4033813b0e22 0x50e0728113122a 0xf8440f85690761 0x2574283802714de) (w 0x126401585b3082a 0x3e439481430f32 0x14943d1879501ea 0x21f40a582828307))) (q (q (w 0xbec22987a90306 0x52e3d580750f36 0x1e620c1c7070f4d 0xb34141824b01d6) (w 0x1fca075c8810012 0x3ac0158bd90a92 0x21dc143861f008e 0x133422987a90f46)) (q (w 0x14a40fa40eb8992 0xb362128bd90c7e 0x126c2c98a6b0535 0x154437786e10db6) (w 0x8241f582f10a92 0x177c3108727050a 0x133426480eb0606 0x1e8c22987a90296))))) (q (q (q (q (w 0x1eac03a879b0f2a 0xa1412681828537 0x18fc0f38a4f0412 0x1e8c3ca81838c86) (w 0x299c2d542858606 0x275c2e0879e86ab 0x1e9c1aa82f1052e 0x126c27f86e10dde)) (q (w 0x13240758303050a 0x1d43cd814b099a 0x1e8c3d584530f52 0x2c3a142c29b0f2a) (w 0x60c22987a90b82 0x1e54075829b050a 0x114c3d483030f46 0x52c26484cd0f56))) (q (q (w 0x2aa075c0750f36 0x27140eb81390116 0xed410084c50276 0x1c845bc8c250dbe) (w 0x9c5f485df0c42 0x16cc20a82cd0196 0x50c3cc84990056 0x1ca40a386bd0242)) (q (w 0x133426480eb01ea 0x1e8c3ca814b098e 0x114c3d484fd0eda 0x1eac03a879b05f6) (w 0x2ae279813a80eb 0x1e72075c4f90251 0x4a63d580750032 0x1d43ce84eb0f55)))) (q (q (q (w 0x1e643d5867b185a 0x1e74094879b0002 0x30c09d412980ea 0x4a433d83cb041e) (w 0x1d43ce80010f36 0x43cd85110f56 0x1eac03a879d0cf6 0xf3c2da88a28187)) (q (w 0x1d43ce867b05f6 0x1eac06187990252 0x105c39d813a80eb 0xeca061cb0f0836) (w 0x41c388412986ce 0x41e5668a3f08da 0x1c420a5ca5510c5 0x17c403381250192))) (q (q (w 0xeb4089813b0bde 0x19440728b07068a 0xcca064c76d1692 0x4ec31684ef147e) (w 0x1e6c21888a50882 0x1ea438e80bb0c16 0x32205dc7990eda 0x39448a813b095a)) (q (w 0x21f418587f28307 0x50c07a842b08d2 0x30f4431879705c2 0xf7c094879b1332) (w 0x19643d181830756 0x50e03a861d0f4e 0x4ec21982b908ad 0x1e743f4809d0b6a)))))) (q (q (q (q (q (w 0x50c3ce83350286 0xe841d5836a8307 0x60c03381430f3a 0x60c2da80c88307) (w 0x61a0a1c1430f3a 0x167c258871101be 0xe3429b8931005e 0x183c1a58b670a3e)) (q (w 0x37e5878b290186 0x2ee21f81430175 0x50c38e80a10f35 0x182c05d83d5087e) (w 0x1ea426081430f52 0xdb424140a18286 0x18bc03184010c32 0x1d432c8b0f1652))) (q (q (w 0x50e05087988177 0x1734283849114a9 0x1e5433386630b5a 0x161c2c280750f46) (w 0x188c32e84868307 0x23438841878c4a 0x1a4c02084dd0242 0x297c46b86e307be)) (q (w 0x4e409a81870bae 0x14b40b580cb019a 0x1e8c3ca826504ce 0x188c2ef85870b0a) (w 0x1ea40c182d50c4a 0x1d42b68507091e 0x16bc52f85d6811b 0xc0c3d1808d0386)))) (q (q (q (w 0x15b40c186250b0e 0x32c2cd408d80ea 0x1d5437682bb04ce 0x18940468411120a) (w 0x1e540c185df0c46 0x161c03a83030f46 0x2363d4843f0f62 0x1ea40468aa70f39)) (q (w 0x2362c181430b02 0x50e24c8c5103e9 0x220c1c2910235 0x38c00440f181e2) (w 0x61e1598a1481c7 0x12409d887314ad 0x13d409d40498eda 0x21404b87108387))) (q (q (w 0xb7c0f681fb0162 0x7540908123138a 0x2243b681330272 0x16bc52d85d6810b) (w 0x213c018880c812f 0xa1657d812c83f7 0xc4c57981db0c51 0x83a14bc2b10f0a)) (q (w 0x22107c0190cf6 0x5cc004417f82fe 0x9d613a800882e7 0x2213bc2770011) (w 0x2224004426f84de 0x36e06d80088537 0x2215cc6130011 0xa2400442bb8c22))))) (q (q (q (q (w 0xa3614680088513 0x2212bc2570011 0x614004417b82f6 0xa4612f8290830b) (w 0x22166c2db0011 0x97c06342c5858a 0xb6e4f68008818f 0x2216fca210011)) (q (w 0x97c5ca433394a6 0xd164978008866b 0x2211ac2350011 0x97c034436787b6) (w 0xb0612f82c080d3 0xdea150c25f0541 0x97c245436b84be 0x6060c0800886f7))) (q (q (w 0x7f201fc25f007d 0x14ac00441fd84be 0xeb62ba80088743 0x10f2076c0ed0011) (w 0x5e400443b384be 0x58e0b1800882f3 0x74a010c0210011 0x87c00441d384be)) (q (w 0xf3e2598008843f 0x221eac5330011 0x97c0c14009820e 0x21612f8084820f) (w 0x60e21780b90979 0x19f425d8bc50071 0x110c23e83648073 0x97e30e8583183e)))) (q (q (q (w 0x8614780211351 0x8ac03989110b71 0x18f41f285ad0baa 0x1ce3f1881d183a) (w 0x16042dc864d1221 0x206418b807312aa 0x84147822904a2 0x1dfc402803904b6)) (q (w 0x15b4433825e80e7 0x96c3f1881d00e6 0x841148251100a 0x2084147877f0072) (w 0x218c1f684d68043 0x1e6a01cc61d0cca 0x196c13540218042 0x12fc02b4073819e))) (q (q (w 0x296c5e84229895a 0x307c2e98abd052a 0x314445788bd0352 0x1d9c338425f8c3a) (w 0x181a135c6150cea 0x1cd212bc63304ae 0xcf41ce4365882e 0x160c221831b11ae)) (q (w 0xb144db8234873b 0x10c4307835087af 0xf6e267826086a3 0x1864235860116b5) (w 0x26416243e186da 0x10c4518409987aa 0xfae20d8a2c87ab 0x37606e8b490539))))))) (q (q (q (q (q (q (w 0x7741c384db003d 0x1e3c2f58455069a 0x37422b85e90212 0x7a06ec3eb0862) (w 0x37425884a50392 0xe145f8802c803f 0xec3ec402d88a2 0x11641a6829c8213)) (q (w 0x21cc2708603005a 0x10c4006805706ca 0x7c06e84b1094a 0x129c25b8872803f) (w 0x225c15f8468805b 0x218c15a8bfc81bb 0x2fd40d541c98c3a 0x9843248a8111d6))) (q (q (w 0x1f2c0d5c5670b2e 0x201461e825b0cfa 0x145c28789ab098e 0x203402b8365076a) (w 0x278c4088b550fbe 0x8dc453429d8a86 0x237c204875d0f96 0x150c4f1850f16a2)) (q (w 0xedc2e842bf9022 0x1f2c0d585850afa 0x2bec094867d100a 0x150c4f187df101a) (w 0x204461e88130ace 0xa7426f82be8357 0x30f440981ab025a 0xd6c1c141ab9022)))) (q (q (q (w 0xafc096841705ee 0x20442b3854313c6 0x4b640481ab098e 0x174214ec60d1021) (w 0xa74247850f0812 0x131c09688130b06 0x204440485670356 0x2022096c54313c6)) (q (w 0xd401e41ab8d46 0x74e27281d2807b 0x9d62f485f904e9 0x228214ec1030581) (w 0x6627180190796 0x19e03381050225 0xafe07080d50745 0x112422783bf01cd))) (q (q (w 0xbde2d3882081cf 0x301a1c2c4990a25 0x3cc499838781ee 0x111454a43a3819e) (w 0xede24c81870566 0xefe10682111289 0x208c3bf83f903c5 0x26a41948b6883c7)) (q (w 0xca40f188048653 0x16042c188190c9a 0x208c410824d1626 0xd1455d881883c7) (w 0x205c3af841103c6 0x8ac1238241119a 0x3bc190831d0cf6 0x1d8c41182fb1042))))) (q (q (q (q (w 0x1712077c8250efe 0x54a0f1c2a9062e 0x2de432286210b06 0x78c18e43178c86) (w 0x209417d80ef0476 0x2d8c0b6891081df 0x2014010881707f2 0x206c40c821f043a)) (q (w 0x2084077856b0ada 0x20943bf87631046 0x39404940ef8f36 0x146403686fe8127) (w 0xfcc00a416d872a 0x183c29b8389079a 0x1b421986010696 0x24c0b683950a32))) (q (q (w 0x10d421980148127 0x13e42fa8aaa802b 0x142c2078c2482db 0xd744d6846283c7) (w 0x22ca10ec4cd0b52 0x1e4a10fc4cf0b4e 0xf438e43298142 0xd2632c8348868b)) (q (w 0xd243d584e70b29 0x1e6c01884b50142 0x13a1a4c3ab003e 0x37c58780c30696) (w 0x13e00f879b0062 0x1e7c22b8b0b0571 0x11545c980150676 0x2843c985b5013a)))) (q (q (q (w 0x13c3d3834901ca 0x13e00f879b068a 0x534284848f07a5 0xca407882b90eda) (w 0xf4a050c04f0f3a 0x3c415c876d097e 0x15c1bb854a8187 0x1a1436b82ff0186)) (q (w 0x1e741a28b850f56 0xc402783290606 0x266c057871081bf 0x8a4283809b0812) (w 0xf5c043829b091e 0x1d5406f8235058a 0x1eac078876d0142 0x1e741948345170a))) (q (q (w 0x6344a740a1809e 0xb840f5882d04ee 0x2bc07580ad07e6 0x26c3888b0700c2) (w 0x1ac0bf80ec80c3 0xae41e7808700c2 0x8d405084c701e2 0xb141a28b850f56)) (q (w 0x13c3ce83290eda 0xb8c21340618062 0x2b609b814d05ce 0x1d541eb80610451) (w 0x1e8c11a81d9015a 0x1eac07887950eda 0x1e741948345170a 0x2d22030c7a7009e)))))) (q (q (q (q (q (w 0x2c1c2e180ad8f06 0x18417f86cb0ce2 0xd145c287ab0d0a 0x1e7419480310606) (w 0x18605084c7009e 0x1aa417087eb0161 0x1e4c4cd8b0701d6 0x106404d865900ea)) (q (w 0x1e4c159805706ee 0x1d541a2865900ea 0x224035803e8143 0xfc0ce8710807f) (w 0xcd40f68121010a 0x22409c81330542 0x1843aa80a1097e 0x1d434286d701ca))) (q (q (w 0xfe018804f0cb2 0xfc11b814d0db9 0x196403a87930f4e 0x184027879d068a) (w 0xe5c5c9879e807f 0x123c3cb87a3155a 0x1874159891b0926 0x13c3ce85cf00c2)) (q (w 0x322035c795068a 0x246c247806b07be 0x1eac4cc83290566 0x1e741a2845f007e) (w 0xfe0728061009e 0x1eac01f800b0f35 0x13e27781c28017 0x9940b581830c6d)))) (q (q (q (w 0x183c3cf843f049a 0x394218848f08ae 0x6a43f0803f0f36 0xacc19440618016) (w 0x190a030c06100d7 0x2c30e806100d6 0x13c43980088017 0xfc3cd876d0186)) (q (w 0x12b419940098016 0x2c01f879b0012 0x2426087a88013 0x13c51f8b588017) (w 0x2a400584411676 0x10c400487a90c16 0xb62004c03f0f36 0x1c0c1b1400b8df6))) (q (q (w 0x169c2e887f5081a 0x1604624403f8ad6 0x11c41b879d007e 0x9844da82170c36) (w 0x1e6c3ca87a30ad6 0x196406c8668807f 0x7942e940478b4e 0x13e158823304ca)) (q (w 0x1e4a030c2ab049d 0x1ea4304803f008e 0x243cc8c3d007a 0x40c3a4403f8f4e) (w 0x5343aa84f700d7 0x1d43c980858eda 0x1e642a1822d0f36 0x28601f87ab0012))))) (q (q (q (q (w 0x2aa024c1030091 0x2a63b6874900fa 0x3fc38884710941 0x1d5420980a9020a) (w 0x102c20887a90e16 0x142428584990922 0x1e543d180a11476 0xfc03a87930f56)) (q (w 0x150c116879b0f4e 0x112a050c0090f32 0x138c23d40a98846 0xfc3d580a10f3a) (w 0xfc3d586170092 0xfc000879a807f 0x243cc80a10f3a 0x2860ed8932807f))) (q (q (w 0x10145698b7f053d 0x1864317836d00c6 0x1964004851f0f62 0x169445740ab80ea) (w 0x2ac3d480750c5e 0x25542e58662815f 0x10ec000879d0932 0x1ea430e80af0f36)) (q (w 0x1e6403a87a70156 0x23ec61840ab8012 0x43ce83b70b66 0x1e643cd803d084a) (w 0x15ba057c7930012 0x186428f89bd06ca 0x5c56940b186da 0x1cc421040178c32)))) (q (q (q (w 0xe2432b83f7005e 0xfa2061c34f15aa 0x30c3888557021e 0x18bc30c851f002e) (w 0x2bc00bc0b106da 0xc9401f87a10156 0x147c05580af06da 0xc9201fc03f0f42)) (q (w 0x5e00b836d0a3e 0x169c04b8bed034d 0x13740818afe812f 0xf7c479847b0276) (w 0x135c01f84c716a2 0x126424e84790f3a 0x117c01f87950f46 0x16ea057c0090f32))) (q (q (w 0x131c4d583650206 0x1b8c55a879d05c2 0x314418a829505de 0x79c3ca87a30b4e) (w 0x1e9c4aa861d0c86 0x5c3d0803f015e 0x176c3808160815f 0x2c654e86650db6)) (q (w 0x30e52d8203034d 0x16643808a0d07fd 0x1e72064c6db0dca 0x102420880df9356) (w 0x1b9c39185d10472 0x1e5400e86db0192 0x117c00487990b4e 0x1e8c05880d90f46)))))))) (q (q (q (q (q (q (w 0x3262d3865908be 0xf8c2e8801d0b31 0x3262d380c9071e 0xde1f18c41006d) (w 0x178422382c30891 0x13fc55b86c10df2 0x102406f80d98b4e 0x1e8c2c681df114e)) (q (w 0x169c01b845f0f2a 0x36206fc0090f32 0x10244d5879d081a 0x1e8c01b80df0ba2) (w 0x243cc845f0f2a 0xbbc33240378b4e 0x1c8c1dd8a2308fe 0x32404b80c307c6))) (q (q (w 0xde3ca85a7006e 0x1db40a6806b0ea9 0x148401b87a680d7 0x2bc00b87a1007e) (w 0x21ca00bc0171652 0xbc1c4838d0af2 0x10dc30085ef0a7a 0xcda017c76d069e)) (q (w 0x1db421c802f147e 0x1eac443803f098e 0x2c9c21d4017802e 0xa8c4ad402f8012) (w 0x14dc2c08be911ca 0xbc3d0851f0c2a 0xedc19d80270576 0x1d43c985b3082a)))) (q (q (q (w 0x1e7426789990932 0xf401f87950002 0x243cc80170f36 0xbe0c28276802f) (w 0xde4a280431101 0x61c1268b790745 0x2e1401e403f8566 0xb7c03387108087)) (q (w 0x19e081807101c6 0x19c1c287f70f51 0x10c3cd80170252 0x1c42021c0090f32) (w 0x1c5c4498b7d005e 0xb3430b88730276 0x1db43d884af0986 0x38c15d80170012))) (q (q (w 0x109426481f4805f 0x1ea43f280670f36 0x131c1f18503005e 0x1eac00b848f0a42) (w 0x25e00487990086 0x1dc03386470f35 0x25c284814d0eaa 0x243cc8017091e)) (q (w 0x13141da81f4812f 0x122421284cd0992 0x38c04c879b0f52 0x131c3aa806b005e) (w 0x25c2868507029a 0x5c24785210eda 0x1e6402187ab09fa 0xedc01e402f8012))))) (q (q (q (q (w 0x243cc879b00d7 0x130c4394097805e 0x40c3d4807d08da 0x14843b687a3007e) (w 0x10c3d58017091e 0x117c01780090f32 0x1422017c4c7012e 0x123c04b802f010a)) (q (w 0xbe02187ab002e 0x5c021c1290035 0x17840a140858f36 0x30f44fc86c10996) (w 0x162431787a10b4e 0x1d2c30e895500c6 0x1e6c05d80850f52 0x123c29087950f46))) (q (q (w 0x19643d384fd002e 0x1e64017879300ea 0x2ac11640638012 0x1e4c03a8063099e) (w 0xbe0048799005e 0xf42128bd903e9 0x24000879880c7 0x4ea042c02f0f3a)) (q (w 0x1e7400b84b90952 0xd3c4b54097805e 0x105c44680ff0e22 0x12e4254809710e6) (w 0x1e74042879b11fa 0x5e3b68017005e 0x4ec43984170705 0x243b684b90952)))) (q (q (q (w 0xdfc4d5402f802e 0x2cac081811304da 0xd9a017c8f3005e 0x21607089d50522) (w 0x124456806d11dd 0x18641b68b390206 0x2340b140498eda 0x13443fa80470f26)) (q (w 0x169c51788bb0d82 0x117c3ca87a30f4e 0x6b43d0879f0a36 0xbc3ce80170092) (w 0x1c5c5808ad0808f 0x221a036c0170012 0x1b41b787110872 0x1e7c2c187a9010a))) (q (q (w 0x11c03a87ab0c2e 0x41a036c0170f4e 0x1dc1c4836f1656 0x15f41d2833b0eaa) (w 0xbc3ce80170f3e 0x6b43d0806d0f26 0x5c3d3804700ea 0x244a017c0670092)) (q (w 0x4a400d87a90b06 0x123c00b879f00ce 0x1ea2023c7a7005e 0x1e4c03a860d0086) (w 0x5c3cf87a7008e 0x26aa017c02f091e 0x2c3c21d404386ca 0x260048017005e)))))) (q (q (q (q (q (w 0xe6a00bc36d04d9 0xd4010402f894e 0x1ccc1b24047887e 0x19f4142867d0a2e) (w 0x22023c837008e 0xa3c00440498476 0x241c063835280cf 0x1d601b8c4e80db)) (q (w 0x93400380b50e55 0xbbc2a08944800f 0xb941758bfc80ef 0x169c18a8c3d18a2) (w 0xfba042c61d12c2 0x2361f285b109aa 0x73204bc1770011 0x257c0d840998566))) (q (q (w 0x2be17482068157 0x2d6177851d06b1 0x2ee40a80351049 0x1d7a061c36d074d) (w 0x2aa2063c75d006a 0x3264c3867509f2 0x2206cc1bd0011 0x19400440df82e6)) (q (w 0x3b60cd800880cb 0x15fa083c17b0011 0x664004410f91a6 0x4ee2d9803c8267) (w 0x50e2e281790011 0x50a0b0c56b0055 0x2754117414381c6 0x2f40ee4115822a)))) (q (q (q (w 0x58e0dc8008817b 0x43e22f8b39021d 0x2420b9c1951289 0x177c4c1857b07da) (w 0x5e601281e882ef 0x1d720bdc881006e 0x4d20bfc75f0002 0xfd206dc12101b6)) (q (w 0x6dc00441838982 0x65601e81fa830b 0xdaa0ccc65f0ec9 0x185c0ba419b8aee) (w 0x5662bb815882eb 0xf20d3c4f307c1 0x125c01e41ad97b2 0x6e60068724836f))) (q (q (w 0x265a0d0c5730341 0xe0401e41bd8c12 0x7362b989288387 0xb2a0efc2b30791) (w 0xd7404641e78c3a 0x7a61208008811b 0x220f5c2430011 0xa2400441ed848e)) (q (w 0x6960d2800883eb 0x220fdc23d0011 0x1ec004407980f2 0x1be037800880f7) (w 0x220bec17d0011 0x6d40044217851a 0x260dd8008836b 0x7120a5ca7f0295))))) (q (q (q (q (w 0x1ec1c441bb8ae2 0x1f4404987ca838b 0x5f4049888a8453 0x2e605c84d8845b) (w 0x8ce1df818f0aa9 0xa1c129820d02ed 0xba42bd83970506 0x16fc13541778c3a)) (q (w 0xc0b7423985fe 0x1a5434880fb0d8e 0x9a451a82ab0562 0x3cc141819304ce) (w 0x244a001c24d0502 0x1ec08940fb8932 0x5f41a780b68477 0x3e00785e2847b))) (q (q (w 0x49a120c02502dd 0xf540568aef095a 0x2b41ea8c10815b 0xaa409a40ad8f02) (w 0x1f3c033811a824f 0x90e08080fc8237 0xacc3898249105d 0x209c072807b0236)) (q (w 0x2b41ba88310126 0x9ba056c0e5122a 0x25c4078411b842e 0x3c612489d70196) (w 0x91e1b880ed0abd 0x93e3f080cb0491 0x98628f817d1301 0x1212135c06711cd)))) (q (q (q (w 0x58a13bc8eb152e 0x2f9c0be80d90346 0x21441741018202 0xdd4418882b0fce) (w 0x1ec2a7408588be 0x1f3c033802b100e 0x38c0884085810a 0xe7c0318117042e)) (q (w 0x1f9c0e181ad011a 0x15ac2b4861d1056 0x117c1ba883100f6 0x21409e8093100e) (w 0xd3c086408d8a86 0x1ec046810117ce 0x4f40498807084a 0x58a042c543010a))) (q (q (w 0x1bec59f408d82fa 0x18740fb82ed055e 0x24c4034101849a 0xaa424789e0821b) (w 0x8040f3863f03ae 0x94c37281810376 0x134c139839f0496 0xba446282b501c6)) (q (w 0x1e043f381430f9e 0x20a428f85211056 0x72c30e81ad010a 0xdd4418810d084a) (w 0x11788be 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,2150190463861488566463151882018862),(2,67),(3,32040297648341825668423699),(4,101166882275464),(5,2028456381881677078189687003561990),(6,163),(7,1035945576334688389),(8,127008694263955),(9,140752589594829),(10,117112150016204),(11,15503990999),(12,1148541614467686593),(13,16980353230),(14,8523726907),(15,15101255893),(16,1013427578131193942),(21,6980034645),(22,9335065932723656384674),(23,9335065932723051700289),(24,16980287575),(25,120958896783493),(26,16979255381),(27,4161183751),(28,2576175536713659888931101622157374),(29,1581168),(30,8322211925),(31,309517050045328049590243958837),(33,123709823860951),(35,16980385985),(36,12953460911),(37,1040451373978804359),(38,279808000370424893023302664236),(39,34156213156219589218418733),(40,918837137985609860),(41,122058542735495),(42,9371945897976021762183),(43,14631420108),(44,13356171400),(45,5152341175650657183257453043965958),(48,35738087759892),(49,36875927261441581319364686),(50,1122439),(51,1581241),(52,9372085527150213128245),(53,8449045682757290172469),(54,626472017819337763989004935221),(55,1122437),(56,1228933),(57,46733271146501),(58,262474118224558294381086736423),(59,69827176079407),(60,1187977),(61,137),(62,140202431144086),(63,110621398517234025747955790),(64,1324114368895565830),(66,1008876142432354391),(70,1031425480878784645),(72,33854018585804027250196524),(73,1876181),(74,161635055099923),(75,15369347237),(76,37783101295547712356753461),(78,123709353992340),(80,32988906004525),(84,116004181540884),(85,2843679882234399119056978591793358854282674224),(86,1148541064576761909),(87,4686036000755170156597),(88,21103725760616665366321801553984733228),(90,14905541237436584550453),(91,76170776127303093832450181),(92,378347999841009668),(93,1144053407936053374),(94,101164197658756),(97,1148544913673740498),(99,1139528367697166352),(100,631424986976139913159822000214),(104,14899970195),(107,4058752127208774164559),(108,101166882259080),(109,120958896726068),(110,1040401339219894294),(111,11611185204),(113,1220660),(115,21103705478203434309998731613725622292),(116,68727664648261),(117,1148531717184864401),(118,15503515783),(119,963876435478429782),(120,7858875987483077419068),(121,387356301359226901),(123,1751958533525987372),(125,4612172460519162650677),(126,10134536324),(128,2576175536713327793483583064547334),(131,15369281588),(132,917568),(134,125909114552404),(135,1040449720550473860),(138,1507476),(139,8449617661900937158708),(140,10067542162),(141,103365100077108),(142,85233956170207278378991634),(147,120956615032893),(148,1761487),(149,123155302629472),(150,68917073707699979160289333),(151,62126769430560),(153,15503581351),(155,508960088569397265),(157,53332153114692),(160,1139540463600836772),(161,1581108),(162,8191322727319388422278),(165,314474552378742799696000466988),(169,32040223829836485148057604),(170,17614360247760827948069403178936975364),(171,218259904036963),(172,4575346525265165926444),(173,262473514684102790939224088597),(174,50583239294995),(175,50583239565331),(176,62129319895125),(177,101166211170440),(179,14647097636781151133702),(182,1148548762098589886),(183,1315106069726666756),(184,4612194982366663966756),(185,2150187988283678258526013876510769),(186,1153061707776221399),(187,38388006963242143821864982),(188,378322711207911430),(189,378336457116655637),(190,15369281669),(191,1013427578130792464),(193,139103053660244),(194,96768164659336),(195,563000535318700052),(196,10133946421),(197,3468379745207820918788),(200,15089914069593136472110),(202,8322375767),(203,1126004373065261203),(204,1837536825943253055),(205,105561505751093),(206,96766755176583),(207,69827377619015),(208,38085258954455229361668140),(210,11879637157),(211,140203236450511),(212,69827377856572),(213,68916593605952107541200932),(214,67076048461901),(215,17614238568164229386743457245607403566),(216,42374213577169033840686215347518963760),(217,140202833780944),(218,101166882275492),(219,4685981957011966451797),(220,127008492937348),(222,1139537714687279268),(223,83021651255349),(225,61578758774869),(226,1622212),(227,140752589643989),(228,21104029996755581210430539469072842798),(229,572025877991931983),(230,277332120254960645426268094510),(231,126458870440032),(232,9335043388884110295188),(233,8523409190180357423157),(234,9335043388883439091857),(235,102266259734690),(238,9798992004),(239,563009331411722260),(241,8032143720095996112946961548836881),(243,572025876515356719),(244,12953460909),(245,11879686289),(246,12953460881),(247,549493036447866899),(248,1031432078687051909),(249,1013427578131185728),(250,12953526324),(251,8523595835),(252,140202699489376),(253,11879702673),(254,9298226487220465991733),(259,38388006918186353922916405),(261,3355828239),(263,1148541614467702977),(265,69825900986415),(266,88255274473445787856699396),(267,1515572),(268,83018967064646),(270,4169432591650964299855),(271,4685981958111478079510),(273,1252047979570151442),(274,2576175536713881281387383289954380),(275,139654017433743),(276,105559827841088),(278,125905155579988),(279,12349268100),(280,68725584339004),(281,468430992672464943),(282,1148513574035144756),(284,9408879932265995960495),(285,1228948),(286,1135033010111971461),(287,572025879736623164),(288,1315106069726666773),(289,1237124),(290,69825498669118),(291,15973802119),(292,64380760693736904388812860),(295,64379912089461370217005109),(296,1144038014773264510),(299,77078097897519442973646900),(300,8322416727),(301,138552828133500),(302,15436906601),(303,314474553079809162984198832194),(304,127008962683013),(309,1581206),(310,15101255878),(311,846777896022474804),(312,7821991513131915575361),(314,1112490274037334068),(315,64985297399527713069129790),(316,140200551743650),(317,508960090381541455),(318,57181517570055),(325,8302016735550037934284),(331,562985691106353184),(332,1035951623716372582),(334,118210386100277),(336,76170444067899766597582901),(338,9003042556542427963556),(339,137454054760658),(346,563017027993190445),(349,16443547700),(350,2150190453584585937943940529537028),(351,112710814703750),(352,105563183808565),(354,103915527094324),(355,13758505095),(356,120960574783635),(359,139103590695117),(360,15101305038),(361,572014334193319983),(363,563000536661000252),(364,2028404388097684947838993942331398),(365,1022418281489924148),(366,9408852908469007302810),(377,106115691282594),(378,2576175538527602074710204653879340),(379,963840146695577686),(380,9445881489759491457186),(382,1040401339421220926),(389,51682885386247),(391,14905478176593689411616),(395,20771479608895618989079653222183116804),(396,14429913224),(397,2535563671855448907461402672087084),(399,140752589668565),(403,1148557008704381135),(405,3689691126247949647876),(406,138553901154409),(407,17614380569794185001388763292597895172),(408,213861857525859),(411,950348591616016516),(412,124809201172684),(415,454899300049502253),(416,1459212463857246212),(417,1459221259950268420),(424,8449599697538193727694),(426,4169432579004298551318),(432,123315082621602646903463989),(434,15101280465),(441,1040455223410835663),(442,139103255052384),(444,112709673779335),(445,623988277988792413891719200821),(450,4686035998007666155573),(451,32040223861371028388487172),(457,4132561619850535206916),(460,1148557008570163388),(462,170159960956102633712153737105174216163372),(463,15053020595190753755202),(464,1130504672546816052),(465,2150183031989975501967411026165781),(468,2576175538225075449395465035399212),(470,950360687451996212),(471,986377388634980484),(472,3763487110841554223108),(473,619044377583625476291825983541),(475,8449171789044414685237),(476,18777536198221792527885992874081648684),(478,4612190474917672091701),(479,7449518127),(482,1148557008503054549),(483,14462814842529937571886),(488,8302034752147771941026),(493,38387564205356127261220902),(494,134155519828115),(509,1153045213625245893),(513,1324141310420336646),(515,140203236384913),(521,139103590523025),(522,53332153114644),(527,140754468741328),(533,53332421566486),(558,1130537661654278292),(567,68723839246356),(569,17114521735),(576,88866230803818928398311428),(578,4685981958661636407358),(582,12349145140),(591,32040260853939468195242022),(592,120958896709765),(593,126456722956352),(597,38388006931717495716503634),(620,378313914779222020),(630,4685860351023786663972),(637,1819512527936544812),(650,69823657405496341939363893),(654,69827377405997),(657,309519165997544756919495245870),(658,6308945939),(659,1139528367697559616),(663,468430992672440327),(669,129757741613220),(674,123709689479301),(685,9372054001961546662086),(687,130857387475110),(689,1099004218327613573),(690,3468379745205874638852),(701,69827176546369),(702,59380540940356),(714,123709958095066),(716,37480722248663321169739820),(720,1035947774888738918),(721,138554371571884),(731,1040453574143393942),(738,12953559092),(739,1745101),(743,572025878663061551),(787,10000318548),(797,127008962699430),(800,140204712927451),(808,14765695172),(809,1148555360443572417),(824,1153061708313116862),(825,135805055565988),(833,1035953271506542656),(835,1751936540138848260),(837,1769950938648330244),(839,454910295165779973),(841,1823994134176776196),(842,3318039),(843,1842008532686258180),(844,117111142457365),(846,4612140935321771057205),(851,3252501),(852,1153061707238965398),(854,139103657705574),(856,135802438254779),(858,38085074315868360040349718),(859,14295695496),(860,139103657795686),(861,3318043),(863,7231862348606625349765),(866,3350817),(868,3252517),(871,18777455061154226417482989511427604516),(873,3252519),(875,17114554581),(877,1769972931565568044),(879,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(885,8523287566048020906046),(891,21103746035596512793178755023663218732),(893,5838979091),(894,3318085),(900,563012082606710829),(901,14942340130748496445506),(902,4021840605965778468868),(905,125359358812256),(906,4169459613798484017169),(908,37480611406061045989883941),(909,68726725025851),(911,37480611406062145702838309),(912,1787976885251268612),(916,140202430939286),(918,120958896783507),(923,9372080965826292457557),(927,116555279818836),(930,1143994578694602878),(931,9371513496330056687701),(934,1008886589873487968),(936,37783101318059662709923844),(937,75564874335436931207626914),(941,69218862368687170989236274),(948,47830500802579),(949,60480052568102),(951,122407539720160235898421252),(963,68723839246372),(964,1108009218089869462),(971,563017030140936269),(996,1040455223410622626),(1008,4026966036),(1010,563003285440143392),(1023,139653278580841),(1051,139103322169537),(1052,69825297096763),(1070,463924093772251215),(1073,69827377741886),(1088,4161183766),(1089,1010196854899879905402200621122),(1093,116558367064148),(1099,51682885287958),(1100,38387453493360987906490416),(1101,1148524018187550862),(1103,963875880353570880),(1112,135255031472338),(1114,968383332164452484),(1118,69827377872958),(1119,9445602264933327028386),(1121,981901280825409620),(1122,69827176415297),(1127,3557064724),(1131,262470492037476332793191841836),(1133,10000318596),(1134,1153061705292906672),(1137,562985691710398512),(1139,1507478),(1141,572019281996005438),(1143,13758939272),(1145,15101255815),(1150,125909182636167),(1157,1139536614974398628),(1158,990904630581239956),(1160,10134519894),(1161,563009333223759925),(1167,69823350849574),(1168,12349145221),(1177,4026966052),(1181,16980336855),(1186,4161183782),(1187,139100905914530),(1189,32040297805993102333558828),(1190,9371945894126522908814),(1194,69827377856604),(1195,69823350874150),(1198,51682885673030),(1199,1148555905367113890),(1202,1153027619828400290),(1212,140202498285778),(1218,869299194036617277),(1222,572010484829167686),(1223,3557081110),(1224,125358553505876),(1230,101165002981399),(1231,16980287698),(1240,314470321470415540720478142508),(1246,127008694296791),(1247,980482667179423296885994389537),(1248,47834259169287),(1250,106115557081250),(1259,563017031214735420),(1265,1035944471051493460),(1266,1035945576267300947),(1273,1148541614467629206),(1276,572024229798355023),(1282,69823350874134),(1283,633902378396380561943999946914),(1286,15053034108739421585474),(1289,4612172464368527310884),(1294,127008023158934),(1300,53332421550148),(1303,572019281996062790),(1305,59380540940324),(1306,14905446628856040955950),(1307,8523227183),(1309,508960089911697440),(1311,14899929223),(1314,16912310332),(1315,572025879736918076),(1324,68725651243067),(1335,68725181653069),(1339,262473817100029646078455365636),(1340,3837386691975785865248),(1343,8523702366),(1349,468430992873545735),(1353,1026937276561793160),(1354,563003285440069692),(1360,123314344747336099095494722),(1373,4612194982366664065072),(1384,1026937276561686660),(1394,56629211316271),(1397,68726724976693),(1399,140202431144134),(1400,32040223973969267557703684),(1401,563017030878896181),(1417,4169450606599229276177),(1422,14429511775),(1424,12349243527),(1433,454892702778163205),(1439,170161456337575601869779096912309474443270),(1440,67076786634805),(1448,123709958094993),(1450,15101296847),(1453,140203236540623),(1468,563000534513369133),(1475,81917643235378),(1483,47834259144711),(1485,69823350931504),(1486,123708817047688),(1494,626473226744648405331644784657),(1496,572025879535558743),(1497,563003285574426644),(1498,1153061705292939448),(1504,17114833121),(1523,123155436830816),(1534,2576128491667288936085707345477676),(1541,13429788193594314104876),(1544,1008926177124515936),(1548,247607957346947703477347958790),(1551,4686022496006420889679),(1554,119687567288493311217205314),(1563,14295695493),(1567,68723436593172),(1570,508967238012370989),(1575,32040297616812779986280454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570471 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x27045a081011295 0x72c08b851d00ee 0x1f9c290810d084a 0x20c4042861d1056) (w 0x9aa080c45f06ea 0x2063e7808101ea 0x187403b86df0da6 0x1f9c057851d1056)) (q (w 0x117c1ba8831049a 0x2ff403f410d810a 0x1d0c30e858f0b06 0x1240eb407f8dca) (w 0x19c091808b063a 0x49c09c874d05c2 0x10401b80e50592 0xc6c1548807021a))) (q (q (w 0x1fc31f81a9091e 0x404413882b0f02 0x1f3c30e80770a3a 0x20c404287e7015e) (w 0x202020c45f06ea 0x13540cf846901f2 0x20ac36f86d30082 0x187403b824d0a3a)) (q (w 0xdd441887e7015e 0x2cfa020c08508be 0xabc26a86fb006e 0x93402081f705da) (w 0x20c430e882b0fce 0x732020c45f06ea 0xab438d823f0b1e 0x20630e857b0382)))) (q (q (q (w 0x15ec11f81e70121 0x436174861d056a 0x15b429a81650235 0x724048807f01d2) (w 0x1fe26a861d056a 0x23c0ee809f1821 0x49409181d70116 0x1e0406d8139026a)) (q (w 0x14c02a855e8117 0x2534090813f03ba 0xc041ec805080a7 0x29402981470262) (w 0x1b1434b81510046 0x123c4aa858f073e 0x3d407c894d0116 0x16bc51b81770622))) (q (q (w 0xaa4071807f0402 0x13542d28081021a 0x15ec37d84c709a6 0x50c3e782e9118a) (w 0x20a408088270082 0x1f9c32c861d010a 0x117c1ba88311056 0x46c06f82348083)) (q (w 0x80402088330f02 0x8043c080e3058a 0x2b940b982d880a3 0x93401b830d0df6) (w 0x144159805385ce 0x20c441587e70f9e 0x209a028c45f06ea 0x15604988290ed6))))) (q (q (q (q (w 0x1544038161105d 0x15610882091052 0x48c4c780f51135 0x7b40f480a303ae) (w 0x1e040b180d901da 0x19c10481430402 0x16602c856080ff 0x18544e2831d034a)) (q (w 0x1fc3c0807b00ce 0x1c4c28f807b16b6 0x15417082010056 0x156020883300a2) (w 0x1fe40380ad0285 0x144020883300aa 0x233c0b2816280ab 0x1ec040c1110196))) (q (q (w 0x2514440818d01ea 0x1440a1805500ce 0xa401388ce80a3 0x50c07a80808053) (w 0xf1a02ac07b00ce 0x1c2457580858db6 0x234413408b8b06 0x20ac0408be70116)) (q (w 0xdd4418882f0606 0x15414180670286 0x10422f824d00a2 0x44202ac07b0286) (w 0x3b44c780f50256 0x19c03d8055031a 0xf9c23240558286 0x1540e7408188ce)))) (q (q (q (w 0x154015807e80ab 0x20c202ac0411066 0x1f3c22f83750f0e 0xdc005407f80aa) (w 0x940b786c701ee 0x1f9c0ed824d08de 0xdd441882b31056 0x1fc02a87cf08be)) (q (w 0x2941bd853a8017 0x2f9c0fc86a8811b 0x2343b080830112 0x7f41c381d90542) (w 0x32c0128317091e 0x20cc415824d08de 0xacc34280510082 0x238c413807f02ca))) (q (q (w 0xdd4418800b105e 0x2e02a87cf08be 0x9bc16d82bb0549 0x6d2028c107042e) (w 0x75c336821b0442 0xb6c12b805104f2 0x85c1d682750742 0x1044198781020e)) (q (w 0x38c22f83750d0a 0x209c00582bb00aa 0xac07888068017 0x20c4417800b0ada) (w 0x1942020c45f06ea 0x5c4509833b091e 0xacc071811b02ca 0xac40380410552)))))) (q (q (q (q (q (w 0x20bc00585830ada 0xdd441880550f9e 0x5a4298400b88be 0x1ec18c40418b22) (w 0x1f2a02ac06700a3 0x6402b407f808e 0x7a40eb401982ea 0x19c419186330b7e)) (q (w 0x83c00c40838cde 0x71c27480568033 0x21c0f581fe811b 0x14e2048c097011f) (w 0x25e304859d012e 0x196032806f03b9 0x205a04fc89f0f95 0x126401f40a38016))) (q (q (w 0x76c1d1403f8d3a 0xac49987e10626 0x2b60cd884e814b 0x154a06dc76f0579) (w 0xb545da40df86be 0x2aa071c67900ce 0xc7411581e90092 0x7a402482348157)) (q (w 0xbec0fa85c5063a 0x12417d88be81d3 0x3c6033867b05f2 0x8ec03e82bf00ad) (w 0x3409484730206 0x40607a823a80fb 0x29da083c2370e29 0x146c2978a791542)))) (q (q (q (w 0x436002824d042a 0x146c214836102b9 0xb0208bc0030446 0x14bc349411b8196) (w 0x934052830f0a36 0xe8a052c7e1019a 0x33400284fb01b6 0xcba06dc0f305c6)) (q (w 0x19cc19d84470bc2 0x104c282840d0192 0x16942d488190bb2 0x36c027833f03ca) (w 0x2940a68309018e 0x59412d82e10c56 0x1f84499803f01e6 0xac40e8005049a))) (q (q (w 0xee422740a580e6 0x5ac01485991452 0x1b2400288cf021a 0x28ec1268ae50dbe) (w 0x1564514804c8193 0x2a2c0c980450686 0x3340678167057a 0xc140014045800a)) (q (w 0x233c08680c902d6 0xacc0158a3b008a 0x1b2451a86fd0322 0xac41268ae50dbe) (w 0x3cc08b40458556 0x64434a8045060e 0x19641268ae5146a 0x206c052802b103a))))) (q (q (q (q (w 0x11601588171042 0x1ae417806b1041 0x20a435683b7108d 0x11412e806b0ad6) (w 0xfec1c5404580fa 0x19dc3208365071a 0x8f4488811280d7 0x1ec035824d170e)) (q (w 0x96a035c0011032 0x1ac15482b30732 0x96a035c0011032 0x208403580991782) (w 0x15ac410406b8002 0xa64000806b014b 0x29a022c07d008a 0x82c02f8945040a))) (q (q (w 0x1b7c34d814f031e 0x27040b386870d86 0xf042ef862116f2 0x33403187e514de) (w 0x105442e802715e2 0x1f5400281c30276 0x15a412d8499084a 0x149c3e687cf0ad6)) (q (w 0x1143e981f3013e 0x1544233404580fa 0x1364027898f085a 0x24cc012815b02f2) (w 0x13e13e824d0fc2 0x18e39480eb00ad 0x18c13c859d011d 0x8540b280231116)))) (q (q (q (w 0x934404800d119e 0x23e2ce809080d7 0x222c116834f0d7d 0x32c047827900c6) (w 0xaac36f86c900d6 0x104c02782a90562 0x202403d880d001a 0x2eb43ae824d15ca)) (q (w 0x1824315880b1022 0x7ba027c8131012 0x5ec2b284d902b2 0x18e3f08933004a) (w 0x1c843b4842b023d 0x1aec1268b330d26 0xe44013834080d7 0x1ac13186cf0356))) (q (q (w 0xaac51a86df0dfa 0x14843ef880d00c6 0x9f4572821d0a36 0x9e403824d067e) (w 0x98c0d58c0b1465 0x64436f873d00d6 0x203403182ab146a 0x2b9428d85210fbe)) (q (w 0x9c126833f04fa 0x9e403880b009e 0x13e14b850116f1 0x126c031c58f1225) (w 0x20402788d702b6 0x2e42b282e30856 0x9f4012817b02f2 0x9343c3846f15ca))))))) (q (q (q (q (q (q (w 0x202c3ef880d004e 0x201c03e87cb100a 0x16a42914027808a 0x11dc11b85d70bb2) (w 0x2d44204836502fe 0x220424782e30a1e 0x8ec40880f5062e 0x2b9401280cb09d6)) (q (w 0xacc126878708de 0x1f7c4068bc11026 0x1f402287cb1016 0x13c0c54027804e) (w 0x1e1c012824d02b6 0x1cfc013404f88de 0x1232013c0451016 0x9c022c07b042e))) (q (q (w 0xd405286ac804f 0x3bc02a8026806b 0xec32c816100d7 0x3f2040c02700ce) (w 0x32c0888b21047a 0x154356881b082a 0x19c03d80811052 0xac0354081804e)) (q (w 0x19c32c808104ba 0x64010406b804e 0x9c035867b0002 0x24cc17d89848033) (w 0x37a035c0d902ca 0x1d442ed832b0b52 0x8c432286430b12 0xc72040c499152a)))) (q (q (q (w 0x4010408f83da 0x29600680e88123 0x1e60f6807900d5 0x6c205cc0e3004d) (w 0xa4c358804d0926 0x75c2eb858b0b12 0x2c4c17d895f138a 0x8ac0f480490822)) (q (w 0x19c03c806b0eba 0x204c3ef800d00f6 0xec405856b0172 0x644038019004e) (w 0x9c00680f08033 0x30fc15b8152809b 0x62035c7e1119e 0xaa40554019809a))) (q (q (w 0x64052404d8c8a 0xd3c0874019804e 0x3b41b6807b038a 0x23bc02b40278c76) (w 0xdb403d8aef034e 0x251c3a940a58032 0x13c411c82790c0a 0xb3c00d805712f2)) (q (w 0x2d6c12d862b012e 0x64006851f076e 0x75204bc0a50146 0x251c3af84a111b6) (w 0xdc42d285bf020e 0x2d6c2b0855d0036 0x742055c8210c2a 0x2cc15f81fb03d6))))) (q (q (q (q (w 0xce420e8089058e 0x1d7c203801b12f2 0x1ec2f68601175a 0x74205cc62b1042) (w 0x1ca402b82bf121a 0x263c4a382e101ea 0x6340768133128a 0x2e45ad80ab0036)) (q (w 0xac40e803f04b6 0x1c3200dc019001a 0x270401fc0cd019e 0x109420a813b01f6) (w 0x2082055c819007a 0x2ac2b6869d04b2 0x29405180970036 0x53c4df80a68037))) (q (q (w 0x10341e0805f0416 0x1a6c15786e31476 0x3064349832b0d86 0x105406681670d0e) (w 0x27042238b790052 0x10943ea87c7049a 0x1f342b687db0932 0x1f643e7809f0a4e)) (q (w 0xcda00dc0a50036 0x27cc2a284390096 0x12e4de836d0186 0x17e32082cf0515) (w 0x3041a382dd0515 0x44c0ee853b018a 0x594168823d03fa 0x1ec23782650196)))) (q (q (q (w 0x17c12d82b3049a 0x6c025851f16b6 0x77204bc00d0032 0x13ac16880d100e2) (w 0x641b8851f16b6 0x2dc0858162813f 0x27c488834f02fa 0x1ec00086150ac2)) (q (w 0x12c28f8b5b00be 0x17e00c801b001a 0x6402f80ed012d 0x19041b2851680bf) (w 0x96c33b8327005e 0x17c40c856d0132 0x3400c804b1042 0x12c0f9801b0002))) (q (q (w 0x6e00c800d0036 0x29400d80e304b5 0x27140cb81dc805f 0x5f41b8895f03ae) (w 0x58c2b081e90092 0x2628f86150012 0x3341d882190221 0x105413d80290196)) (q (w 0x3bc2128b970276 0x28c24c807b0076 0x294017824d00ce 0x6c00c85430cb2) (w 0xee006804a805f 0x6400d802f0122 0x21c0f580b28037 0x6e00d8044805f)))))) (q (q (q (q (q (w 0x34c0bd80f70d49 0x60c250404b804a 0x51c4a3809b1116 0x48c00682390292) (w 0x8e4006827903ae 0x21c0ce862680bf 0x8e402f81d503d6 0x7ec0e8405f801a)) (q (w 0xde401780b30c4e 0x13c402b841d0112 0x1ec006818300be 0xbe00c801b080e) (w 0x13340d08a0d0ba9 0x143417182b10322 0x4dc09783130a16 0x1d740a682370822))) (q (q (w 0x642a18659005e 0x201440887df101a 0x6c3e58807014a 0x5a4003804a805f) (w 0xacc3c387e1009e 0x2014017825b000f 0x642a187cb014a 0xbe00d8807101a)) (q (w 0x26fc55d404b81c6 0x30fc36681e102de 0x159434988cf0fc2 0x22c035405f8a4a) (w 0x25444080d306aa 0x1ae35386d30e42 0x309428085890099 0x134185805e809b)))) (q (q (q (w 0xc0c32c806b03c6 0x2022026c411049a 0x189c59980ed0012 0x8c44581110196) (w 0x18542a182fb009a 0x93403387df101a 0x6c03d8019001a 0x2403c875c8013)) (q (w 0x2672004c01b00ce 0x634076898f0c4e 0x244c8851f00b2 0x204c052880500f6) (w 0x6430a80670096 0xbc00d8811100e 0xbe00c803b0013 0x313a01dcbc10011))) (q (q (w 0x127c57585dd1382 0xacc2c1870913ae 0x44c11e888a8097 0x32c025880900f6) (w 0x150c159846f00a6 0x204c40887df101a 0x281c041404b900a 0x13ac17d865311ba)) (q (w 0x1f2c033867b0c2a 0x64006802f0096 0x11400d803b0012 0x6e28f82ce8013) (w 0xbe12a84290bcd 0xee5bc839301f5 0x1e1a025c2af14b1 0x362026c46f02f6))))) (q (q (q (q (w 0x1d12029c06f02fa 0x1f8202cc0d501c2 0x15ea02fc8cf0e32 0x192035c5770ae6) (w 0xefc334406f8242 0x1bc0a3407985de 0x113c014868a80df 0xdc11180f30d5e)) (q (w 0xa60af824d000a 0x20e133871f04d1 0x9da043c6b91051 0x1652044c2e9037e) (w 0xa9a045c4e51276 0x24621b87890be6 0x1f2c3e784990fb5 0x211c24c880a812b))) (q (q (w 0x26639b8814812f 0x26e26d84e106a1 0x27e15782b70dbd 0x14c29d81f10b45) (w 0x29600682f280a7 0x2712053c00d12c9 0x341d740ab801a 0x2de00687c88167)) (q (w 0xf4205cc00d03a9 0x3401640c1801a 0x30e00682be805b 0x22d2062c00d03a5) (w 0xa9c02b400d801a 0x22e25d808a8193 0x29c0f480a50641 0x26c2588056814b)))) (q (q (q (w 0x17ac22e409b89c2 0x1b5c1b281b281a3 0x29402480aa81a7 0x130405c4049814e) (w 0xb5c34e803a814b 0x12640c380cf0566 0x1be03781128077 0xd3c0be8b9d00a5)) (q (w 0xf6c13f88ea80a7 0x24c41e40a7843e 0x2e607281148157 0x3662d684d10cc5) (w 0x12a06dc6ad108d 0x1f3206fcc3f0d32 0x1fc4094047808e 0x11e023882281c7))) (q (q (w 0x3a6424807d1035 0x3ae42d807d1045 0x3b63ee807d0f99 0x3c640b807d1065) (w 0x2e6a07bc2e901e5 0x5e2050c2b10142 0x11bc499803701ee 0x3de15982e9140a)) (q (w 0x3ee49982410fc1 0x205a043c087108d 0x38c4034047808e 0xba403a895681fb) (w 0x208403e885880eb 0x63426386ea820f 0x42e17489570a2a 0x4365ad85bd02d9)))))))) (q (q (q (q (q (q (q (w 0x35a087c1951039 0x15ec05886690bb6 0xbdc058c2e900d6 0x4c04640d78142) (w 0x2440a4013863e 0x43436b8056811b 0x45e24d8882821b 0x2d5406880150191)) (q (w 0x30204ec4b5013a 0x1a0400940918122 0x8601087cc8183 0x12aa064c0a10161) (w 0xf4068c02b084a 0x92406581de823f 0x2b42090c2b30b06 0xdb44de801f0a8a))) (q (q (w 0x7e03d8821105e 0x21c091c005015d 0x7e00f8844810f 0x462092c0271041) (w 0x2da008c1030022 0x136c04d40b780ce 0x7204dc2610372 0x63402d855d0b4a)) (q (w 0x16e0508957006e 0x7e4228125003d 0x15b438980171031 0x94409180208233) (w 0x1cb2091c0930012 0xdc431681dd0766 0x496004855b00ae 0x49e1b484170715)))) (q (q (q (w 0x5041be864b083d 0x2e1c0b28135037a 0x4ae25d824d1266 0x4ac15480330249) (w 0x2428f855b0766 0x18b425d86090126 0x172019c01b00ae 0x7741b88247044e)) (q (w 0x3d4038823b01aa 0x1ec4ab8a05031a 0xcc2fb82a680bb 0x6c09380570c5a) (w 0x28c03d81231046 0x464013801f0232 0x21c074401b803e 0x2f2043c01b0067))) (q (q (w 0x128c41b806700a6 0x20d403d88fd010e 0x15b400d88291036 0x32c008401b803e) (w 0x21e18180c48023 0x2e205ec36d0215 0x1f3401080b980ce 0x31630e858315e6)) (q (w 0x17603d812700b9 0x28c32c80c5008e 0xf1441140c59032 0x209400488190242) (w 0x3ba085c0a3018a 0x31408587cd00ce 0x31600f801b1036 0x42e06280170065))))) (q (q (q (q (w 0x77208cc0170189 0x278c07f8105186e 0xadc2d7839d11ce 0x6a412f8c1f055e) (w 0x18740338841000a 0x1f4c41b88470b06 0x6c0858119106a 0x3a200dc0c5003e)) (q (w 0x5e062801b002e 0x31200dc2b3148d 0x5c0788829017a 0x7c02a87ce803f) (w 0x17200bc0c5002e 0x8200fc81b0cb2 0x24c004405d8126 0x5c02e801f104a))) (q (q (w 0x1ac174805a803f 0x16e28f861900fa 0x55c363809f01f5 0x22c42118b410662) (w 0x187403b851d0faa 0xdca02ec619016e 0x14f402b833b0152 0x147c46781651216)) (q (w 0x182403680110c12 0x38c28f86190fb6 0x16c04d852100ba 0x7c05b8017003e) (w 0xcc02a87d28023 0x3b2008c01f0022 0x44074808700aa 0x9c4144011803e)))) (q (q (q (w 0x4600b80110146 0x42432c83030181 0x5e008800b0062 0x204200fc06904b5) (w 0x440058001002e 0xce32c80c0802f 0x16e033822f04d5 0x2c01880b90065)) (q (w 0x6c00f40338022 0x6e008865908be 0x19c03d892100b5 0xcc404801b03e6) (w 0x2c000845f002e 0x34c34040178022 0x23401883030026 0x440058001002e))) (q (q (w 0x23405c87dc8027 0x2a00dc00b0002 0x4c00d801101a6 0x2c0008017011a) (w 0x5e04980138022 0xba4034820704b5 0x5c0048815000a 0x4422f800b0002)) (q (w 0x1ec029805a8037 0x1fc0f9801f80ce 0x117c00980170036 0x4e008800b0002) (w 0xa64422825d049d 0x117c06d82b30016 0x5e00988350022 0x90c08983dd00c9)))))) (q (q (q (q (q (w 0x11bc3ad80cb06ae 0xacc00b860f049a 0x117c009829901b6 0x1f4a00bc0110016) (w 0x4c14c80170172 0x2e008845f0016 0x2a009c1031439 0x5e41334007800e)) (q (w 0x394052401784ca 0x10c42db401b8ebe 0xcc00d88228067 0xc44334814d098e) (w 0x1d41008203041a 0xdc03580170556 0x220407a80a1123e 0x93421f85430016))) (q (q (w 0x150c00280af05d2 0x18045ad80148037 0x4c41285c7133e 0x41c2b6824e802b) (w 0x206400a88230566 0x8ea00ac0130126 0x39408682e10312 0x2b4003885b0b8e)) (q (w 0x10fc2a180150062 0xbf400d80158606 0x150c005801505d2 0x19c02a80ee802b) (w 0x120200dc01501da 0x5a019c6a70da6 0x62a029c24d01f2 0x9341338265004a)))) (q (q (q (w 0xbc424d804a80b7 0x263c104805b184a 0xcc37880531102 0x9941338a45004a) (w 0x96005824d000a 0x1f5407281010d69 0xc401282b7049a 0x19c35b4025887e)) (q (w 0x9603d80250067 0x1ec01280330fb5 0x542a1801b0062 0x313c08088968037) (w 0x1f6c07285cf0a3a 0x29fc126830b0062 0x9600584cf03ee 0xb84154867f0641))) (q (q (w 0x196427e886300b6 0x92025c067099e 0x150c00d80150172 0x5400987cc8037) (w 0x1f72009c0b90036 0x93400488150076 0x70c0d68224802b 0x2bc3e587cd084a)) (q (w 0x66c00280150c3a 0xac1db87fe802b 0x2440a87dd104a 0x270406783b08037) (w 0x10944c6841502be 0x3643e580950f9a 0x5400d861d015e 0x5627e80050c6a))))) (q (q (q (q (w 0x1d4115820d1131 0xa40b28061030a 0x63440284ed01e6 0xba4050891f05fa) (w 0x96c08785270176 0x150c005807b002a 0x5612680130012 0x9c03d8a930539)) (q (w 0x56009801506da 0x12c0fb82f512b9 0x18d400584cf1762 0x6e30e80770a3a) (w 0x239c08a80e11221 0x4443688402804b 0x57c06580cf0d16 0x10943a384151382))) (q (q (w 0x240028815104a 0x2c00a8067049a 0x9e03d80130a86 0x18d4015c67f0091) (w 0x4c27e80670012 0x262a1800b002a 0x3d408880cb0105 0x133c17e80dd05de)) (q (w 0x9c0338303049a 0x542a1800b00f6 0x92004c009021e 0x14400a800900ce) (w 0x18a004c01500ce 0x1324372870b022e 0x16c17184fb099a 0x13c19f82b3009a)))) (q (q (q (w 0x4e126800515ca 0x211c3e98841000d 0x37c04240078012 0x3d41218881069a) (w 0x8cc02080e50476 0x10fc34182290a36 0x4c01880ad0126 0xc40038009015a)) (q (w 0x39404e4013887e 0x4e00980158146 0x1b94292819903dd 0x220401182e302aa) (w 0x2b9400280f50486 0xcfc28d823b049a 0x2ac07287db049a 0x1c0098023821e))) (q (q (w 0x1ec0198031087e 0x3c488823a8027 0x24009807b01ca 0x52c35d811c801f) (w 0x7dc05a89f90752 0x14003851d0a4a 0x133c30e86671762 0x133c0568797000f)) (q (w 0x5430e8031087e 0x4e03d8033001e 0x36c01980310045 0x4e004807b0026) (w 0x934109856901ad 0x24c40c881b001e 0x1f32007c0090026 0x4c03d800f0066))))))) (q (q (q (q (q (q (w 0x21240b08858801f 0x240078019102a 0x1405787d28027 0x5408f8006802b) (w 0x24267819b0f2e 0x1e009861d0c6a 0x28c000827103e5 0x4c00780070016)) (q (w 0x23ac2308484800f 0x149c1748a051022 0x96c06d803d0e7e 0x4c0078009000e) (w 0x111c01f8954800f 0x25c0db8bb31382 0x2400d880b13ca 0x18d40038013001e))) (q (q (w 0x18d4068804a8037 0x4c003801b099e 0x400f812c8037 0x18d400d800b0146) (w 0x60038013001e 0x133c408856b014d 0x406d803d01fa 0x2400980070606)) (q (w 0x125401c4001801e 0x18740028643093a 0x207417482b3070a 0x20140048019104a) (w 0xaa003c001001e 0x1c01087cd00ce 0x3c00c80010c6a 0x84c06b40078012)))) (q (q (q (w 0x64412881b049a 0x2e00780010012 0x84c00585690005 0x93440d881d100a) (w 0x64000882505d2 0x3112005c009001e 0x23c15e80c70822 0x3cc08882e101ea)) (q (w 0xb5406580cd019e 0x2074402800500be 0x9341098067008e 0x20842d3801d00f6) (w 0x206c003825b0a4e 0x2c0048019104a 0x2401a800f0002 0x4003825b100a))) (q (q (w 0x39414e4001801e 0x18437b40078002 0x3cc01482130192 0x117c0028813108e) (w 0xba412280a1049a 0x26c2005c0090002 0xaac09488c3076a 0x3e00280171276)) (q (w 0x3cc01481af0fc1 0x84c06485b1001e 0x117c126806b000a 0x91401b8a050142) (w 0x1e2007c00105d2 0x168403a80c3163a 0x4a449d80610582 0x2c007880b01e6))))) (q (q (q (q (w 0xba40508a0501ea 0x117c004806b000e 0x34477400b8002 0xdbc477400d81aa) (w 0x24ec160805700b2 0x2c07581030252 0x403d807d08be 0x1cc0af80808017)) (q (w 0x212404c869d077a 0x18d415980f7102a 0x2403e845f0016 0x20e2005c0070002) (w 0x1f8402f8a3f098e 0xb0402b80cb0186 0x93416987d51276 0x2403e87d30fba))) (q (q (w 0x2c09481030fb6 0x46c073400f8002 0x14744aa89f90206 0x1f7400784990c3a) (w 0x2c3e587d30faa 0x403e845f000a 0x15f2005c0070012 0x235c19e844d0786)) (q (w 0x1a4c214802f0c46 0x1840018a350d1e 0x16c42a688110fc2 0xb0405880890196) (w 0x2840358007000a 0x4412682d312ae 0x281407a82e9006e 0x16000845f0016)))) (q (q (q (w 0x17d42b18a2f0fa1 0x1e2405987d90bd2 0x2d440a28043017e 0x40c479802d0582) (w 0x1f6c136835b09ca 0x2c00880050f9e 0x3c2002c00108be 0x2c00280eb0116)) (q (w 0x3da002c00108be 0x242007c00108be 0x1f3c136810309ca 0x4002800b001e) (w 0x1394170806e801f 0x11bc06580f30206 0x3c40a80ed01e2 0x117c003800b000a))) (q (q (w 0xcb2002c00100fa 0x40048431133e 0x84c0358002800f 0x15a42b580071022) (w 0x422f82e9049a 0xb0400685a08007 0x24ec03d812900e2 0x2400188470206)) (q (w 0x128a001c0050002 0xe00280030012 0x5417485471179 0xc002800912ae) (w 0xe00280090946 0xc424856b020d 0x1f422f8009000a 0x15400040038002)))))) (w 0x450006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h108 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4101,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨(R (R Z269 u5 5) u14 14),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2299 u173 173),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1601 u91 91),Z2439,Z3644⟩,⟨Z927,(R u100 Z1857 100),Z2753,Z4000⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4129 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),(R Z2061 u120 120),(R u57 Z3112 57)⟩,⟨(R u79 Z346 79),(R u85 Z1481 85),(R Z2353 u14 14),Z3375⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1655 u80 80),Z2541,Z3746⟩,⟨Z985,(R u101 Z1889 101),(R Z2802 u120 120),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,Z1219,Z2124,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u78 Z1529 78),(R u78 Z2374 78),Z3470⟩,⟨(R u79 Z769 79),(R Z1734 u36 36),(R Z2593 u116 116),Z3823⟩,⟨(R u21 Z1050 21),(R u37 Z1912 37),Z2851,(R Z4046 u120 120)⟩⟩,⟨⟨(R u76 Z172 76),Z1294,Z2188,Z3231⟩,⟨(R u78 (R u76 Z496 76) 78),Z1553,Z2413,Z3522⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R Z2644 u116 116),Z3909⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),(R u57 Z2926 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1140 21),Z2011,(R u121 Z2977 121)⟩,⟨(R u78 Z288 78),Z1431,(R u101 Z2311 101),Z3318⟩,⟨(R u79 Z556 79),Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨Z932,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2767,Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1180,(R u57 Z2074 57),Z3129⟩,⟨(R Z377 u136 136),Z1500,(R u78 Z2359 78),Z3417⟩,⟨(R u79 Z657 79),Z1659,Z2553,Z3753⟩,⟨Z1020,(R u101 Z1894 101),Z2812,(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4153,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1232 u120 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3198⟩,⟨Z455,(R u78 Z1536 78),Z2383,Z3491⟩,⟨(R (R u79 Z774 79) u80 80),(R u100 Z1751 100),Z2604,Z3866⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R Z2856 u120 120),Z4066⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z500 76),(R u27 Z1560 27),(R u79 Z2417 79),Z3598⟩,⟨Z901,(R u100 Z1797 100),(R u60 Z2649 60),Z3917⟩,⟨(R Z1102 u150 150),(R u37 Z1970 37),(R u121 Z2930 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),Z2031,(R u121 Z2981 121)⟩,⟨(R Z296 u69 69),(R (R Z1442 u91 91) u124 124),Z2330,Z3323⟩,⟨(R (R u76 Z612 76) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2484 u80 80) u108 108),Z3668⟩,⟨Z955,(R u37 Z1875 37),Z2771,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1196,(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨(R Z403 u80 80),Z1511,Z2366,Z3425⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3765⟩,⟨Z1032,(R u101 Z1901 101),Z2823,Z4037⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1245 57),Z2161,Z3207⟩,⟨(R (R Z480 u12 12) u14 14),(R u78 Z1540 78),Z2390,Z3500⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1755,Z2613,Z3872⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R (R Z2880 u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1336,(R Z2220 u108 108),Z3261⟩,⟨(R u78 Z504 78),(R Z1577 u15 15),(R u79 Z2424 79),Z3609⟩,⟨(R Z907 u20 20),(R u100 Z1801 100),(R u37 (R u21 Z2710 21) 37),Z3984⟩,⟨(R u85 Z1106 85),(R Z1983 u167 167),(R u121 Z2934 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1158 85),(R u100 Z2044 100),(R u121 Z3039 121)⟩,⟨(R u79 Z334 79),(R u21 Z1456 21),Z2341,Z3328⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1641,Z2488,Z3697⟩,⟨Z969,(R u37 Z1880 37),Z2778,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4143,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1203 u20 20),(R u121 Z2106 121),Z3167⟩,⟨(R u1 Z415 1),(R Z1521 u14 14),(R u78 Z2370 78),Z3441⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1704 65) 101),(R Z2589 u116 116),Z3810⟩,⟨(R Z1039 u116 116),(R u37 Z1907 37),Z2830,Z4042⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4164 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1271 121),(R Z2167 u108 108),Z3211⟩,⟨(R u76 Z489 76),Z1544,(R Z2406 u15 15),Z3506⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R (R Z2619 u59 59) u179 179),Z3904⟩,⟨Z1076,(R u101 Z1940 101),(R (R Z2885 u64 64) u184 184),(R Z4075 u120 120)⟩⟩,⟨⟨(R u100 Z186 100),Z1340,(R u37 Z2278 37),Z3294⟩,⟨(R u27 Z532 27),Z1588,(R u79 Z2428 79),Z3635⟩,⟨Z923,Z1811,(R u101 (R u85 Z2736 85) 101),Z3991⟩,⟨(R u85 Z1110 85),(R u101 Z1988 101),(R u121 Z2938 121),(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4102,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨(R u78 Z284 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1606,Z2444,Z3645⟩,⟨Z928,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2764,Z4002⟩⟩,⟨⟨⟨Z35,Z4131,Z35,Z35⟩,(R u85 Z1169 85),Z2064,(R u57 Z3117 57)⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),(R Z2354 u14 14),Z3384⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1656 u80 80),Z2547,Z3749⟩,⟨(R Z988 u91 91),(R u101 Z1890 101),(R Z2803 u120 120),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,Z2126,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),Z1530,(R u78 Z2375 78),Z3471⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1735 u36 36),Z2594,Z3825⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),Z2852,Z4048⟩⟩,⟨⟨(R u100 Z174 100),Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u27 Z1554 27),Z2414,Z3524⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1787 u36 36),(R Z2645 u116 116),Z3913⟩,⟨(R u21 Z1082 21),(R u37 Z1960 37),(R u57 Z2927 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4117,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1141 21),Z2019,(R u121 Z2978 121)⟩,⟨(R u78 Z290 78),(R u76 Z1432 76),(R u101 Z2317 101),Z3319⟩,⟨(R u76 Z594 76),Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z934,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2768,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4135,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨Z395,Z1501,Z2361,Z3418⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1666 1) 37),Z2557,Z3755⟩,⟨Z1021,(R u101 Z1895 101),Z2813,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4154 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3199⟩,⟨Z459,Z1537,Z2385,Z3493⟩,⟨(R (R u79 Z775 79) u80 80),(R u100 Z1752 100),Z2606,Z3868⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),Z2860,Z4068⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2217 u108 108),Z3258⟩,⟨(R u76 Z501 76),Z1562,(R u79 Z2418 79),Z3602⟩,⟨Z903,(R u100 Z1798 100),(R u60 Z2652 60),(R Z3981 u20 20)⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),(R u121 Z2931 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1154 u151 151),(R Z2033 u36 36),(R u121 Z2982 121)⟩,⟨Z300,Z1447,Z2332,Z3325⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2485 u80 80),Z3670⟩,⟨(R u27 Z956 27),(R u37 Z1876 37),Z2773,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1197,(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨(R Z405 u80 80),Z1513,Z2367,Z3427⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3769⟩,⟨Z1036,(R u101 (R Z1904 u69 69) 101),Z2824,Z4039⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2164 u108 108),Z3208⟩,⟨(R (R Z481 u12 12) u14 14),Z1541,Z2394,Z3501⟩,⟨Z830,Z1756,(R (R Z2615 u59 59) u179 179),Z3899⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R (R Z2881 u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u100 Z183 100),Z1337,(R Z2221 u108 108),Z3262⟩,⟨Z505,(R u79 Z1582 79),Z2425,Z3610⟩,⟨Z920,Z1808,(R u37 (R u21 Z2716 21) 37),Z3988⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R u121 Z2935 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),(R u100 Z2048 100),Z3105⟩,⟨(R u79 Z335 79),(R u21 Z1461 21),Z2343,Z3351⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1647,(R u57 Z2490 57),Z3703⟩,⟨Z972,(R u37 Z1882 37),Z2796,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4144 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1213,(R u121 Z2109 121),Z3168⟩,⟨(R Z429 u137 137),(R Z1524 u14 14),(R u78 Z2371 78),Z3447⟩,⟨(R u79 Z761 79),Z1712,(R Z2590 u116 116),Z3816⟩,⟨(R Z1040 u116 116),(R u37 Z1908 37),Z2832,Z4043⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),Z2168,Z3225⟩,⟨(R u78 Z491 78),(R u78 Z1545 78),Z2409,Z3517⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R Z2641 u116 116),Z3905⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),(R u57 Z2923 57),Z4077⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u27 Z1353 27),(R u37 Z2281 37),Z3300⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1589 79),Z2429,Z3637⟩,⟨Z924,Z1817,(R u101 (R u85 Z2742 85) 101),Z3992⟩,⟨(R u85 Z1111 85),(R u101 Z1995 101),(R u121 Z2939 121),(R Z4096 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4114,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨Z286,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2307 101),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u76 Z547 76),Z1608,Z2450,Z3649⟩,⟨Z929,(R (R u100 Z1866 100) u108 108),Z2765,Z4004⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨Z353,(R u85 Z1490 85),Z2356,Z3412⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1657 u80 80),Z2548,Z3750⟩,⟨Z1016,(R u101 Z1891 101),Z2806,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4150 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1222,Z2135,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R u78 Z1532 78),Z2376,Z3475⟩,⟨(R (R u79 Z772 79) u80 80),(R u100 Z1749 100),Z2600,Z3854⟩,⟨(R u85 Z1060 85),(R u37 Z1914 37),(R Z2853 u120 120),Z4049⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z498 76) 78),Z1557,(R u79 Z2415 79),Z3525⟩,⟨Z883,(R Z1788 u36 36),Z2646,(R Z3914 u120 120)⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R u57 Z2928 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4118,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),Z2025,(R u121 Z2979 121)⟩,⟨(R u78 Z291 78),(R u76 Z1434 76),Z2325,Z3321⟩,⟨(R u76 Z599 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z936,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2769,Z4014⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4136,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1191,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R Z400 u80 80),Z1504,(R u78 Z2362 78),Z3420⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1672 1) 37),Z2560,Z3756⟩,⟨Z1026,(R u101 Z1896 101),Z2814,Z4035⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4155 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2142 u58 58) u170 170),Z3205⟩,⟨Z469,(R u78 Z1538 78),Z2387,Z3495⟩,⟨Z797,(R u100 Z1753 100),Z2607,Z3870⟩,⟨(R u85 Z1065 85),(R u101 Z1934 101),Z2862,Z4069⟩⟩,⟨⟨(R u100 Z180 100),Z1322,(R Z2218 u108 108),Z3259⟩,⟨(R u78 Z502 78),(R u27 Z1566 27),Z2420,Z3604⟩,⟨(R Z904 u20 20),(R u100 Z1799 100),(R u60 Z2658 60),(R Z3982 u20 20)⟩,⟨(R u85 Z1104 85),(R u37 Z1972 37),(R u121 Z2932 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),(R Z2034 u36 36),(R u121 Z3036 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1449 21),Z2335,Z3326⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1634,(R (R Z2486 u80 80) u108 108),Z3689⟩,⟨(R Z959 u20 20),(R u37 Z1878 37),Z2776,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1198,(R u121 Z2100 121),Z3158⟩,⟨(R u1 Z408 1),Z1515,(R u78 Z2368 78),Z3428⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3773⟩,⟨(R Z1037 u116 116),Z1905,Z2826,Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2165 u108 108),Z3209⟩,⟨(R u78 (R u76 Z486 76) 78),(R u78 Z1542 78),Z2399,Z3503⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R (R Z2616 u59 59) u179 179),(R Z3900 u20 20)⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),(R (R Z2883 u64 64) u184 184),Z4073⟩⟩,⟨⟨(R u76 Z184 76),Z1338,Z2222,Z3263⟩,⟨Z512,Z1583,(R u79 Z2426 79),Z3613⟩,⟨Z921,Z1809,(R u37 (R u21 Z2719 21) 37),Z3989⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2936 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4127,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨(R u79 Z343 79),(R u21 Z1462 21),Z2346,Z3352⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1653 u80 80),Z2511,Z3742⟩,⟨Z981,(R u37 Z1885 37),Z2797,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1214,Z2112,Z3178⟩,⟨(R u65 Z434 65),(R Z1525 u14 14),Z2372,Z3449⟩,⟨(R u79 Z763 79),Z1729,(R Z2591 u116 116),Z3817⟩,⟨(R Z1041 u116 116),(R u37 Z1910 37),Z2849,Z4044⟩⟩,⟨⟨Z139,(R Z1282 u91 91),(R Z2169 u108 108),Z3226⟩,⟨(R u78 Z492 78),(R u78 Z1546 78),Z2411,Z3519⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R Z2642 u116 116),Z3907⟩,⟨(R u21 Z1078 21),Z1957,(R u57 Z2924 57),Z4078⟩⟩,⟨⟨Z247,(R u27 Z1355 27),(R u37 Z2284 37),Z3306⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1595 79),Z2435,Z3639⟩,⟨Z925,(R u100 Z1845 100),(R u101 (R u85 Z2745 85) 101),Z3996⟩,⟨(R u85 Z1112 85),(R u101 Z1996 101),(R u121 Z2940 121),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4115,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1133 21),Z2009,(R u121 Z2945 121)⟩,⟨(R u78 Z287 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3317⟩,⟨(R u79 Z551 79),Z1609,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨Z930,(R (R u100 Z1867 100) u116 116),Z2766,Z4007⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1171 85),(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨(R Z376 u136 136),Z1496,Z2358,Z3415⟩,⟨(R u78 Z651 78),(R Z1658 u80 80),Z2551,Z3752⟩,⟨Z1018,(R u101 Z1892 101),Z2811,(R (R Z4030 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1225,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3196⟩,⟨(R u65 Z449 65),Z1533,Z2382,Z3488⟩,⟨(R (R u79 Z773 79) u80 80),(R u100 Z1750 100),Z2601,Z3865⟩,⟨(R u85 Z1061 85),(R Z1931 u166 166),(R Z2855 u120 120),Z4065⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z499 76),(R u27 Z1558 27),Z2416,Z3546⟩,⟨Z900,(R u100 Z1796 100),Z2648,Z3916⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4119,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),Z2026,(R u121 Z2980 121)⟩,⟨(R u78 Z293 78),(R u76 Z1437 76),Z2329,Z3322⟩,⟨(R u76 Z605 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2483 u80 80) u108 108),Z3666⟩,⟨(R u27 Z954 27),(R u37 Z1873 37),Z2770,Z4016⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4137 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1192,Z2086,(R u121 Z3138 121)⟩,⟨(R Z401 u80 80),Z1507,(R u78 Z2365 78),Z3424⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3757⟩,⟨Z1027,(R u101 Z1898 101),Z2815,Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3206⟩,⟨Z479,Z1539,Z2388,Z3496⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u100 Z1754 100),Z2610,Z3871⟩,⟨(R u85 Z1066 85),(R u101 Z1935 101),Z2863,Z4070⟩⟩,⟨⟨(R u76 Z181 76),Z1335,(R Z2219 u108 108),Z3260⟩,⟨(R u78 Z503 78),(R u27 Z1571 27),(R u79 Z2421 79),Z3608⟩,⟨(R Z906 u20 20),(R u100 Z1800 100),Z2700,Z3983⟩,⟨(R u85 Z1105 85),(R u37 Z1974 37),(R u121 Z2933 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),(R u100 Z2042 100),(R u121 Z3037 121)⟩,⟨(R u79 Z331 79),(R u21 Z1452 21),Z2340,Z3327⟩,⟨(R (R u76 Z615 76) u108 108),Z1637,(R (R Z2487 u80 80) u108 108),Z3696⟩,⟨Z968,(R u37 Z1879 37),Z2777,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,(R u121 Z2102 121),Z3166⟩,⟨(R u1 Z414 1),Z1518,Z2369,Z3430⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R Z2588 u116 116),Z3774⟩,⟨(R Z1038 u116 116),(R u37 Z1906 37),Z2829,Z4041⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4163 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1268 121),(R Z2166 u108 108),Z3210⟩,⟨(R u76 Z488 76),(R u78 Z1543 78),(R Z2404 u15 15),Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R (R Z2618 u59 59) u179 179),Z3901⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R (R Z2884 u64 64) u184 184),Z4074⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1339,Z2276,Z3293⟩,⟨(R u27 Z528 27),(R u79 Z1587 79),(R u79 Z2427 79),Z3632⟩,⟨Z922,Z1810,(R u37 (R u21 Z2720 21) 37),Z3990⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2937 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨(R u79 Z344 79),(R u85 Z1475 85),(R Z2351 u14 14),Z3372⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1654,(R u121 Z2516 121),Z3745⟩,⟨(R Z983 u91 91),(R u37 (R Z1888 u5 5) 37),Z2798,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z87,Z4147,Z87,Z87⟩,Z1216,Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1527,(R u78 Z2373 78),Z3469⟩,⟨(R u79 Z764 79),Z1732,Z2592,Z3820⟩,⟨(R u21 Z1046 21),(R u37 Z1911 37),Z2850,Z4045⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z1288,Z2170,Z3227⟩,⟨Z495,Z1548,(R u79 Z2412 79),Z3521⟩,⟨(R u85 (R u65 Z868 65) 85),Z1784,(R Z2643 u116 116),Z3908⟩,⟨(R u21 Z1080 21),Z1958,(R u57 Z2925 57),Z4081⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u27 Z1358 27),(R u37 Z2290 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u76 Z542 76),(R u79 Z1599 79),Z2437,Z3641⟩,⟨Z926,(R u100 Z1851 100),(R u101 (R u85 Z2746 85) 101),Z3998⟩,⟨Z1128,(R u101 Z1997 101),(R u121 Z2941 121),Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
