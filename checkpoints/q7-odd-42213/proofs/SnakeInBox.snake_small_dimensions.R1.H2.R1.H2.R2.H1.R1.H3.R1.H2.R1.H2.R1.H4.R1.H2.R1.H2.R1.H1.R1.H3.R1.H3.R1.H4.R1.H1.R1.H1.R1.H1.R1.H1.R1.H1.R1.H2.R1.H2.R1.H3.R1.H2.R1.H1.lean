import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353804124246) (lf 57349) (lf 57349)) (lf 12684992653) (lf 53331750395921) (lf 67076786634802)) (node (lf 86321394720901) (lf 33538661720085) (lf 8255152219) (lf 140204578693311)) (node (lf 118209782161559) (lf 4094124061) (lf 9445746397716005126304) (lf 3178801)) (node (lf 125906229436549) (lf 127008023044231) (lf 13429734148748914294828) (lf 92369177608216))) (node (node (node (lf 2508919334607006007301) (lf 138553901154406) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 16040468655) (lf 1080987069898670224) (lf 17114783959)) (node (lf 7674638256168252833928) (lf 828761849185206420) (lf 68725987057693) (lf 141303956250849)) (node (lf 6789122479188201341064) (lf 103915996946589) (lf 130307497435301) (lf 3162443)) (node (lf 96218610196615) (lf 1695949) (lf 1957999) (lf 123155772080156))) (node (node (lf 10134560903) (lf 3288670225) (lf 1810629) (lf 16980599003)) (node (lf 29139004465171) (lf 9076626847213796245654) (lf 16980353181) (lf 3293449)) (node (lf 121508719730843) (lf 140200551833775) (lf 127008828350631) (lf 3244383)) (node (lf 22542538801160) (lf 15906611405) (lf 132507191861423) (lf 2080894))) (node (node (lf 1677795333) (lf 3959857203) (lf 14430036119) (lf 1153060609606910140)) (node (lf 10537312389) (lf 1116994424494424216) (lf 140202699612375) (lf 3195173)) (node (lf 55528357437477) (lf 13758931077) (lf 136904835899561) (lf 3285391)) (node (lf 1532079) (lf 14027448463) (lf 132507192107241) (lf 131953475846196)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 62128917192721) (lf 2023603)) (node (lf 918828892453707908) (lf 32988905898004) (lf 16846135515) (lf 9445881521099733975230)) (node (lf 963853893275631750) (lf 4094074909) (lf 15504023779) (lf 3227955)) (node (lf 1368103) (lf 5436399685) (lf 132507057823949) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 5839151123) (lf 16577650871)) (node (lf 3422740499) (lf 34638307581975) (lf 12839492372788972978204) (lf 1157563659344281824)) (node (lf 102814874558611) (lf 851282596235411612) (lf 1062975421309026468) (lf 3293515)) (node (lf 127004935774343) (lf 1679437) (lf 69826572574799) (lf 138548935098396))) (node (node (lf 13355835527) (lf 91882494582086001678942224) (lf 120960373522580) (lf 16846119099)) (node (lf 29139004465157) (lf 101717107974297) (lf 69825498701915) (lf 3293461)) (node (lf 6936696433977169445004) (lf 139650796011694) (lf 8781695141208057757862) (lf 3342687)) (node (lf 128105521160357) (lf 5436465223) (lf 1080995317645164718) (lf 123156577386536))) (node (node (lf 2751668233) (lf 11289668611578937106450) (lf 1843415) (lf 2089087)) (node (lf 1237015) (lf 4228341811) (lf 1843297) (lf 3162407)) (node (lf 55528894341157) (lf 1630279) (lf 1117024664621465768) (lf 3187075)) (node (lf 4094042157) (lf 16040845519) (lf 9445818464107210014928) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 3154436111) (lf 132505178595473) (lf 1859795)) (node (lf 113261375774854) (lf 103915996995749) (lf 16846119067) (lf 141304359002361)) (node (lf 13745371906056) (lf 8389107741) (lf 59930162274341) (lf 3178821)) (node (lf 56628540153895) (lf 5369282628) (lf 132507057627309) (lf 136349643374616))) (node (node (lf 13221798021) (lf 1450033) (lf 1728659) (lf 1153058410315186360)) (node (lf 10403094675) (lf 34088551759894) (lf 139103053766813) (lf 3227907)) (node (lf 119859250954395) (lf 8523341883) (lf 61029808136231) (lf 3342675)) (node (lf 1035923583082487942) (lf 6241755205) (lf 13503521126143398363182) (lf 1490998))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 47834326425623) (lf 68727664902236)) (node (lf 99516339626131) (lf 136901614297241) (lf 69825364451415) (lf 3227927)) (node (lf 8117414155484147122316) (lf 507952) (lf 132506789404901) (lf 3178861)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 62129856946225) (lf 136350717116456))) (node (node (lf 92919001325703) (lf 12550856883) (lf 2040033) (lf 69827176546366)) (node (lf 47830433718279) (lf 16845873339) (lf 6510329936) (lf 3309863)) (node (lf 10773348927599370608644) (lf 5839052807) (lf 62129722662989) (lf 92368640737296)) (node (lf 7315234853) (lf 1712209) (lf 9445818464106941382832) (lf 131953610063926)))) (node (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 4058562945784431820814) (lf 132506252353681) (lf 17114800375)) (node (lf 7674566190327676371080) (lf 101716973625493) (lf 53332555816989) (lf 141304358969569)) (node (lf 1677885448) (lf 95509714816837451367415836) (lf 55531914428452) (lf 3162439)) (node (lf 10846928735012546469894) (lf 647245) (lf 139104127393965) (lf 92369446043676))) (node (node (lf 4764803079) (lf 3288703017) (lf 1810643) (lf 8389615675)) (node (lf 7748434236364146507923) (lf 105015642742935) (lf 123709890863261) (lf 3318163)) (node (lf 51131384569877) (lf 69823216705591) (lf 60480052314150) (lf 3277149)) (node (lf 22542605918217) (lf 14027432133) (lf 132507192058063) (lf 1884262))) (node (node (lf 2751537159) (lf 1080961229026328744) (lf 47834259308566) (lf 139105067180253)) (node (lf 10537345173) (lf 136901614182553) (lf 12913288357382577635406) (lf 3244315)) (node (lf 88521156264080) (lf 5167947781) (lf 132506789404841) (lf 3342701)) (node (lf 483373) (lf 4058707078566841466894) (lf 62129789829168) (lf 117659824472116))) (node (node (lf 684626317392527492) (lf 1482805) (lf 136354475983000) (lf 141304358985919)) (node (lf 10256632912558071889926) (lf 16845856923) (lf 15101304993) (lf 3244331)) (node (lf 99517145063557) (lf 12027736550504854511622) (lf 62129722466349) (lf 131951059927056)) (node (lf 15906250925) (lf 53331750412305) (lf 1007667) (lf 123159664394326))))) (node (node (node (node (node (lf 155653) (lf 138552827412566) (lf 155653) (lf 155653)) (lf 15906349229) (lf 7584096337) (lf 2056439)) (node (lf 95118293082253) (lf 32988906012708) (lf 6376087635) (lf 140203773386943)) (node (lf 118209782145171) (lf 8389107771) (lf 1859683) (lf 3211569)) (node (lf 810742502202318980) (lf 117661570228358) (lf 13429788193594314162220) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 1080987069898653840) (lf 17114783927)) (node (lf 1204243) (lf 846776247694688404) (lf 68725718491165) (lf 1157564759124410608)) (node (lf 1270046982634954770) (lf 139100905971885) (lf 1062977070778040516) (lf 3195211)) (node (lf 127005338443943) (lf 1794253) (lf 69826572574823) (lf 125354795368476))) (node (node (lf 11208302727) (lf 7583703081) (lf 1810581) (lf 16980598971)) (node (lf 15944596496389) (lf 9076653869361651826838) (lf 9298167940976811278492) (lf 3178773)) (node (lf 103914654638229) (lf 105015844192430) (lf 131407143297191) (lf 3277151)) (node (lf 26391030841352) (lf 15906480269) (lf 140203773452495) (lf 98967321215016))) (node (node (lf 2751537157) (lf 3557187603) (lf 118211661586583) (lf 1153060609606779068)) (node (lf 12147990677) (lf 4228358203) (lf 140202699579599) (lf 3227941)) (node (lf 29139809902597) (lf 125907840311429) (lf 136905372803241) (lf 3309935)) (node (lf 12483674284) (lf 14966972615) (lf 141303419363565) (lf 136351522422836)))) (node (node (node (node (lf 1204357) (lf 131956428636256) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 101553901350691461298487312) (lf 2056419)) (node (lf 113809185431687) (lf 103916265447603) (lf 14832853147) (lf 9445881521099197104318)) (node (lf 963870385950048390) (lf 8389107765) (lf 15436906723) (lf 3277117)) (node (lf 30239724216359) (lf 4765294601) (lf 132507057823917) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 138555109113976) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1522266157846519826) (lf 2039929)) (node (lf 5570224147) (lf 34088551858214) (lf 12839492374438441746460) (lf 3162371)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3342667)) (node (lf 127005875364007) (lf 5436448837) (lf 69826572574767) (lf 139648446742556))) (node (node (lf 11208417415) (lf 132503030849705) (lf 1761367) (lf 1144052860663316666)) (node (lf 10182728842672787832836) (lf 136901614297269) (lf 53332690001999) (lf 3326229)) (node (lf 8117288054694580748428) (lf 4228358193) (lf 9076843046387410583718) (lf 3228003)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 1144046262788145326) (lf 125355600674856))) (node (node (lf 79790579942186610048679940) (lf 12282405043) (lf 2040023) (lf 69827243663423)) (node (lf 30238247673875) (lf 12819341499) (lf 53332690051153) (lf 3211559)) (node (lf 55528894275589) (lf 5839118407) (lf 1117024664621449384) (lf 3219847)) (node (lf 3288702989) (lf 14966972559) (lf 9445818464107210014896) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 126459138850916) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 132506252353741) (lf 1859763)) (node (lf 114909770817679) (lf 103915996995733) (lf 9224371956933029675162) (lf 141304359002353)) (node (lf 1677901844) (lf 68723570810925) (lf 59380406698052) (lf 3227973)) (node (lf 56627600613383) (lf 4698177544) (lf 139104127590605) (lf 138548666662936))) (node (node (lf 1105927) (lf 3288719401) (lf 14698602707) (lf 2056315)) (node (lf 12013707411) (lf 105015777091751) (lf 15101305037) (lf 3252619)) (node (lf 119859250946194) (lf 4228309039) (lf 60480052543558) (lf 3178845)) (node (lf 1035927981531652230) (lf 7315497029) (lf 13503584177088541343790) (lf 1753174))) (node (node (lf 1122313) (lf 132503030833297) (lf 52232641372183) (lf 68727664902204)) (node (lf 10537312403) (lf 101716973658265) (lf 69825364418639) (lf 3277079)) (node (lf 8117414157133615890572) (lf 491568) (lf 136904835916005) (lf 3244397)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 62129856716849) (lf 138549740404776))) (node (node (lf 84122371432581) (lf 12282388627) (lf 1843353) (lf 69827176415294)) (node (lf 47832447000599) (lf 12819325083) (lf 6510313552) (lf 3326247)) (node (lf 99517413531813) (lf 6912794631) (lf 62129722662957) (lf 100065222246416)) (node (lf 7315365933) (lf 6510223439) (lf 9445818463007429755056) (lf 136351656640566)))) (node (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 1080987069898670284) (lf 16712130791)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 68725718605853) (lf 141304358904033)) (node (lf 10805780631) (lf 103916399665309) (lf 59380406452260) (lf 3211591)) (node (lf 10847144907794660253702) (lf 745549) (lf 1080994217999302828) (lf 98966515908636))) (node (node (lf 2617434119) (lf 62125695672361) (lf 1728709) (lf 8523833435)) (node (lf 1220629) (lf 7010591510958326464662) (lf 139103322218653) (lf 3326211)) (node (lf 51131384569869) (lf 69823216672815) (lf 131407277777095) (lf 3293533)) (node (lf 26940786663433) (lf 15906513101) (lf 132507192058031) (lf 1966192))) (node (node (lf 13745036271621) (lf 1080961229026328720) (lf 51682885550102) (lf 139105067180221)) (node (lf 99516071190661) (lf 833265998702641304) (lf 140202833862875) (lf 3293467)) (node (lf 123156108116120) (lf 6778560517) (lf 136904835915945) (lf 3162479)) (node (lf 163831125229612) (lf 14027448519) (lf 508967238280806448) (lf 123157382692916))) (node (node (lf 756688309476966532) (lf 33538661834789) (lf 1794139) (lf 141304358887615)) (node (lf 10256777044238822162438) (lf 9224227824150620029082) (lf 123709890896033) (lf 3260715)) (node (lf 125906229469349) (lf 127008023109831) (lf 68726792429645) (lf 139647641436176)) (node (lf 12684992677) (lf 6510223437) (lf 811091) (lf 125358687682646))))) (node (node (node (node (node (lf 155655) (lf 139652339056726) (lf 155655) (lf 155655)) (lf 15906218125) (lf 6510223377) (lf 2023651)) (node (lf 112710479126669) (lf 32988906012692) (lf 8255168603) (lf 9445881521099734106334)) (node (lf 118209782145159) (lf 68723570860085) (lf 6913040483) (lf 3244337)) (node (lf 1026915284316102788) (lf 126457663250566) (lf 13429788191944442740780) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 136355548954736) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 1728595) (lf 16577781975)) (node (lf 1543675923) (lf 846777897163456660) (lf 12839366271999406604316) (lf 1157564759124345056)) (node (lf 1270064576834273307) (lf 139100905971869) (lf 1062977070778040484) (lf 3244363)) (node (lf 100616656707719) (lf 1794255) (lf 62129856897103) (lf 126454307012636))) (node (node (lf 13355786375) (lf 62125695639569) (lf 1613973) (lf 17114816731)) (node (lf 29139004497941) (lf 9076653868811560468630) (lf 1826911) (lf 3227925)) (node (lf 103914654638221) (lf 139650796044470) (lf 9076870068535266394310) (lf 3293535)) (node (lf 26391030824968) (lf 8707854109071898083468) (lf 140203773452463) (lf 100066832859176))) (node (node (lf 1677860873) (lf 3959873587) (lf 122609976533143) (lf 1139548160517701820)) (node (lf 12147925125) (lf 4094124083) (lf 1008928926708973774) (lf 3309861)) (node (lf 55528894308389) (lf 15369543813) (lf 1080992019110461608) (lf 3342703)) (node (lf 1417261) (lf 16040714439) (lf 132507192107185) (lf 138550545711156)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 132506252353743) (lf 2056403)) (node (lf 113811198713999) (lf 101716973740197) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 1253401) (lf 4094009373) (lf 1876069) (lf 3277119)) (node (lf 56628003282983) (lf 5436399625) (lf 139104396091597) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 139654620758136) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 1761491) (lf 17249018103)) (node (lf 3025491222364862709779) (lf 34088551858198) (lf 16980353243) (lf 3187075)) (node (lf 102265051635858) (lf 1564735) (lf 1892455) (lf 3178833)) (node (lf 127005875298439) (lf 6241787981) (lf 69826438291535) (lf 1376296))) (node (node (lf 13355901063) (lf 132503030849681) (lf 52232641470535) (lf 2072701)) (node (lf 10182836931262867980292) (lf 101717107875993) (lf 69825498701911) (lf 3162391)) (node (lf 8117414157133615939732) (lf 4161241136) (lf 9076870068535266164902) (lf 3309923)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 1974385) (lf 126455112319016))) (node (node (lf 84122371432583) (lf 12550840499) (lf 1761433) (lf 69826438225983)) (node (lf 47830433718291) (lf 12685107379) (lf 53332622934096) (lf 3227943)) (node (lf 10773132750418941878276) (lf 6912860231) (lf 1941613) (lf 83572547584016)) (node (lf 7315267629) (lf 16040714383) (lf 8892402629997261095088) (lf 125356540198966)))) (node (node (node (node (lf 1409359877) (lf 131956697071716) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 123709085556881) (lf 1728691)) (node (lf 97317584773261) (lf 103916265447589) (lf 1810525) (lf 141304359002337)) (node (lf 13745371906056) (lf 68723570810909) (lf 59380406698020) (lf 3293509)) (node (lf 56628540203047) (lf 5369282568) (lf 139104127590573) (lf 139648178307096))) (node (node (lf 1543577607) (lf 62125695688745) (lf 14430134419) (lf 8523849851)) (node (lf 14161191059) (lf 105015777091735) (lf 16980386013) (lf 3260675)) (node (lf 1286173) (lf 8523341879) (lf 60480052543526) (lf 3195229)) (node (lf 1384489) (lf 7315628109) (lf 13503584176538181550126) (lf 1835104))) (node (node (lf 22541666164743) (lf 132503030800529) (lf 51682885648454) (lf 68727664771132)) (node (lf 12147925139) (lf 136901614280873) (lf 12913153249393756520526) (lf 3293463)) (node (lf 88521223381137) (lf 1613893) (lf 128108608659625) (lf 3260781)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 62129722499121) (lf 139649252048936))) (node (node (lf 92919001325701) (lf 12550824083) (lf 2039961) (lf 69826371108926)) (node (lf 47832446984211) (lf 16845889723) (lf 15101321377) (lf 3162411)) (node (lf 95119098552453) (lf 56630687948871) (lf 68727060930637) (lf 125353990062096)) (node (lf 11879686309) (lf 7583965263) (lf 1007715) (lf 138550679928886)))) (node (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 1008921229322190992) (lf 16712130743)) (node (lf 7674638256168252850316) (lf 846777897163571364) (lf 68725987057741) (lf 141304224751857)) (node (lf 10268893321) (lf 139100906021045) (lf 130307766132901) (lf 3293511)) (node (lf 10847144912193109417990) (lf 745551) (lf 1135039063399170220) (lf 100066027552796))) (node (node (lf 4764917767) (lf 3288702993) (lf 1728661) (lf 8523833403)) (node (lf 15944596496403) (lf 9076653869361651925158) (lf 16980353229) (lf 3350935)) (node (lf 270231922305826828) (lf 11732696719070832541742) (lf 131407277777063) (lf 3342685)) (node (lf 26940786647049) (lf 15906480325) (lf 140203907735759) (lf 2031736))) (node (node (lf 1140924421) (lf 1466419) (lf 14967038151) (lf 141304224653501)) (node (lf 12147957909) (lf 1116994424628740248) (lf 140202833862871) (lf 3326235)) (node (lf 1351717) (lf 1459221259950268420) (lf 136905372803301) (lf 3211631)) (node (lf 1433773) (lf 14966989007) (lf 62129789599792) (lf 125356405981236))) (node (node (lf 756688309946753158) (lf 33538661834773) (lf 6376104027) (lf 140204578824415)) (node (lf 100615582834835) (lf 1548349) (lf 15101206689) (lf 3309867)) (node (lf 125905424130181) (lf 118211393151111) (lf 68726792429613) (lf 85772107743256)) (node (lf 11611185293) (lf 7583965261) (lf 811059) (lf 126458199326806))))) (node (node (node (node (node (lf 141838207991812) (lf 125359358771296) (lf 141838207991812) (lf 141838207991812)) (lf 1433647) (lf 7583965201) (lf 2023635)) (node (lf 112711552966797) (lf 29140413874196) (lf 4501428942933745877018) (lf 9445881521099734106302)) (node (lf 819738705199775878) (lf 4094074925) (lf 194620404039779) (lf 3326257)) (node (lf 1026919682631049348) (lf 126458200121478) (lf 139104396091621) (lf 117657945423896))) (node (node (node (lf 11074084997) (lf 138554572243056) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 6107619411) (lf 16577781943)) (node (lf 3422724115) (lf 1499191) (lf 12839492374438441861148) (lf 1157564758855909600)) (node (lf 1270064576834265106) (lf 139100905906333) (lf 1044961022799544484) (lf 3260747)) (node (lf 127005875314855) (lf 14631420108) (lf 62129856897071) (lf 131951865233436))) (node (node (lf 11208351879) (lf 7583703057) (lf 14832672917) (lf 17114816699)) (node (lf 29138736029701) (lf 101717107974313) (lf 53332690034775) (lf 3277077)) (node (lf 103914386137229) (lf 139650796044462) (lf 9076870068535266394278) (lf 3318163)) (node (lf 101716705222823) (lf 1695823) (lf 131407143362735) (lf 117659019165736))) (node (node (lf 2751602697) (lf 3691405331) (lf 9076798001593970114710) (lf 1153060608667254972)) (node (lf 6641530511650192507012) (lf 8254890043) (lf 1144036915530088654) (lf 3326245)) (node (lf 55528088969221) (lf 125358017388676) (lf 1117020816129425576) (lf 3252619)) (node (lf 3288703013) (lf 13893165199) (lf 141303419347177) (lf 139650057355316)))) (node (node (node (node (lf 9798992004) (lf 138553498501216) (lf 9798992004) (lf 9798992004)) (lf 4228243495) (lf 123709085573265) (lf 2056371)) (node (lf 113261375783055) (lf 101716973740181) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 13745439023113) (lf 8389107757) (lf 55531981545509) (lf 3350935)) (node (lf 30239321546759) (lf 5436383241) (lf 139104396091565) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 139654889193596) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 1794259) (lf 17249018041)) (node (lf 10134659219) (lf 30239925518358) (lf 14832853149) (lf 3195139)) (node (lf 119857237680274) (lf 4228341815) (lf 56631493189671) (lf 3277139)) (node (lf 819750800968704134) (lf 7315529805) (lf 69826438291503) (lf 1474612))) (node (node (lf 13356032135) (lf 97318390276241) (lf 52232641470487) (lf 68726792364093)) (node (lf 99516071190675) (lf 136901614297257) (lf 69825498701903) (lf 3211543)) (node (lf 8117414157133615939724) (lf 507964) (lf 9076870067985174806694) (lf 3342691)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 62129856946257) (lf 131952670539816))) (node (node (lf 92918464454791) (lf 12148170899) (lf 16711950551) (lf 69827176546398)) (node (lf 30238247673863) (lf 12685107355) (lf 6510329948) (lf 3260711)) (node (lf 10773348923201055662084) (lf 6912925767) (lf 68727060930661) (lf 1179664)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 9445818464107209818288) (lf 126456051843126)))) (node (node (node (node (lf 2483101701) (lf 136354743648356) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 132505178579089) (lf 1126035161941164210)) (node (lf 6493974569610265067656) (lf 103916265447573) (lf 68725987057755) (lf 141304358969585)) (node (lf 1677901832) (lf 68723570745373) (lf 486444291670442020) (lf 3342661)) (node (lf 56628540137479) (lf 5369266184) (lf 130307497500845) (lf 1277980))) (node (node (lf 2617319431) (lf 7583703087) (lf 14698569875) (lf 8389615707)) (node (lf 10403111059) (lf 101717107859607) (lf 15101304989) (lf 3293443)) (node (lf 33537050976269) (lf 8523341871) (lf 56631426072614) (lf 3244381)) (node (lf 26940786663461) (lf 3984911095072614285324) (lf 140203907735783) (lf 1867876))) (node (node (lf 1677795335) (lf 797232803100295312) (lf 51682885648406) (lf 68726725247036)) (node (lf 99516339658901) (lf 136901614280857) (lf 12913288357932669026382) (lf 3326231)) (node (lf 123705863938193) (lf 6778626117) (lf 136905372803303) (lf 3309933)) (node (lf 385069) (lf 7449731087) (lf 62129789829200) (lf 100067638165556))) (node (node (lf 92919001391241) (lf 837769598330101906) (lf 16711950489) (lf 141304358985951)) (node (lf 47832446984199) (lf 12550824091) (lf 15101305041) (lf 3195179)) (node (lf 125905692598437) (lf 56630687883271) (lf 68727060930605) (lf 126453501706256)) (node (lf 12685025453) (lf 62128917192783) (lf 1007699) (lf 139650191573046)))) (node (node (node (node (lf 4630814725) (lf 136354877866086) (lf 4630814725) (lf 4630814725)) (lf 11879702671) (lf 1080978823360118928) (lf 17114783975)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 53332555702301) (lf 141304224686305)) (node (lf 12416393353) (lf 139100906021021) (lf 128108474179749) (lf 3342663)) (node (lf 100617059377319) (lf 181425459019852) (lf 1135037413527748780) (lf 117658213859356))) (node (node (lf 4765048839) (lf 7583703085) (lf 14161584277) (lf 17114833147)) (node (lf 29138736029715) (lf 9076653869361651925142) (lf 14832738461) (lf 3211529)) (node (lf 103914654638235) (lf 140200551866551) (lf 128108608413863) (lf 3211615)) (node (lf 26391030841380) (lf 13758931085) (lf 140203907735727) (lf 2064508))) (node (node (lf 22541666164741) (lf 3691421747) (lf 16577650887) (lf 1153060609606910172)) (node (lf 99516339626117) (lf 1116994424628641944) (lf 140202833862863) (lf 3178789)) (node (lf 29140078370853) (lf 15369609413) (lf 132506789388457) (lf 3244399)) (node (lf 1532077) (lf 16040730831) (lf 62129655382064) (lf 126455917625396))) (node (node (lf 756688309946753156) (lf 29140480991253) (lf 6241869907) (lf 140204578824383)) (node (lf 100615582834823) (lf 4094124085) (lf 17248821409) (lf 3326251)) (node (lf 125906229502117) (lf 127007486173319) (lf 68726792233005) (lf 1245208)) (node (lf 15906218149) (lf 62128917192781) (lf 679987) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb0a418c36f08a9 0xafa15dc2bb0c12 0x5e415242c384d6 0x18d4339483381be) (w 0x20de2fb8672906b 0x116a41cc36f0725 0x184c2a3483b86de 0x168c338483d8c12)) (q (w 0x5ec0b9859a907f 0x185421f83bd0546 0x224045809a9083 0x19408b408b874e) (w 0x21162fc82ac9087 0x17fc22b48478ce6 0x212e12f82ac9093 0x1952426c63f0cbd))) (q (q (w 0x1d84377484f8c6a 0x2146301865e8ddf 0x2132429c5050a65 0x1f543e987cb0b0e) (w 0x1dac39148558f9e 0x1d563b0875490af 0x198a42cc63f0cc5 0x216e34a863f0646)) (q (w 0x115442ec5f70cdd 0x218631f866090bf 0x2162431c3350ce5 0x1b3c07c48658d2a) (w 0x219e0b981e28d9f 0xaaa434c0dd0f35 0xa1a108c2150422 0x15b4332421584be)))) (q (q (q (w 0x161c333486b892a 0x1b5635c86d490db 0x1ca2437c0dd0fcd 0x76c1cf86fd0e8e) (w 0x21ce2df81e290e3 0xa7a43ac1a50581 0x21e606a887784de 0x217a43dc0d5001d)) (q (w 0x1bfa1e9c3d307ae 0xafa1ebc1db0d7a 0x17f428c46ff8c46 0x21fe192866290fb) (w 0x1b42440c32d06a1 0x36443446d18ece 0x1f0c16687d690d3 0xb4c16487c49107))) (q (q (w 0xb343ce48839106 0x1af436b48858f32 0x78a07cc0f90daf 0x1334278488783ea) (w 0x130431f887e9113 0x69c313854c9117 0x223e192829e911b 0x78a448c19f0575)) (q (w 0x15bc3c54893867e 0xa8c30a8448912b 0x18643488630912f 0x226e16a86309133) (w 0x19ca44ec56d0ccd 0x1854160489f8c76 0x1bf40ed48a18c0e 0x1ae60f286b90dfb))))) (q (q (q (q (w 0x19d2451c4b510c9 0x4ac24948a58b46 0x20dc22b412b886e 0x22a631482c0914f) (w 0x3a447c26b111d 0x1fdc455c0ff01fa 0x22be12f8284915b 0x21ea458c1650511)) (q (w 0x128432a487b81ca 0x167c2f686a49167 0x22de1218350916b 0x1e1245cc23106a5) (w 0x1f5a45dc7830596 0x22ee45d82d105ae 0xaaa45ec33506a1 0x59414148bf866a))) (q (q (w 0x230e32486169183 0x17e432a48c5885e 0x23262668454918f 0x1334465c40309e1) (w 0xe7c42b875c919b 0xcdc468c5b1119f 0x235621288c891a7 0x218a46bc31106a5)) (q (w 0x236626688bf0bf2 0x1a1246dc25f0555 0x19c3b648dd8c7e 0x23863b386b091bf) (w 0x1672471c0070df2 0x2396291852703fe 0x149c32e84450549 0x78a32ec17b0a4a)))) (q (q (q (w 0x5940df48e78646 0x23ae017818291d3 0x239a476c4950891 0x23be14f88e7863a) (w 0xe7c00388e10e49 0x23c62b6865291c3 0x2392479c8670541 0x15bc2ef48e586ca)) (q (w 0x23de12f828291eb 0xa8247cc5f50a29 0x90c2ef48fb84d6 0x23fe13681e291fb) (w 0x240613a86430c2d 0x78a481c2fd053d 0x1aea482c31f064e 0x9bc05c46bb8d7a))) (q (q (w 0x241e13886168d7b 0x78a068c0d110ed 0xcd446d487784e2 0x242e20184f29213) (w 0x24362f881f90bd1 0x191c11182b30685 0xe0c1f186850d1a 0x1a32487c04f0c62)) (q (w 0x11ac487491188ba 0x243e2a1853f0c36 0x244e2f4890d0b3d 0xd4a48ac64703c5) (w 0xb2c3ec89178616 0x17c411881c7035e 0xb5448487d89233 0x1f660c487e9035e)))))) (q (q (q (q (q (w 0x1a448dc2430385 0x1f640d387c7123b 0x1f660c489190ffe 0x1a448cc4030729) (w 0x17c43e387ff123f 0xf6c3ec821b0346 0x13c1b488050706 0xe523ecc53f0a86)) (q (w 0xda448f492180d2 0x2496079845a9247 0xaba493c9230f89 0x1334492492984be) (w 0x1fc2496c7f11257 0xe0c1ed85f111b2 0x24bc46c8926925f 0x13c0c481af0436))) (q (q (w 0x24c62bb8652924f 0x8c4499c5f10f75 0xe0c1ed87af122e 0x13c49382cb119a) (w 0x1f0429f85430fb2 0x24be4978828926b 0x24de1c183db0be2 0x1f0249cc5d10ca5)) (q (w 0x71c49b893b919a 0x6243ec8935034e 0x11ac29f8543009e 0x24d612189168fb3) (w 0x1f6648787d90efd 0x18c2487c0e9022d 0x1f6629f861b0fb2 0x1ac635986b1000d)))) (q (q (q (w 0x167a359c4910171 0x24de2f585f10776 0x24f63e5891d1029 0xe4a49fc4331185) (w 0xf5c3b2494180d2 0x251607481129287 0x17b24a3c3b30ca1 0x1a43cc494987e2)) (q (w 0x6ac43b82be9297 0x253e135829c929b 0x253413882f50c2d 0x3a4a8c1ab03c6) (w 0xa7c419895384de 0x25560d181e29067 0x76a4abc56f0f9d 0xb2c47d48e391c6))) (q (q (w 0x256e20284f292b3 0xaaa37cc6f903b5 0x17d4289495d8bfa 0x1c96392839e92bf) (w 0x2586190831b03c5 0x254a419c2d51066 0x254e152829f02f2 0x23ca4b1c56f0cad)) (q (w 0x1dea479c60f05e2 0x1a43e74965880a 0x1a5c41349678806 0x1a7441449698d22) (w 0x241a4b4c969105e 0x71c0f181af0c86 0x25ae2f8890d0436 0x23a24b6c60f0545))))) (q (q (q (q (w 0xbc14f496f8486 0x25ce013807a92e3 0x253a4bac1fb053d 0x1943b849778596) (w 0xb2c161497980d2 0x25f62ca852492f7 0x22fc4bfc5f90ce5 0x1ab435580069303)) (q (w 0x1ab607984588d57 0x6ba4c1c0e908b5 0x3bc08b48339066 0x261e05d8112930b) (w 0x1ffa4c4c63f0d0d 0x17c44c5c7c7123a 0xe0a4c6c3db06f6 0x6244c6898f88d6))) (q (q (w 0x1dfc29f8543009e 0x264e48e87d49323 0x249e2258189124e 0xe0c1ed85f1125e) (w 0x6ac4c489910896 0x624111821b0346 0x186c3bf8543009e 0xcc44a1492f8a7e)) (q (w 0x19bc33982170b62 0xe0c1ed89329323 0x150c29f804f0896 0x265606381189267) (w 0x264a4cbc0610231 0x6244998993919a 0x6bc15989890efe 0x14fc318804f125e)))) (q (q (q (w 0x264a499c61b0a86 0xacc4c4877f0312 0x18c4027892f035e 0x264e30d85430a7e) (w 0x7d44be88e91279 0x266611882590fc2 0x161c3d788e90f6d 0x8c40c489990bd2)) (q (w 0x1f3c46a896a91d3 0xe0c1ed88e90faa 0xacc4c4844b06d2 0x1dfc2a0804f035e) (w 0x13c49781af0596 0x186c2a1853f0c62 0xe0a46ac9931266 0x20a2474c5f107b6))) (q (q (w 0xf8c49288dd099a 0x23a41b487f10706 0x237449d492f8896 0x24bc225838307c6) (w 0x13c46a81a7038e 0x186c318877f0a86 0x11ac3d941c78a7e 0x1eca0e3c1c711ab)) (q (w 0x1eea497c46b099a 0x24bc34e89339196 0x232c3e7492f838e 0x24bc34887c09277) (w 0x125427741c7838e 0x23ba4b5c4cd125f 0x3a477c1af04d6 0x185413784490052))))))) (q (q (q (q (q (q (w 0x5cc0fb82a103aa 0x3a4c9c87b12a6 0x185c0bc89998862 0x264c47f887b0542) (w 0xe841d288330986 0x254c479846b0706 0x186c0d381a305aa 0x13c43d85410a7e)) (q (w 0x11642ff82ae8987 0x1a32479c0f31067 0x150c30d864b0c5e 0xe0c1f183a5038e) (w 0xd9429348ff809e 0x249e493882692a7 0x17b4352898b0fb2 0x10c400789530b3e))) (q (q (w 0xa5447f86170d1e 0x14fc0c4861b0516 0x130c3bf85410a86 0x7840ee84e9038e) (w 0xe840d5821b0446 0x13c1c183e307b6 0x3c4a988b48517 0xa84307826f0d1e)) (q (w 0xf6c1d0887b09d2 0x23fe318838307c6 0x22d600781811169 0xe8430b868f0862) (w 0x18c41c183e307b6 0x86c14588ff0522 0x71c27481dd0446 0x13c29f85430a82)))) (q (q (q (w 0x17fc22c42918c36 0x1a5c479898a91ff 0xa2c31882910c96 0x14fc0c4861b06d2) (w 0x13a40e384c30efe 0x13c1c183a503c2 0xa2e23581ab0f62 0x1a344c688e9124d)) (q (w 0x62430d862f0fb2 0xf8c0e385430a7e 0xa463bf804f0706 0x183c137868f1169) (w 0xa44318829f054a 0x21ec2a1853f0c36 0x77427481c70986 0xa2c0d5821b0446))) (q (q (w 0xe0c1f183db0742 0x45a145c04f08d6 0x22e42f6429180d2 0x10c400781810b3e) (w 0xbac34786170d4a 0xf6c1f181e305e2 0x11ac17e83830742 0x2564318829f03f6)) (q (w 0xa2c0d782cb04d6 0x13a430d887b0986 0x15042a1853f009e 0xbc4195428b838e) (w 0x5940e044c38406 0x23a60278382916b 0x1dfc235892b0f65 0xa12493c7b106d2))))) (q (q (q (q (w 0x974142498d918e 0x31418582849327 0x267611280909337 0x24524cfc46b11d1) (w 0xe7c0d187290d72 0x127424b88f31316 0xcbc34786330caa 0x1a5c46d832d0666)) (q (w 0x150c0c4861b06d2 0xdec1e3830b0efe 0x23cc40246b987c6 0xda44cf837b0d72) (w 0x1dfc3d889270312 0x27235cc1c70f7e 0x31408c492784a6 0x26860e387be9317))) (q (q (w 0x267a4d1c24306a5 0x1a408c499f86f6 0x77c33c864a934b 0x183c3068951057e) (w 0x186c317894512a3 0x11ac47483a50a82 0x269e3bf81c70d72 0x2dc4d4c1510f2d)) (q (w 0x149400781fd03f6 0x1a44ab49ab86ca 0x1a9448a89ab127a 0x1834224856d09d2) (w 0x54404a814c927b 0xbe417882571296 0x1a5c2f6864b03be 0x12542b68117127a)))) (q (q (q (w 0x3a431986550ca6 0x53603487ac812b 0x254204ac30b0129 0x269c05d80950c5e) (w 0x186c47483a507b6 0x150c29f804f0312 0x6ac0d381c70a82 0x11ac4d0877f0d72)) (q (w 0x95e196834e812b 0x150627486a50d1e 0xd4c11888f10bd9 0x1a943e086350616) (w 0x150c1ed84e9038e 0x22d235cc9a10a7e 0x22cc04a48e980d2 0x1ae434b85410c66))) (q (q (w 0xf8c0e385430c36 0x1f5204ac9a10616 0x185a2a0c7c7099a 0x1eba35cc43104e6) (w 0x1efa04ac28b012a 0x263c0e380950fb2 0x106a04ac475009e 0x55404b809f010a)) (q (w 0xa2e0398098838f 0x185a3ecc69d0be1 0x194a17bc2f905ee 0x1cfa17cc5770626) (w 0x215e26c839f10ae 0xd4a459c0810515 0x91c3b748f18482 0x252e2fb8454927b)))))) (q (q (q (q (q (w 0x1eea4a8c3e30705 0x7ec19549578806 0x24444a8868c9343 0x11de23b88109223) (w 0x18c416882d9035d 0x13c23b89110446 0x1fac47987f885b3 0xda423884778f12)) (q (w 0x254623580950312 0x186c4a882b31221 0x186c3188543009e 0x11c440842b38a7e) (w 0x25416c82b31223 0xace30d853f0a86 0x70a16cc2cb0c61 0x15b42ec495180d2))) (q (q (w 0x244604a8910934f 0x1e2434b891d1015 0x1a6404a818908ea 0x11da4d5c2b31222) (w 0x69c1b4818908ea 0x244434c89ab0f92 0xace4cf80950566 0xa1c23bc5fd0a29)) (q (w 0x17c41dd85ea9223 0x26ae2fd8532933f 0x168c33749ad88b2 0x7740ef8346935f) (w 0x154c284854a9363 0x2408449b38c36 0x17140f149b58016 0x26e6175832a936f)))) (q (q (q (w 0x25c6135897112ed 0x14a24ddc103001d 0x141429a49bd86aa 0x9b40c2829c937f) (w 0x13c16049c183be 0x57415249c3809a 0x2bc017800e938b 0x271e135829f129e)) (q (w 0x21c24e4c3e50b95 0x14da4e5c5ad0b5e 0x14242a349cd8bf6 0x274606e82a0939f) (w 0x194a4e9c6350cdd 0xda42a749d58ade 0x2766196883493af 0x276e0c480e90581))) (q (q (w 0xa8414f82eb1341 0x277606e829e9343 0x19c4efc407072d 0x278e0d582bc93c3) (w 0x199a4f2c9cd08b1 0xd5428c49e7896a 0x27ae2c3866093d3 0x221a4f6c36f0ffd)) (q (w 0x1142a54887843a 0x27c62d189d293df 0xa724f9c60b0d0d 0x187c2a549f58c26) (w 0x27e630982a093ef 0x194235dc6bb000d 0x18942a549fb8c6a 0xe5a4fec5090aa2))))) (q (q (q (q (w 0x6b416049ff80ce 0x280e1b784589403 0xd1a502c36f0a71 0xd04449434785d6) (w 0x281e0f0832a9127 0x1a1a504c1810541 0x89c15e4a0b8b42 0x18fc1a08687141b)) (q (w 0x88c1604a0f8c46 0x278a508c26b0586 0x189c16149e38c4e 0xb0c50883469427) (w 0x25d64ba82a0868f 0x42e00580090215 0x28560c4832d0575 0x271250bc5a30bb1))) (q (q (w 0x9043bc49c585fa 0x101c2ef4a198486 0x287601581529437 0xdbc50fc5050a6d) (w 0x288e0fa82589443 0x28961358347053d 0x289e1358a0f11cd 0x1a1a514c04b0579)) (q (w 0x14242a24a2b8c1e 0x28be31a8670945b 0x28c641083110f49 0x28ce32f860b0a51) (w 0x1a2e34586030d19 0x1a3601581fd0309 0x25ea023c0471339 0x187416c497b8c3a)))) (q (q (q (w 0x130e32d84c285b3 0x22ca4b8c2cb12e1 0x189c4a648b382aa 0xf4e26983d2929b) (w 0x1a35bc6b7000d 0x1ad400346af8d5e 0x1ad637a81da800f 0x76a37ac6f703b5)) (q (w 0x1c2413441db8df6 0x1bde390839e84d3 0xe7a37dc723073d 0x1ca41cf47098e4e) (w 0xe7e395839e8e43 0x10aa391c72f0855 0x1d2c283442b8e62 0x1ca63a785068e4f))) (q (q (w 0x1b32283c74d0a0d 0x1da437446cd8ed2 0x1c663b487188dd3 0x1ad2395c7690eb5) (w 0x1da437b46b58ed2 0x1b863b586e08def 0x1aba397c76b0e69 0x1dac37a46af8ed6)) (q (w 0x1bee3b586fa8deb 0x1b8a362c7670d89 0x1d9c37646e38ece 0x1c4e3b387128ddb) (w 0x1c9a134c76704d1 0x1d8400347278ece 0x76e3b081da800f 0x1b02384c7610e11)))))))) (q (q (q (q (q (q (q (w 0x1d1c36446c18e8e 0x1b6e3a386da8d93 0x1c7238ac7470e29 0x1d1c39d471d8e8e) (w 0x1cd63a387448e63 0x1c8235bc7470d6d 0x1c3c37347218e8e 0x1b7638786dc8dcf)) (q (w 0x1b2a379c70f0de5 0x1c3c38346cb8e1e 0x1c3e4a682ba8e0f 0x2442045c0090115) (w 0x59428d473b82ca 0x59443e82828e8b 0xc2418587a88e8f 0x98c13088e28e97))) (q (q (w 0xa2414281630e9b 0x1d6e23b82828e9f 0x69c3b0c6270a95 0x190c12883288ecf) (w 0x161c333865f0be6 0x104c2f447698abe 0x80c331476b8b12 0x96a488c59b0f53)) (q (w 0xcac14f425b843a 0x2536307864712ea 0xd4a37fc8930dfd 0x15bc50d499d8612) (w 0xecc4384a35848e 0x28de28a851903da 0xd0a51cc36f0fbd 0x18fc46e86890456)))) (q (q (q (w 0x28f61b886b09477 0x28fe22b845b0852 0xa82520c24706a1 0x29161358a4382f2) (w 0x291e18583110f35 0x198a488c9110cbd 0xd542244a498982 0x27542fc88c09497)) (q (w 0x293e17e8352949b 0x294610e8229012d 0x9b4529c02f0539 0x17d432849c19382) (w 0x100c1cb4a558a2a 0x29660ff859a94af 0x296e0c6819311c5 0x61252ec63f0d11))) (q (q (w 0xa7414f802f03fe 0xbe33386630c1e 0x270613689c1053d 0x227a52fc0eb0d61) (w 0xffc1cf489f8992 0x15c41cf4a6187ee 0x2996335860094c7 0x462533c5710bad)) (q (w 0x6444df4a698186 0x13cc43585de94d7 0x45c15481c290d7 0x59c13288e294db) (w 0x13c2537c1c10556 0x1c3694a718cda 0x1612539c0fb0da7 0xab253ac7210eae))))) (q (q (q (q (w 0x29e60758a7784ce 0x180253dc4c909dd 0x17fc156450f8a1e 0x29fe321866294fb) (w 0xc6618c81db0e15 0x29ea385c0070d8d 0xc41b34a7b8932 0x21ae201886a9503)) (q (w 0x14da540c3bd1501 0xf043314a838322 0x2a1e05e86b6950b 0x2a2628285a30a65) (w 0x2a2e0e285110bbd 0x2a360348403072e 0xaba547c5f90555 0x3bc52f4a91831e))) (q (q (w 0xd5405d88ec94bf 0x100c1cb811909e6 0x18d44ea48ed80d2 0xefc01683669527) (w 0x2a5607181530892 0x195254bc2650c01 0x18843474a998c72 0x23b621688ec9537)) (q (w 0x1fec546c2431519 0x26ea476c8ed153b 0x83433849bb820a 0x2ec08c4a9f8416) (w 0xa8c13582de9543 0xec0e04aa3854a 0x160a552c055022e 0xebc553c6f70ea2)))) (q (q (q (w 0x7b45534aa983da 0x8245478a9e9557 0x7428d4a8f8416 0x1cb637b872c955b) (w 0x146c2fe81b70555 0x7b42c14aaf8a26 0x2ace34988dc9563 0xe7a55ac01d0231)) (q (w 0x1b5e55280fb0dae 0xd3c1cf833107ad 0x79c55182fd0466 0x2ec05286d702ba) (w 0x1a41fd8119022e 0x13241e581b5021a 0x2abc1ad88e08daf 0x2aa405280ef066a))) (q (q (w 0x1a41fd8119022e 0x13241e588ed0dae 0xf428889408daf 0x1d4436680fb154a) (w 0x46405281ed0b06 0x1b4a366c069022e 0x2a9428d80fb06b6 0x1a408b8119014a)) (q (w 0xba413486f88da7 0xf4287894085d3 0xbf41a782e914e6 0x1b4c0ae81671546) (w 0x8e442b8483090a 0x2ec05286cd0466 0x1a41fd8119022e 0x23b40da8279021a)))))) (q (q (q (q (q (w 0x1aaa174c6d70796 0x29ac1bc894106b6 0x1c6439582330b66 0xf2c0f685830ea2) (w 0x45c0778119014a 0xc04066448580d2 0x1c35b86c70dfa 0x146c154835b069e)) (q (w 0x1bf2003c0a50382 0x59c53786b7065e 0x8cc11c8007036e 0x45c05280ef090a) (w 0xba403483fb0232 0x13bc47682790dae 0x17f429b400789e6 0x1216383839e85d3))) (q (q (w 0x143e10582090561 0x18d454f830310e1 0x1324328857b03d2 0x13cc1e58635109e) (w 0x1b1e0f486568b07 0xc0c54c46cd8afa 0x250453583788da7 0x1b5e000835b01f6)) (q (w 0x1942383c3791281 0x29ae2bd83ab12be 0x195418886d70199 0x45c43880a50c6e) (w 0x1d942d980690232 0xf5c36486d50e3a 0x13cc53583cb0dfa 0x1b3413c82330da6)))) (q (q (q (w 0x1b5e38580cc8d9b 0x1c47685830d99 0x160e0ae8aa2800f 0x14da003c00709dd) (w 0x8244df46cd807a 0x141428a470b841a 0xf3c1ea853294df 0x2abe36b89a49553)) (q (w 0x1b3255ac05f1569 0x1ac438246cd8076 0x2ade2db85f08e0b 0x2ab255cc5050a25) (w 0xfcc3924aad82ce 0xec41da851a9577 0x1ce405e84a8957b 0x2afe39287090d62))) (q (q (w 0x2b06151860f0cc5 0x2ac4561c3d70eb1 0x2b1e1f98870958b 0x2b26198863d0ce5) (w 0x1eea565c3b50a25 0x14143664acd8d26 0x2b462168448959f 0xf4569c94106aa)) (q (w 0x2ec24a8a7315ab 0x45c08c8167014a 0x67256bc007037a 0x1d643758ab114de) (w 0x46405286bb0d5e 0xbf41a74ad98382 0x2a940348ad895b7 0x2b661198291157a))))) (q (q (q (q (w 0x14143a886e90339 0x70428d85191562 0x2af456c805f156a 0x1c4768ad7154a) (w 0xcbc37c46e98466 0xa9417e834f15af 0x3ac07780bb0d62 0x6f40b381170232)) (q (w 0x2b6611c823302ba 0xcbc1a78301155d 0x8e411986b70dfa 0x12a41ce870695bb) (w 0x1d443ab87190e62 0x146c0c880c31562 0x17c55a81c10232 0x2af414880eb15ba))) (q (q (w 0xa9c16f8ad9154a 0x6d413c810d0dd2 0x19ba1cec00711da 0x1ba626784f1079a) (w 0x1c1e2be81e90ca5 0x194a38cc331069d 0xfcc1ca475192be 0x29456a86d691db)) (q (w 0x59c08b81190176 0x12542508279037a 0x257e05286d6837b 0x3ea558c031001d) (w 0x14140ce86f10daa 0x17c55a81c10a32 0x257c4d240038006 0x2a9425082790006)))) (q (q (q (w 0x3ac55740038522 0xaa4327834e8dab 0x17c55a81c10a36 0x2a9400182910daa) (w 0x6f425082790466 0xe5a001c007073a 0x23e43834007880a 0x1544c241bd8afa)) (q (w 0xe00187b6873b 0x70236ac0e90521 0x17c35b47078036 0x1b1e0f686c6954b) (w 0x1aa2557c3f309e1 0x2ad6344868f0b6e 0x2b560b3805f0389 0xaba56cc0690389))) (q (q (w 0x5740e24add8372 0x160a570caa315bf 0x160e08c81c50176 0x2b8e21680e30891) (w 0x160a572c32d0ce5 0x16c22c1c1b5021a 0x133c3394ae78ebe 0x2bae31e867095d3)) (q (w 0x2372576c4c10f2d 0x16dc2a74aef8b7a 0xc8c2c7886095e3 0x2bd6349885895e7) (w 0xd4c17e80690b05 0x1d5c2c040038006 0x1d942d845838e42 0x13a4086847895ef))))))) (q (q (q (q (q (q (w 0xc0c38c40038006 0x8cc11c86fc95f3 0x38c1928aa295f7 0x2bfe19b835095fb) (w 0x2c062dd81ab0a8d 0x26a579c69315e5 0x1c3419e4b038122 0x1c360348396867b)) (q (w 0xd3a582c33306a1 0x1a3a583c303065e 0x10b42334b098c16 0x2c36180834e9617) (w 0x21c2587c3550725 0x190c3324b119592 0x2c561ad83929627 0xe9a58bc5050a31))) (q (q (w 0xd5c1cf4b19897a 0x2c762d0866e9637 0x152c2a2822703c5 0x198c2c7860b0c86) (w 0x190c3304b1f8cce 0xe23580029643 0xb2c4a789710309 0x2c962dd854c9647)) (q (w 0x25ec1a389b11645 0x2c9e25084ee868f 0x16dc342860b0a8d 0x1512594c5570d2e) (w 0x16dc04a86850c16 0x2ca634b85571652 0x2cae25083110ca9 0x2cb626784c90e41)))) (q (q (q (w 0x1c92582c2331609 0x1362597c4cf0992 0x18d45954b3188fa 0x2cd634888609667) (w 0x100c59bc4c509e1 0x2cee1f2868e9673 0x13c2200c40109e5 0xda42334b3d880a)) (q (w 0xc441a74b3f81d2 0x2d0e18783529683 0x6ba423c335108d 0x2d162a58545044e) (w 0xa7a5a3c2fd1345 0x8ac2e44a5394a6 0x2a165428b348b93 0x244a5a4c4890c95))) (q (q (w 0x2140a949138b7a 0x163425e884c9697 0xe00187b2969b 0x2d3e1658a271645) (w 0x2d460718961053d 0x2d3c33081ff12ed 0xb2c348863f144e 0x2d4e1ef85ca969f)) (q (w 0x1a242c4850491 0xf3c278400780ca 0x45a5aac3f30722 0x143c1a84b5780ae) (w 0x2d6638583508a1f 0x2d6e1ab857b0a25 0x2aa25aec3bd06cd 0xdb41c84b5f8a0a))))) (q (q (q (q (w 0x2d8e55484f096c3 0xaaa5b2c053039d 0xaba5b3c333032a 0x1be435b8a5f032e) (w 0xf242994b698dfa 0x2d8e5b18b6b879a 0x17b25b6c75d0b65 0x8f41a94b6f8b6e)) (q (w 0x2dce0cf82bc96e3 0x19525bac1f102d9 0xacc2a34b778bee 0x186433485450567) (w 0x2dee185865296f3 0x1341f184650705 0x2df605b813288cb 0x11225bfc0f70335))) (q (q (w 0x8c0444b818a42 0xd3a011c09d013e 0x3a415d409d866a 0xd140f083489707) (w 0xd262b785d8868b 0x197a5c2c6231311 0x161c32f4b878d3e 0x28063138a009713)) (q (w 0x27ba3a8c56f0ea1 0xc2c3a849ef8086 0x258e18589628ea3 0x2e2e2d2836d0a65) (w 0x2e36018851f0309 0xa845c7c9750309 0x27364e688309723 0xcb407482bb0312)))) (q (q (q (w 0xdbc41a8b939076 0x162c0bf8524972b 0x2e6630d8630972f 0x186c5cdc5570c61) (w 0x151404a8546973b 0x2e7e2848524812b 0x1a5c5d0c55d0c61 0x154c28485229747)) (q (w 0x28361158a0c974b 0x25ea5d3c1ad1365 0x28a6135861d1452 0x198a5d4c69d1741) (w 0x2eae31f8691144e 0x186c2a985090129 0x3b407886ba975b 0x1c941cf8a3f175f))) (q (q (w 0xf4e1e983d89763 0x2ea21ecc5a906d6 0x2452428c58710a2 0x224c3458689141a) (w 0x277e03289de9767 0x2ed624b84c709dd 0xd4a5dbc49d1215 0x185a363c30f0d8e)) (q (w 0xc2c5264bb98a12 0xa7c1378ab0949b 0x3140894bbb854a 0x2eee5dd8448977b) (w 0x140249cc9390ce1 0x1a1220cc69f0832 0x2a5a5dfc61f0b6e 0x137c3454a9785ce)))))) (q (q (q (q (q (w 0x59458b4bc18b7a 0x2f160ff81829787 0xa0a5e3c4c10cc9 0x9041a84bc98616) (w 0x2f3631a88629797 0x20fa5e7c3bd0b35 0x161c2924bd1866a 0x2f4631a8bd097a7)) (q (w 0x186434285c90d11 0x1a162668bcc8b93 0xa8a5eac25d0c2d 0x14020e4c29f0392) (w 0x161c5904bd7896e 0x2f66102859c9643 0xd325edc5090a4d 0x19142494bdd866a))) (q (q (w 0xc3c4984bdf89b6 0x2f8619a82ac9263 0x2f960798be384be 0x2f9e12384070bb9) (w 0x17725f4c2030b39 0x64446c4beb8486 0x2fb622282a091b3 0x105e20b80850141)) (q (w 0xd3a5f7c5c10bd5 0x69c0e84bf18612 0x2fd634f886c97e7 0x197a5fbc6290589) (w 0x2fe631f85870d26 0x18c25fdc2130b65 0x1a544264bfd8d3a 0x69c1604bff896a)))) (q (q (q (w 0x300e12383529803 0x2ff24c9c993057d 0x33c1504c058aae 0x1b040354c0782f6) (w 0x2bbe26f8aee8d83 0x60a604c6ed0339 0xb1c14f4c0b83fa 0xb1c0bd88fa981b)) (q (w 0x30462228526981f 0x244a609c30b069d 0x244e34d83a1081a 0x52a60ac849055d) (w 0x172a042c4b9010a 0x9b414e44b98442 0x92c2f54c1782f6 0x306633389050b76))) (q (q (w 0x306e0d1824b03a5 0x151260ec6270579 0x18941c14c1f8c3e 0x241a610c5470a92) (w 0x187c2a649078c4e 0xc40c14c238b6e 0x309e29181fb184b 0x14cc29b82130331)) (q (w 0x30ae28487669853 0xff432883b10721 0x38c1504c2d8aea 0x2c4a617c26b0596) (w 0x1af2589c1e3120a 0x2e12618c43101aa 0x21241564b859126 0xbac0f14c3381e6))))) (q (q (q (q (w 0x30d6331865f0406 0x30de06284c10f4d 0x2ce059828f04ed 0x1952147c74d0509) (w 0x165c294474d8626 0x30ae2aa8c2a9873 0xc4c14181f10cad 0xabc01f84589877)) (q (w 0x8c41a84c3d81ee 0x290e0728a42987f 0x291243ac10510e9 0x1122620c2c701b6) (w 0x9ac52149e993d2 0x6ac4e74a43858e 0x310e2b68514939f 0x115a622c903069d))) (q (q (w 0x187c4c4485d90ba 0xbf43324c478b6e 0x177c1a984950ada 0x91c2048c4989e6) (w 0x312e1d983908813 0x1a2a626c00906cd 0x18c2627c5a1098a 0x314e2b18c518d2e)) (q (w 0x1a6630c86990c61 0x315631a84cd0cdd 0x2c9262bc4a109e5 0xf6c6104b258346) (w 0x233c2d94c218a92 0x316e1f2838298b3 0x3cc60a4c5d8a8e 0x31862db8b7898bf)))) (q (q (q (w 0x166a44ec2fd1139 0x2492631c3c3040a 0x319e2668c6586de 0xa0a634c60d0891) (w 0x13342774c6b85fa 0x31be1d684a898db 0x1ba41e485f71191 0x273e31389ce98e3)) (q (w 0x2e6a639c3f109e1 0x155c6304b9b8d2e 0x163420985f298c3 0x31de1d9839698eb) (w 0x28a25ecc3c317b1 0x1a4c6234a298596 0x2e6e30f8b9a988f 0x2ca2522c2c71489))) (q (q (w 0x186c04a4b298c3e 0x2ee630d8bb8812b 0x21d2428c69d10a1 0x156460d48758c52) (w 0x2160ab80849837 0x2c92603c2d3180d 0x18fc4a64b258ab2 0x2a1631f8a84929b)) (q (w 0x6f25d5c2cb1755 0x134c1ec41bd83ce 0x2ece3118bb287b3 0xd1a55ac61f1569) (w 0x156460c43478596 0x1f4004807e9833 0x108c1d0842080fb 0x1524302854c80ff))))))))) (q (q (q (q (q (q (q (q (w 0x108e30c8ba28843 0x2a122a4c26f180d 0xeb4535454d8d22 0xf661fa83d894d7) (w 0x8521a3c61d068d 0x30c5434a8582ca 0x2b043068b80950f 0xc9426086630cce)) (q (w 0x2a042244b8181c6 0x21fc56086670c1a 0x2e8e26080e3064a 0x54a46fc06911bd) (w 0x318e3338c0798c6 0xb8c05286cd11c5 0x6fc14382830416 0x64412f88db055e))) (q (q (w 0x6fc0f4828298f3 0x31e60c8825f18f2 0x97c63c8015050d 0x59428281910382) (w 0x31ee0b5828698f3 0x31f60c980550381 0x18c263fc69511b9 0x4ca640c61d059e)) (q (w 0x1a340c281510016 0x1904258887e9907 0x321e2b18bfc990b 0xa7a644c1911441) (w 0x1162645c02f0886 0xdbc646c42901da 0x32462b18c80991f 0xaaa649c7050491)))) (q (q (q (w 0x14d264ac2e305ca 0x2576106820b12ba 0x141464bc36f0a65 0xe442128a4a9933) (w 0x3cc08a4c9b88aa 0x327e3118616993b 0xc8c3334ca18c7e 0xdc0cc4ca38b1e)) (q (w 0x329e0768456994b 0x32a603881a503a1 0x32ae37d873f09ad 0x17ec1ab85710a25) (w 0x3d413382ae995b 0x32c610985b4995f 0x2742659c1e702e1 0xe425c7c0dd171e))) (q (q (w 0x133441d4cb586de 0x32e61b38448996f 0x1ecc65dc4cd0f81 0x15bc2508656997b) (w 0x15bc47c89d4997f 0x33062b7851a91f3 0x26de30f89b70a9d 0x1992661c69111b9)) (q (w 0x7b453a4cc58976 0x1c8a663c5d70bba 0x9ac60647238906 0xecc2b98870981b) (w 0x19ba664c5190a2a 0x19c2665c63b09a2 0x134c4384ccd908a 0x103c1d34ccf89a2))))) (q (q (q (q (w 0x1844224440f882a 0x13c41d684ee8c23 0x8c41f885f299a3 0x1e44236880099a7) (w 0x11ac23a878699ab 0x1fba66cccd519af 0x11d43c74cdb8c36 0x337e34e8c9099bb)) (q (w 0x338635b86f10335 0x31bc384c7090e71 0x1adc378819899c7 0x16c4358875e99cb) (w 0x20c446483d106e2 0x33a641e82c099cf 0x14240d385550a8d 0x2526118894899d7))) (q (q (w 0x33b63fd81650f8d 0x1b92058c0b10925 0x1fda677c16f0d6e 0x33c664086310c32) (w 0x33ce37c86ed0331 0x19d2661c6191985 0x100c2ee4cf589a6 0x186430d882299ef)) (q (w 0xd4c1978afa99f3 0xdac1c84cfb869e 0x5941434cfd87e6 0x74c01381cc99ff) (w 0x81410181529a03 0x340e4aa8420840b 0x341637b87330949 0xa0c142801b19dd)))) (q (q (q (w 0x134c1b584549a0f 0x1b3e35786ce9a13 0x342e0ee81e10651 0x253a686c1690505) (w 0x131c3924d0f858e 0x8342d84d118996 0x1bfc0cf88769a27 0xb2450448778576)) (q (w 0x224c3474a0981b6 0x30063138c009a2b 0xab268bc635107d 0x71268cc25f01e6) (w 0x34760348d1b82ca 0xe0a68fc62719d5 0x15442a34d21808a 0x10f621e86169a47))) (q (q (w 0x153a692c0691939 0x6441554d279386 0x5744de4d2984be 0x34ae2bb8870937b) (w 0x34b607981911251 0x1a1a697c66d0561 0xda42104d318c3e 0xb141b489829a67)) (q (w 0x34de313854f1a6b 0x34e615785ff0d59 0x30962928c250a45 0x115a69dc3650a51) (w 0x3cc4234d3d81ea 0xb244e84d3f899a 0xb245c74d4184d6 0x29f43564b8f84d6)))))) (q (q (q (q (q (w 0xccc4384a7d81e6 0x351613582bc9a87 0x351e0f781f30a29 0x352617f830707ad) (w 0x296a6a5c8371061 0x22fa6a6c26104c6 0xb12174c19105d2 0x27326a7c32d01d2)) (q (w 0x3dc4f249cd86de 0x6444e649e586ee 0x2e0e1968b829aa3 0xe126a9c9430b65) (w 0xa041a94d55809e 0x35661218ad89aaf 0x26b26adc6350ca5 0x35761b785a301e6))) (q (q (w 0x357e201836f1241 0x30a46b0c6b70de1 0x35960ae82889ac7 0x325a6b3c36f1511) (w 0x20c26b4c8310bf6 0xd6c28c4d6b8bfe 0x15c44384d6d82ce 0x90c1a645738ae6)) (q (w 0x35c61968d189adf 0x44a6b9c49709d9 0x13345ca4d7581d6 0x35de0638c7a972b) (w 0x2dd628c8b750a25 0xa0a6bcc0bf11c1 0x16b43374d7b84c2 0x112c23c4d7d899e)))) (q (q (q (w 0x1aec38b835c9aff 0x6f60de88e29b03 0x11526c1c4d111c1 0x36161b7842709a2) (w 0x7126c3c26314e5 0x102a6c4c1610472 0xddc50f440b8e5a 0xec4279472d8326)) (q (w 0x13ca6c5c3fb072e 0x2b2e1fd83571596 0x92403080570e09 0x36361988aea8e0b) (w 0x1ac26c7caa50231 0x19426c8c6f9031e 0x29826c9c63708fa 0x365627784f1092e))) (q (q (w 0x365e31c83050ca5 0xab26ccc5ab0df1 0x7b42eb4bd597aa 0x1a1a6cec5dd1b37) (w 0x8dc37e4d9f8d52 0xe401b8d389b43 0x12544854da381e6 0x369e0ae88f89b4b)) (q (w 0x175a6d4c6f50dd5 0x36ae2ba8651075a 0xd541e583cf0721 0x36a66d4819a9b5b) (w 0x36be19b83310df9 0xac231ec63d107d 0x17d429a4db18312 0x36d62d189af1b67))))) (q (q (q (q (w 0x10026dbc4c710e1 0x3dc3584401893a 0x1aac36180ca9b73 0x27960cb89e49b77) (w 0x36f610782170a69 0xd3446d81b70505 0x15407881149b7f 0xf541e585dc9b83)) (q (w 0x37161868dae9b87 0x11626e3c0f70d75 0x37265d786bb06ee 0x372e50f83d10b65) (w 0x37361cf84d11591 0x274a6e7c4810c01 0x134c22a8dd187a2 0x375623e8abe9ba7))) (q (q (w 0x6726ebc57d0ca5 0x37660e081c50412 0x19ba6edc03f0381 0x194a6eec6650c66) (w 0x75c0ce4ddf8c72 0x70465981c29bc3 0x378e0f781c49967 0xb0431386231045)) (q (w 0xc1c0b482889bcb 0x375e1878dd69bcf 0x223a6f4c1b7137d 0x6fa447c0d70592) (w 0xc0c6ef4deb82e2 0x302660486f89bbf 0x37b63d5888f0fed 0x22966da8a151149)))) (q (q (q (w 0x1c1a50ac1ad0a95 0x6c0e24707802a 0x1bac6ec4db5802a 0x57c18382889bdf) (w 0x37ce0f681c49be3 0x8d40e182130bb5 0x16dc2848c1e8bb7 0x1c842834c1f8aa2)) (q (w 0x37d631182c48a0f 0x37de11d82350df1 0x35ea6fcc3b50b09 0x224c52e4dfb860a) (w 0x197c3f885950c46 0x202a6fec63f1712 0x28ca6ffc6950d26 0x161c43682fd1aca))) (q (q (w 0x376e01c8dda9acb 0x116401d80350381 0xac6054ddb9bb6 0x380607a84589817) (w 0x348a701c5b71a61 0x348e30f85090b6e 0x38161b880590725 0x3122703c0ff001d)) (q (w 0x182c2914c498486 0x187c2e28c7e9c13 0x382e2a8852298ff 0xd3a53bc0f514ed) (w 0x14247054e0d8272 0x383e05286ce9c17 0x175c2da82350bbd 0x384619986fc846b))))))) (q (q (q (q (q (q (w 0x271652a89c50cad 0x166a52aca0d1a29 0x54c33283c3040a 0x27162b789c4840b) (w 0x1492709c25f1879 0x38562af81770b16 0x1a3a70bc0350729 0x21ce307826d10e6)) (q (w 0x195a70cc6cd1851 0x17e41414e1b8616 0x387e1d5839e9c3b 0x1bf25edc55517b5) (w 0x1952710c2ff060e 0xdc422c4e239c3a 0x18fc3118a549c4b 0x389e2d0868a94ab))) (q (q (w 0x1dba712c0f71c49 0x21c2714c79702aa 0xc0c1a74e2b860e 0x38be0bd8bda9c5b) (w 0x21625b9c89316e5 0x78a718c695120a 0x5ba719c24b04a2 0x2f7c1d34e358dbe)) (q (w 0x38e60bd8d0e9c6f 0x38ee37585051851 0x29744c483e909c9 0x21de44988769c7b) (w 0x1f143cc888f0f85 0x38fe0fd8666911f 0x72a720c5c51311 0x3432721c5df0462)))) (q (q (q (w 0x9cc6004d0d860e 0x16dc12885ea9c8b 0x9ac6004e478ab2 0xccc11b83509c93) (w 0x3936107819a9c97 0x72a657ccaf14ee 0x25841514e4f80a6 0x394e2d586709ca3)) (q (w 0x33aa448c89111cd 0x33ae3138c2b1392 0xd3272ac1f10505 0xbe46d786710ba2) (w 0x395e31a830b0ca6 0x39663388d130699 0x396e34f840d0a01 0xd3272ecc2b0f71))) (q (q (w 0x16ac2ec4e5f953e 0x157c2c38e089cc3 0x7fc0f14e099712 0x39961d683909cc7) (w 0x31762ad8c5d0a95 0x1ada733c9c90a8d 0x1a4442c4e6981e2 0x94469081d290b3)) (q (w 0x8ac4e483e503c6 0xaec2ad883d0ece 0x187416082710c26 0x2e662ad8b989cd7) (w 0x151a736c17712f9 0x3cc0894e6f8b76 0x39ce34f8b889ce3 0x139a73ac97d03c5))))) (q (q (q (q (w 0x27d473a44e78746 0x75410d88e7182e 0xef42ce4c1783a2 0x2584152459d8a4a) (w 0xc7451d40d781ae 0x39d61508609054a 0x398260bc17b182d 0x1a4444d4e77953e)) (q (w 0x9b44334e798c32 0x2584433c29f054a 0x34ae2ba8d2a9cf7 0x39f62ef83cd0bb1) (w 0x1d473fc071001d 0x3a062a4855f182e 0x3a0e26d84df074d 0x39ba629c61918a5))) (q (q (w 0x397a742c1e312aa 0x8dc7304e5f866e 0x3a1e2d084209cc3 0x2382744c5c30705) (w 0x1ac43a04e8b86e2 0x69c62e4e8d89ae 0xaec33d883c98bb 0x3a747c1a71802)) (q (w 0x156c7474e919386 0x350e1978d429d27 0x16025eccbd902a5 0x13344184ac39586) (w 0x17c42068d209d2b 0x8f611e8cce9d2f 0xb0262ec61d18b9 0x1bb46884e9981fa)))) (q (q (q (w 0x65e0cb88e29d37 0xe9a743c3691d0d 0x5ba74ec6650b26 0x3a7e1428287060e) (w 0x3842750c6b71b5d 0x12ec7184e11865e 0x103420983a69c63 0x1da673987690c82)) (q (w 0x2c7a751c0170511 0x26b258fcb25120a 0x198a752c0f106ee 0x2c7404a4ea7920a) (w 0x3aae01581489d53 0x229622b80e91149 0x18fc34383e914b9 0x2d1662d8b4494bb))) (q (q (w 0x1cee144889d0e75 0x60a346c68d12d9 0x17142a3489d83f6 0x316e11089ce92db) (w 0x1992733ce670a95 0x3cc3d84ead8b36 0x391e2c78e469d5f 0x187c0f1895512d9)) (q (w 0x3ac62c781e292db 0x182c3218b010cce 0x7dc2f54eb38cc6 0x189c6744eb58b1e) (w 0x3ade10d85ea99d3 0xc9c75cc5bf1709 0x89c75b4ebb920a 0x17862f08b84844f)))))) (q (q (q (q (q (w 0x3ade61281f50a49 0x12c632084b10cc9 0x1782743c1891d0d 0x15445cf45e18b1e) (w 0x2e142e28904973f 0x182c3198ea89d7b 0x3afe2e28b849d53 0x28404c821f04b1)) (q (w 0xfe61fc84f09d83 0x29d2761c6b71c41 0xf47074ec5875e 0x3b2602a81169d8f) (w 0x2442765c26110e1 0xbac1944ecd8776 0x3b36766865e9d9f 0x25f62ca8e3f12f9))) (q (q (w 0x177271fc1fb0a51 0xff41c84ed18cda 0x3b5611b8e209da7 0xa0a76bc5c5139d) (w 0x9ac5044ed982be 0x39261638e489413 0x2bba654c2cd1951 0x1a7c63a4aef8d2a)) (q (w 0x2c063138b0098eb 0x3452562c1ed1589 0xb3c7494d158c46 0x3a061698e809d27) (w 0x178275dc6931d75 0x182443945e18bce 0x21ce0ee8a548bcf 0x32ba4aec19512b9)))) (q (q (q (w 0x156458f4a55800a 0x34619280d0963f 0x14845dd800916b9 0x183c33286150892) (w 0x38c15284c1053e 0x2e045d14bbb864a 0x2e8e30d8c049703 0x20a2602c9c3174d)) (q (w 0x30cc3c04caf969e 0x2efc16b832d098a 0x1a4431f8b9b188e 0xff403188e085af) (w 0x3b1676285dc9db7 0x198c33386431d61 0x19408c4eb1920a 0x1f7c5d187e09dbb))) (q (q (w 0x180c30782c49dbf 0xe4476d83929dc3 0x216c75f88e69db7 0x27047314ee390ca) (w 0x283c513829d10c2 0x250c2da4a0f8592 0x3b960b182869cc7 0xe9a507c26b141d)) (q (w 0x1a4430c88dd0b7a 0xc744e04ee7898a 0x154c2e18b789383 0x7fc6414b798a12) (w 0x32143338ac10c86 0x30d410e85f09907 0x3ba61758342990b 0x21fa0a5c48f0295))))) (q (q (q (q (w 0x123e19284bb1906 0x301c0a9868d1989 0x123c34f83250976 0x1a366d18116891f) (w 0x21fe11f823707ad 0x3922603c8e710cd 0x3ad43304c8381d2 0x311c2db88930b1e)) (q (w 0x39ba662c63f0d26 0x184c15f4eb58c06 0x309c5cf4eeb8c0a 0x391c4494c278a12) (w 0x21da723c693188e 0xcb433a4eed859a 0x108430985a1058a 0x115c1b480e90a96))) (q (q (w 0x3bbe26686271192 0x1a7c2c384bb1831 0x208c75d87a48977 0xa9c62088ac9de3) (w 0x239c53f81e2915b 0x306c6908d0294ff 0x198a60dc1e10b76 0xbfc6834c418c16)) (q (w 0x13047594ef383b2 0x1ba44694ef58c4e 0x2642469c8370cde 0x11c43de4ef79b12) (w 0x1cee0b2873a9df3 0xd4277dc263050d 0xbfc1838afb1b5e 0x3bf402a8aa49dfb)))) (q (q (q (w 0x59477d88b10232 0x3bf60768112954b 0x379c144816b051d 0x3c061a783371dff) (w 0xd3a781c0f108ad 0x26943d64f059b5e 0x2094238880a9e0f 0x3c2e01b819c9e13)) (q (w 0x1bd4375896f038a 0xbfc1838351066e 0x22c612181651162 0x2fd24b7c369161d) (w 0x2c3e2a88587184e 0x2c62786c0e9147d 0x16842ee4b19895a 0x3c3e5d682430806))) (q (q (w 0x2132788c5bb0be1 0x2bea3d4c63f0f52 0x31c42784f1385fe 0x131449787a89e2b) (w 0x18fc6238bbf1126 0xbf4524877c925f 0x1e3c1218353133a 0x3c5e0d581e29493)) (q (w 0x2042783cf070efd 0xd4278cc69f0d26 0x36bc76ac34f1daa 0x3c760b18dd89e37) (w 0x3c7e2c9835f0a51 0x1ef4790c55b1901 0xb3c7498e6a9e47 0x3c8c3de8e6b834e)))))))) (q (q (q (q (q (q (q (w 0x3c8e089844b01d2 0x156c62e804d0ecd 0xcf60ed833c98bb 0x73a791cf231e0d) (w 0x8740f144b98972 0x3c9e11b8efe9e4b 0x175a791cf230f61 0x11c43f94f2987fa)) (q (w 0x1ba419b8e2a9e57 0x17dc2138837050a 0x3bbc5648cd10bfe 0x31b43d54e2b899a) (w 0x3cb624a84c10f42 0x391c31383091d66 0x1f9c4b58eb29e5f 0xd3a4b5c6270fb6))) (q (q (w 0x9746a7c1131a9e 0x25ac7978f31850a 0x25ae72381a70c4e 0xd4c08c823116c9) (w 0x391e144815d16cb 0x25ac17e87af034e 0x8ac4a28ee092d7 0x31042a387671392)) (q (w 0x69c3138f2d0cc6 0x2bb657686629e5b 0x391c1848f2d0c7e 0xbf47234f2d834e) (w 0x3cb60d38f2d1e5f 0x1eba799c23f1b5d 0x1f024b5c96b1e5a 0x38ae3da81a71c56)))) (q (q (q (w 0x38aa796c3091e61 0x109c4694e2b8d26 0x13346688eef0bee 0x1a4c71587db0fce) (w 0x234e0d3852d0b9a 0x73c0fc8b190cc9 0xa1c4b685c302ba 0x9743098271107a)) (q (w 0x73a715c63f034e 0x224c5e381ff03f2 0x189c71582c50f2e 0x14c797863f034e) (w 0x3cb4089811901d2 0x254a715c627034e 0x1eba797c50902fa 0x18ac46986a71c56))) (q (q (w 0x234e7838f2312d6 0x1684210883d1a69 0x17dc41b866f065a 0x25ae31384cd1dde) (w 0x272431384b51d65 0x3b842a387670456 0x69c31386631882 0xf9425c4d35896a)) (q (w 0x20f4143876702ba 0x12e60d3825d0c26 0x174c2e884a7076d 0x333c26880190026) (w 0x25fc39886b70ce2 0xa1c78d82370bf2 0x73c0ae87bb0f82 0xb1419683510462))))) (q (q (q (q (w 0xbfc69a869f0972 0x14c72382fd060e 0x46407480ed01e2 0x3cb4274864d0226) (w 0x333a25cc627034e 0x394c28c85150766 0x17e42fe827b12fe 0x33d46658a628ba7)) (q (w 0x1ac437c85ab1cc2 0xbfc2e98c7b175e 0x174e07880ed1bce 0x3c42e98f270699) (w 0x1e5c1018ebc8ba7 0x219431f86950cbe 0x189c79684b50972 0x3afa25cc7af034e))) (q (q (w 0x12d434a8e310f52 0x234c25c8f0694c7 0x2ebc58d83908973 0x184229847d0996) (w 0x464201890b1196 0x1ed43dd87b70226 0x2c6e1bf83a691a7 0x44a67ace211dfd)) (q (w 0x3b473445d38ba6 0xb1269acc7b0226 0x36bc69a825d128a 0x298c3e085d3065a) (w 0x1eec3db87971bce 0x15640d386271e5a 0xd422e9cf070aaa 0xcb4180830d1b42)))) (q (q (q (w 0x44c07482c51a9e 0xc0418686fc928b 0xd3c79983529b43 0x234c2e987ae9bcf) (w 0x12e478385550ab2 0xd5c1fe83b68973 0x15c479445d38ae2 0x21f2469cccb073e)) (q (w 0x21f60b58c7b06b6 0x28fc2138cad0e49 0x6428c4e2b88ae 0x379c0eb8e209c63) (w 0x3ace35b8e479e36 0x1ec225dc4bb0ed1 0xb1225cc77f0972 0xa123b4c89304e2))) (q (q (w 0x184c60e4ebd84c2 0xda42d0832d0a9e 0x115c22d885d106e 0x275c22a4eef8c4e) (w 0x3c1e33a88370b42 0x33342d08d3314f9 0x34ce0798db101e6 0x368c0f782e31b51)) (q (w 0xabc64e88af041e 0x3cc12f82151a32 0x3054743885c9b63 0x2b746d84c159256) (w 0x1ebc079825f042a 0x12e625c852d193a 0xc1c14481e706a5 0x13340798c1495bb)))))) (q (q (q (q (q (w 0x12e625c877e982b 0x3dc157803f08b5 0x3a9e2608ea69d0f 0x15b428d8281069d) (w 0x107a78dc35513ce 0x103e1dc83db081e 0x18342248adb1e35 0x198a20fc4b50176)) (q (w 0x107e25a841f15b6 0xcc426983d711a5 0x1eec20f83370cda 0x3ac43ce441f9a1a) (w 0x31d2469c1a70346 0x151c2dc83a71c66 0x180c30586430c82 0x16ec74b4f1b8ab2))) (q (q (w 0x2c7c71981e3039e 0x1e5c18f87b10c4e 0xbf4101828302ba 0x234c78d86630cbe) (w 0x314225841f0ab2 0x18344f4441f896a 0x1e9a74bc4b50176 0xf7c2a74cc99992)) (q (w 0xee42078955074e 0x103e6318501064e 0x55c3b7823d06a5 0x14041a783371992) (w 0x3a5c4888ecd0752 0x134c26884c5018a 0x197a11ec50d096a 0x8f44698f1b1886)))) (q (q (q (w 0x17f4130827d04fe 0x8f625a80c5083e 0x1834320840f0891 0x318c766831f0c16) (w 0xe9a13ec4b50a02 0x25541af854b07b6 0x183432186410892 0x103e2aa85090c06)) (q (w 0x107e3ce8d0b19d5 0x308416e804503a5 0x16841188d1f0842 0x25543dd85d70bbe) (w 0x197c2b6841f063e 0x14041f8840f0cc6 0x12d4284897d0cd2 0xf941d342dd8aaa))) (q (q (w 0x25541af854b0a8e 0x183432186410892 0x103e2aa85090c06 0x55c1a9893d0f75) (w 0x198c17e841f127b 0x15544be82dd081e 0x12d433487b70a12 0xb7425d87b685bb)) (q (w 0x131425c80c50176 0x1ed425c823d096a 0x18cc58e8d36847b 0x1dba16ec60b0c1e) (w 0x55c1aa87bb13be 0x180c306827d0892 0x24f4280427d896a 0x9f43318ecd05fa))))) (q (q (q (q (w 0x2b9416e427d896a 0x107e3d882dd8c66 0x107c48883a109cd 0x318c193831f12aa) (w 0x19a4225827d09ea 0x1e5c13ec0bb096a 0x1e8a20fc0c50a1a 0x217a13ec0c504fa)) (q (w 0x30ac68f83690b42 0x12e420f827d0f62 0x17c41f88c9a84fb 0x2c7c71985bb06d2) (w 0x15643d88627120a 0x12d478d8663063e 0x12d413e88d30f2e 0x1ed425c80c50176))) (q (q (w 0xff42ee423d847a 0xd346d7866d0e42 0x1a40e2828102be 0x3143cc87a70486) (w 0x1dba13ec4d309a2 0x55c3d687bb13c2 0xfc438687ac883f 0x11241aa841f0a02)) (q (w 0x176220fc4b50c1a 0x1eec121834d0cda 0x197c17e856d0f5a 0x12d405d841f0cc6) (w 0x1d6a13ec27d098a 0x55c20c441f82ca 0x12ee12081c48833 0x1edc3b7816511be)))) (q (q (q (w 0x12d420c8b0f0f5a 0x314262827d0f2e 0x355c0e2427d8972 0x346a273c0690833) (w 0xd7c1d344f58486 0x139e12184e68a03 0x3bba3adc7ad0f76 0x7140d58afb1cd2)) (q (w 0x5940348ac91d62 0x31c3d687b70f62 0x12d458784b9017e 0x24f60d58eb090bf) (w 0x9f43ad885f0f2d 0x1ed425c80c505c2 0x13a46bf423d847a 0x1d6e0d3896a84fb))) (q (q (w 0x1d6a11ec27d0479 0x3c4759485f8ab2 0x3a2a4bec0bf018e 0x277e1cb839506ae) (w 0x25f408b80571d65 0x2b9a4bec0bf018e 0x116c42e8a3f07a2 0x12e44be87ba93c3)) (q (w 0x2b961b2800e92fb 0x1ed2573c1651bb1 0x8f611e897d0d3e 0x332c44f833719cd) (w 0x13341f98bb1084e 0x8f613e823c963b 0xd72610c6af1bdd 0xeac1c94c638e22))))))) (q (q (q (q (q (q (w 0x339e0788ec89993 0x1eba5abc0f116ad 0x85c41b423d847a 0x21764f0885d08ae) (w 0x1304331893d05b9 0x7400d851685bb 0x99467087dd0ae6 0x394c26885550bfa)) (q (w 0xdc415682b114ee 0x29f44238d3307b2 0x3cc19a88450a5a 0x22dc3e14517836a) (w 0x145e19a87e10a2e 0x15ce19a85591a65 0x1a43ae8d890de9 0x9940c587dd0b62))) (q (q (w 0xac466684d30aa2 0x1f0c4238d33055a 0xcd428b85cd0ae6 0x3cc25c852d17ca) (w 0x1d6c3d0423d847a 0x11c43da45178f3a 0x1d6e1b88eb28ae7 0x21162ad8e6b1901)) (q (w 0x263a28bc4c10a2d 0x18441ed83670012 0x39bc2c685870fb2 0x2c7c2dd893d8496) (w 0x234c3ce8eb11832 0x145c4be869d1922 0x31430d80bb08e2 0x145e11e855b0972)))) (q (q (q (w 0x1f3a469c5730479 0x2fc06382910eb6 0x13c23adc4cd08b6 0x263e2668d8b163a) (w 0x23344f0c0c7017e 0x145c25c875b021e 0x1a44f0475b91a6 0x3aa40d58ea70f32)) (q (w 0xb6c26680c512d6 0x17345d1869d0aae 0x12e411e88d30eb6 0x241477a45178a2e) (w 0x155c34e896b0356 0x68c49e475b847a 0x155c30d8c19163e 0x1a742608eb10b76))) (q (q (w 0x1e84482c2db11a7 0x155c60a84711746 0x31411e80bb12fa 0x145e28b82a70972) (w 0x24f623888cd0fb5 0xb6a4bec3551281 0x11c43ed88d30eb6 0x1f842968edf0176)) (q (w 0x145c11e84b9127a 0x234e1988afa8eb7 0x1a44c749e1869e 0x27864f08352931f) (w 0x1f5c648898f0f85 0x2f449e87e10d3a 0x1f6c3ad879b0186 0x145c25c823d08e2))))) (q (q (q (q (w 0x24f43f08557182a 0x145c11e84710fb6 0x171412b8d30847b 0x1e5c53187c08a2f) (w 0x31411e87b10f6a 0x15c670475b8972 0xabc199811700d2 0x3cc05f80c71a32)) (q (w 0x1d6c25c852d04be 0x24f610b89a68eb7 0x13043d48ebf1d4d 0x4ac1d3498f8c7e) (w 0x9f613e875a8257 0x2e8a3adc5c30a01 0x8f43e04905920a 0x3144c78796847b))) (q (q (w 0xe8c27249a78d22 0x17147534a638742 0x2c7631f8691175a 0x298c58e89051221) (w 0x198c18f8a3b0f6a 0x1a444d387970982 0x112c238823d0c7e 0x186c25c80c50176)) (q (w 0x9f63d7823d84fa 0x134425cc42708ad 0x21747638454934f 0x366258ec4d1084e) (w 0xff42ef85dd0af2 0x1dfa58fc7251bee 0x10a469e427d84fa 0x13c453d8aba9833)))) (q (q (q (w 0x17fc1414abb99a2 0xcbc24f887099d7 0x79c26584c70416 0x232c1a9834f09e6) (w 0x100c12f83090506 0x34f65318a3a9a3f 0x1dc612182470ee1 0x355e16680fd1c89)) (q (w 0x9f46ccc4730f69 0x96e4d8825a9bb3 0x2a426f7c47304f9 0x11dc4604a9181ee) (w 0x201c2b6841e9bef 0x292a20fcb890cbe 0x292e39d87470176 0x2c746848ddb11c1))) (q (q (w 0x17fc131801d06ae 0x59446087470512 0x2bde1eb8af6963b 0x309a722c0c51ce1) (w 0x39a62c38c278aa2 0x17ba735c5fb08a9 0x1dba3bdc77b0822 0x17ec4f44e8b880a)) (q (w 0xbb465049e9884a 0x2fe43d4850b0652 0xbea74bc4ad085e 0x114045412f825e) (w 0x3aa621786168117 0x158c3dc8d290f59 0x3ace5ae84489a53 0x9dc194800b01a6)))))) (q (q (q (q (q (w 0x1ea4426861705da 0x142c1d384ad085e 0x18fc16d8ba30846 0x38f2069cb4d0c32) (w 0x30d274bcc471d2e 0x3aec6858e971632 0x11d4274844b01a6 0x185a069c63f0c32)) (q (w 0x1ea4285832905da 0x38f4256842f17f2 0x3ba474bc63f188e 0x2c5ae4d0b9a16) (w 0x2ce05982770892 0x34840a38143012d 0x185c2858d03120a 0x8a420e842f0166))) (q (q (w 0x28ec4c485f109ca 0x2fe442685bf0496 0x13047588327063e 0x158c6488c531a16) (w 0x11d4274844b01a6 0x2ce31f8619169a 0x198c069c4ad074d 0x2ce5a6863f0166)) (q (w 0x51e2c781f70bdd 0x17c43d885571a51 0x3aec1968343043a 0x297417581470652) (w 0x16f466183dd0c32 0xc243ce421d8166 0x198c7538e9684ef 0x38f44c484ad0b7e)))) (q (q (q (w 0xf740a3431f8c7e 0xf76079877e828f 0x10760ee81df0685 0x139615e81891441) (w 0x198a482c61d19b5 0xb14770825d18d6 0x206c633878a9477 0x11042914c538fda)) (q (w 0x1402428c58710a2 0x319e5c48e090c82 0x110428086411711 0x161c5d68ba50b72) (w 0xabc2ff8a0298d7 0x11d43bf4cdb8322 0x3cc66d87ac9a17 0xb5c3e64d299a16))) (q (q (w 0x14aa16bc0f30522 0x15744f582950882 0x108c31f8bf90b0e 0x342c69482d69c13) (w 0xb5c5a787b085af 0x296433042d79c12 0x107a52cc2a50c1e 0x1d1220fca4b0c1a)) (q (w 0x18342b6844906aa 0x34a633186670e8b 0x1cec05d841f05fa 0x17f46218b86883f) (w 0x12d452588c10c1a 0x1d143314a4b82ca 0x2ec52582fd13ce 0x35923a2c4b50e76))))) (q (q (q (q (w 0x1122525c4490176 0xc7a475c52911d6 0x1faa621c6231126 0x112c3d48c4311ee) (w 0x23726b2c7db02ca 0x16f43118b85028e 0x382626d8bbe828f 0x187c34585671909)) (q (w 0x12d457784df0b7a 0x11cc3ca4567881a 0xd541c98069190b 0x1f54411836f1496) (w 0x18345878bf90fce 0x1e02587c4b51712 0x3547594e3d88e6 0x10bc5ef812d0016))) (q (q (w 0x2d345ff8567074e 0x1e544e08e978c7e 0x12d45c0847305be 0x3ae453f4ea7854e) (w 0x11cc3ca87851d67 0x1f5275cc4b51946 0x3a5e25a8b811d2e 0x136c2248a811ce9)) (q (w 0x12d42b383a7085e 0x159e5ff8b4d0c7e 0x2a0608682df130e 0xb7c4e082911d2d) (w 0x270608682a701e6 0x3aca2b3c2df0acd 0x2a0273ac4b51946 0x2a063e08e751d5e)))) (q (q (q (w 0x208a73ac1b7146d 0x17042f485511072 0x11241aa8501081a 0x29fc0348aa10c1a) (w 0x173432688550f2a 0x161c5fc850d1946 0x12d45c484730c82 0x116c4ed8a208bd3)) (q (w 0x109c418483986de 0x3a5e2d08c9893b7 0x39b47198bef03c5 0x157c2c3860b0c86) (w 0x3ace64c878c97df 0x1a2a75fc4730efd 0xbbc0f185bf1ae2 0x136e21784db17be))) (q (q (w 0x2fc0638da30d6d 0xca475d87b09ae3 0x21942178bdf05de 0x2d341d384b50f52) (w 0x168464c882285df 0xca663a85ef0ab2 0x32e2177c2ef0f81 0x2f7c096800b01aa)) (q (w 0x2e045a683a7085e 0x12d46518a7f03c2 0x141467082ae825b 0x11241aa85130bfa) (w 0x2ec06180bd1b46 0x2f7e0798113022e 0x2ec14d8e4f0231 0xb1c0cf83670892)))))))))) (q (q (q (q (q (q (w 0x15b45ef87f71486 0x19042178b870cc6 0x81c25a81b50746 0x206c5c087ab0496) (w 0x163420983289487 0x11cc3ca8a43074e 0x29fc125812d1036 0x1d7a096c4b51946)) (q (w 0xdbc53e43298dda 0xe1c62684489487 0x8a476783ef0286 0x187c3458e5b186a) (w 0x16f43d484df0c0e 0x12d431f886515de 0x1bf20a1c40d0742 0x45c199832f1ae2))) (q (q (w 0x3cc68c8d0d0226 0x50c3e0460784be 0x22c1c341438896 0x396c0ac822907de) (w 0xe941d084df0d16 0x328c53f85c1081a 0x37242418a3e8117 0x1d943af86fb175e)) (q (w 0xd6c1ab85b30eba 0xdbc2898c8f10a6 0x206c3ca88230a0a 0x17c42b685590116) (w 0x81c12585c10bde 0xf1c2e6844b14fe 0x2e042398ca3081a 0x319a045c4b50286)))) (q (q (q (w 0x644479414397de 0x6441b788f282b3 0xfbe21388e0870f 0x27b42628c7f1039) (w 0x2f7c21286ad08ae 0x12d422588150f4e 0x81c0798bff0ada 0xcb4713448391ce)) (q (w 0x17c60798a7d135a 0x3592470c55512d9 0x2eac31f866305fa 0x330a577cc910f92) (w 0x1f6c53f85c514c6 0x3cc66d88091a36 0x112c23a878900d2 0x1f2412187a9100e))) (q (q (w 0x34743ed4bdf9016 0x1fac23a8bab0f12 0x201c3e4824317be 0x3cc08b4bab9016) (w 0x1f6c5a787eb17bf 0x2fbe3e480691316 0x2e6421c850b17a9 0x3cc72287db05aa)) (q (w 0x29741968bef0c7e 0x2c6426087a10c32 0x286446f81c494bb 0xd5c6a38aa69433) (w 0x5945e188c114de 0x2ec08a4aa78a0a 0x2f56063887c9733 0x116a5f7cca314fd))))) (q (q (q (q (w 0x3cc2f88c4d898a 0x63455485b28be3 0x288464c88310eba 0x17fc053801d0d5e) (w 0x218417e88c10512 0x1cb45e18a6f0ada 0x1eb4282866902ca 0x1e92053c7b70b9a)) (q (w 0xbf418486630982 0x2bb2633c7cd1182 0x1eb446082fd0612 0x97c3db863f15db) (w 0xe9c0a3886098eb 0x328428a842f0ada 0x1fbc0b2825d0bfa 0x18fc28587cd18ce))) (q (q (w 0x24bc3e24147969a 0x2e1413b4c678f92 0x2184331858f0982 0x1ada13bc63f05fa) (w 0x98c00e8afb1bb6 0x1d1c14485ff04c2 0x319c2c7c1651182 0x16dc1968277069a)) (q (w 0x29c63a8147188e 0x204c49787ec828f 0x29c63a8147100e 0x51e64487ac814f) (w 0xd3c24a82fd15e9 0x311c262832d09de 0x9de31f87b9177e 0x2e120a3c7b7028e)))) (q (q (q (w 0x1ebc5798c990b42 0x29c3da81470f62 0x11e2497c7b504ee 0x24bc3f687dd141e) (w 0x112c05387b5028e 0xaa441b40a78c56 0x15044e6883b1062 0x31e43e4844b0faa)) (q (w 0x109c2d68aa6828f 0x24be4188c990bfe 0x34a2507ce8b09e1 0xbf418487ab0982) (w 0x1f5454288c10176 0x84c57b4a8584be 0x20dc33a88c907a2 0x133419a89091592))) (q (q (w 0x97c0a38d0d150a 0x133449787ac828f 0x2bce6868cf2954f 0x2672633cacf0bfe) (w 0x1f0263ac3090b1e 0x2a9e2e6864d154e 0xbf43d882dd0f2d 0x1ee413e810d163a)) (q (w 0x31d426682790b9a 0x51c55387c10f5a 0xd320a3c0a70b9a 0x3264184866d0b1e) (w 0x130440487a1125e 0x1f2420f88111bb2 0x29c2e6864d028e 0x820a3c7b704f2)))))) (q (q (q (w 0x860b3835b00c6 0x29fc67d82071b41 0x125424c87211946 0x13c42778cd107e6) (w 0x107e6d08cfa85bb 0xfec2c7c49f09e5 0x2a9e1198350925f 0xd4a20fcb05083d)) (q (w 0x1c8457d83511b8a 0x17ec4644b0594f6 0x79c28d85150712 0x21c46d08353158a) (w 0x1c846518a7f040e 0x13c427783f3092a 0x1e645648a7b125e 0x112c32687d50a82))) (w 0xb1d8b9a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(3,53330877554705),(16,454886103695065093),(17,515044718053547161499015979150),(23,633901773084911518939671339176),(35,13825794191),(62,92369178460297),(63,131956429430928),(66,8301958157414907936913),(69,5192923329040899391452341571928151),(74,9187550532977523703905),(78,8523317303),(83,5192928284428313620683389804683351),(88,75566055071195379098886291),(89,5192928284428608827125469513785431),(104,1139511872942481555),(105,139103053660364),(107,6789217066326187810969),(124,15089679859869974413318),(133,117659959222405),(149,75566055071188231870718099),(150,42540427911503047814773085157563809879),(151,619035913110468662295442718866),(161,77380587638373577205186729),(163,5192923329040899386927298246271029),(165,67405731997284298554245260),(166,11274493961),(172,3800421130838347161625),(203,255033179546521786635035754500),(222,309515537338333352333466976260),(227,4868332964280174423327107244474504),(228,8597029514596345782420),(237,220455974060076),(258,5132068672287477190466749028606100),(264,30239925592079),(266,30240126828564),(270,42540468506039163511735285063264952373),(275,9445818463007429484711),(282,906210194089666827543739220009),(286,76473081297118850762317849),(299,1564732),(301,1144046259566682256),(308,14646976032994075500562),(315,9445881522748664889441),(318,1139537711398584407),(325,62870046267194771252543621),(327,18135842856281024290144260),(328,2751668246),(345,616568497283720817802066059390),(349,855785096552431766),(353,9076653869361651949718),(363,633902378470289163465786720343),(364,1153058409375260853),(366,5192923329039164820986530512576541),(372,572013782222954537),(375,633901773564549392749592297526),(379,1108009767241474203),(380,563017031214342189),(396,37478951172067865758367772),(399,5192928284428498146670925143589044),(404,3006759),(414,4648863265240792809516),(418,17047216310),(419,76775977050998992453042326),(420,563012083211083824),(451,463918594066292761),(462,30239321432071),(463,224306412503116),(489,38387453479846891496267846),(491,224854020571180),(492,69826572378191),(494,83568722632727),(503,26297199087456973920190468),(508,53332622827537),(512,68725986926609),(516,1139548152262303761),(517,33853465129440271045066768),(519,626473528497010444405973524628),(523,72845344589573134576918664),(524,238717171281338376),(526,12819284141),(527,222105040134173),(528,1071984270166769830),(529,1148554810352246968),(533,1837518131762454546),(542,1126035161940902037),(562,14966907031),(571,59380406312996),(577,23295503715937839188689583183119577575214060732441),(578,2271852728392916064217720206721040),(583,626466576951970530033482834068),(600,1139540462795194525),(604,51683154124822),(605,22542404427784),(609,138004615635100),(621,2854842513473736579290529825906295232321200153),(626,609123930094064865856539369559),(627,508935897702670357),(634,508962286787174408),(640,125908712800453),(643,3763586205431351590988),(647,34088551833622),(651,9445881521098726957116),(672,9371909852130196578344),(676,1031423831812808851),(678,1148557009912176828),(691,2854842515468045120384990684972522058919641236),(697,2039904),(705,33853944789827131569438764),(711,53331683287069),(718,623994323909329235073576566948),(740,633902378359608698477062373582),(745,508962289404715020),(749,4169450593401734242312),(752,9408979020804653916343),(755,77077913330979720920457388),(756,5192923329040936284926195272761431),(760,77380660758732454125559833),(771,454911394811650073),(776,124809335308436),(798,572019281995743291),(814,636377653311096785366513262761),(834,572025878663061559),(837,1153061708313116862),(838,391843405828898823),(844,1148554809748234424),(853,213856219611140),(854,391858252256043033),(855,216055242866692),(856,218254266122244),(857,75868175800576053846638739),(858,213858904293420),(859,222652312633348),(860,1126035161940942995),(861,224851335888900),(862,7748447747163028619411),(864,122405215083602288457072644),(866,3252501),(867,8389361709),(868,3318037),(869,3350805),(870,56631425687559),(871,1992356458997280194564),(872,3252503),(873,8389361723),(874,10133774361),(875,1918587496001439842308),(877,3318043),(878,3350811),(880,3219749),(881,3252517),(883,3350821),(884,69827176439887),(886,3252519),(887,3285287),(889,3350823),(890,216057927548972),(891,213861052039244),(892,217707194990636),(893,216060075294796),(894,222105241501740),(895,9408668240540568223894),(898,2271751207637107473953484406128649),(899,22542538678277),(900,191870819483724),(901,56631627227183),(902,43985028849689),(903,8523251547150365327510),(905,3252549),(906,3318085),(908,8523317307),(910,3318087),(912,222657145061452),(913,1801492083522560018),(914,217709342736460),(915,218259904036963),(916,224307217989731),(917,3187055),(918,463926292795170823),(919,3219805),(920,3318109),(922,3318111),(925,77380587498685011130130452),(930,77380587593328776247156777),(931,454900949786730537),(933,138548934582325),(934,563017029805056045),(935,18135842856281025699545094),(936,563012082606833717),(938,3285357),(941,9408915964911775596741),(944,8560329705973257527462),(947,8560329705973257527465),(948,77078097640790622163222678),(949,77380144857964065217847501),(952,92368641335345),(957,5192925804921346946633961932046352),(980,1153061709319733421),(1004,76473745654672370307825840),(1048,56631157776466),(1049,391851654179504150),(1050,69827377741886),(1051,69825297276990),(1052,609122116668419396535401037911),(1053,56631157776406),(1054,1071984270166614182),(1055,572024230469492798),(1056,72544293883936524698296489),(1057,1677901841),(1058,9187518997881305768086),(1059,69825297047574),(1060,51682885394454),(1061,34088551882774),(1062,1153061709319864540),(1063,69827377725500),(1064,76473745654669071571763384),(1065,60480052568134),(1066,633891797232867035849656401960),(1067,4649007398023202455628),(1068,1148557009912299708),(1069,9408979012007419617453),(1070,38387527302855832113430532),(1071,72846303851795110653861975),(1072,1153061709319864508),(1073,69827176415287),(1074,1148557008301686972),(1075,6936804533563708219540),(1076,84122639171612),(1077,9335178504565552848944),(1078,9445872508951536042172),(1079,1143998427991883828),(1080,3320765255823988736044),(1081,77078356052834191549022383),(1082,7932928714643804070023),(1083,9408668240540165546134),(1084,103366442524819),(1085,12147925126),(1086,55528894136325),(1087,224857711657009),(1088,1564720),(1089,833250047327371304),(1090,6825997952930667626524),(1091,105015844151461),(1092,69825498636368),(1093,1153061709319413917),(1094,8781695141206178586793),(1095,76470756885714495001133084),(1096,626455090828532136795864113302),(1097,140200551833772),(1098,8412399913481976782872),(1099,8117450201325408387220),(1100,1148557009912398008),(1101,9445854497302006636713),(1102,851279296895164548),(1103,69825498669118),(1104,950360688727212182),(1105,140204712927420),(1106,455617247499249268558897274962),(1107,572008835561537558),(1108,7932928714643804045462),(1109,100615582834820),(1110,76773541869104381845233790),(1111,32989040254996),(1112,314470925896481387388047007764),(1113,7674552683927042113669),(1114,454892702174330888),(1115,7583809577),(1116,1450044),(1117,1121498015665127448),(1118,8523276336),(1119,69822679760934),(1120,454896551270432809),(1121,9076816018191502762162),(1122,1108009767845454002),(1123,68725651243059),(1124,572010484829143110),(1125,7584096350),(1126,69826572460119),(1127,201766424133708),(1128,33854018585810625662386222),(1129,1819524072674304041),(1130,2039894),(1131,8389001245),(1132,4685936918815998140457),(1133,34088551882790),(1134,9445881522749001547998),(1135,83572547723273),(1136,77077544427643235665805481),(1137,2140029502323630850052),(1138,76171182117838041390874757),(1139,139100905971886),(1140,454892702174330905),(1141,4787215711312213245700121644335272),(1142,53331616120840),(1143,626453277144609765429198618758),(1144,4026867729),(1145,391851654179504153),(1146,563012082606932016),(1147,32989040255012),(1148,563012082606768164),(1149,828762948898160788),(1150,62129655382057),(1151,47833453846550),(1152,9335160511064274591891),(1153,828761849185075261),(1154,136905774383158),(1155,9224412492627606724791),(1156,69822679785510),(1157,7584096348),(1158,9445818464106941382829),(1159,10133643272),(1160,77380587633869427754893516),(1161,77078319244940828349309135),(1162,140204578291884),(1163,8389042224),(1164,62128917102600),(1165,62125158744072),(1166,62125158744089),(1167,508960088904769561),(1168,43985163067417),(1169,896278454763593753),(1170,423386198426705945),(1171,72845455256526777146785932),(1172,30240126844950),(1173,4685909891719534927897),(1174,594266229667752448791673356313),(1175,6510190621),(1176,68727664943149),(1177,16106922078),(1178,68727060471849),(1179,633901471333153050184327233708),(1180,38388007008284184792236081),(1181,1080956276055982120),(1182,1067415238322028591),(1183,9076816018191838306482),(1184,38487470710809),(1185,201764276387884),(1186,8194702601689527294289127728685076),(1187,563017029805252677),(1188,8892402629997260054577),(1189,67626274054214),(1190,9408969982265559056532),(1191,846777897297813668),(1192,26391030841369),(1193,1044961022799282309),(1194,1040433780048076967),(1195,16106922065),(1196,1121496924677243028),(1197,6510313489),(1198,56628540219439),(1199,1918587497101152796676),(1200,103915996954781),(1201,563012082607030325),(1202,1143993478645817425),(1203,8855193813449732988937),(1204,1157562001888608368),(1205,70126220757660545743331415),(1206,77077581330138582339649705),(1207,13356277768),(1208,1121499673590669445),(1209,756695457309204614),(1210,828761849185280148),(1211,1121499673590669476),(1212,92368640614409),(1213,1121500773102297238),(1214,108306593292313),(1215,69825297104947),(1216,572008833883758630),(1217,83019436843078),(1218,30238247550983),(1219,9999425558),(1220,9445881522749001547966),(1221,29139004497928),(1222,563000534983155732),(1223,9445881522747994464413),(1224,38387896282777701094899756),(1225,609123930094064850460490506260),(1226,29138735923205),(1227,1677885445),(1228,14161068164),(1229,562979093835128857),(1230,3557163037),(1231,9445818464106941358256),(1232,76169374120719644240347284),(1233,7583793193),(1234,2751668244),(1235,69825095983126),(1236,8117414153834476961820),(1237,60480052420678),(1238,495452589698629654),(1239,572024230469492830),(1240,17047216301),(1241,1121523316177813670),(1242,117657945956485),(1243,77077544414117043620905126),(1244,1135012122142802076),(1245,118209782145156),(1246,1062975421307985957),(1247,60480052568102),(1248,2854839792378200246457135656556658318851366937),(1249,9076694401758298259591),(1250,55617266090229096805867612),(1251,6936804534663689461894),(1252,1144046262788087982),(1253,38387490413869084560539692),(1254,56631157776422),(1255,8781695141208258961583),(1256,828761849185206425),(1257,69827377872990),(1258,563017031214735420),(1259,9076870067985174544455),(1260,105011884302430),(1261,56631157809239),(1262,846777897163571353),(1263,250091091976681944363867111428),(1264,222109872128041),(1265,8523251547150365376687),(1266,56630687752199),(1267,1153060608667295932),(1268,990873288660639780),(1269,9445872513900143747260),(1270,1080981565830127687),(1271,9076843046387410083975),(1272,572025879736934494),(1273,9445881518900173889726),(1274,1022420481855627428),(1275,9408884439714182512806),(1276,1022418282630906004),(1277,69827377856604),(1278,8892371100950437871782),(1279,43985028849681),(1280,8523224525002509566087),(1281,56630687973398),(1282,60480052453414),(1283,1135011021691650204),(1284,1031424932129742981),(1285,9445881521099733713007),(1286,9076874545743393079471),(1287,9664471134),(1288,9076626847213997645974),(1289,8523251547150365401238),(1290,74357498236005667501957255),(1291,572019282331623472),(1292,1080947483116642340),(1293,62129655119889),(1294,66497856797758229383905413),(1295,56631627399206),(1296,56631627538470),(1297,1080961229026295973),(1298,76775866172376166591283348),(1299,77380661434328480975610037),(1300,1121500773102297223),(1301,9445881518900173586611),(1302,9076870068535266418886),(1303,69827377872958),(1304,1135033560404377661),(1305,77380587570812985120686244),(1306,68727060865041),(1307,250093509938992619872183500836),(1308,1035926876180766772),(1309,42540427923880029064611982449494630436),(1310,1787976885586771972),(1311,1787980734951243780),(1312,7583809553),(1313,463918594536169497),(1314,824258248953725061),(1315,98966516506685),(1316,633901773896658310375437312024),(1317,633901773564567414846697013301),(1318,563012082606710825),(1319,1548336),(1320,7047444454062500708488),(1321,846777897163571333),(1322,10847144930335655264275),(1323,62128917086216),(1324,42540427909027166961358010368744906900),(1325,31131979875570177766735876),(1326,348491518001472823560417998222916307050521),(1327,1787959290313760772),(1328,1837530776884428881),(1329,123160269340877),(1330,4685972948162437439538),(1331,508967237811044429),(1332,15944596389893),(1333,68726255394893),(1334,2324537477657939615752),(1335,59380540940324),(1336,572018182081609791),(1337,3173083187703512612868),(1338,37480722248671019093557292),(1339,47832917008403),(1340,34088551653395),(1341,69825498669085),(1342,391851654649405465),(1343,9445872497403442348204),(1344,348491185593042022272599567450763954937881),(1345,463924642386993193),(1346,633902076238469405011387801653),(1347,1823973793681547270),(1348,572019281996062790),(1349,34155881006742070077235208),(1350,508962289739964441),(1351,69822679752751),(1352,391843407506776071),(1353,572025879736918076),(1354,68916889231285583149793437),(1355,441397847553171511),(1356,68725651243067),(1357,9408965508355497582782),(1358,68916667433457500624855065),(1359,69827176046639),(1360,9999425544),(1361,74960337607122626161082516),(1362,4685927887424400334868),(1363,4161134633),(1364,56631426277455),(1365,37480832969667857997201457),(1366,486444287844851717),(1367,6510329935),(1368,108312969494662),(1369,9408979023553701462238),(1370,631425591586668718407550746814),(1371,77380661380308928101482672),(1372,59380540940356),(1373,1783495277937410077),(1374,55531578957860),(1375,2515249074903823188992562502352900),(1376,77380587498732848476881044),(1377,33853944789819433645621292),(1378,37480832969660160073408558),(1379,29319771904421380357472300),(1380,8523595835),(1381,55531914666061),(1382,141304359002224),(1383,56631627014151),(1384,120960709066900),(1385,8117535747720645779481),(1386,454889953395154949),(1387,1783460090746355756),(1388,26391030824985),(1389,1548350),(1390,3557138452),(1391,90712930852872),(1392,5030503101870477696321527396769800),(1393,990910128676315293),(1394,125907303022726),(1395,727939574434689301093657149446),(1396,572024229395554366),(1397,69826370846779),(1398,77380587633829836812099634),(1399,348491518001472827489426907514691193143383),(1400,77078097884011393944436902),(1401,2048666987335829961805140569939974),(1402,1148557009375428796),(1403,33854018585804027250196524),(1404,8523849787),(1405,222105241526313),(1406,76473708490929757775700120),(1407,8523218991),(1408,8892375605650314944687),(1409,515045322516465967765447049350),(1410,38386973792437332219338781),(1411,8389091383),(1412,9408947493957323702462),(1413,1108007568553853078),(1414,4161232925),(1415,5192923329040936284925645516947543),(1416,38386863166017186210103340),(1417,9335115471767049961629),(1418,55530034888709),(1419,56631627382820),(1420,16980353230),(1421,1040451374381850759),(1422,348491351847953529198360610623260784779304),(1423,119688342123799251673104425),(1424,9445872508951535780027),(1425,75264044833085625088704680),(1426,9076883578782177681577),(1427,68725987065885),(1428,9408961006405741690977),(1429,68727664812061),(1430,1824027674583752780),(1431,1783495277937418316),(1432,12913288357382778961998),(1433,69827377766429),(1434,1148557009912430780),(1435,14966071376),(1436,14966202465),(1437,77078245480477032680317118),(1438,6510329873),(1439,9076798001593969074199),(1440,8389115933),(1441,8389001261),(1442,4990064567963310287404147288637574),(1443,12684501033),(1444,1144052860663341242),(1445,66498484090639526938181777),(1446,1153061709319905485),(1447,77078356174455570743861416),(1448,828761849185288349),(1449,1144046262788169902),(1450,6510207044),(1451,5838675975),(1452,56631627333679),(1453,68726255534157),(1454,130307430326404),(1455,56631627604047),(1456,56630218186820),(1457,56631426293839),(1458,70123933284833108085121044),(1459,56628540227631),(1460,2089231806845254059076751080964100),(1461,56631426162767),(1462,14462814868921438027822),(1463,77077913394053208803508400),(1464,4026900497),(1465,631423775762676315618001911977),(1466,88255311515560969450618884),(1467,68725651431484),(1468,1148554809681158351),(1469,68727664902197),(1470,119859250946199),(1471,727939573918184966781059522583),(1472,140754468380829),(1473,828762947890700311),(1474,9445881522748464226476),(1475,9335178533710866424028),(1476,9445872513900143747292),(1477,62129319985231),(1478,1049447026616762533),(1479,8412539555860442194052),(1480,68915560935102388437680260),(1481,55617339674526364237086783),(1482,55617339782629798798172247),(1483,8892375604550803300525),(1484,81915294171144),(1485,1148554810352263352),(1486,1153058409979633848),(1487,1085497268072390820),(1488,9445854497302611009720),(1489,1139547611097522360),(1490,1121526065091354820),(1491,9187519006128649724039),(1492,9335174032860353700024),(1493,2854842515468065400318714221349847288932728919),(1494,1121527164602982497),(1495,1842020078028251140),(1496,28413077566733106960080900),(1497,77380661294714143680905388),(1498,68725987041367),(1499,68727060832333),(1500,9224493560170953719986),(1501,139100570427549),(1502,29139004497942),(1503,9445881521099398504670),(1504,9445881516150522241214),(1505,463926291520200745),(1506,1067452079008948356),(1507,1139548160517439645),(1508,68723033915428),(1509,4161085457),(1510,69827377741879),(1511,1080994217999245484),(1512,572025879736934455),(1513,9335137996365948010660),(1514,55528894177285),(1515,9445746397715199426717),(1516,623994324093756122520821670036),(1517,1040457421158686884),(1518,69823015346224),(1519,47832447000584),(1520,69822679760918),(1521,69822679785494),(1522,572004985123282969),(1523,7584202769),(1524,1135039063399170237),(1525,62129789599785),(1526,887310293809905828),(1527,9445872508950931742894),(1528,4161183773),(1529,70126220762173494038659208),(1530,9335137994716412084412),(1531,7932955736241568268438),(1532,1148557009375502556),(1533,13503584177088541343783),(1534,9335174032860353724600),(1535,140204713017569),(1536,8523224525002509721750),(1537,7583793169),(1538,616568497025452864129841119367),(1539,9334881263145949929620),(1540,30829748465705265861550086),(1541,98967322140813),(1542,846777347407683732),(1543,1031424932129874068),(1544,1044961022799282325),(1545,8389115957),(1546,70126220505421030774726681),(1547,76473118411300978417803400),(1548,51682885427219),(1549,4888635188481643205669913334481065),(1550,8523251547150365376678),(1551,1148550411634647238),(1552,252556090025577527100190015492),(1553,9408924972660920205478),(1554,71335183677961894102401192),(1555,72846488535441619373424808),(1556,88859848212345678522023942),(1557,1040457421293019305),(1558,563017031214538822),(1559,1121496924677243037),(1560,99516138307731),(1561,423386197889835033),(1562,9445872513898734149806),(1563,76473413523137769741950997),(1564,8449626711987856973988),(1565,563000534513369133),(1566,391858251249369095),(1567,1450046),(1568,1153060608063275196),(1569,5192928284428313602663494744178860),(1570,828761849185075262),(1571,1148557009375518910),(1572,9335178463332792926249),(1573,59928753053766),(1574,122601385541654),(1575,1153061705090981983),(1576,9408961009155191931064),(1577,628942455443990660116910973015),(1578,572025879535558743),(1579,68725986951197),(1580,38085295888482371839295534),(1581,8560329707621518287023),(1582,75264155684703895750516887),(1583,423386197419933721),(1584,1148554810352263394),(1585,1747451636101980164),(1586,463922444504588313),(1587,17115859174616338620593948362111508503),(1588,138003474841748),(1589,77380587629366378084737121),(1590,69825498677335),(1591,12839492372788973019164),(1592,572010484829134927),(1593,14026547294),(1594,454911394677334045),(1595,59928753053704),(1596,463926290647785513),(1597,454892702778163205),(1598,463893304023654407),(1600,1153058409375260841),(1601,1040432131384614935),(1602,139653077254168),(1603,9335174032860353331369),(1604,463926292795285545),(1605,633901773084767401552370876584),(1606,47833453633555),(1607,56630687506451),(1609,2271751207637107473949635981131780),(1610,33539064520742),(1611,60480052543575),(1612,60480052568151),(1613,8117233976859939176518),(1614,391843405828882440),(1615,9408965501757622247602),(1616,9408979012556504359090),(1617,9445872508950931742893),(1618,10846928735012546469897),(1619,423386199231766547),(1620,8560113501852780404871),(1621,4649011904371877331020),(1622,62129185644621),(1623,5132066196407398453069165263569008),(1624,13503584176538181550119),(1625,88255274414892394825711620),(1626,56630687957060),(1627,572013784035155990),(1629,139644487065687),(1630,139652338819167),(1631,4612194980717128024093),(1632,563012082606833700),(1633,1148557009912447198),(1634,9408979020804318355639),(1635,307043285955912527111399260236),(1636,44535388880904),(1637,69826371084375),(1638,572017629976780822),(1639,38386900045993434027507756),(1640,6510329933),(1641,9445818463007428714545),(1642,136347495612440),(1643,16710811672),(1644,8053768216),(1645,463918594066292758),(1646,136905304703000),(1647,1139547611097129129),(1648,30829305680793252013326340),(1649,37480131907819716311875612),(1650,16322195845417701916852228),(1651,47831507476487),(1652,71939646596753318401589398),(1653,45633759518756),(1654,8412679160296561352741),(1655,30224768984008543076139012),(1656,77380439978821254500040758),(1657,17531416839961858464342022),(1658,14905424104259827433478),(1659,62129789739056),(1660,136905774579814),(1661,222105375793193),(1662,53332153065540),(1663,454892702778335252),(1664,8560118009301034123397),(1665,71939646596761015184359593),(1666,3542193746400837730332),(1667,247606143699950350403966746630),(1668,69824827506767),(1669,2039832),(1670,55528894382125),(1671,846777347407683748),(1672,1783478785128718412),(1673,13503521126143398363185),(1674,9408965508355497320620),(1675,572025879736934462),(1676,391847256133115929),(1677,454892702644117512),(1679,4169401057654660833309),(1680,117661570228361),(1681,1148550411634647206),(1682,391843406902665236),(1683,4990062091780815605130976052953223),(1685,37783101318059662709833774),(1686,3800421122591875735577),(1687,4685972946511357853718),(1688,9445881521099197178046),(1689,70126220505415531538866201),(1690,122407465870126401263443988),(1691,4827785482278566801817606686490711),(1692,3210048751038498021398),(1693,1062975421308764293),(1694,5192928284428498070104233316139190),(1695,572010484828921881),(1696,100617461989529),(1697,3320765255824324354092),(1698,9076653869361651949734),(1700,224854221955118),(1701,572013783833829438),(1702,31131795439656287464644612),(1703,74355690216362669104111636),(1704,463922444504588329),(1705,38085295888475773427105836),(1706,126457663250599),(1707,1040432130579177619),(1708,62125158727705),(1709,69827377856572),(1710,4685981958110806728729),(1711,4169428084752130580505),(1712,162179173105668),(1713,255045269358156281734655688708),(1715,572019281996062807),(1716,60480052510807),(1717,56631157776435),(1718,55531914207237),(1719,62126568210473),(1721,563003286044237904),(1722,30238247649299),(1723,454892702778204165),(1724,222852783928994738480156295172),(1725,32989308690468),(1726,572024229798355023),(1727,136354475475031),(1728,3689691126247949647876),(1729,314465485176787228646323568644),(1730,69825901322327),(1731,25993897608793307228454916),(1732,55528357437448),(1733,6510190600),(1734,8523726907),(1735,14942047361034696671238),(1736,143617668984422448746939432964),(1737,68726725271643),(1738,1837537375027994718),(1739,68726724976693),(1740,1253472),(1741,508967236401504301),(1742,62129789599789),(1743,5172638446277990208757447295500478),(1744,222105442828317),(1745,391843405828792327),(1746,14831984737),(1747,743162665576996924),(1748,30829748429675369062522886),(1749,563017031214809165),(1750,13221224527),(1751,222109872152620),(1752,30830818381368988665061396),(1753,67627347927078),(1754,26391030702085),(1755,240189082819664412155060797484),(1756,14647106637931078631428),(1757,1033125766064871882756),(1758,56631426015279),(1759,2287666511357753573417),(1760,391835709247488007),(1761,62128782958640),(1763,15089828495700107870212),(1764,123616465476733266517180420),(1765,906210194052786850746367066150),(1766,15053115169133661093947),(1767,441403896880578610),(1768,572025878461669447),(1769,572025877991931983),(1770,2515254027570674695224633979879428),(1771,68727664844845),(1773,391858250309730311),(1774,76473265944723366846775390),(1775,8389492795),(1776,10847144912193042309126),(1777,274745968568901640),(1778,55617340012335922936791142),(1779,222109872562236),(1780,4058747622506346389541),(1781,722987208006830026910370938884),(1782,76776124413265903276703772),(1783,1139537714418712663),(1784,29140078370836),(1785,490917101146767368),(1786,9408695262138332397718),(1787,3984951616472533508132),(1788,13429788191944442880044),(1789,68723436593188),(1790,633902378470199081030495633462),(1791,1157565308946219104),(1792,391858252256043027),(1793,9445881521099398504638),(1794,47833319546887),(1795,824242854582960260),(1796,77380661420846272550281435),(1797,1085497268072390852),(1798,51131451678741),(1799,1992356458997481521156),(1800,222105577119788),(1801,391858251249393671),(1802,1085493419445690537),(1803,43985162919943),(1804,88859848212345678522023959),(1805,68726725247029),(1806,67623992074276),(1807,1837518131426869317),(1808,222105442885678),(1809,563000534983155748),(1810,47834259185671),(1812,88520953921552),(1813,34155881069802362478182404),(1814,8389115963),(1815,1040457421158785193),(1816,454917440850173957),(1817,132503634845865),(1818,14315123785353289572356),(1819,77077323026173159754268826),(1820,1031427681043259561),(1821,118478530806414892184436742),(1822,123706332741656),(1823,8707894651363545030829),(1824,77380661434359820211175599),(1825,455613017697956356830343823440),(1827,222109872562229),(1828,1040432131384615062),(1829,7583752239),(1830,10847144917140509089798),(1832,6678523091085048389780),(1833,572024230469156911),(1834,490925348289396781),(1835,1819524076835577909),(1836,906210496653181138926179958844),(1838,1031433178601300070),(1839,69827176136751),(1840,69826572550191),(1841,38085258954455229361668140),(1842,51132458647620),(1843,628947897750361596845895303334),(1844,76473450461726243993059496),(1845,54432134520902),(1846,9335097462319832473769),(1847,74357830281905344559308966),(1848,47832447000596),(1849,9335178533710396661980),(1850,2048766033420227541992927238889511),(1851,572024230469533743),(1852,9408979025202364457129),(1853,6789217066326523355284),(1854,62129655373872),(1855,761192459464155268),(1856,9335137994713458876569),(1857,140202833862860),(1858,609139345669368582630597296297),(1859,423386197420032007),(1860,9408915964910768808070),(1862,311989907624873321228211896324),(1863,636378257774015576790543966358),(1864,74356280539203979342659716),(1865,77682892871240829436764310),(1866,572013784035156050),(1867,131398552559703),(1868,74355727132375418844422291),(1869,1328615222764298316),(1870,76473782494107425654292668),(1871,88255274419400942389723140),(1872,4685756745689214271492),(1873,270245116042616837),(1874,495452589698260999),(1875,348491185593042022272599567450763954675736),(1876,1126035161941237938),(1877,56825601668094157741260933),(1878,626473226597592430477972045996),(1879,100061396803607),(1880,9445872508950931685533),(1881,8486186881529672294424),(1882,75868987556423631027691686),(1883,71335183677961894102442152),(1884,633901773564549379002072481816),(1885,9408979020801432281245),(1886,32989308690452),(1887,1843224),(1888,594274089346039146732810502280),(1889,2250741493062791380996),(1890,2515298598551167508531403343396908),(1893,27203708975707367282163756),(1896,4685981953712290521136),(1897,62127574925380),(1898,222108932620341),(1899,9408884439714383716527),(1900,270245118056177705),(1901,279801652587444636142385905670),(1902,1677885457),(1904,1130507972356915350),(1905,633902378470208089879018397877),(1906,238718270792957957),(1907,77078356174462719918440543),(1909,1022421581367271574),(1910,9408663730893022765206),(1911,571983915489803958286568579094),(1912,626470506145387755356470165532),(1913,30225322444884697820577798),(1915,2576168110887034316544274585690120),(1916,1843320),(1917,29139474219027),(1918,47830433693715),(1919,3726512548007116963846),(1920,4685927891273496297478),(1921,423386199231766535),(1922,222109872128044),(1923,609136323133165828765366542398),(1924,131949449314400),(1925,10847144912193109417993),(1926,1788012071502929924),(1927,9187519006122944765993),(1928,77380144830941916288123055),(1929,1819487788119498793),(1930,572010485298946127),(1931,1040433780786299047),(1932,1157564208629399648),(1934,727939572700690847966047551493),(1935,1139536614974398628),(1936,1153058409308151977),(1938,105015844151468),(1941,123707272921142),(1942,74355690162257349088321556),(1943,1044962122512277637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c41f98b050f2d 0x2b242668b8119a2 0x2e0458e87c1099a 0x2c7605381470f5e) (w 0x2c162788c711609 0x2c3225dc0670975 0x2c743da4b0d8662 0x31c66d08352963b)) (q (w 0x1c845f78afb040e 0x13bc53d83f3092a 0x1e8c5648cd109e2 0x1f7440d8b81099a) (w 0x51c58e88070f96 0x15b46fb40a7814e 0x594331884d05fa 0x2ec63441478c7e))) (q (q (w 0x1f5a32fc73b0cbe 0x14145b1473b9886 0x2b1413f8a6e963b 0x363a562c3531dfe) (w 0x31c2621ca871dfa 0x339c6214c6995f6 0x28da621cac918d2 0xd3c198866d1bd2)) (q (w 0x287a634c50506a6 0x46453784530372 0x199c543856d0226 0x1cb463482fd1b42) (w 0x31c662184d109a6 0x3b8263fc337154d 0xcb43e280e90312 0x19cc431883b139a)))) (q (q (q (w 0x112c42a85410f9a 0x6e46754c918c66 0xe4c65e89cd1062 0x32e6225882306de) (w 0xd4c1f882310bdd 0x133433785a109e2 0xd546488cb919d7 0x193413c8e691496)) (q (w 0x161c5fc850d0b9a 0xbf45c486330c1a 0xa6c2244c9190da 0x9043bd429b9466) (w 0x14042e083530462 0x21543f38bef0536 0x161c28685cd0c9a 0x2e24320860d17f2))) (q (q (w 0x3244675886d05fa 0x2e24436863305fa 0x16f43e0477b8b0e 0x8c41f885ef074e) (w 0x161c17e835309e6 0x1dec24a84bd095a 0x215443087c090ab 0x1dec24a8c6d0b0e)) (q (w 0x78a053c7b5014e 0x3c2c0df424d849a 0x90c3dd41bf838a 0x1f840a388288ef7) (w 0x2e043d34855902a 0x28ce2a088ca90db 0x36ea436c86d0fc1 0x7dc12c4b899832))))) (q (q (q (q (w 0x26bc2fb88a49923 0x26bc2fb8830914b 0x32e60d68c1c935f 0x1eb2053c0a70f75) (w 0x33ae05382fd1346 0x16844c486230f61 0x2136426856d0bb2 0x12542ec8c4f09dd)) (q (w 0x18fc43086630ada 0x313e10b833c90c3 0xd4419688610f81 0x29c67587ad0486) (w 0x1122053c0a7119a 0x29c3da486181ba 0xd3c11f8e10814f 0x24f43324ceb86a6))) (q (q (w 0x4f268ec2fd1b42 0x4e06181190026 0x12a209ec3ff0b1d 0x1c2655e858f8e12) (w 0x2eba102c4c10409 0x30646e34d2980be 0x351c4248e869a8f 0x2afa6a3cc190d76)) (q (w 0x2ebc089811700aa 0x29a602f8a6880ab 0x214a55fc05f1329 0x13ba6b2c5a506ea) (w 0x2fec5104d718b1e 0x4ec0104d8f9932 0x13bc67d8d470272 0x447868a248043)))) (q (q (q (w 0x1fdc5c782c90c4e 0x208c63a87e70042 0x1c941cf875d1b1e 0x126466886fb0e42) (w 0x31d443783f309de 0x2b24582402189e2 0x82582ccd10277 0x2c1427480a70d26)) (q (w 0x21c2010c7bb0f5a 0xd4431f8665127a 0x1a9c17e830d0602 0x17344d1824307ee) (w 0x13c424a84990042 0x29c3158cd109de 0x35c2010c7ad09d2 0x86010893d8c9a))) (q (q (w 0x3bda5c7c6930f81 0x13c463ac831071a 0x109c22a8b8f0c76 0x1eb427480a70042) (w 0x1f02010ccd10b9a 0x13a405386931e2a 0x8649980211a8f 0x29c22586931979)) (q (w 0x1eea010c02109d2 0x1a9c4ab863f1892 0x13a4053862b0042 0x15c447e40218f5a) (w 0xfcc02a839e92af 0x13c43ca849914d2 0x1565828cd109de 0x2c161cf8baf0521)))))) (q (q (q (q (q (w 0x19343498cbd00a9 0x1eb427480a70896 0xfcc58240558042 0x3126668878f14d2) (w 0x268c1a887211a39 0x1264624824307ee 0x334427784f1092a 0x1e3c5348b049893)) (q (w 0x268c17e886a9a3b 0x35c631f886b8486 0x312426384cb1a3a 0x4f43dd4c498c7e) (w 0x18ac02a86a71892 0x843d684e9014e 0x1f0249ec93d00ab 0x13bc240845518ea))) (q (q (w 0x1a4c49e84f1084e 0x1eb42e684e9014e 0x2ab249eccd11a8e 0x17c56a81191556) (w 0x2bf43f34aad960a 0x146a582c15d02ca 0x146e27983af0756 0x1eac5568b050e12)) (q (w 0x133426584c70f2a 0x19342e68693127a 0x1eb427480a70c56 0x1eec49ec0550042) (w 0xffc4ab4c499196 0x2ab6556878e92af 0x84556858f1215 0x1543d6893d0996)))) (q (q (q (w 0x2ab63268c49098e 0x5740b28afd0fc1 0x2bf455e851a95fb 0x24f455689570f4e) (w 0x1eb4315802100aa 0x156266813a8043 0xd4a010c0210f6d 0x17b209dc30d0472)) (q (w 0x39a475b8ddd0b42 0x146e2c385510a12 0x24f633782170b61 0x24641c8806306b9) (w 0x75c53a49578806 0x255c1b782350b6a 0x1bdc37d87110eba 0x15a211ac403198e))) (q (q (w 0x574294852b0a12 0x177c0e283550ada 0x15a6122806713fe 0x1eea4abc6ab0e21) (w 0x27fe465802117f2 0xdbc2fd8e1908b5 0x1543e04aad9062 0x15649789ff0f5a)) (q (w 0x2fe43d682350f75 0x24bc010850d0c9a 0x15426384cb099a 0x1562258055197a) (w 0x13bc2018acd1979 0x112c02a849509e6 0x13ba02ac4e9014e 0x27fe26382358932))))) (q (q (q (q (w 0x2b362748acd014d 0x218c28d8279111d 0xd4a28dc7d50f9a 0x1f044c882391bc6) (w 0x1154418838d0a36 0xfcc67184270902 0x1a9c02a80210c9a 0x334427480a70c56)) (q (w 0x13c41f884ef092a 0x112c5668cbd159a 0x1eb2240c8cb0043 0x13cc2c783b511fa) (w 0x132c263864d0806 0x8602a80210902 0x13a402ac62b1afd 0x325a010c0210903))) (q (q (w 0x6542fd842718b2 0x1ee228dc9cd1062 0x1f02431c7b110be 0x17341f9851b04ee) (w 0x301a13bc4f119a2 0x2e3c13b451b85a6 0x66c19485b084ef 0x3dc10988311a12)) (q (w 0x211c4c08675106e 0x173401081b5066a 0x1cbc63740f784ee 0x20c455684270dd6) (w 0x1ec4311831e84ef 0x2ab4411431f8f82 0xd3c196831e8653 0x9e4274844b0612)))) (q (q (q (w 0x311c77887ee8e5f 0x198c17e834f065a 0x1cbc13b87c10c7e 0x3dc01081b50c9a) (w 0x2e3c277849509e2 0xd042608eb084ef 0x1a4c3d8831f0f2e 0x2ab43f7431f8f82)) (q (w 0xcb43928c470dda 0x1cec17e8a27069e 0x112c31f87a90cc6 0x3924194472f9106) (w 0x1f9c39288ad0dda 0xca60da872f0fee 0x1cec43b888b0f39 0x37b43f3472f8f52))) (q (q (w 0x126422b80e90e5e 0x13a42258329084e 0xfcc24a81b51106 0x13c42778cd1171e) (w 0x9de07b802104ee 0x109c3768d7d0e49 0xca64188aad0bee 0x9dc0da8cd110c6)) (q (w 0x3de49980f70042 0x1c846758e4b1b41 0x1cbe1b58e2a84ef 0x316207ac0f51b71) (w 0x326428281951596 0x1a4c5df87b91442 0x112c65e87b70c7e 0x131c26584cd098a))))))) (q (q (q (q (q (q (w 0x33aa39dc0f70b9a 0x32b417e8e130d82 0x364102816b1b16 0x1e5c71487090b1e) (w 0x100c68f840909e6 0x32f43db87bb0c7e 0x840da844b0c9a 0x3dc26384cb021a)) (q (w 0x37428d40d98e76 0x84c5b642058f5e 0x146e64c8a210df6 0x1c84360cda119d5) (w 0x2eec1038797125e 0x1ebc3dd820505a6 0x20de497851a8e13 0x131c06c873b0e11))) (q (q (w 0x36601080f70996 0xbf42798cd306a5 0x2fe434989eb092a 0x32f439dc5870c7e) (w 0x3dc010844b0abe 0x641ae486381b2 0xaba43bc3950722 0x21dc229836f1962)) (q (w 0x1bec389875d198e 0x131c26584cd1a22 0x15544fb488b8806 0xabc3dc81890a12) (w 0xe441b4845306de 0x222c20184f30762 0x1bd2447c50d0f76 0x212c3ae88ad865e)))) (q (q (q (w 0x8fc229836f0b6a 0x175c2ef8391046e 0x133444583b50762 0x223a445c25f0996) (w 0x36412f88630c9a 0x13ca447c02101ee 0x223c41484031116 0x3dc266864d10c6)) (q (w 0x1f9a431c0d90a1a 0x1c242af8e810e76 0x133401080d910c6 0x36607b84c70996) (w 0x1edc18f88370f71 0x2efc2e684e90896 0x329218fc63f0d26 0x169c1ca8acb1d36))) (q (q (w 0xdbc64c8a210a0a 0x5746bd47098806 0x8dc11f81cb10e2 0x163c4ce83090462) (w 0x15c40ae8e42906f 0x1ee40d38837157a 0x13cc3b780770e12 0x1eec16684030812)) (q (w 0x6d432687b10f6e 0x9e418f84c70996 0x132c26684c50042 0x18fc06c80f7098e) (w 0x8141358872863f 0x6d444187b10f5e 0x3dc26280d9063e 0x3dc2258cbd0042))))) (q (q (q (q (w 0xc7e2af873a840b 0x102643b87131a21 0x39722b8c3910762 0x13cc2b8836906de) (w 0x1ec418f87bb0806 0x143406c80f70042 0x8607b8cbb040a 0x1afc35784291c01)) (q (w 0xe441ca801900d6 0x9da035c36f13ca 0xdbc2f840d9827a 0x31c05f86ba81ef) (w 0x860108480827b 0xb1c1918b7311cd 0x14ca102c62304d6 0x1b5a18fc5fb089a))) (q (q (w 0x5ac71844818852 0x265435b4571932a 0x5741aa88968d7f 0x19942b68a6f0a26) (w 0xee429147098a0a 0x305a1ddc41b0776 0x1e3c16985491cfe 0x9b442086168a93)) (q (w 0x18fc30f896d063a 0x2fbc1258f108e77 0x21060628f2c906f 0xa2413180f119dd) (w 0x314142811315ba 0x3a8c08c48638612 0xc24062886310e7 0x201c63c87da90c7)))) (q (q (q (w 0x222e40487c90fd6 0x1f72447ca851035 0x1f0c3eb87df1912 0x1e043a2878a912f) (w 0x2f8c447496d8d3e 0x1f141b780f30be2 0x34b43f6488f8f9a 0x25b444787451026)) (q (w 0x222c34f889708e6 0xba478c488b8042 0x29c3e487eb06de 0x1e2a053c0211012) (w 0x1e043c2878d1912 0xdbc19a8a7c85d3 0x225e3e687c5111f 0x1fbc3ce8c710fd9))) (q (q (w 0xbf45408897013a 0x11cc16f802f05d2 0x1a7c5c084b50c56 0x2fbc103888b014e) (w 0x222c05384b50d3e 0x225e17e809c9117 0x25b62c3869f13ce 0x11cc525897d0f09)) (q (w 0x1f143f787d706de 0x183434f8b0f12da 0x12d44458587170e 0xdbc4a047d7814e) (w 0x1f143f7878512db 0x11cc14d8355013a 0xbf430687d70bd2 0x12d434f89e7170e)))))) (q (q (q (q (q (w 0x29e4458587014e 0x20c441d84290d9d 0x1f5e01087b48d9f 0xd3c1a98a8711a5) (w 0x1d143db488b8232 0x1f5c3d687af0d3e 0x25f61aa896c91a7 0x1ee2475ce3f11d5)) (q (w 0x1eb43bf88eb12fa 0x2fd4739860b0c1a 0x12d423988d30b0e 0x134463448d38fae) (w 0xd441808e749303 0x1b3c268866d1302 0x288410385ad1ada 0x2fbc282872d1d66))) (q (q (w 0x1e343c58eb90efa 0x1a7c5c084b5054e 0x1f5c05388d308e6 0x1aec6e640a78f5a) (w 0x36241ad8b6b14b6 0xeac282872d1442 0xd7407889568d9f 0x1b3c3d18a69022e)) (q (w 0x323c4b689210756 0x25024abc36f00d2 0x114c5d789df1c3e 0x45c05284d309a2) (w 0x29a410389a51886 0x204c3d28bef00d2 0x1eb40538a8112ae 0x1a7c5c084b50c56)))) (q (q (q (w 0x222a053c7d711a6 0x25f43d280691c0a 0xa6c1aa87ad0efe 0x39cc2f482fd0c1a) (w 0x11cc053858717ea 0x1a7c25a88d31702 0x97c57640a78fae 0x18fc3d48b850f8a)) (q (w 0x359c64c87d50b42 0x12d43e187cf0f96 0x1e5214dc7d7014e 0x1e3c3c18d67028e) (w 0x51e25a84730f16 0x17a640a86cf10a9 0x1c5c1ae81650f5d 0x7140c9801f0d76))) (q (q (w 0xeac2f482430386 0x1a4647896d1242 0x29c14d814706de 0x1f120a3c7d7096a) (w 0x11cc5c287810be2 0x32643ea85a110b6 0x1f3c3e5836f1ace 0x216c5c2429b896a)) (q (w 0x3acc6b385a10f2a 0x17a63c5878f05d2 0x1d8c1a982430b65 0x63452d86b70602) (w 0x28846c4835b16d6 0x1edc282872d1932 0x323c4b689210f2e 0x1b3e1b7895700d2))))) (q (q (q (q (w 0x2e0414d84730bd2 0x1f5c25a80a7028e 0x64c0b18d80828f 0x90c4a881c50f5e) (w 0x25b449083ab0f76 0xdbc64787ad00d2 0x1f5c0a38ebf0a1a 0x11cc3c7429b814e)) (q (w 0x1e5452788648bd3 0x1cb612184b508e6 0xebc53a81f306a5 0xf6450b8beb1996) (w 0x90c39687638b46 0x14343268e3d0bd2 0xd745d787168bd3 0xeac3cb8a69022e))) (q (q (w 0x1eb4034896d1242 0x2e04286836f0bd2 0x1f5c05381470536 0x1f2c54487d4828f) (w 0x2c140e2429b8f9e 0x11cc3ca80690d9e 0x1eec121862b1036 0x51c34a836f0536)) (q (w 0x1e2a2f4c0a70fae 0x29d423981f115b2 0x285c5f58ccb075e 0x17a42d18d6707b2) (w 0xdbc14d87bb0486 0x51c34a80a70c9a 0xebc37d429b8fae 0x8fc3758a170bba)))) (q (q (q (w 0xcdc19a8cf30332 0x17d401d883f0662 0x325c4d685391996 0x1f3c3ea83d90b46) (w 0x7c6c045e986de 0x25440e283fd0326 0x323c034896d1242 0x20a41218c8506de)) (q (w 0x90c3b146cf8a1a 0x19342f486cf0f76 0x51c14d850d0d2a 0x1f5a053c7d7014e) (w 0x29c3dc414788e6 0xa6e4378794814f 0x20ea2f4ca390be1 0x32aa2f8cc990cda))) (q (q (w 0x20ec5018427195a 0x20a46b28a210552 0x22c09646cf866a 0x51c3bf412d8d3e) (w 0xdbc70c85f08e5b 0x43402a47638a0a 0xddc2fc8af280ab 0xcc44df88530cde)) (q (w 0x319c22a483f866e 0x238a42ac53108b6 0x16bc6868acf01da 0x19d4564897f114e) (w 0x2da242dc97f1aee 0x97c6868c8f17aa 0x17a43f3486f8e5a 0x1a7c197886f025a)))))))) (q (q (q (q (q (q (q (w 0x14146de80a700aa 0x9e417745e98e5a 0xbba437c69f0116 0x22c2f482ef825a) (w 0x29c39680550d3e 0x17a4521872c8bd3 0x15434f808b05de 0x21ba177c0a70e5a)) (q (w 0x1ea43ee83a709b6 0x206c0968b4d10ca 0x1a7c25a808b05de 0x22e053872d00aa) (w 0x21242148d0d1d41 0xecc562412d88ae 0x38840b4851914de 0x114435b86011b5e))) (q (q (w 0x14dc1bb812d01da 0x223c41f866b10aa 0x4b619b83310a0a 0x4b2177c66d1931) (w 0x173428282ef0ae2 0x18042278112825b 0x28dc319827b0502 0x1c2c17e82ff0cc6)) (q (w 0x13442828351069e 0x1a7c25a885b09a6 0x3582096c64d025a 0x323c2f88763159e) (w 0xbbe0308b1484f7 0x9ee0da836f04f6 0x28da227c01d0725 0xbf41808d0f02ba)))) (q (q (q (w 0x1ec43cb8351069e 0x352c2d785ad09a2 0x1a7c3d78b811932 0x6d4096827b0a0a) (w 0x1cb402a808b111e 0x3392045c7b7014e 0x4b64df885306ee 0x34d213dc429194d)) (q (w 0x4b2228c263017e 0x66437884510ae2 0x36f44df885306ee 0x2a1c360412d8a0a) (w 0x38c38443778226 0xdda228c4c1064a 0x358a26dc0f313ca 0x1cb22b8c36f191e))) (q (q (w 0x114424145e98c0e 0x12d441487e110ca 0x3de34a80f68907 0x1f9c26d84510f55) (w 0x1b3a07bc48301ee 0x842f480f70c7e 0x36f405387d7036a 0x3de045872d0a0a)) (q (w 0x4b43118dff1415 0x114619687f11052 0x2e142628eaf1c55 0xcb409685a10d16) (w 0x1ea4537816b1aca 0x6d45ff86950ada 0x1f0439684b5014e 0x1142096c7d701ee))))) (q (q (q (q (w 0x8409688290c7e 0x1cb404580a7036a 0x8143d8412d81ee 0x1f0425a88650f5e) (w 0x29c3eb80f7025a 0x12d456d886481ef 0x1edc07b87d70f82 0x1edc6b387ba81ef)) (q (w 0x39ca045c08b01ee 0x14e207bc4b50286 0x325a096c9ad0552 0x168c33881438bea) (w 0x3de34f80f688a3 0x8fc37d8579142d 0xec0cc8cf30dd6 0xdbc1ec89ad0a72))) (q (q (w 0xcdc19885a31996 0x18ac23c445188a2 0x109c1ea8e8c8907 0x1ab441d89ad018e) (w 0xdbc0798e7113ca 0x164c74144db991e 0x20a45ff86951bfa 0x17f46834579896a)) (q (w 0x213464b8ea5047e 0x1ec45c288930b42 0x1a5443287a905fa 0x17a6647850d096a) (w 0x32922f8c2611de5 0xff43a183950dde 0x109c29b8cab09ae 0xdbc41d8a030bf6)))) (q (q (q (w 0x15e42f487c08c0f 0x15407b802109b6 0x29c396808b036a 0xd64030839289b7) (w 0x114622887ba86b3 0x3b1473045e997ca 0x136a335c1d7046e 0x15407b81b50bd2)) (q (w 0x136e39680a70116 0x32ac39f83590d5d 0x116c21383d509ae 0x3cc4f286ad135a) (w 0x181a1accc8f06de 0xdbc4d685a70b4a 0xd3c19688908b4f 0x3abc71c82c705fa))) (q (q (w 0x15e43d785a701d2 0x3dc0da802106b2 0x223c228402180aa 0x3dc0da84db0042) (w 0x1cb4053808b00aa 0x4dc2e940218f72 0x13446f387250272 0x15c71586b70d62)) (q (w 0x44c08b8015017a 0x22e346837680ab 0xab2053c72f08b5 0x34ca09bc8bf16fe) (w 0x37bc0104139866a 0x1e5226dc7d708a3 0x1f5c34f862b1382 0xb7c01782fd013a)))))) (q (q (q (q (q (w 0x12d431582a70ace 0x136c3eb869f028e 0x18ac5408eb88acf 0x45a2bcc7d70d3e) (w 0xbf42d3c88b01e2 0x1f143ce802f00d2 0x174e315878505be 0xd3c19686d50589)) (q (w 0x1a7c33182fd0f5a 0x1eb22f4c1ab0c4e 0x11241b483551282 0x17a4305860d0a9e) (w 0x2fbc2dd81ab0e5a 0x174c13580210c4e 0x1a7c5c085670af2 0x136c3eb84b5028e))) (q (q (w 0x18ac5408ea68acf 0xbf404e87d70d3e 0x18ac15382df005e 0x1f5c34f8147096a) (w 0xbf46a745e989b6 0x6ac13586270176 0x153c58d800e8c0f 0x199c62086410b1a)) (q (w 0x16ec0d586070cc6 0x174c3bf862717de 0x35407285e90af2 0x8434f8b810ace) (w 0x1f5c0a384db096a 0xe7435b8cfa8acf 0x1e5c08980bd0186 0x5746ac45798f5a)))) (q (q (q (w 0xa9441487d50b1b 0x12d42bc82fd10ca 0x1cb407981391776 0x136c01082a705be) (w 0x159c2b587d7028e 0x1a54771456b8c56 0xd4a2bcc7c50faa 0x20a22e9c2fd0ef6)) (q (w 0x174c4328ac10b1a 0x15ac2bc872d0ace 0x843eb84b509b6 0x1a45278ae08b1b) (w 0x163434a88290486 0x12d4010862b0af2 0x159c3eb814709b6 0x1ada2b5c72d0ad6))) (q (q (w 0x1e5a2bcca87132e 0xc9417e80690b4e 0x36846ed8a868b1b 0x1e9c2d389e9134a) (w 0x7141048243102a 0x123a2d3c0690382 0x57450c85a702ae 0x15ac3d6858d1546)) (q (w 0x136c25a862b0e5a 0x123e2b387d7028e 0x189c13581ad1289 0x39c407687c50af2) (w 0x1f3c3cc80330226 0x269407180bb10f6 0x123c05d877f0ad7 0x51c26d80210ace))))) (q (q (q (q (w 0x123e0f08bee828f 0x306c6908295039d 0x38cc2dd840d0842 0x15643318bef106e) (w 0x12d4651848f12aa 0x39bc53f45678d3e 0x15642b386030c16 0x12d4651848f12aa)) (q (w 0x1f5c010844b0d3e 0x4da247c14709b6 0x145c4734137866a 0xbf43e0863f0d2a) (w 0x3cc04587aa8a2f 0x145c43287c08117 0x136c3eb84b50042 0x1d9411f85b08a2f))) (q (q (w 0x1bac3798bdd0dea 0x84c0e4819b05fa 0x134c01f825d04ca 0x29f415882ad199a) (w 0x145c09c8335108e 0x136c010852d01e6 0x7263968147036a 0x145e16386271a89)) (q (w 0x1fdc30f86951c81 0xc744aa88e70a2e 0x159e17e82570646 0x159c4328c0d0fed) (w 0x169e07685788b1b 0xf6402a8de701e2 0x1563f687f10f3a 0x255402a82570a2d)))) (q (q (q (w 0xbf4191831d064a 0x16c460687b08b63 0x12d401081c90b1a 0x123c0a384db0fae) (w 0x320c3fb41c98e5a 0x159e2b388650226 0x368228bc1a70a2d 0xcc2c6c1130b4e)) (q (w 0x145c007879d00aa 0x1bf202ac32d066e 0x3b418682370af2 0x2c341a7835101e2) (w 0x1eec3cb85178226 0x38c738856700aa 0x72405d80d501ca 0x12d4010848f0e5a))) (q (q (w 0x1560a384db0fae 0xa8a0a3c0a51b75 0x3ad20e4c6650a42 0x39cc2a88587044e) (w 0x174c3d642278a12 0x15425a8227091f 0x1f5c22888e70042 0x14860c08d3a844f)) (q (w 0x1f5c113869f091d 0x1a43bd81c4844f 0x123e0ae87ad0efe 0x18ac1138bf51546) (w 0x1f5c2288473096a 0x39c43bf422780aa 0x1f5c11380bb08e6 0x6ac5068d268acf))))))) (q (q (q (q (q (q (w 0x26943c2800f0c4e 0xa4c14b88e70f5a 0x2ec01080550a12 0xa4e22880e501aa) (w 0xa4c5fa856b0e59 0x12d411380bb0ace 0x1543eb845108e6 0x8840e742278042)) (q (w 0x25540f189ef107a 0x4e404588288527 0x81c2aa83250efe 0x379c5ab8a868117) (w 0x1e743f887f716ca 0x239c4aa808b0f0a 0x39b417e831d064a 0x22e0bd85090aaa))) (q (q (w 0x9bc1368293001d 0x22c0e442938c12 0x11cc25a8c0f081e 0x1f5c07b85250e76) (w 0x136c0bd8e2f0526 0x89c2aa8f2f1cda 0x72601080550a12 0x196c04586270c2d)) (q (w 0x39b40bd82930a4a 0x333a045c5090aaa 0x25fc15884531da6 0x1bd437581370336) (w 0x39841a7830d0602 0x152414d877d066a 0x39c40198279036a 0x38bc1aa85550a5a)))) (q (q (q (w 0x16345b241378176 0x1fc43fb8517066e 0x38e409b87850f3a 0x3c01981a90116) (w 0x2ec06a80e3087e 0x3cbc07b873b0392 0x14942b68e2f1cda 0x11cc2aa850902f6)) (q (w 0x1543eb822709b6 0x322440f40218042 0x8402ac8170fa2 0x1f3c4d787d48117) (w 0x112c3e487cd0a82 0x4de01087bc81ef 0x109c55541a988ea 0x72674a83c706a6))) (q (q (w 0x1f7c3c183870f85 0xa4e26689ae844f 0x13ba14dc7f10fee 0xe9457a84951dce) (w 0x2ce5a680b3043a 0x20243e483870f11 0x22642b280b3043b 0x6a404582a705b6)) (q (w 0x1e042a08c648117 0x314a16dc44b0f9a 0x103e15381911442 0x103c4118be50f19) (w 0x22c10ec21d05b6 0x1a4410e408b8352 0x6a4010808b00aa 0x4da02ac1a9044e))))) (q (q (q (q (w 0x18fc524408b8166 0x2cc48f87ba8167 0x2692059c36f0f5a 0x1f343c6821d89ce) (w 0x6a404580b3103a 0x2bbc5d589108117 0x1a44c587a10982 0x1f2440687eb0f12)) (q (w 0x8431f808b100e 0x1c02045c0550352 0xca2059c2490d6a 0x15043ea84f107f6) (w 0x722113c44b0f9a 0x12f43be83a70612 0xd5c32f84c1095a 0x29bc28c856d06aa))) (q (q (w 0x1e2c3ca850502ca 0xfbc46441c98c9a 0x13c41f983fb0f82 0x269406380bf06de) (w 0x112c65e8a210326 0x7262e681c90f6e 0x3c435b86f115cd 0x1a405f80c710ba)) (q (w 0x208c3c689a5099a 0x173411381c91026 0x1e54149878e8393 0xcb40748a3a844f) (w 0x352c61b8189022e 0x18740b28a21099a 0x209440a8829134a 0x89c48f80690042)))) (q (q (q (w 0x2a9216dc36f0536 0x208c3c6881d09ce 0x72407b82db1026 0xb6e6b38f088393) (w 0x6a404581c90f69 0x1a74113408b80aa 0x11e20e4c7910d22 0x2092113c44b0d3a)) (q (w 0x36ba194c7d1123e 0x31c6a586b71b12 0x20a44d284cd017e 0x20540348a210326) (w 0xca434880f7123e 0x841b781c9044e 0x22c2113c08b0352 0x1a74411881d09ce))) (q (q (w 0x204c3e6878d0d22 0x6a40108227103e 0x204202ac08b00aa 0x2034348869d05b6) (w 0x22c02a8809100e 0x8d41cf40558042 0x22e08c80c3175e 0x205a02ac0550f5d)) (q (w 0x11c43c841a98e8a 0x89e02a802108e6 0x8411ac4710fa1 0x1a7c01081a885b7) (w 0x6a602a82db08e2 0x8440b84f51049 0x8411a847100d2 0x6a602a82270352)))))) (q (q (q (q (q (w 0x1540d484710fc5 0x11d43c040558042 0x187441c41a98fa2 0x342c09b422784d6) (w 0xb6e16b87d4846b 0x24ac3e282cb044d 0x1f243e582db099a 0xb5c3e0422786de)) (q (w 0x564045879c8653 0x13c41fd83f3022e 0xd1c034836f099a 0xca4334811701d2) (w 0x1ed403480551702 0x15409b8235044e 0xb6423a82e88117 0xc7a113c56500aa))) (q (q (w 0x13146618a030b42 0x1f14079823588b6 0x1fc2174c36f01ee 0xba40ac87eb123e) (w 0x159409b82d9044e 0x22e1b780550116 0x84045869d0f79 0x7260e48788844f)) (q (w 0xa6c266891f195d 0x2052174c36f02b2 0xba427888390806 0xa6c165826b0c3a) (w 0x20420acc36f02b2 0x564403880b1ace 0x1a4407b84750392 0x840458227026e)))) (q (q (q (w 0x2f7c3c6408b80aa 0x3de010881f08ea 0x30c51280e910b9 0x208c26681190176) (w 0x24143f782cb169e 0x1e9440485cd01ee 0x11d43c680691702 0x3de3e68021103e)) (q (w 0x159416c8bdf0fdd 0x11d43c6806901ee 0x1f34010881f00aa 0x9ac48140f78116) (w 0x1fbc4d180bb0596 0x11d43c68d3f134a 0x1a4434e8823103a 0x207c40487cd01ee))) (q (q (w 0x15602a80210116 0x154045c471026d 0x3de26682dc80ab 0x31fc0accda1069d) (w 0xfec53d87211b5e 0x4ec0e4c88907e6 0x1df407b88ba844f 0xa4413c869d01ef)) (q (w 0x3cc113879c8537 0x2e8c14d80f7044f 0x155c13e82d904f2 0x30543e240f78d3a) (w 0x2e0401080f70352 0x155c23a827d05b2 0x2f7a07bc69d00aa 0x1e243f581a980d2))))) (q (q (q (q (w 0x9f416c80f70f92 0x1a7402a855708ea 0x6a43fb40f7826e 0x3dc16b8d0b05b6) (w 0x155c23a827d05b2 0x3de02a81370d3a 0x100c1218a8b14ad 0xb5e40d88290537)) (q (w 0x6a43f8829b0fd9 0x2d3c16b429b80d2 0x9f43bf80690536 0x198c18e8d3c8537) (w 0x18fc6d282db9222 0xa6c3e787d5169e 0xa6e13e861b0896 0x4da16dc63f05b5))) (q (q (w 0xa6e02a80f70536 0x2d3c16d8a5d0fd5 0x9f414d87891022 0x15409b861b0896) (w 0xa6e09b847501ee 0x2e0416dc47504f9 0x15416d813685bb 0xba6266893a85b7)) (q (w 0x90c1358a4f1915 0x1a41138116863f 0xba44d1878f044f 0x110c52c432988ea) (w 0xbe0178c8b097a 0xca4174831f0f75 0x15416e802f05fa 0x89c466878e863f)))) (q (q (q (w 0xc7c16582e9044f 0xb7414d82db08ea 0xa6e02a813701ee 0x1fac1658a4f005d) (w 0x9f43c4806917be 0x11d43e4880b0486 0x3dc02a81370536 0x6ac43d88ee805f)) (q (w 0xb2c1358a29057a 0xb5a14dc27d0c36 0xcd43e242d7844e 0x18bc5dd42db8faa) (w 0x1e5403482d685bb 0xcb414d82db044e 0x7243d3422780aa 0x7261a882430472))) (q (q (w 0x7260e488b712d1 0x112c0e48a330f9d 0x193413e82dd044e 0x1ed423a869100aa) (w 0x11c409b802f01ee 0x271a017c0210f7a 0x307465c81ab11ce 0x9ac1a8832d1426)) (q (w 0xb3c7498cf080ab 0x17842cd40f78ab6 0x2cd42a6851d03fe 0x72616c8a2712ee) (w 0x31aa0ffc5b91459 0x62c6c842278d3a 0x2dac1e58e6a8537 0x11844e1838285af))))))))) (q (q (q (q (q (q (q (q (w 0x151c2a582c10b72 0xa6c52f82ae85b7 0xba612f80bf018e 0xc7e08b8b3f0729) (w 0xd4030825f1b0d 0xca60898119050a 0x1a445a82090389 0x1e40e9434782ca)) (q (w 0x36cc33843ef9a02 0x14940fe8c24881f 0x142478b854e88a3 0x133c2d48674895b) (w 0x45c00a811289b7 0x13d611c8b4289cf 0x145e1878303199d 0x146636386d30df1))) (q (q (w 0x1a9a2a0c74b0fc9 0x152633386650c7e 0x186c28485530a89 0x307c0278d228a9b) (w 0x159e1898ed8809f 0x15ae0c089f912a5 0x14da2c6c497073d 0x2b3c08b80370072)) (q (w 0x99401b88e28b37 0xab415884e7022e 0x15a22d3ca790a1e 0x1d642c24407880e) (w 0xffc533456987ae 0xc44434829e87ff 0x149a2c2c27905fa 0x8ac67445b18aa6)))) (q (q (q (w 0x174e0ee81ab0e1e 0x2fca2f0c0af0211 0x3a2f4c2cf0ab6 0x69c0e88ca900ea) (w 0x17b2301cd57059a 0x25d43d7459f8b3e 0x196e00187c68c0f 0x194232fc3350ce1)) (q (w 0x161c5cf4663893a 0x109c23e84548ccf 0x1a7e1d88e648d1b 0x3332367c3b51a09) (w 0x90c1a446d5866a 0x1c265b58b608ddf 0x1c3e31f869313d5 0x315a396c3cf10e1))) (q (q (w 0x90c536472f8806 0xce4575473b80d2 0x41e08384668673 0x31ea39fc32d1825) (w 0x5ae063816b08ee 0x2f7223bc30b1525 0x1d0e31a83351272 0x1adc21384d11e05)) (q (w 0x31c06280bf094a 0x9ac65047318e62 0x1d8e1358c9e8e8b 0x1dee2138d9308a9) (w 0x1e0e20184c709d9 0xe9a3e2c5f708b1 0x14241bd86170922 0x149c2a88be88f9b))))) (q (q (q (q (w 0xd940c085211546 0x14a23ebc509181e 0x3a72261c2950986 0x2c64224860d085e) (w 0x183613e8299052a 0x1f76618843105ed 0x12b42e385010c19 0x189c321864103c6)) (q (w 0x170c25a86a68fbf 0x147430686650cc2 0x153c2a585510a3e 0x1f7c35c800f035a) (w 0xa540bf81810a12 0x12d60bd82df0c4e 0x5c228ec6451d51 0x1adc36f86f11bc2))) (q (q (w 0x6c07980ed0d56 0x71408c81170076 0x1836121806912a2 0xf5c69583170ca5) (w 0x198605f86ae862f 0x1abe53b8d190dad 0x1f7e2828dbd16b1 0x23023f1c3870fed)) (q (w 0x3a6c60c47e7918e 0x15e4360480d94aa 0x15c2b8481f81d6 0x1274279457180c2) (w 0x7fa41cc3fb106f 0x90c67b483f86f6 0x2841f08096908f 0x2136034898a87c3)))) (q (q (q (w 0x157442ac5890a45 0x219618588f690b7 0x45a437c4cb08b5 0xc7a444c0570076) (w 0x84c6a9488b80d2 0x2246282853710a6 0xe2c1c48b37063d 0x7cc0f68352914f)) (q (w 0x22c602b898483e7 0x522463c5090ec1 0x4ca469c0af016e 0x23be0a9848b8916) (w 0xd72481ca87083d 0x14242d849118756 0x33e4159854c8b63 0x1a6c55b42b38a12))) (q (q (w 0x8b611680908a9b 0x11842e989c919d1 0x24ae6708c948ba7 0x252073c00901cd) (w 0xa6a49cc61913e6 0x100c2eb429b84ca 0x8ee11d85de9277 0x2e24a2c4cd1069)) (q (w 0x4d443440b984ea 0x20fe312883e84eb 0x1a448f88a714ad 0x8b61f6822c90d3) (w 0x229e03080570d61 0x255660f804f0705 0xabc15686eb1c99 0x25f625783a692af)))))) (q (q (q (q (q (w 0x2aca4c0c71310ed 0x26162de84e30c42 0x19ca41fc551107d 0xf441c8493d927a) (w 0x19be26783f30cde 0xde24c5c6931699 0x265e1c883970072 0x18a413981030581)) (q (w 0x39e00680e69383 0x2744e3c1e906a1 0x2aea4e6c3350b4e 0xd9456849e7965e) (w 0x27ae03f83c493d3 0xd3c1a881e90b4d 0x30d411588dc8b4f 0x1a4c46ec63f0d12))) (q (q (w 0x117422f868e93df 0x117e2d1840e88bb 0x238a4f9c22b0b95 0x1c2e282870b0b36) (w 0x238e28485551cd9 0xb5a330c0c70cc1 0x7dc79242d78792 0x282e0e589f785d6)) (q (w 0x284e21384291db5 0x285e49885f90acd 0x265406380170429 0x1e04203878e945b) (w 0xe841ed859e9467 0x2d441258b251836 0x158c23580950c26 0x2cea2cfc61b05aa)))) (q (q (q (w 0x129a51cc38307c6 0x230a1cdc4ab0736 0xadc35e4437886e 0xb12253c26b053e) (w 0x6ac4e784ab8456 0x40c1c146bd8c4e 0x151c16283e51187 0x185c17a800d0ec2)) (q (w 0x189c284826b0862 0x273c06a84a6939f 0x10c430b82f705e2 0x129e13585090c4e) (w 0x149410180d50545 0x14240d581e302fe 0x27ca4e7c4a704d6 0xa6433f85250b16))) (q (q (w 0xb14160861703c6 0x9ac05780b50d7a 0x151c3b083e5094e 0x2d63138509139e) (w 0x5fc29282030545 0x78c46186bc8533 0x151c1f280b50532 0x3425389cf0ec2)) (q (w 0x2d613585090c4e 0x10bc2808855074d 0x13416282f50c2e 0x78c13585430706) (w 0x189c2848b01172e 0x60400744a78b72 0x3a42ac1ad0a87 0x6b442a88c392a6))))) (q (q (q (q (w 0x2d4253854b10ab 0x230a253c6270a12 0x151a461c00f0302 0x189c05a850910aa) (w 0xa6421f852690ab 0x19fc449861702fe 0x13435e82c51392 0x142446181ad0ec2)) (q (w 0x215431380b504d6 0x230a14cc855094e 0x285205ac509016a 0x2d421fc6270702) (w 0x1db205ac5090532 0x25e408b42999466 0xb2474c8e90894f 0x1ef235ec26b1412))) (q (q (w 0x25043c347618aa6 0x15443dd48558f8e 0x90c3d648c3816a 0x273e196834d12f3) (w 0xe0c1f388b9045d 0x9ac4e782c5009a 0x14fc313853b0aaa 0x8be17e88c3016a)) (q (w 0x78c3b882010135 0x1ec35c82f106a6 0xf9c1ed87d7001e 0xa5c02683830742) (w 0x9ac28482bd058a 0x324417e88c30aa6 0x155429f86270d7a 0x2d42a8822f11ce)))) (q (q (q (w 0x1f4c5a087989173 0x22e4196834d0486 0xbf4117896111ce 0x8be46180b50aaa) (w 0x230c05a855512f1 0x139c02b84808f33 0x3a408b811308b2 0xd4446b832d058a)) (q (w 0x9ac13c87810fa6 0x120635e802106d2 0x13e445cc0891d81 0x11e450c8449096e) (w 0x57428f817f12e6 0xe841ed82a30fae 0x11641c1887b084a 0x154c13580e9009a))) (q (q (w 0x1af4240802106d2 0x154429f822f0f32 0x8be31380b50aaa 0x9ac11788810589) (w 0x1e6431380b50a7e 0x8bc3b080b4845f 0x16d40f78de6845f 0x1b9c2ec81710426)) (q (w 0x1c5c38a856d0e56 0xfd448885290e22 0x2b64490815d003e 0x2154121835512a2) (w 0x143411787c70f0e 0x155413c85090a5a 0x14fc31386bd06d2 0xe9a0b8c8c3016a))))))) (q (q (q (q (q (q (w 0x27a429084890782 0x112425f8130845f 0x1f34248842586be 0x3c0818c310fba) (w 0x10b443d8617045e 0x189c0b8838106f6 0x10920b8c26b0a12 0x1522117c491085a)) (q (w 0x4c419385950982 0xfa427184ad0c96 0x1244234822f074e 0x40c61887dd08ce) (w 0x5c405a85530aa2 0x1424135842d0c2e 0xf045f4422f8c4e 0x60429082a30cb2))) (q (q (w 0x19f44f9432793d2 0x119c2a78bf707d2 0xf063138105035a 0x8ba193c0e5064d) (w 0xf04193800f01aa 0x1424313842d0c2e 0x5c405a855104d6 0x5fc19182a2845f)) (q (w 0x12b40d584aa864f 0x5c4135862703c6 0xa8c19081308783 0x1f7424883c102fe) (w 0x1ae406a826b1862 0x1db2098c5090c4e 0x1096253878111e2 0xbc40f18a0d0959)))) (q (q (q (w 0x9ac43c89750903 0x189c35c80d502e2 0xfc438644898a12 0xd5423c815717ae) (w 0x2d24351848d0892 0x354218832b0c96 0x3c7c1d3448d85e2 0x1eb2255c6410923)) (q (w 0x171c3bf84ab091a 0xadc2a781e3136e 0x3a407e842502e2 0x154c2aa822f0262) (w 0x1ae417880b50aa2 0x122414a85090c4e 0x56c27d8e36891b 0x25c1af8b5307be))) (q (q (w 0x7dc10084c30136 0x10c424681dd0642 0x2c03d80b70d72 0x122415b854f045a) (w 0x340b885090c4e 0x4c407480fd084a 0x7de05a85510aaa 0x12cc25b84f71171)) (q (w 0x5fc224847909f2 0x10940fb82a30a3e 0x8bc2a9855104d6 0x3f403d80e90862) (w 0x2d400685550262 0xa620fbc0d50016 0x13dc0448ec1094e 0x11e427c84b3096e))))) (q (q (q (q (w 0xa8c28f817f0892 0x154413581f705fa 0x3a4218822f0aa6 0x155409880fd00f6) (w 0x35400580b5001a 0x22632389b680f7 0x4c632583a50b95 0x153c09886450eb5)) (q (w 0x130c290800f035a 0x5fc15183210406 0x142431381dd03be 0x5c405a855104d6) (w 0x53408b41f780f6 0xf04074877f029b 0x3afa100c0b50aaa 0x12dc0118203894e))) (q (q (w 0x3a4224847909f2 0xb141d083ed0a3e 0x9642e58b530546 0x8040f082f105ea) (w 0x15542a9854f0112 0x8bc0b880b50aa2 0x189c284826b0c2e 0xbc42a182a28113)) (q (w 0x22429e81ad095a 0x1ec0b880b503ee 0x189c284826b0c2e 0x12f422440898592) (w 0x78c2e38501074e 0x19043218327095a 0x9ac30b81710112 0xa7a044c6270a12)))) (q (q (q (w 0x185c04489750902 0x5c413585090c4e 0x2df404284248113 0x3a41958be908f2) (w 0xa54294849105fa 0x1992042c42f0a02 0x123c15141f7897a 0x28342e382c9010a)) (q (w 0x189c25683c103c6 0x15542a9826b0a12 0x8bc0b880b50aa2 0x39443cb40858112) (w 0x1efc0e288d702ba 0x1dfc01080690486 0x2263d987ad0f76 0x2d42aa855104d6))) (q (q (w 0x1d8404281e1045e 0x18343e94201816a 0x246c3ff422d904e 0x5fc61c42598f8e) (w 0x37d407f82008533 0x6b42a785cb1126 0x2d42a8826b0c4e 0x2140f083a102e2)) (q (w 0xade284835f0532 0xadc0078a090401 0x14241af829900f6 0xaf414b812e8403) (w 0x7842e586471126 0x4be0d6826b0c4e 0xf0407481130efd 0x3c0d6854f025e)))))) (q (q (q (q (q (w 0x2ec07280dd01c6 0x2d42a886270402 0xe8c1d0807b02e2 0x4be284835f0532) (w 0x8061d3851d13e5 0x20143ea860d1051 0x28bc1168802852f 0x67412c422d852e)) (q (w 0x2c7c034866b0dda 0x8b401087c70ffe 0x28bc6c686710c76 0x2a84151419d852e) (w 0x9ac02a84b511ce 0x1a4117880102e2 0x1f442a888250486 0x15605a85530aaa))) (q (q (w 0x20b402a8a2f1055 0x8041e385c3033a 0x1434153832d0456 0x155413582790a5a) (w 0x1684019812f0aa2 0x142431381ad0a9e 0x2d42a9822f02e2 0x2240348b9880ab)) (q (w 0x212044c7bd0f5a 0x2240ee81e1130e 0x154c11785550aa2 0x15416280e9016a) (w 0x1561358627035a 0x2262e1851d074d 0x280202ac0550efd 0x154164817181fe)))) (q (q (q (w 0xc74042405584d6 0x14843eb82a30b2a 0x3c0728a090302 0x9ac284812f00aa) (w 0x15603d80b50aa6 0x9ac4ba86ff1449 0x3c7c44e81f680f7 0x189c162889311c6)) (q (w 0x18fc0d680550a12 0x142478f40858b26 0x4be31f81f6816b 0x4bc44e81fb11c1) (w 0x164c02a8509016a 0x2161d3808504e2 0x4144d98bff08f1 0x164c042804d01fe))) (q (q (w 0x80a042c3a7035a 0x14a460583c5082a 0x41423c85010966 0xe9c02a80e901fe) (w 0x6b428489b31856 0x1f40478050816b 0x1f625983c5082a 0x119c34182e10575)) (q (w 0x26cc03e8479085a 0x6b4313854f0b8a 0x15428485291816 0x1d2c141407d9856) (w 0x1f0c52389a2811f 0x4be04787e50fc2 0x19fc162419d84ba 0x10e425f819d0c2e))))) (q (q (q (q (w 0x6b4313854f074e 0x1f845f587c2833b 0x7de12e808f811e 0x8061a78b2b0a81) (w 0x80e3e48beb1015 0x8044428beb0f4d 0xcb404785f90406 0x53c0fb8de5058a)) (q (w 0x1b402881330126 0x6741e283f100fe 0x60c0ef807d08e6 0x14a40ae889d1816) (w 0x15429682a70a02 0x168461583a70cd2 0x6b428486270a9e 0x1460078085016a))) (q (q (w 0xb1415e80ff05c1 0x165c0f1889304e2 0x26cc2a785c500a2 0x15428486271856) (w 0x14600783a7035a 0x3b5c0bb876903c5 0x1f6313855517b6 0x21c0a784fd0789)) (q (w 0x4cc2cb80e711d6 0x228413888930892 0x1f417089c30576 0x142431385010966) (w 0x6b41d3804d00aa 0x1f6007805108e2 0x14042d88bc51749 0x1f423c884500ff)))) (q (q (q (w 0x144026838100aa 0x1d2c1a7407d801e 0x1f6c595879a810f 0x17e419680870fca) (w 0x1aa4531812f0d16 0x27aa043c47308ea 0x14ec04384bf038e 0x60c0fa85970a46)) (q (w 0x154284815d1816 0x1141c08085074e 0x140400780510092 0x367a024c07d08e6) (w 0x165c29d88931dc2 0x11cc02485290a4e 0x1424313850108ea 0x13404283a7035a))) (q (q (w 0x12603e800f00a2 0x155477681771951 0x144026807d0092 0xefc5d24049801e) (w 0x11f446840518786 0x19c410685d107aa 0x2dec1da834d0ce6 0x216185884f0c6a)) (q (w 0x21c2043c271110d 0xd3c32b820b075e 0x23e36386d306a6 0x24e01c80371065) (w 0x2d65348ce70d61 0x194c72c83b5119d 0x195423e8635109e 0x28bc41a83d50c6a)))))))) (q (q (q (q (q (q (w 0x4be2a982b281cf 0x214a099c5ff1c49 0x1aba0a7ca1f17f6 0x39c415884e7007e) (w 0x2b1a0cec0f314fa 0x334427784f1092e 0xab472682ae838f 0x80628189d683ef)) (q (w 0x80e6898a8f1285 0xc3c1a681ed0ca5 0x16041ad8390845b 0x8be39083d9079a) (w 0x1a7c4fd83af1895 0xf3470b86b084b3 0x109c2148871045e 0x1d644e9845b08aa))) (q (q (w 0x1bf41eb86f9199e 0x20d410b89d2845f 0x4be296812e852f 0x7fa14cc0e50ad5) (w 0x1a440e441ff8aa2 0xace1b5886e8393 0x143a15bc0bf1df5 0x189c16d42e18666)) (q (w 0xbd6034857085b7 0x2421dfc1b5080d 0x2460508099043e 0x28634d86451c11) (w 0x182c48a821b0a8d 0x141c300421b8c3e 0xc5c25289fa843f 0x1ccc1cf86351a56)))) (q (q (q (w 0x77450343178dee 0x18dc23e86548783 0xf160f385148787 0xb9617282e30559) (w 0x216c1d3837f03fd 0x37420ffc61b0a12 0xf2c4e94407879e 0x38540f143cd879a)) (q (w 0x14e220ac61304e2 0xe4a212c20f042e 0xb6a218c3951222 0x16dc49c42db834e) (w 0xd404944818d2e 0x13345c98d4a8127 0x9ac454448986de 0x123e5438d74891b))) (q (q (w 0x1246534841f0d6e 0x16c12484db01b1 0x1adc54387010232 0x227c5478da10d6a) (w 0xc3407780eb117a 0xcd404e89cd0602 0x129e5168ec280b7 0x2734077849100b5)) (q (w 0x298434f84f280b7 0x1c743b283791a26 0x1bac37886f30df6 0x32546c68ae90336) (w 0x227c69f831905ce 0x273407784a703d2 0xcd453c88bd151e 0x66e296805b013a))))) (q (q (q (q (w 0x80c4388d2b0cc5 0x18d4517830315d2 0x227c547852d0336 0x27445e81e9066a) (w 0x2b8a101c7b90337 0x34a408c42e78982 0x298441b44918226 0x365426584c7073e)) (q (w 0x12ae2668296894f 0x1bec4538cc90729 0x12b62d9875d0ebe 0xe5a1c4c38908a9) (w 0x23b2259c35714d6 0x23fc15644b586d6 0x936129824c897b 0x2a0a129c311197d))) (q (q (w 0x2de44aa44c38bfa 0x3dc2308c2a89ef 0x1aea07bc669054e 0x7cc6ad44f996ae) (w 0x13f6041892689f7 0x25f2283cee10d1d 0x2454483450f897e 0x18fc354451d83c6)) (q (w 0x14a616b839e8a43 0x1284188808f09e5 0x27bc4c28b18811f 0x16840c485068a73) (w 0x141e31185330a6e 0x127427683af0ca1 0x14ee19986b48a67 0x14f600c801f0389)))) (q (q (q (w 0x13b211dc5770475 0x20321fbc3f70996 0x3d435d84291406 0x150602181b28a7f) (w 0x317a2a1c26703ed 0xbea2a7c0f31a5e 0xec44a342fb8c92 0x15c66c589e68ad7)) (q (w 0x1b5a2c9c6b1163d 0x18ec49e45978e0e 0x14242a88b968b97 0x4ce0998a908ba3) (w 0x26940618a5f0521 0xa92061c0690ae2 0x2b5a2b8c9f51822 0x1b240658a770666))) (q (q (w 0x6c0b786e50dc6 0xbc617881e28c1b 0xa6a31dc94d0f5d 0x33c007426784ce) (w 0x179475b429b9722 0x4be2db812e8bcb 0x24da320c2230365 0x257410c46438b42)) (q (w 0xcec10885af032a 0x8665168a5e8423 0x65a19dc3051531 0x97c42582af041e) (w 0x5264778148832f 0xa22324c53d14b5 0xc4c6ad864b83e2 0x198e01087fc8cb3)))))) (q (q (q (q (w 0x16c2335c0210ff1 0x60c2a985090b3a 0x16760638d788307 0x19ce63f8e2113c1) (w 0x31c05f867d8d6e 0x11ac4018b57134a 0x1424630882f0d07 0x1a8e3e980550f5e)) (q (w 0xb6e167841505b5 0x2c0423a87930d46 0xb6a20ac5090aa6 0xb6e28485531602) (w 0x1543d7825d1791 0x186c60246a382ba 0x2c9c22089a88d5f 0x40c05780b7197a))) (q (q (w 0x2dc39f82be816f 0xc435186af001e 0x148c2928c2708a2 0x318430d85e30c5e) (w 0x154c284809505b6 0x1ae2018c0550f5e 0xe9c222843b0d66 0x114455883b9016e)) (q (w 0x186c29285f3184e 0xb6c2f285b918c2 0x154c284809500aa 0x2b9421b83a6816f) (w 0x2dc2c5858903c6 0x2542dc8b010c36 0xb1205bc5530a12 0x6b45d3804d04ae)))) (q (q (q (w 0x1ebc185861b016e 0x78a018c03100aa 0x216c2c583a7118a 0x2c0430d8031174a) (w 0x154c28480950b72 0x10fc62a87b28063 0x148c2928ab10f82 0x9cc13881e30b16)) (q (w 0x2c0463085a10062 0x10542a98509012a 0x2de78787c68063 0x6b614280bf1a0d) (w 0x1eec185850d126a 0x209c4918ba684af 0x1e02162c7d30062 0x168423a8cdd108e))) (w 0xc42a98509012a 0xee623a879285b7 0xb6c20acc5d1089 0x2db8a12))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(3,53330877554705),(9,270231922305867781),(16,16979533911),(17,515044718053547161499015979150),(23,139103523110999),(24,76171514199764864521920609),(35,13825794191),(36,5172608729973948614067075218030724),(39,1148550411634647175),(40,1121523316177870989),(42,127008962437301),(45,572010482681225241),(53,31133049948863736154619920),(61,9076626847213997441172),(62,42374010715946587046437480186510459012),(63,616563963479792805474123186308),(66,572025878998401077),(67,860288146155643045),(68,77078097875004194689745074),(69,16980385879),(71,563003285775695901),(72,62871743399174749788635270),(73,47832446869511),(74,9187550532977523703905),(78,8523317303),(80,1148550411634614491),(83,4169419075903608242180),(88,75566055071195379098886291),(89,33852062992223840661471248),(90,14647106630234899947538),(91,616563963479774770180395901014),(92,7748474768760792842387),(97,4685909874125402513433),(104,1139511872942481555),(105,139103053660364),(107,6789217066326187810969),(108,4169401059305471795229),(115,4686036006255144190012),(122,1787976884513071108),(123,77078208519438739678093481),(124,15089679859869974413318),(131,4990022472863264961743147158880390),(133,117659959222405),(149,75566055071188231870718099),(150,4058747614811174461495),(151,9408961006405741748350),(152,76776087835077566113726638),(153,47832447131655),(155,16980574295),(156,8560329651539981819929),(157,3020234781),(158,1842001386330562566),(161,67627347927127),(163,1033125767164584837124),(164,56826376431345253139759244),(165,67405731997284298554245260),(166,11274493974),(167,110621361578704934185582662),(172,222105509937181),(181,486444288650190853),(184,8523224525002509590663),(193,5111783786803857670274693641601156),(203,255033179546553311831286497284),(205,8522967772536494161945),(206,391847256132911129),(212,47832447131673),(214,247606143699950350403966803974),(222,309515537338333352333466976260),(223,88859811120687052333850660),(227,4612122919272182038572),(228,9408979025199143248053),(237,220455974060076),(249,892973),(251,88859811125191751070040070),(255,75264524642111616764641415),(256,9076870067981147463751),(257,4685932415214223163417),(258,9408978992213727289513),(264,572013781216280623),(266,30240126828564),(268,1787959292192825367),(269,77078282337941882249027756),(270,62125964075033),(271,302088200883787143912926838834),(275,9335174030110903541857),(278,68727664525357),(279,2576175537620022149189554646925356),(282,77078356174386844823765014),(285,563012081197359145),(286,76473081297118850762317849),(294,132503634845841),(297,563012082607071261),(299,594280434472080206170213785606),(300,69827377602630),(301,1144046259566682256),(307,2029371555881054167044),(308,14646976032994075500562),(314,86321931657268),(315,4169369527510876217373),(317,51682885181459),(318,1139537711398584407),(325,62870046267194771252543621),(327,18135842856281024290144260),(328,2751668246),(329,572019281996030039),(331,69827377741871),(332,1044961019980849285),(333,564556275180358766081812250756),(345,53332153065494),(347,29139474259987),(349,855785096552431766),(353,9076653869361651949718),(354,41875732759213675167689119728499695641),(363,56630687965263),(364,1153058409375260853),(365,623997043955529873243790647320),(366,1157564209166721181),(368,3691372566),(370,33539064520726),(371,1139528916379541661),(372,982941922646356913473246666773),(375,55530035027973),(376,138001394286764),(378,3800470679780029833225),(379,1108009767241474203),(380,563017031214342189),(381,8080529691580627828890),(395,2576175538829280073252304631316526),(396,37478951172067865758367772),(399,74357129229057795259834376),(403,9335083925129450070164),(404,387342556859670548),(412,69826370822199),(413,68725651234869),(414,4648863265240792809516),(418,17047216310),(419,454892702577008665),(420,563012083211083824),(428,4649043430118823223321),(443,34154183753142909691674630),(451,463918594066292761),(452,423386199232225349),(461,1567320846489067548),(462,30239321432071),(463,224306412503116),(476,138555176222744),(477,72544109497576526230200526),(479,9150666050372171538449),(480,138551150108828),(481,68725852823612),(482,486444291670286381),(486,69827377635407),(489,38387453479846891496267846),(491,224854020571180),(492,69826572378191),(494,83568722632727),(496,7637744768020833730696),(503,574459795310133834047684739206),(507,508960090381541455),(508,53332622827537),(511,508967237811183693),(512,68725986926609),(515,69827377619015),(516,30226724586605827746005062),(517,33853465129440271045066768),(519,572017632728301606),(522,9187519004480456024233),(523,72845344589573134576918664),(524,238717171281338376),(526,12819284141),(527,222105040134173),(528,1071984270166769830),(529,1148554810352246968),(530,56629546967087),(533,1837518131762454546),(536,1459221259547115524),(542,1126035161940902037),(551,38484316323845),(558,9408965508355027689662),(559,572019281995743270),(562,14966907031),(571,572025879736918069),(576,77078208564476386293039201),(577,123159664853113),(578,2271852728392916064217720206721040),(580,6789226047682825166935),(581,121508518387858),(582,7932928714644005372054),(583,14942110413628838666246),(584,1842020079102009364),(595,1837537375027994711),(597,572025878663061551),(598,2555860942179922658157415312334866),(600,1139540462795194525),(601,68726255362056),(602,53332153065480),(604,51683154124822),(605,2751758353),(606,391851654649405462),(609,463909248217538601),(621,572019281593229374),(626,609123930094064865856539369559),(627,1677901829),(634,8388976681),(635,9408961006405741748438),(636,1842020078028210180),(637,69827377463341),(638,72845455256526777952116878),(640,125908712800453),(643,631416522429119541329473060934),(647,14832746653),(651,38388006886672702141603886),(652,217711691661358),(653,311994743623349231121865490508),(654,77077544414123640489361580),(656,9482775009797043257568),(660,15053007084392475664460),(665,563017030140936269),(668,9408979023553701331159),(669,1751934893556162604),(670,37936372719621),(671,8296488481604386996760089563545604),(672,1035927981531652233),(673,88859811125186252303917062),(676,76473708756679523212951740),(678,77077913376038260135559344),(679,4685972942113311342617),(691,562979093835259945),(692,37480722248663321169739820),(693,68727664648261),(696,8560320677882342318244),(697,2039904),(700,1823973793681522694),(705,33853944789827131569438764),(706,6789217068524472606781),(710,15053106167432971141196),(711,4575211414528572620828),(713,2576145821316349534419402820206596),(715,15717548459156403866714118),(717,463926293533237255),(718,27203708975707365537128454),(719,343046002966324820440256761756661417484385),(723,34088551653398),(728,1121523316177797284),(740,633902378359608698477062373582),(741,110621398472192531379216462),(744,1085494519158710445),(745,5152326320672602172008432993231014),(749,4169450593401734242312),(752,963853893275656326),(755,77077913330979720920457388),(756,9187518980837935972488),(760,3689614556259667820550),(769,8560329682331811217561),(771,828760199582089268),(774,2028456378556356211906523108147221),(776,124809335308436),(797,9408969982263881269300),(798,572019281995743291),(800,1035932929870848134),(801,633901471333126026384050061423),(804,255036504203215198506912636946),(805,490925348289355796),(812,572025875709927444),(813,68916667739741308687400985),(814,636377653311096785366513262761),(815,69827176546359),(816,1769943792292634630),(817,1139537163924217958),(819,1139543212379906212),(821,1139533865389334624),(823,572024229395554372),(825,222109872070697),(830,4685711708043673124868),(833,76171513686295671317274649),(834,572025878663061559),(837,1153061708313116862),(838,51133398310982),(844,1148554809748234424),(847,6241755206),(853,213856219611140),(854,391858252256043033),(856,218254266122244),(858,213858904293420),(859,222652312633348),(860,1126035161940942995),(861,224851335888900),(863,14942101404230090817542),(864,1819516375556014109),(866,3252501),(867,8389361709),(869,3350805),(870,56631425687559),(871,4021822604766240948252),(872,3252503),(873,8389361723),(874,69826370789398),(875,1918587496001439842308),(877,3318043),(878,3350811),(880,3219749),(881,3252517),(883,3350821),(884,69827176439887),(886,3252519),(887,563012083211083817),(889,3350823),(890,216057927548972),(891,213861052039244),(892,217707194990636),(893,216060075294796),(894,222105241501740),(895,9408668240540568223894),(898,2271751207637107473953484406128649),(899,22542538678277),(900,56631426146372),(901,255046175609776619138863742980),(902,43985028849689),(903,1148557009375502524),(905,3252549),(906,3318085),(908,8523317307),(910,3318087),(912,222657145061452),(913,1801492083522560018),(914,217709342736460),(915,218259904036963),(916,224307217989731),(918,28715308972093318854197292),(919,68727060832285),(920,8214690355266556165292223898001429),(922,3318111),(925,508941396200464409),(929,572025879736582199),(930,9408979012556504359093),(931,454900949786730537),(934,563017029805056045),(935,18135842856281025699545094),(936,563012082606833717),(938,3285357),(945,9408965501757622247605),(947,8560329705973257527465),(949,77380144857964065217847501),(952,92368641335345),(957,563009333156831302),(961,508960090381574231),(980,1153061709319733421),(994,67625804152854),(1004,76473745654672370307825840),(1007,6913040431),(1009,76773504727881966606950425),(1011,4612140932571314167849),(1039,34154183753142909691682822),(1048,56631157776466),(1050,69827377741886),(1052,8389402701),(1053,56631157776406),(1054,1071984270166614182),(1055,1085494519158989007),(1056,9076622334259930308633),(1057,1677901841),(1060,51682885394454),(1061,34088551882774),(1062,29139809837081),(1063,69827377725500),(1064,76473745654669071571763384),(1065,60480052568134),(1067,4649007398023202455628),(1068,1148557009912299708),(1070,38387527302855832113430532),(1071,72846303851795110653861975),(1072,990907379897245849),(1073,3689740657049234284569),(1074,68723168157732),(1075,6936804533563708219540),(1076,74356870952069440016293913),(1077,1139548152262303785),(1078,9445872508393927114780),(1080,3320765255823988736044),(1081,270245116378251269),(1082,7932928714643804070023),(1083,1459221260218761286),(1084,103366442524819),(1085,12147925126),(1086,55528894136325),(1087,224857711657009),(1088,1564720),(1089,833250047327371304),(1092,2617450503),(1093,74357129229057795259965465),(1094,8781695141206178586793),(1095,572013783363805209),(1096,311994743623349224523654709292),(1097,140200551833772),(1098,8412399913481976782872),(1099,12684615735),(1100,1148557009912398008),(1101,9445854497302006636713),(1103,69825498669118),(1105,140204712927420),(1106,55617339782623201728381015),(1107,218254735982601),(1109,100615582834820),(1110,1769949291864244268),(1111,32989040254996),(1112,3691192327),(1113,7674552683927042113669),(1114,454892702174330888),(1115,7583809577),(1117,1121498015665127448),(1118,8523276336),(1119,69822679760934),(1120,454896551270432809),(1123,8560329707622524969126),(1124,572010484829143110),(1125,7584096350),(1126,69826572460119),(1128,33854018585810625662386222),(1129,6936696433976968110220),(1130,2039894),(1132,4685936918815998140457),(1133,34088551882790),(1134,9445881522749001416924),(1135,83572547723273),(1138,76171182117838041390874757),(1139,139100905971886),(1140,454892702174330905),(1144,4026867729),(1145,391851654179504153),(1146,563012082606932016),(1147,32989040255012),(1148,563012082606768164),(1149,828762948898160788),(1150,62129655382057),(1152,9335160511064274591891),(1153,2029326511637369364486),(1154,136905774383158),(1156,69822679785510),(1157,7584096348),(1158,9445818464106941382829),(1159,10133643272),(1161,77078319244940828349309135),(1162,140204578291884),(1163,8389042224),(1164,62128917102600),(1166,62125158744089),(1167,508960088904769561),(1168,43985163067417),(1170,423386198426705945),(1172,30240126844950),(1173,2068956826090948387987620001529860),(1174,594266229667752448791673356313),(1175,6510190621),(1176,68727664943149),(1177,16106922078),(1178,68727060471849),(1181,62129789829217),(1183,9076816018191838306482),(1184,38487470710809),(1186,572025878663061566),(1188,8892402629997260054577),(1189,67626274054214),(1191,846777897297813668),(1193,1044961022799282309),(1194,9408924972111030304974),(1195,118478493705750165850341382),(1196,1121496924677243028),(1197,6510313489),(1198,56628540219439),(1199,1918587497101152796676),(1200,103915996954781),(1201,563012082607030325),(1202,1143993478645817425),(1203,8855193813449732988937),(1204,1157562001888608368),(1205,70126220757660545743331415),(1206,463918594938707993),(1207,13356277768),(1208,1121499673590669445),(1210,828761849185280148),(1211,1121499673590669476),(1213,1121500773102297238),(1215,69825297104947),(1216,1787984033016807494),(1217,83019436843078),(1219,9999425558),(1220,9445881522749001547966),(1221,140204713058509),(1222,563000534983155732),(1223,9445881522747994464413),(1224,38387896282777701094899756),(1225,609123930094064850460490506260),(1226,29138735923205),(1227,12027736550504988786756),(1228,14161068164),(1229,562979093835128857),(1230,3557163037),(1231,9445818464106941358256),(1232,76169374120719644240347284),(1233,7583793193),(1234,2751668244),(1235,69825095983126),(1237,60480052420678),(1238,495452589698629654),(1239,572019281996005463),(1240,17047216301),(1242,117657945956485),(1244,1135012122142802076),(1245,118209782145156),(1246,1062975421307985957),(1247,60480052568102),(1248,968375087236694163),(1250,55617266090229096805867612),(1251,4161249325),(1252,1144046262788087982),(1253,38387490413869084560539692),(1256,828761849185206425),(1257,69827377872990),(1258,563017031214735420),(1260,105011884302430),(1261,56631157809239),(1262,846777897163571353),(1263,250091091976681944363867111428),(1265,8523251547150365376687),(1266,56630687752199),(1270,1080981565830127687),(1271,9408979023553701331164),(1272,572025879736934494),(1273,1144046262788145343),(1275,12819341489),(1276,1022418282630906004),(1277,69827377856604),(1278,8892371100950437871782),(1279,53332421566493),(1280,8523224525002509566087),(1281,56630687973398),(1282,60480052453414),(1284,1031424932129742981),(1285,57733181584613656612864136),(1287,9664471134),(1288,9076626847213997645974),(1289,279800746077583395805943111686),(1291,563012079385419817),(1293,62129655119889),(1294,66497856797758229383905413),(1296,56631627538470),(1297,1080961229026295973),(1298,76775866172376166591283348),(1299,77380661434328480975610037),(1300,1121500773102297223),(1301,9445881518900173586611),(1303,69827377872958),(1304,1135033560404377661),(1306,68727060865041),(1307,250093509938992619872183500836),(1308,77078245480472634096861318),(1310,1787976885586771972),(1311,1787980734951243780),(1312,7583809553),(1314,824258248953725061),(1318,563012082606710825),(1319,1548336),(1320,7047444454062500708488),(1321,846777897163571333),(1322,10847144930335655264275),(1323,62128917086216),(1325,31131979875570177766735876),(1327,1787959290313760772),(1330,4685972948162437439538),(1332,22541934731269),(1335,59380540940324),(1336,572018182081609791),(1337,3173083187703512612868),(1340,34088551653395),(1341,69825498669085),(1342,391851654649405465),(1345,463924642386993193),(1347,1823973793681547270),(1350,508962289739964441),(1351,69822679752751),(1352,391843407506776071),(1353,572025879736918076),(1354,68916889231285583149793437),(1355,441397847553171511),(1357,9408965508355497582782),(1358,68916667433457500624855065),(1359,69827176046639),(1361,74960337607122626161082516),(1363,4161134633),(1364,56631426277455),(1366,10847149437785720930344),(1367,6510329935),(1370,631425591586668718407550746814),(1372,59380540940356),(1374,55531578957860),(1375,29139809804293),(1377,33853944789819433645621292),(1380,8523595835),(1381,55531914666061),(1384,120960709066900),(1385,8117535747720645779481),(1386,454889953395154949),(1388,26391030824985),(1390,3557138452),(1391,90712930852872),(1393,990910128676315293),(1396,572024229395554366),(1400,77078097884011393944436902),(1402,1148557009375428796),(1403,33854018585804027250196524),(1404,8523849787),(1405,222105241526313),(1407,8523218991),(1409,515045322516465967765447049350),(1411,8389091383),(1412,9408947493957323702462),(1413,1108007568553853078),(1414,8523309085),(1416,38386863166017186210103340),(1417,9335115471767049961629),(1419,56631627382820),(1420,16980353230),(1422,56631627620431),(1423,119688342123799251673104425),(1424,9445872508951535780027),(1425,75264044833085625088704680),(1427,68725987065885),(1428,9408961006405741690977),(1430,1824027674583752780),(1431,1783495277937418316),(1432,12913288357382778961998),(1433,69827377766429),(1435,14966071376),(1436,14966202465),(1438,6510329873),(1440,8389115933),(1442,4990064567963310287404147288637574),(1443,12684501033),(1445,66498484090639526938181777),(1447,77078356174455570743861416),(1448,828761849185288349),(1449,1144046262788169902),(1450,6510207044),(1451,5838675975),(1453,68726255534157),(1454,130307430326404),(1455,56631627604047),(1457,56631426293839),(1459,56628540227631),(1463,77077913394053208803508400),(1464,4026900497),(1466,88255311515560969450618884),(1467,68725651431484),(1468,1148554809681158351),(1469,68727664902197),(1472,140754468380829),(1473,828762947890700311),(1476,232759023551496071958751133700),(1477,62129319985231),(1478,1049447026616762533),(1480,68915560935102388437680260),(1482,55617339782629798798172247),(1483,8892375604550803300525),(1485,1148554810352263352),(1486,1153058409979633848),(1488,9445854497302611009720),(1491,9187519006128649724039),(1492,9335174032860353700024),(1494,1121527164602982497),(1495,1842020078028251140),(1496,28413077566733106960080900),(1497,77380661294714143680905388),(1498,68725987041367),(1499,68727060832333),(1500,9224493560170953719986),(1501,139100570427549),(1502,29139004497942),(1503,9445881521099398504670),(1504,9445881516150522241214),(1505,463926291520200745),(1507,1139548160517439645),(1508,68723033915428),(1509,4161085457),(1510,69827377741879),(1511,1080994217999245484),(1512,572025879736934455),(1513,9335137996365948010660),(1516,623994324093756122520821670036),(1518,69823015346224),(1519,47832447000584),(1520,69822679760918),(1522,572004985123282969),(1523,7584202769),(1524,1135039063399170237),(1525,62129789599785),(1526,887310293809905828),(1528,4161183773),(1531,7932955736241568268438),(1532,1148557009375502556),(1534,9335174032860353724600),(1536,8523224525002509721750),(1537,7583793169),(1539,9334881263145949929620),(1540,30829748465705265861550086),(1545,8389115957),(1546,70126220505421030774726681),(1550,8523251547150365376678),(1551,1148550411634647238),(1552,252556090025577527100190015492),(1553,9408924972660920205478),(1556,88859848212345678522023942),(1557,1040457421293019305),(1558,563017031214538822),(1559,1121496924677243037),(1560,99516138307731),(1561,423386197889835033),(1563,76473413523137769741950997),(1565,563000534513369133),(1566,391858251249369095),(1567,1450046),(1570,828761849185075262),(1574,122601385541654),(1575,4649079440771954163756),(1576,9408961009155191931064),(1578,572025879535558743),(1579,68725986951197),(1580,38085295888482371839295534),(1581,8560329707621518287023),(1583,423386197419933721),(1585,1747451636101980164),(1590,69825498677335),(1593,14026547294),(1595,59928753053704),(1598,463893304023654407),(1599,8523210793),(1600,1153058409375260841),(1603,9335174032860353331369),(1604,463926292795285545),(1606,47833453633555),(1607,56630687506451),(1609,2271751207637107473949635981131780),(1610,33539064520742),(1611,60480052543575),(1612,60480052568151),(1613,8117233976859939176518),(1614,391843405828882440),(1617,9445872508950931742893),(1618,10846928735012546469897),(1621,4649011904371877331020),(1625,88255274414892394825711620),(1626,56630687957060),(1627,572013784035155990),(1630,139652338819167),(1632,563012082606833700),(1633,1148557009912447198),(1634,9408979020804318355639),(1638,572017629976780822),(1639,38386900045993434027507756),(1642,136347495612440),(1643,16710811672),(1644,8053768216),(1645,463918594066292758),(1647,1139547611097129129),(1648,30829305680793252013326340),(1651,47831507476487),(1652,71939646596753318401589398),(1653,222108932603959),(1654,8412679160296561352741),(1657,17531416839961858464342022),(1658,14905424104259827433478),(1659,62129789739056),(1662,53332153065540),(1663,454892702778335252),(1664,8560118009301034123397),(1665,71939646596761015184359593),(1666,3542193746400837730332),(1667,247606143699950350403966746630),(1669,2039832),(1670,55528894382125),(1672,1783478785128718412),(1674,9408965508355497320620),(1675,572025879736934462),(1676,391847256133115929),(1677,454892702644117512),(1680,117661570228361),(1681,1148550411634647206),(1682,391843406902665236),(1685,37783101318059662709833774),(1688,9445881521099197178046),(1691,4827785482278566801817606686490711),(1692,3210048751038498021398),(1695,572010484828921881),(1696,100617461989529),(1697,3320765255824324354092),(1700,224854221955118),(1701,572013783833829438),(1702,31131795439656287464644612),(1704,463922444504588329),(1706,126457663250599),(1707,1040432130579177619),(1708,62125158727705),(1709,69827377856572),(1710,4685981958110806728729),(1711,4169428084752130580505),(1716,60480052510807),(1717,56631157776435),(1718,55531914207237),(1719,62126568210473),(1720,1148557000784486441),(1721,563003286044237904),(1726,572024229798355023),(1729,314465485176787228646323568644),(1730,69825901322327),(1732,55528357437448),(1733,6510190600),(1734,8523726907),(1737,68726725271643),(1739,68726724976693),(1740,1253472),(1741,508967236401504301),(1742,62129789599789),(1744,222105442828317),(1745,391843405828792327),(1747,743162665576996924),(1748,30829748429675369062522886),(1749,563017031214809165),(1750,13221224527),(1751,222109872152620),(1752,30830818381368988665061396),(1753,67627347927078),(1754,26391030702085),(1755,240189082819664412155060797484),(1757,1033125766064871882756),(1758,56631426015279),(1759,2287666511357753573417),(1760,391835709247488007),(1761,62128782958640),(1764,123616465476733266517180420),(1765,906210194052786850746367066150),(1767,441403896880578610),(1769,572025877991931983),(1770,2515254027570674695224633979879428),(1771,68727664844845),(1773,391858250309730311),(1775,8389492795),(1778,55617340012335922936791142),(1779,222109872562236),(1781,722987208006830026910370938884),(1784,29140078370836),(1785,490917101146767368),(1786,9408695262138332397718),(1788,13429788191944442880044),(1789,68723436593188),(1793,9445881521099398504638),(1794,47833319546887),(1795,824242854582960260),(1797,1085497268072390852),(1798,51131451678741),(1799,1992356458997481521156),(1800,222105577119788),(1805,68726725247029),(1806,67623992074276),(1808,222105442885678),(1809,563000534983155748),(1812,88520953921552),(1814,8389115963),(1815,1040457421158785193),(1818,14315123785353289572356),(1820,1031427681043259561),(1821,118478530806414892184436742),(1827,222109872562229),(1828,1040432131384615062),(1829,7583752239),(1833,572024230469156911),(1834,490925348289396781),(1835,1819524076835577909),(1839,69827176136751),(1841,38085258954455229361668140),(1843,628947897750361596845895303334),(1847,74357830281905344559308966),(1848,47832447000596),(1851,572024230469533743),(1852,9408979025202364457129),(1853,6789217066326523355284),(1854,62129655373872),(1858,609139345669368582630597296297),(1859,423386197420032007),(1860,9408915964910768808070),(1863,636378257774015576790543966358),(1864,74356280539203979342659716),(1867,131398552559703),(1871,88255274419400942389723140),(1877,56825601668094157741260933),(1878,626473226597592430477972045996),(1879,100061396803607),(1885,9408979020801432281245),(1886,32989308690452),(1887,1843224),(1889,2250741493062791380996),(1893,27203708975707367282163756),(1896,4685981953712290521136),(1898,222108932620341),(1899,9408884439714383716527),(1902,1677885457),(1906,238718270792957957),(1909,1022421581367271574),(1911,571983915489803958286568579094),(1916,1843320),(1918,47830433693715),(1919,3726512548007116963846),(1920,4685927891273496297478),(1922,222109872128044),(1923,609136323133165828765366542398),(1927,9187519006122944765993),(1929,1819487788119498793),(1934,727939572700690847966047551493),(1936,1153058409308151977),(1941,123707272921142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c43228b7900fd 0x774284861b0d72 0x1fe02a818303be 0x22412e82570589) (w 0xdfc4e4807d0746 0x1fc0078033174e 0x4340c181dd03ca 0x1ebc30d841505b6)) (q (w 0x154c284809500aa 0x1f4a019c46b0062 0x5f43b889171e1e 0xd8c02a87af0b62) (w 0xc2c478407d8066 0x1f441387cf0ef2 0x1543d785b102fa 0x1f6019803106c6))) (q (q (w 0x288c03e80470135 0x11ac1c1854b0356 0xeec2d8817d004e 0x186c1d0805106c6) (w 0xc427485530a12 0x142447280330012 0x9e01980310aa6 0x30ac20a80f70ba5)) (q (w 0x154c28482cf034e 0x9c13e87ff016e 0x1ec423a846b00aa 0x9e3d88027044e) (w 0xc63fc827d0d49 0x15ca019c5f916f5 0x118420a4027804e 0xaf4023c6130ece)))) (q (q (q (w 0xb3c30d8e8f0cf6 0x1f62ad8c81034e 0x186c15e80470575 0x11e2ad81a7059e) (w 0xc413e8cf70ffd 0x7d475640318d4a 0xc4603829d0886 0x27dc23882310d4a)) (q (w 0xe842d08c81059e 0x1d9c309860b13e6 0x1f4023822b1392 0xc6235855b004e) (w 0x78c0c382eb10cd 0x10400780af1362 0xc468081cd03a6 0x1d9c3098c01034e))) (q (q (w 0x1f4023822b1392 0xc6167855b004e 0x3c12d802b0515 0x46c08e80ff03a6) (w 0x300401886031aae 0x2d4c1f687670c26 0x1f411589f31392 0x11c2ad81a7059e)) (q (w 0xac04c825a8063 0x46c08e8e9103a6 0x1f60d386031aae 0x1fe1188881008d) (w 0x8c06884710d49 0x3443524023859e 0x61c01184ff02b6 0x7341f7800f1362))))) (q (q (q (q (w 0x186c03e807f1a02 0x11c64081a7059e 0xe0c1f383db0742 0x8e026855b08c2) (w 0x17a40e6824f00f1 0x11e0d382cf0ab6 0x1eea03cc1170f11 0x74c02980791232)) (q (w 0x3c6ab804703ea 0xda42ad81a7059e 0x26d40ba8602808f 0x8c68a8699008e) (w 0x134230860b01d2 0x151c674883d08ca 0xb3c0d38031111a 0x1ec42ad80270c36))) (q (q (w 0x31c05f84f88047 0xc6159839f0226 0xf5a023cb2d1c8d 0xcc1424079861e) (w 0x15bc03ec30b0067 0x26c44dc8b2280ff 0xd044f140999452 0x24d45468818815f)) (q (w 0x2dc13e8a9c816f 0xb443dd80b78f5e 0x3de01387b10596 0x1e1c526827d0f25) (w 0x1eec01380f70f16 0x1ec416587af05a2 0x3fe25a89de81ef 0x3fc07680bf0221)))) (q (q (q (w 0x125c2b7816b0806 0xacc39240ff92c6 0x44605f810f114e 0x5ac0898baf094d) (w 0x125c07f81110ade 0x1f4c07fc963176e 0x1f2c3c087c7047a 0x1eec011802701ee)) (q (w 0x1ec416587af05a2 0x44624884a681ef 0x1eba07bc46b01ed 0x43405b411b8006) (w 0x9c13c846b0f76 0x4c60178cd6816f 0x8c0988a4d0771 0x4c605b87bb004e))) (q (q (w 0x2dc09884750f15 0xbc3e340b7804e 0x11d407f87808263 0x11ac09887d30f8e) (w 0x9c05b87cb0f76 0x26400740b78046 0x9ac5c880e301aa 0x394084807a81ff)) (q (w 0x11d407f800b0012 0x336207fc61b005e 0x1eb407f862b0006 0x1cbc3d140038f5e) (w 0x2a34129877c81ff 0x2bc5a8847501fe 0x2d3c3df87ad04d6 0x11ac05b87af0006)))))) (q (q (q (q (q (w 0x1ec4011802701ee 0x369c4ac40038f76 0xa6c4b880db05fa 0x2be135880702e2) (w 0x35640ae8a4f129d 0x1f2412180af0f12 0x2bc017880e815f 0x1f22057c46b0ff2)) (q (w 0x1ec405787af149a 0xc40387bb0046 0x1fe205bc471004e 0x203c13e80db88d6) (w 0x2bc23a80b701ef 0xc01387bb0f62 0x3da057c02308e2 0xb4416587af149a))) (q (q (w 0xc40387c9015e 0x8c3d884710f76 0x280443d4003804e 0x182c698402380f6) (w 0xc2c78040af8b6e 0x1adc6d78c12816f 0x2d5c05b80c7017e 0x16ec2cf40b79bae)) (q (w 0x1e7207fc1dd01ef 0x3c843d84109964e 0xb6413e87b28263 0xc5ce82d10aae) (w 0x1a0c3d7416b8f62 0x11ac0b587be82e3 0x22d44448c2082d7 0x46405f80c700d2)))) (q (q (q (w 0x1fec676818380d2 0x4c4013852d0f8e 0x155c3d882d90f5e 0x61e66b846b0006) (w 0x1bda0fac30b0fcd 0x32c02c86c3096a 0x5941448d6d1b76 0xc2c46082630bfa)) (q (w 0x7d424b84a1093a 0xb443c080270f16 0x1ebc5ce81870262 0xc2ab87b105b2) (w 0x8ba0fac57302d6 0x19ca11ec99106d6 0x45c4d280a50d7e 0x95e03487af16ae))) (q (q (w 0x9c05bc0b70f95 0x61c0fa86350262 0x1ec416c87af02d6 0xb6412b80030aae) (w 0x61c3d880030aae 0x5940c1416b83ea 0x14b43ea881b0307 0xb643d78131004e)) (q (w 0x1ec4001816b0aae 0x31cc486413183ea 0x16dc2408893098a 0x15cc2ab81311652) (w 0x1082098c7b10006 0x2e420b5c5b906f6 0x9ac071807b136a 0x1ec442f88d4830f))))) (q (q (q (q (w 0x21720fac5730006 0x1ec5c880e90022 0x9ac0c3809910f6 0x1a5c2e680270a5a) (w 0x15cc23a861b099a 0x1ec446a844b03ea 0x5c400181310d3a 0x1a741dc81f50fa6)) (q (w 0x308204cc0030262 0x59415b89a5018e 0x2d5c04c82cb0f5e 0xee40fa87d300d2) (w 0x1ec4013852d1032 0x235400181310d3a 0x7d431a80b68133 0x9e404c802704ae))) (q (q (w 0x3da05bcd0b11aa 0x61c6178b5102e6 0x4c434e8573004e 0x186c3d882cb04d6) (w 0x9ac01141718006 0x3a415989908047 0x14b43d18dd70046 0x5c45938635099a)) (q (w 0x2dc3d782cb08ea 0x235422584cd0132 0x15cc2e680270c36 0x1a5c3e080030f62) (w 0x22ba001c0030262 0x131c25c40238616 0x2662f18524804f 0x16c41af8be90ae1)))) (q (q (q (w 0x45a05bc5090a4a 0x2fc0798ce1006e 0x346419981b5018e 0x14b412f80f3055e) (w 0xc07981130006 0x2de0bd80b6806f 0x4c62538e4b07ad 0x1eea0b8c57f0cad)) (q (w 0x61e3d782d51736 0xc3c0c3823f06a5 0xc5838130830f 0xb545cd87bb030e) (w 0x39e43df41318f5e 0xdc3d781310ab6 0x5ec2b840378f82 0xcd41998e628263))) (q (q (w 0xab413382b0830f 0xc2c12f8dbe83eb 0x96e61887ae84af 0x237206ec0dd0f5d) (w 0x3cc3d942678d22 0x9f631a865e84f3 0x7fe2dc850103fd 0x1eda145c65b0ff1)) (q (w 0xa6e3d687bb151a 0x342c1458f0f0ffd 0x3a141768bec858b 0x17440988e2f02f6) (w 0x142432e41318a12 0xb6e23587c685a3 0x129c24e853f1a21 0x1f3c3e984f309e2))))))) (q (q (q (q (q (q (w 0x1a44b3806100ae 0xc079814c85d7 0x131c6b9414d9a16 0x2eec3178b8085db) (w 0x1a9409880f686c7 0xdc73d866903ba 0x186c2ad82d51136 0x13a4685836301c6)) (q (w 0x3de0a687af0ae6 0x10bc13682f705f5 0x16ec0ff896103c6 0x14242e88bad168a) (w 0xa9c30d846b0cb6 0x15cc3d78d0b0006 0xb12098c0f70aae 0x15cc27487af08d6))) (q (q (w 0x4c607b813105b6 0xb5430d8c8701fd 0x3fe2b981310f5e 0x3fc0ffc0e31cf5) (w 0x3fe09887af05aa 0x14240bd80991759 0x186c3d7889b0ae6 0x26609880ff0ab6)) (q (w 0x3a07fc3250d49 0x3484352838101a2 0x1714680854b03a6 0x39ec0d182210b8e) (w 0x171407f40d181c6 0x184c0718e7b053e 0x226c16a84e901a2 0x4c42ad861b0f5e)))) (q (q (q (w 0x1eba068c5730132 0x2ce43ff40ff81c6 0xc94352845d0d1e 0x25d414f81e11a06) (w 0x182c30980ff1cf6 0x15cc27480d1012a 0x1ebc44d82d501ee 0x264098855b0c36)) (q (w 0x34611581fe8133 0x25407f86131889 0x1ebc2ad82d501a2 0x25604c832d0ae6) (w 0xd8c32d82eb17bd 0x15cc3d78bad08d6 0x3460018d0b012a 0x342c04a829b0ae5))) (q (q (w 0x10e4028815081ef 0x9b41798bb90112 0xa9c30d80e30686 0x1ebc11589610006) (w 0x26433f80f70a12 0xa9c04c834501a2 0x30fc4cf40518006 0xa2c27084e3074e)) (q (w 0xcb427487af1866 0xc68580950132 0x19a409786970aae 0x15cc59484c50b6e) (w 0xa9c1a2405180a2 0x14604c80510006 0x89c3e0827d1005 0x3c3c2d087ff09ee))))) (q (q (q (q (w 0x53432d87c7175a 0x15cc3d78d0b0006 0x2ccc3cf408988d6 0x1f042358c151006) (w 0x1440018b9b190e 0x1ebc16a85731a16 0x256044855b0c36 0xd5c37c88a7072d)) (q (w 0x9dc11f82370602 0x136c53c88bd069e 0x1ffc19a8403113e 0x1e7a04ccc150ff6) (w 0xc2358099182a 0x156c02885731a16 0xb443e080950112 0xb542b984e90d4a))) (q (q (w 0x156c30d87af1136 0x2da04cc0950112 0x2de2ad87af05aa 0x1e7c3ff82530ff5) (w 0xdc05b846b1006 0x25404c86691cf2 0x1ebc68580890ab6 0x34aa01bc0510ae6)) (q (w 0x1844ca40518b52 0x2560c48c228113 0x44c02b866112ad 0x266079825f022e) (w 0x342c46a852d0352 0x272001c0370006 0xba469240378616 0x3cc157818b0df2)))) (q (q (q (w 0x1bdc63140b784be 0xc4c72a865281a3 0x97c2b380b681c7 0x3de16a87ae816f) (w 0x1c92097c32f0a75 0x30f43588d070af6 0x17dc31b80c10192 0x30ec32a88af0cae)) (q (w 0x252a098c25f062a 0xc5409886550792 0x54652987ae829b 0x78603080c70229) (w 0x2aba0ffc4fb1b5d 0x25ec3d742218996 0x8ae13787ae844f 0x82c56e8ecb0509))) (q (q (w 0x13ba129c34f06a6 0x17fc071426f892e 0x116c6468d8281c7 0x2a7c2ee427d84b2) (w 0x2a4c0d6428b8b56 0x18d417c830504c2 0x2b44cd8124835b 0x13442268263017e)) (q (w 0x1bf451f86b10db6 0xe3414581ad0df2 0x15c31a82f904fa 0x3b441a840ad87b2) (w 0x9f60628adc824b 0xd4c5bd81e71c39 0x8ea14dc30703e6 0xb1643883170806)))))) (q (q (q (q (q (w 0xb462b583fd072d 0x284c10f80a908b1 0xe341c786b1084a 0xa2c58f8dab0692) (w 0x18d42d58a9f1ca6 0x87e031805907b2 0x34ac16283fd11f9 0x1c9a10fc3d9043e)) (q (w 0x2a430088fd0ade 0x8ec37e86f90d6e 0x26bc14b8457071a 0x87c21384d108aa) (w 0x16603180590c6a 0x1eba054c3210f5d 0xa743d7417382e6 0xa2e15087ae843f))) (q (q (w 0x1eba14ec2c30f5d 0xb2c3d7429f853e 0xa8e15187ae8543 0x1eba152c2a50f5d) (w 0x33c3d740df81be 0x35606a87ae819f 0x1eba072c0e50f5d 0x5e43d742c385a6)) (q (w 0xb1616387ae82f3 0x1eba163c2c90f5d 0xa343d7426b84d6 0x9b613687ae851b) (w 0x1eba164c31b0f5d 0x5ec3d742cb863a 0x5fe0bf87ae82f7 0x1eba0c0c1810f5d)))) (q (q (q (w 0xc943d74295852a 0xb5619187ae85a7 0x1eba16dc94f0f5d 0x25843d742e992ee) (w 0xbde4ac87ae85d7 0x1eba16cc2d90f5d 0x239c3d742fb9342 0xc6e51287ae862b)) (q (w 0x1eba18eca270f5d 0x27e43d743219422 0xc9652287ae8647 0x1eba1a2cae30f5d) (w 0x2a543d743499546 0xdfe5a887ae86c7 0x1eba1c1c87b0f5d 0x27443d7438f9452))) (q (q (w 0xeee47d87ae8743 0x1eba1f7cc2f0f5d 0x2e043d744159946 0x10e650487ae886f) (w 0x1eba21dc9c50f5d 0x39243d7443f8bce 0x111671c87ae8883 0x1eba06bc0d70f5d)) (q (w 0x8143d7444d9776 0x11462c287ae840b 0x1eba14cc2990f5d 0xb743d741c98392) (w 0x11764ee87ae85bb 0x1eba230c7630f5d 0x21e43d7446590c2 0x12d63a287ae8903))))) (q (q (q (q (w 0x1eba02ac0550f5d 0x2e5c3d7407b80f6 0xc9e19387ae8973 0x1eba246c48d0f5d) (w 0x35043d742e785ce 0x13e62b887ae89ef 0x56227dc5d10f5d 0x56619a88bd151e)) (q (w 0x101e1e684070729 0xefe2e6862b077d 0x1a2a27fc0c71dc9 0x148630f868f0a42) (w 0x4c2291c99f074d 0x53427641318942 0x4c625081310996 0x536323826d0c2d))) (q (q (w 0x13b613682c90545 0x2c2a29dc3230a4d 0xc0c03c453f8c42 0x1ac45438efc80f3) (w 0xcc46d786f919ce 0xd3c09d8c7f14d2 0x155e05e8efc8aa7 0x7e60ee81f91605)) (q (w 0xf12155c4c30555 0x843df43c583da 0x156e02a811a8987 0x37ca155c1910555) (w 0xed42c0457182be 0x161659681c68aff 0x20022c5c6e910e1 0x4bc71a459f88ea)))) (q (q (q (w 0x26244fb85ea8b63 0x365c0b2857e8b73 0x26322bfc1d91bf6 0x9e43f445bb8616) (w 0x10bc1d342799d5e 0x171e3028b088b8b 0x4f22e8c8930d0d 0x11522e9c49119ce)) (q (w 0x132c2d283751356 0x178e02f811888ab 0xd3a2f2c2a10391 0x1a6c5e041ff83fe) (w 0x17a601c86ba8bcf 0x125c0f68af90b15 0x2dec72f8353093a 0x7b631a830b109e))) (q (q (w 0x2d2a264c4c904dd 0xf2c59344bf897e 0x195431b84f3011e 0x131418f408f8942) (w 0x1864133458b967a 0xa0c0f885d884cf 0x23da0f8c307047e 0xfd42eb45d983ce)) (q (w 0x5662bc81588bd7 0x36ca301c9c7069d 0x370a104ca9f0412 0x212a1e5c3cb1b36) (w 0x30ea30bc8db0076 0x2ec151461b8bf2 0x22c453c81588c5f 0x22c3d94159866a)))))))) (q (q (q (q (q (q (q (w 0x196e30b8da88117 0x212c37583331159 0x97c00280a503ee 0x197655f867c83ef) (w 0x1bfa33dc917104d 0xb6c0a881731376 0xaf2102c26b040a 0xcdc667467d9416)) (q (w 0x345c4f88dab1b1a 0x19fe31a89310b46 0x102e392840b1301 0xf342d684d307a5) (w 0x16b622287ac87a7 0xe5c1c880150bd1 0x1a0e19a80848bd3 0x1aaa231c4631be9))) (q (q (w 0x152a343c0eb01de 0x29ca2a5c5471d12 0x17841134699807a 0x2a7c57f4227871e) (w 0x1c841cf81ff00f2 0x7fe31a84010992 0x1eb20eac1d50f59 0x8ac145417b82f6)) (q (w 0x183c14f45e1819e 0x134c1e68c9a853f 0x1c603887ac879b 0x1eb2269c0030f71) (w 0x62469c41d183a2 0x3cc2a2854706d2 0x2561b480948a8b 0x171c1968a7d0562)))) (q (q (q (w 0x187c2db80f30a8a 0x1abe1c182a28d47 0x1ace32f83d515ed 0xa3a35ec5f912fe) (w 0xd41a7827d0416 0xc2408c811306a6 0x6c0a3427d818a 0x1afe4258617028f)) (q (w 0x9418a819f0cf9 0xb14135832502a2 0x234c0a4402582f2 0x5260ef80a90106) (w 0xc6a192cc4f0ddd 0x15ac55c467d858e 0xdac1e646c98af6 0x1b6e23487b2879b))) (q (q (w 0x1eb401289bb0881 0x1bc6314844b0ab6 0xa740c4832d08bd 0x943e089bb091a) (w 0xa72102c629040a 0xd440a8832d1376 0x1eb44d1824305fa 0x9ac37887b9040a)) (q (w 0x60431742058c52 0x2fdc07489bb0226 0xd44196891d0312 0x90c08d89a305fa) (w 0x1ed410282c50f5a 0x1efc135844b08d2 0x1ed465e88a48303 0x72423887b90f82))))) (q (q (q (q (w 0x843de80030542 0x6063df81810f66 0x46c3d9846f0f69 0x337c5d487ad005e) (w 0x2c4a017c61d0542 0xfc411885ed0b82 0x14045c6870d15b2 0x57426082e706aa)) (q (w 0x1eb416984b10692 0x843d985870176 0x26f20e4c7bd021a 0x1b3463e89410a06) (w 0x2f41488a7306e6 0x1ee40e4879714d2 0x46c2ad8587064e 0xa9c05d84690f6a))) (q (q (w 0x1eb401087b304d6 0x1eb44d2802f0f7a 0x7263df81810f76 0x5cc285890103c5) (w 0x110418a82db088a 0x3c08184350642 0x7241628875004a 0x1ef401087b30c52)) (q (w 0x1efc0c087bb005e 0x843f4402584d6 0x2b603080ac805f 0x2c420c0c3c304dd) (w 0x11220e4c6e90992 0x1722102c0bb1632 0xb7421b43498006 0x10d631185d085bb)))) (q (q (q (w 0x1142220c0031569 0x83410444458616 0x83600185208413 0x152a028c5ab00a1) (w 0x18d472f44518c3e 0x11be34985b888bf 0x166a1bac37507a5 0xbc414f43d38a0a)) (q (w 0x1eb214fc60f0c0e 0x93c3d642f18ac6 0x94612887ac849f 0x1eb20bac1750f59) (w 0x15843d6417382e6 0x14862af87ac8993 0x1eb22a5c5550f59 0xb3c3d645558ab2))) (q (q (w 0x95612a87ac859f 0x1eb2125c24b0f59 0x1d43d6407780ee 0x1be03787ac80eb) (w 0x1eb20bcc1790f59 0xb143d642cd859a 0x67e0cf87ac858b 0x1eb20d0c1a10f59)) (q (w 0x69c3d641a38346 0x5de0bb87ac834f 0x1eb20bec17d0f59 0xb0c3d641a5834a) (w 0x3de07b87ac8587 0x1eb20e6c1cd0f59 0x74c3d641cb8396 0x73e0e787ac83a7)))))) (q (q (q (q (q (w 0x6c20d7c1b5035d 0x6d40c241b1836a 0xb7e0da82de830b 0x356a0dac1b50ac9) (w 0x149a2acc3130ae2 0x188c3e0455f82f6 0x188c51582bc8ac3 0x159611181ae8ac7)) (q (w 0x117613582c708b9 0x6f22b8c5210abd 0xd1c68d8dfb0076 0x6f6034816511d2) (w 0x5c21a3c61918a1 0x15fc28c4171893a 0x2fc35b86b115f6 0x339c55f87590e9e))) (q (q (w 0x2ca28cc30b0ba6 0x84c35e40b3953e 0x166e15682b104ca 0x53c2138dc90ec9) (w 0x53e647836f0a36 0xcd432f8dd70b35 0x15540e7459b8c6a 0x73a2dcc255034e)) (q (w 0x21cc13e45c982ee 0x3a13ec0c50612 0x3bac15d86b9034a 0x78a2e8c2cf0c3a) (w 0x14aa317c2510496 0x10c235ec58906be 0x16942f546f18e2e 0x1c5c1fa88768bd7)))) (q (q (q (w 0x15c45386bb0e4a 0x14bc49446f780c2 0x14be2fd80f30d5a 0x213c24d84a3062d) (w 0x31c3a781ac862f 0x2b20d6c3050002 0x964168845300d2 0x1c8472b40ad8c6a)) (q (w 0x1efc3bf84d1015a 0x21c2056c3d90042 0x18d417c8bb1035a 0x6b42ba8b7a835b) (w 0x6b614b863507b2 0xa242e7801f072d 0x1ac41858b7b018e 0x2b2417c86f9114e))) (q (q (w 0x9ec0d689a701e2 0x18d405689d3052e 0x2b6010877f0f7e 0x3c1a0d6c0210f25) (w 0xaec160832d0c26 0x189c0d38eef01d2 0xcc418b86ce852f 0x213c0428b7b08be)) (q (w 0x843df86350616 0xb3414b84d1197a 0xc5e1ec844b0cd2 0x1640e183711811) (w 0xcc41218575045e 0x2145bd845f142e 0x843df86350616 0x8be03181c280b3))))) (q (q (q (q (w 0x1661538059062d 0x843df86830f61 0x1663dc80ad00b2 0x164010867f0f7d) (w 0x2b600d816e80b3 0xc141308dfb050a 0x308218bc6e10dea 0x4541318d4d0076)) (q (w 0x1a40b28cff10fa 0xf408a439791d2 0x4a405c40398072 0x57411881ca8173) (w 0x14240be89528253 0x84c6d4417d8a96 0xb0404381d287b3 0x67c0f140878576))) (q (q (w 0x224c13882bb08a7 0x9440ea449b8dfe 0xeb61d68caa8947 0x74a1ddc17b0775) (w 0x852268c1a70aaa 0x3af2341c01f003a 0xf3c22b46cf860a 0x398c2eb445988b2)) (q (w 0x1c4c1ae46e18476 0x69c2a588c68e03 0x9ac22289a28e23 0xbc45fe4727858e) (w 0x21e04381d08e57 0x7321a3c2f1068d 0x28ba397c2bd13ee 0xa3a399c3370b5e)))) (q (q (q (w 0x1cb2002c005017e 0x19c442989d31b7a 0x19c631a85051396 0x1cb62be81690a29) (w 0x75239fc50115a1 0x68402181e302e6 0x1d160b981cc8087 0x158a3a5c0e91325)) (q (w 0x39ba2b1c5bf033e 0x14aa2dfc5550346 0x53a295c52102f6 0x2d6c177839505ae) (w 0xbd6282836f05ea 0x162628085890a55 0x86a3a7c5510ed5 0x15362db854d121a))) (q (q (w 0x1d6e41083870fe9 0x17ba021c0430399 0x2ec2209c4130b22 0x20c42ff842709fe) (w 0x16540bb85248b23 0x165603a800e82ef 0x5cc16d45ef80e2 0x3f4067807a8ec3)) (q (w 0x1d8e0bc828a819f 0x12323b3c6b71da9 0x41616281a5020a 0xb5616282d50ec1) (w 0x1d9a3b0c87f073d 0xf3c429476994f2 0x36741da856910e2 0xccc34785a10bae))))))) (q (q (q (q (q (q (w 0x11f4262832d065e 0xd54281855e8ad3 0x373a2afcb5516c6 0x383467a447f88fe) (w 0x21c4390858f065e 0x11fe12f8d0d08fe 0x16c40e38b5f10e1 0xa6c41c8181065e)) (q (w 0x97c5b3830b1826 0x71e01188650036 0x92c021859503a9 0x148413a80d709da) (w 0x35e0bd82c30bc2 0xd4c1a783c51c21 0x9d61cf872100f2 0x1c0c37d8b1d062d))) (q (q (w 0xa6c0c0820b0492 0xc5e1858c13122e 0x10cc1c2812b020d 0x18841d283a30c8a) (w 0x4ae0ab876e820f 0x8521c2c21319e5 0x1a0c52b8017002a 0x5e10c8112802b)) (q (w 0x8663678ac300f9 0x135a1d1c57b1c35 0xa6c30643a588b2 0xc521e2c02310ca) (w 0x26ec15e8151033e 0xb1416a86ff1126 0x128a16ac62104d6 0x27dc0e5443382e6)))) (q (q (q (w 0x185423142b98572 0x14240bb88930a3a 0x69c2a588c71dae 0x17bc31784d082ef) (w 0x33a460e80fd067e 0x15540d3883d059a 0x68c0e940fd8b6e 0x802231c5550496)) (q (w 0xffc34f8acb0b42 0x1afc09786c28403 0x5a40fb801b0196 0x1bb452a86b0825f) (w 0x114026808682d3 0x14242a588c708a2 0xdda022c1a70c3e 0x2fa2026c6f914be))) (q (q (w 0x18bc3a24087877a 0x69c60e833f1126 0x7de2aa826b058a 0xcfe1a88f13069d) (w 0x78a1ffc6cd14e5 0x2874151414d829a 0x9b449f40df81be 0x286c1df88948947)) (q (w 0xf445f54245848a 0xefe03483f5072a 0x1a1c08786df1965 0x176c37043d18e0e) (w 0x83c3778dea89af 0x1b9c03c8db5042e 0xd4c2538111061e 0x115a088c24306a2))))) (q (q (q (q (w 0x23f473e8657075a 0x24c42bb85f70c6e 0x3d2107c243061e 0x327210bc2a9045e) (w 0x7d2117c05f1b6a 0x90c107822f0e76 0xc3c4d1420f81e6 0x348c0278564875b)) (q (w 0x15de12f85668acb 0xfe228cc2330a31 0x85c01387210996 0xc0c1998e110df2) (w 0x9044788bcb0802 0xa6c28c421789ea 0x2843a783a68483 0x21921fcc5b70d36))) (q (q (w 0x2fc3b345198d7e 0x3a454d8113065a 0xda42eb853f0b42 0x18402b869f076a) (w 0x15ee310842d063e 0x7cc2cac7551bf1 0x2e2c2f587390a0a 0x11f42bd858f0952)) (q (w 0x242c13e88cb098a 0x1fac3f787850806 0x16c631f864d0fe2 0x242c45885690ed1) (w 0x1ee400a84031196 0x18fc32687bb0efe 0x11b42d887b50c42 0x1a7c2988c948b63)))) (q (q (q (w 0x175c06c858f0632 0x8dc2a4856d0bd6 0xd3c301835105fa 0x13cc24a847d0ad2) (w 0x18fc326862b1196 0x1e3c3c685698806 0x297c2a145db8c42 0x384437c86b70dda)) (q (w 0xccc34785a11b3a 0x1bf22a1c32d065e 0x180c35b82371256 0x150c53c834f06a2) (w 0x15a418f805700c2 0x18fc21686210806 0xe34487853e8ad3 0x194382453f86d2))) (q (q (w 0x176c2b487ba8bc3 0x18ac35487b10b62 0x131449945b188da 0x16c63da85b10bb7) (w 0x17be5aa83550689 0x1dfa28cc5190045 0x1435b45f788da 0x33dc0f8834b1c22)) (q (w 0x392c196868b0b42 0x232c262825f0ed2 0x215c2f7879683e3 0x112c3df88390942) (w 0x21da250c47d092a 0x1c545c5836d0a0a 0x36741da8e1110ae 0xcb434585a10bae)))))) (q (q (q (q (q (w 0x17be262847d0cd2 0x2cc418183990951 0x1cdc3a086f90d82 0x180c45386b7046e) (w 0x19a453c834f06a2 0x18402b88cb08fa 0x1a0e38a88768c1b 0x215c708856f079e)) (q (w 0x168441c89310bae 0x1a2434588210c66 0x15a4306832d0bde 0x15c03087b103e2) (w 0x232c23e84c5063e 0x112c334890b0806 0x17dc2d8842d0c42 0x175e4ae8da08b63))) (q (q (w 0x16c63da85b10f75 0xf2c39c85050b29 0x12a45c585eb0b4a 0x11f42bd827d0b1e) (w 0x1ee4465890b0806 0x1eec16a863f0c9a 0x1bda13ec5f70b62 0x2fc2f5836d0ade)) (q (w 0xc2c41c832910ae 0x11f418f87b90f7e 0x19a4465890b0806 0xb56225842d0c42) (w 0x4145d983830c0d 0x1eec16a826b058a 0x16c4315827d0d52 0x9f63da85db0bee)))) (q (q (q (w 0x1ec216ac6210a71 0x82c41c8871065e 0x245c14d834f0302 0xc4404743298616) (w 0x6400285e0811f 0xf2e1f98b55063e 0x1efc3d881c70f71 0x71e13e82d50f6a)) (q (w 0x9f4254c2d50f7d 0x355402584668a73 0x5ec29081ce8af7 0x1bc42b8a0e839f) (w 0x18bc1d381cf08f6 0x14842af84ed0d7a 0x157e07f866902f6 0x13cc363853f1121))) (q (q (w 0x2d8c13a84970da6 0x20e433487df0a0a 0x41c2bd855e8b2b 0x188422583a7095e) (w 0x5ec29086bd085a 0x12c02081ce820f 0x113a025c37d08ce 0x46418f895f0a7e)) (q (w 0xdf62168621022e 0x26c04f81450d5d 0x89420881dd087e 0x73c3b781b30c82) (w 0x12c1be805300ca 0x5ec276862f020e 0x3fc45885950f6e 0x10b431087971072))))) (q (q (q (q (w 0x1ee4047810d0b9a 0x17dc13e85390f62 0x1d8a025c7b5038e 0x26e4dd826b058a) (w 0x1da2083c46904f9 0x5420188b10a86 0x18fc29686210f62 0x11b43bf81070f76)) (q (w 0x27542f841458f6a 0x184319833d000a 0xc7c220823700ae 0xc2c19683530536) (w 0x1fc43fa84031826 0x41c3bf842d0cd2 0x160a2846d0c42 0x1aa400a88b103e1))) (q (q (w 0xf2c43840158c56 0x79c0c08839065e 0x2194609830b0416 0x188400a88270cf6) (w 0x11b43bf8005085a 0x1623487b5028a 0x3a00ac2010b1d 0x119c6fa838104e6)) (q (w 0x5160d386211376 0x166456880b1074d 0x3c17e854916ba 0xcb44498381069e) (w 0x18ac4dd814508ce 0x5dc31f842d0c42 0x1eda058cb19020e 0x18844858b55002a)))) (q (q (q (w 0xd541b083a708f6 0x21040bb80e115a2 0x2c408381a70c42 0x1e5c58c80050bee) (w 0x17dc0d386211082 0x1efc3da8107000a 0x15240fc8bce802b 0x1de42498091027e)) (q (w 0xa400383a70836 0x2b441aa8361005a 0x2c643d3800901c2 0x2104058863f02ee) (w 0x18ac00a880b104e 0x41c0d3842d0c42 0x1eda003c0050bee 0x514319817d13aa))) (q (q (w 0x304c185832d0882 0x143268107085a 0x14c0e540098f76 0x5d41a881170462) (w 0x224c15a80e91376 0xdec1068467065a 0x17dc00480070b86 0x41c0d3842d0c42)) (q (w 0x1ec2002c469000a 0x1ed42fb80050ad2 0x128446540078f76 0x1ed43dd86691216) (w 0x5640f83768013 0x1e00380050011 0x26a048cdad10ad 0x2704246800f01ca))))))))) (q (q (q (q (q (q (q (q (w 0x26e0d382c5020a 0x1404d8469000d 0xccc1e54005820e 0x304c1a983290536) (w 0x1ec4236877f0616 0x173421686210f7e 0x1e3da800505aa 0x11042e385bf1229)) (q (w 0x183c220409b8b6e 0x5cc20e80a90546 0x2e40bc800e8153 0x81c1c081e309da) (w 0x29e40748c9308ce 0xcb42d383510c06 0x173421686210136 0x2a407f800505aa))) (q (q (w 0xdf407f806100ca 0x17dc04788b10f2e 0x12c16a87bf0f62 0x1e3da8005000e) (w 0x532025c48f0af1 0x348c28484fb0346 0x2a625480048137 0x1ee442b8b3d062d)) (q (w 0x1884334844b0796 0x82c00285cd085a 0x60414d8353069e 0x11b43bf88390616) (w 0x160c6cb40a98152 0x2a43da40b183b2 0xcb460987be8153 0x15540d385470b8e)))) (q (q (q (w 0xb5431080a90b6e 0x26ea002c007000a 0xe0c03d828b02f2 0x1408282c504d6) (w 0x162348621000e 0x1e14003c4031115 0x2a621686210fe2 0x2fac2d088811535)) (q (w 0x1e4c31f84030486 0x2b4a05cc00508da 0x222c05d8c370a7e 0x1884413878f134a) (w 0x386002846d085a 0x10b431080070171 0x269205cc0e1000a 0x1e22070c0690832))) (q (q (w 0x1405c880b043a 0x1c3bf40b988da 0x14236842d0c42 0x24d405c41078f76) (w 0x2e608380051016 0x3ac35b8e11067d 0x384148839d0472 0x1c02070c25f09fe)) (q (w 0xfcc4a08725037a 0x14fc41c8181017e 0xa444d28abf1116 0x1421686210616) (w 0x2e625480b881d7 0x11b405c80eb0efd 0x21ac3c740b98f6a 0x143df863f08da))))) (q (q (q (q (w 0xe74481837c81d7 0x2a40028069134a 0x1405c80eb021a 0x35c43c740a98952) (w 0x224c28340eb8f7e 0x2ec29f80e9064e 0x140c4d2888b022e 0x1c413881d096a)) (q (w 0x3ac08d80690ab6 0x11b421686210896 0x2a4254800504d6 0x11b43c240078172) (w 0x3ae36587168153 0x14fc0008431019a 0x222c148837d014a 0x10b4310808f134a))) (q (q (w 0x112c08d850d00d2 0x2e400385f7000a 0x22c402540058f6a 0x162348004800f) (w 0x137426289330f69 0x262c3df404b800a 0x13841d3804b0173 0x12083c00509c6)) (q (w 0xfcc242413f8bb6 0xa6c278826f0416 0xea4185834f06a6 0x41c27184e1074e) (w 0x131459e804b0b9a 0x1426e87b5000a 0x193426e80088097 0x26002804b020e)))) (q (q (q (w 0xd4a0a2c55516dd 0x141413a414d80f2 0xef40a287b90fbe 0xfc41f98255068a) (w 0x283c3cb8495092e 0x1edc04784ef09e2 0x41c1d484c50f62 0xe9c02580090b12)) (q (w 0x41e00284e309c2 0x40c14f80e5001d 0x1a0433b829d0ac6 0x4140fb850b08c2) (w 0x242c48107058a 0x13841d3842d0c42 0x1ed4025800509c6 0x4fa004c00509ba))) (q (q (w 0x138c27083a70172 0x6f43db404b800a 0x2fc55f82910096 0x12544d280bb0e7e) (w 0x131400485f709de 0x12e00284e309c2 0x2ec24a873f0235 0x17dc4d284ef0096)) (q (w 0x138427184c50896 0x13743da8009000a 0x7fc0594005800a 0x2304561404b95f2) (w 0xd7433740b98ace 0x1d5c0b185830e2a 0xc142bf8dfb1182 0x18d40ec82611b2e)))))) (q (q (q (q (q (w 0x114a083c497093a 0xafc15d81e504e2 0xde4330871a827f 0x58e23587bc828b) (w 0x14920bbc8890a6d 0x132431841818a96 0xcb409f8dae8367 0x6f6444865c827f)) (q (w 0x71e1b683730b39 0x72e02b813d0225 0x7760c682090385 0x2fc20f2c9151a29) (w 0x15040ea41f1866a 0x14240c041cd839a 0xe540e5839e8303 0x72e1b78bb50566))) (q (q (w 0xe7c453813d0231 0x7de5da84cb1a22 0x14240d3854b0a8d 0xc40448bae83f3) (w 0x31b46be849d073e 0x3aec57a40898c6a 0x82e16682968403 0x80207ac0f503e9)) (q (w 0x35743f541f58982 0xa4c3dd42019012 0x232c40e420d89a6 0x58c10687b2843b) (w 0x9ce3da87c10f7a 0x1dba13ac4d30f79 0x8c41238053013e 0x56c1ef85dd1232)))) (q (q (q (w 0x330c1a485a107da 0x100c31f8691098a 0x100c13a836f09e2 0x9cc0b187bd0f66) (w 0xdbc11a415b8f76 0x1ef423a815a846b 0x100c62b87bf0f6a 0x56e3da87970f76)) (q (w 0x56a123c59f0f0d 0x2cdc133415b9df2 0xc20188cd1046 0xc40488210982) (w 0x9cc14987b484e7 0x3cc11a87c084fb 0x58c3d9827304fa 0x8d214bc7bd02b6))) (q (q (w 0x9cc14b87f704f2 0x1ef43d9815b04fa 0x9f43e0429782c6 0x1ef40ad81630f66) (w 0x8d4074849a84fb 0x9cc13e86910f52 0x58c3d9815b0982 0x1efc3de8297059e)) (q (w 0x130413387c084fb 0x9cc2018293166e 0x1ed43de815b0f66 0x9f4133c3b902c6) (w 0x2d1c42c42738f7a 0x130400188cd1046 0x58c3d9815b1abe 0x20820adc2730f7a))))) (q (q (q (q (w 0x58c3d980031abe 0x1ed4139815b0f7a 0x9ce23a879482b7 0x1eec3de815b04cd) (w 0x1eca0adc7bd08e2 0x3c40fb426782c6 0x100c5db81cb01da 0x232c133827502b6)) (q (w 0x5c437c415b8f6a 0x31c05f86b103ee 0x39c44588b67160e 0x1eea0b8c30b04be) (w 0x342c3de415b82b6 0x1ef4238815b0397 0x1874167863082b7 0x2ed441c839e83ef))) (q (q (w 0x99a13ec0f30566 0x31344f7429797ca 0x2ef41b787970982 0x1efc0ad826701e6) (w 0xa7614b82750f82 0xa5c14e86190f81 0x5c449242978f7a 0x5c6411881106de)) (q (w 0x99c458813d04f9 0xa5c1338e710f6a 0x23742de80d284fb 0x34e4c586191986) (w 0x226266826f0111 0x7dc77c827d0f61 0x7de3de815b05e2 0x1fba13ecbe50fe9)))) (q (q (q (w 0x1ef4133800317ca 0xdc04487ea852f 0x7dc34e86a104fa 0xa5c3de826702b6) (w 0x25a40b887f68113 0x1a5c2e680030112 0x56c3de81f70d42 0x1a743df408984ce)) (q (w 0x5c63de815b03ee 0x1adc30780110ba1 0x3a4076813f057e 0x2d5c24e832d0062) (w 0x13346368c1304de 0xb3c30e80031012 0xc63a581128023 0x78c0ba802903a9))) (q (q (w 0x67c2e884490c5e 0xaec307861504e2 0x2ec65b80e9057e 0x304c24a832d0062) (w 0xb3c30e82f118da 0x2240b880110616 0x1ef40fb815b0d42 0x7dc35087b504ce)) (q (w 0x1a5c3e087bd02b6 0x460ad87bd03ee 0x2afc014cbaf0de1 0x9d41b780690522) (w 0x2302018c2670022 0x1adc7108d891a9a 0xadc0c68193018e 0xc40b28a21134a))))))) (q (q (q (q (q (q (w 0x99c13a801100d2 0xc610985368023 0x2265d0860510a1 0x1ef423a80110efd) (w 0x4fe27584088023 0x56e15680271a85 0x5c626384cb0a35 0x265a0bac62703f1)) (q (w 0x11c267871d0762 0x242c46688cb1c8e 0x64e3e087bb0806 0x232c49d83b5008d) (w 0x1f043dd85a31216 0x512023c7b50326 0x250438683c9007a 0x1e842608ad106aa))) (q (q (w 0x269408b80bb018a 0x44335802100d2 0x265c2f4871e828b 0x75633188208327) (w 0x18ac023800508f1 0xfd449040478022 0x125c3c141f786d6 0x9be1b5887684cf)) (q (w 0x9c63d98469008d 0x46402b8061051d 0x9f60cf82bc84eb 0x1ac2147c0050f65) (w 0x20ba14bc6ed1e3a 0x1643e0429d8042 0x1bc202cc2710022 0x28f41c9429f821e)))) (q (q (q (w 0xb44156c0d10e4a 0xdac1fa8394856b 0x135a15dc4b31a0a 0xab431c83fd0aea) (w 0xab60fb8069056a 0x129415d88a70e6d 0x27541ab8e1b0c6e 0xad618587510ade)) (q (w 0xaee00884c304e1 0x290418382ff189d 0x4215fcc0317ce 0x6043f642cf8986) (w 0x3b743bb42d18fde 0x1dd40ae818085ab 0x1f476e82890ada 0xb5616a807f0616))) (q (q (w 0x15b42b7815d05a1 0xb46185807d0512 0x10bc28e824f0b91 0x170c690800d0092) (w 0x7e438884511dae 0x187c284817d0a96 0x1fc3db400d834e 0xb543dc82d1001a)) (q (w 0x164138844b1b62 0xafc3b740498576 0x1ec203fc6690132 0xad43db40998132) (w 0x1fc04c87b9001a 0x13a402480c5017e 0x9c402c844b008e 0x2ebc394400d8576))))) (q (q (q (q (w 0x109c1e184570c02 0xa0413f82ad0c6e 0x31c0348ad91a36 0x344d28243017e) (w 0xaec13880590cd2 0x17f45c58d04801b 0x16ec14285750d1a 0x126185836f00fa)) (q (w 0x2ddc2d28c2d1a09 0x280c4d687c50786 0xa203fc36f1076 0x15bc4314029821e) (w 0xa7a04cc0c50066 0xad4024813d018e 0xc2c04c807f01e2 0x11c274836f191e))) (q (q (w 0x12600682bb04e2 0x175419d86491409 0x1dec34682f90b9e 0xff42c88cab0c6e) (w 0x1244b681f71242 0xaec006836f191e 0x13a413880590cd2 0x15fa006c7bb008e)) (q (w 0x2dc09e833b0eb2 0x1d4a023cd250266 0xed42c080ed052e 0x37c403e8115072e) (w 0x11c0348dc10b76 0x21c42128a2e808f 0x361412c86591396 0x126367836f06ea)))) (q (q (q (w 0x162a006c00d0efd 0x80c3da4059880a 0x22c401407d8f62 0x1f603e807f88d2) (w 0x2641180090ff9 0x4404cc0050f81 0x1fda087c7b3016f 0x43a08ac7e9000a)) (q (w 0x16e43b7407d80fa 0x18453982b702ba 0x464089805300ae 0xe4a099c2a71dba) (w 0x172a0fbc1170d32 0x229c3af8725165e 0x2d540c983fb03ee 0x31c05f820506aa))) (q (q (w 0x1ed415385cd0266 0x15540d3816b085a 0x1f400687bf0f72 0x4ce3d984690f66) (w 0x2dc4018cc51009 0x2600880090aaa 0x2de41180050ff9 0x3403e81330011)) (q (w 0x20bc00288028013 0x4ce0d3896a80fb 0x2600884c30011 0x1c5405f835d03ed) (w 0x59415b81bc82d7 0xda44fe419391d2 0xd540e089410312 0x161c3338e0b02ba)))))) (q (q (q (q (q (w 0x64c3f641bd80d2 0x5aa0c9c00901c2 0x269455f8d8b0306 0x51415380690ce6) (w 0x2400681bd0326 0x1efc03f87b30f72 0x206c070818280ff 0x2dc0068005037a)) (q (w 0x44004807f00fa 0x3844c787e8828b 0x201442686930f3e 0x2dc004800d028a) (w 0x130c008807f00fa 0x15f46ad40098022 0x7b43da407f8626 0xcea0a2c00901c3))) (q (q (w 0xe41c94107820e 0x98c28888a71dfe 0xa1414486f91586 0x2dec1da845f0cb2) (w 0xe6185884f0c6a 0x18420a2c6db0289 0x5ae2a3842112de 0xe4398829b1b5d)) (q (w 0x213c1da80850662 0x13a431a8b7b0616 0x340a285cd01c2 0x2643d940858012) (w 0x16603280588133 0x1963fc80051021 0x38600880850131 0x38422584830021)))) (q (q (q (w 0x21604287c0828b 0x34642a2832d015d 0x10d2057c5b70c3e 0x244c305852304a2) (w 0x1ec40d381f90a8e 0x16dc34d80a1015e 0x1ee42aa80850c3e 0x384326800d028a)) (q (w 0x90420c40858012 0x3840428069008e 0x2600685cd0012 0x7bc17f80170df1) (w 0x97c1088215115e 0x26fc5328350802f 0x1c0c74f82490a0a 0x1be437a8cf30dc6))) (q (q (w 0x2161048afe808f 0xbfc13180ab008d 0x5c76e827514e6 0x18402b8add0226) (w 0x342e680850232 0x22c476140178012 0x21405f80c7013a 0x1c2c38a835c808f)) (q (w 0xcc46d78d8b03ee 0x31c1a9834f0bc2 0x2ae0238085017e 0x229c1b983d30861) (w 0x2be37c87150d6e 0x31c05582ff1c42 0x29c2055c085017e 0x6646148535071a))))) (q (q (q (q (w 0x38602b86610dd6 0x17f407083ff022d 0x180c1a981e70506 0x31c02380ab060e) (w 0x10c2055c085017e 0x38638a86b706e6 0xcc46d785e10e16 0x5161a78353066e)) (q (w 0x1bf20c1c0bf018e 0xbfc04280af815e 0x2fc0638183010b 0xedc24381c68307) (w 0x14d41c5838d0cda 0xe6c6528c290246 0x1cf437586d9022e 0x4f433086b114e6))) (q (q (w 0x31605f80c5018e 0x17fc062837302ed 0x7ac14185f90bfa 0x180c1a981f303ce) (w 0xc1c0eb81d9008e 0x2400b80ab0306 0xe200bc00d0b9a 0x2be405740398d9e)) (q (w 0xe405f80c70e66 0x173400480170536 0x203a00bc10f001a 0xbc3fa40398042) (w 0x4402484c2805f 0x1260428144808f 0x29bc2ff80291405 0x7cc1a981e70506)))) (q (q (q (w 0x31c6478049060e 0x11e2e6804706de 0x1aac38a80570861 0xe12024c6df0dca) (w 0x325c29b8a030076 0x5bc14385fd0bfe 0x7bc0cb403b86de 0x3cc10a88af03c2)) (q (w 0x14da042c6cf191e 0xc4c2fe8c97070a 0xe4c00f8289050e 0x1b3c1b7800100c2) (w 0xc4c3258032803f 0x7c024803b0067 0xdbc367808505ea 0x442e684c3191e))) (q (q (w 0x2aa4256401f808e 0x20ec4d68425084e 0x3cc68c852f0d5a 0x12b201dcc8f06de) (w 0x17ec21383d50062 0xdbc41d8a03135a 0x198471d4031991e 0xec01880f10052)) (q (w 0x1734023801f018e 0x24006801706de 0x38200fc9a5002f 0x1a452d86fd11d2) (w 0x1c6201dc0bf018e 0x8e456c404785fe 0x774023803b02be 0x7c008809900d2)))))))) (q (q (q (q (q (q (w 0xe7a00fc0170012 0x25b41d58d850ba6 0xee1b7892105ae 0x2694063814f0051) (w 0xb5c1d5803b0062 0x7c1b7896d1242 0x342e68009002e 0x2cb455787208013)) (q (w 0x1dfa006c92f14f6 0x17645ee40098012 0x333c11e4017860e 0x1414396401f8c6a) (w 0x2ddc34f813e8063 0xee1b7883b1406 0xa14023c13f1ad5 0x388a030c36f131a))) (q (q (w 0xdbc0a38d07008e 0x21601d8061014a 0x12741c883b30cad 0x38c46440ab87f6) (w 0xed400f40bf8c6a 0x356c427845f0662 0x41c37e401f81ce 0x77443840c58956)) (q (w 0x96420580b100ce 0x5946fd86708163 0x96439080c50162 0x2c61b78d8506ea) (w 0x2b0c43b877b0a51 0x3161eb871706de 0x160c3ab82d70d05 0x365c34f868d0afe)))) (q (q (q (w 0x102a063c36f0676 0xc42ac80bf00ce 0x36141ba82590162 0x10941a6403186de) (w 0x16cc0a140678466 0xe6434f87650caa 0xdbc06380c507ae 0xd6c6a640318062)) (q (w 0xc45e18a211182 0x23dc05688ae8063 0xcd432d8908815b 0x206c00287fa8163) (w 0x1ffc0028828817f 0x63419b840e818b 0x143cf40c78b5e 0x12742c640e18f56))) (q (q (w 0x39e30d874c81c7 0x2efa019c0330431 0x11b400440f18a9a 0x48e6cc8008820f) (w 0x3c620684df01e1 0x1f02022c2cd0089 0x1eda07ec00901fa 0x4f63b787bf146a)) (q (w 0xf946908c5b03a5 0x69c0ba87111cce 0x14242a582cd0c4e 0x1a6c07883f88287) (w 0x116022814281e3 0x50e004846d0f65 0x1ec400480fd0089 0x1ec2022c1430896))))) (q (q (q (q (w 0x48c2a580450266 0x4a447a40458286 0xc2c20188f900ee 0x1efc3db87bb027a) (w 0xb3407e81a70012 0x8409180090f62 0x3f602280110286 0xc2c03f8477003d)) (q (w 0x133410587ed005e 0x112c004804501fa 0x440a1852d0246 0x43409883c4803f) (w 0x4c4011812f0012 0x48c004810d10ca 0x14b401087bf008b 0x4404c801f0022))) (q (q (w 0xa0c0a3828480ff 0x32f207ec009021a 0x2c4109867508da 0x22fc30b80fd05fe) (w 0x2442581f1002e 0x19a412f852d0246 0x5e03f801f066a 0x240868e871711)) (q (w 0x97c14282830036 0x1c8407183a28037 0x384426584c707ae 0xc2c28c801b065e) (w 0x4345b383c51a1a 0x114098825f0012 0xd4c0f380ac803f 0xe7c3718d4911ee)))) (q (q (q (w 0x100c1fd81711a22 0x131c265825f16ce 0x4fc282847e808b 0x1ac1c8895b0762) (w 0x2408684cb008a 0xdbc12f8b6713ca 0x100c1fd8c58808b 0x2cf4213806b05ae)) (q (w 0x2d9c02288311ad2 0x24086801f03aa 0x48c008825f002e 0x5c3dc401f8f66) (w 0x1f144ea8170802f 0x33ca022c36f1076 0x11436680fd04c2 0x32645108b5b0426))) (q (q (w 0x23c18585050e5a 0x10c407580ca808b 0xd60528001006a 0x21407e804701cd) (w 0xec0558061006a 0x114004810d06de 0x7c00b808f0616 0x7e3d982cf0246)) (q (w 0x843df87b1006e 0xb345ca40378022 0x7c00b81230012 0xf344684017806e) (w 0x8400b87be803f 0x5e08387b30022 0x4401bc4c30f65 0x1a143d94011820e)))))) (q (q (q (q (q (w 0x31da022c011020e 0x56c0dc8e1b075e 0xf5c265892901c6 0xccc197801b028e) (w 0xc2c0118bc9011e 0x15dc004810d04ae 0x43c00b825f1522 0x38a00dc011008a)) (q (w 0x23246e9803d01f2 0x2e42ff82631092 0x14cc198849700a2 0x3154266884f1ab6) (w 0x4342558635128a 0x8e18580170012 0x98c1ad8ddb1b75 0x23043a382890bfe))) (q (q (w 0x5c004810d02ca 0x366400d87b0808b 0x23c43b7401b8012 0x11e00b80110616) (w 0x8e46da80351c1d 0x19c05580310066 0x6c153836f0076 0x50c004810d0616)) (q (w 0x13f40f24031802e 0x10440d583e307ce 0x16dc4aa8d23183e 0x55408387c10f72) (w 0x143401887bb0012 0xa9c3da80110046 0x6e02381430036 0xc2c00d80450f6d)))) (q (q (q (w 0x268c3cb81430022 0x11cc008830b002e 0xd7470240118012 0x30413086bb1182) (w 0x94c43887130192 0x884119839f0e4a 0xc244ce892f0276 0x1ed4008801713fe)) (q (w 0x2600484730286 0x1eca008c1010cf9 0x11b401b40178042 0x241698bc68037) (w 0x11f46e184d88047 0x107c46584f30e6a 0x201431f80230f3e 0x100c47e856d117a))) (q (q (w 0xc601087ff0486 0x6e00d84750f79 0x14040f180090945 0x13ec41f85bf0ae2) (w 0xce00486250a12 0x274101863d0631 0xd6004833500b6 0x4b464780270959)) (q (w 0xacc1b78a7d0666 0x266404d403781e6 0x24027861f02fa 0xb9401f85928077) (w 0x29f453c82b10b52 0xcd436a8bdd134e 0xfe121822f01e6 0xd3c08981a51705))))) (q (q (q (q (w 0xeec17e80bb0706 0xa2022c2c50b5a 0x26941b78117003a 0xd42014c06912da) (w 0xcd4006809d0bae 0x1e3430580230efa 0x14840198bd30f12 0x1e540bd84690b0e)) (q (w 0x240108787000a 0x10dc06c877c808f 0x1e2435384db113e 0x1e5419a878f0c56) (w 0x240108787000a 0x11c010878708d2 0xeea023c01b0f7e 0x14616281050706))) (q (q (w 0x6c3c380470f0a 0x11e00487bf0042 0x2433284470545 0x182c309889700c3) (w 0x161c295852117a6 0x8404c800902f6 0x10dc01a87a680cf 0xd44353860312ba)) (q (w 0xcd431584e90406 0x10dc3d0407f8012 0x21623480090d4e 0x14315815900fe) (w 0x1efc03380210132 0x26ec1904067808e 0x73a03fc009058a 0x2412581a100de)))) (w 0xdf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,17114521721),(3,222654795849753),(4,53),(6,222659628245021),(8,76775866311987753160704052),(9,270231922305867781),(10,4169211883928577843206),(11,16980295801),(13,1253500),(15,299473076184523407319020449691223173201966),(16,16979533911),(17,139105000063133),(18,100613635866649),(19,53332421566486),(20,463925743039356953),(23,963870384137904182),(24,76473413491617523105718313),(25,1085494519158988840),(26,2576173062949238238336320960528409),(27,38085295852457423714836505),(28,1008874494372872279),(29,1148550411634647080),(31,4685981949312566108185),(33,574460400068223070638363279400),(34,1031424923471773721),(35,1031392492509265944),(36,10810242425641119137796),(37,2576175541549953494720774559596584),(38,2292055902881623180348188325363716),(39,1148550411634647175),(40,1031442524449177640),(42,127008962437172),(44,9076766473640214732817),(45,572010482681225241),(48,76473782525619976648671396),(50,1008875593884500054),(51,8449577127856700842024),(53,31133049948863736154619920),(55,8892362064059671044136),(56,84121834545192),(58,84121834528808),(59,84122371432488),(60,224858516987950),(61,9076626847211917049908),(62,1134976383652405334),(63,9076766458802043125800),(66,76776124715054913039368220),(67,1135039063399112893),(68,77380587629366378151846072),(69,16980386006),(71,8389402653),(72,7268584670827454840908),(73,47832446869511),(74,9408924972660919164967),(76,8456708182),(78,8523317303),(80,1148550411634614491),(83,4169419075903608242180),(84,118209714241560),(85,563003284903215164),(87,31131979884579025349394436),(89,314473646348316744244521140240),(90,14647106630234899947538),(91,1035897191648772182),(95,1026889992394014806),(97,4685909874125402513433),(98,1080933187922559062),(99,69825900961833),(103,9076626847212118368308),(104,3689754181594427990020),(105,9445881522749202899166),(106,10000425012),(107,8892362054164602585128),(109,136904230830166),(110,10268876852),(111,66497856856305024539598900),(112,702630819223224348),(113,1837537373954220110),(114,10000310324),(120,9408924972660920459489),(122,119989097609474187471429636),(123,136901613223976),(127,10537312308),(130,968374534258720808),(132,6715317473098133651510),(133,117659959222405),(136,37783101264014816168976409),(138,819724409534857270),(141,8412152194057900466201),(146,572019281459019824),(149,123705863938064),(155,16980574295),(156,8560329651539981819929),(157,3020234781),(158,138553767100529),(164,52291945363584463420923956),(165,67405731997284298554245260),(166,224858516881454),(168,846777896961876020),(172,69822679588889),(177,1761400),(180,119989651124386389173518340),(181,609138438975003868358839009288),(184,311994743623349234970693132364),(185,95118829191208),(188,90718635196456),(189,125905154768936),(191,125905692565556),(192,1062976521021718568),(194,1026915284114505769),(195,33551454981412405790564396),(205,8522967772536494161945),(206,391847256132911129),(207,100617059360808),(209,127005338427432),(210,100616522227752),(211,127005875298344),(212,47832447131673),(214,684615321202122776),(215,819750800901324841),(216,1035923583015108649),(217,9445854497301805334568),(218,1080992019110461481),(222,76473450461726245736751129),(223,88859811120687052333850660),(228,314474553411792001817219809324),(229,983064),(230,574473698252265859756737200168),(232,8560118003803140194344),(234,1035945570361876582),(237,220455974060076),(250,1148557009375125661),(251,25994414122116676736581636),(255,572025878662987793),(256,569520124632360207799183663129),(257,4685932415214223163417),(262,1121528257134207063),(263,311998673001175340491322236953),(267,4612122915423689973777),(269,77078282337941882249027756),(270,1080990361252012126),(271,846777896962129972),(272,6510272591),(275,75263528333258758529654836),(277,12013690932),(278,68727664525357),(282,9408979025193706643478),(285,563012081197359145),(290,45943793376372016097198097),(291,117655797940248),(293,132503030849576),(294,132503634845841),(298,132503030603816),(301,84672462872628),(307,563012082338586711),(308,14646976032994075500562),(309,12282388532),(310,12550823988),(311,11953940567560651661388),(313,139654687866904),(315,4169369527510876217373),(316,117659958190103),(317,51682885181459),(318,74355948497810652570968104),(325,828760198978109492),(326,101716839407668),(327,17113751638),(328,2751668246),(329,572019281996030039),(330,103916265316404),(332,1044961019980455988),(334,1143983582907146327),(336,136901614297140),(337,846774597487591476),(338,846777896022474804),(341,463909248687333417),(345,53332153065494),(348,472950223541218124266982146088),(353,101715093651496),(354,101717106917416),(355,101717107744820),(356,103916399468596),(357,139100906020916),(361,139100905775156),(364,1153058409375260724),(365,846777897297674292),(366,139104932306996),(367,1116994424628510761),(368,3691372566),(371,1139528916379344948),(372,1121499673590530100),(373,103915527053364),(374,563003285842878544),(375,55530035027973),(376,136905372803112),(378,311998672964313385240023711769),(379,1121496923536261172),(381,76169374120717993496444980),(394,139100905914420),(396,37478951172067865758367772),(397,76775866172376164510892084),(398,77380661434328480975609908),(401,1022418281489924148),(402,2555893129225812748660907943755817),(403,9335083923479846879284),(412,69826370822199),(418,990910128676118580),(419,1148554810351878184),(428,4649043430118823223321),(433,68916889231285581740482612),(442,572025879065714767),(447,828760199649271860),(449,10000318516),(451,463918594066292761),(452,423386199232225349),(455,1121500773101920308),(462,30239321432071),(463,224306412503116),(464,828760198978150452),(466,866596112205286806849086701590),(470,68727060406313),(477,8449437548705657290792),(479,62127708905497),(480,138551150108828),(488,247604632505741808273891450901),(492,33551454891329966674599942),(494,83568722632727),(496,7637744768020833730696),(503,1121496923536334900),(507,508960090381541455),(512,68725986926609),(515,69827377618952),(516,30226724586605827746005062),(521,77380144857960215316136109),(522,9445872508950931677236),(523,72845344589573134576918664),(526,12819284141),(529,1148554810352246968),(533,1837518131762454546),(537,72846340749789057327202344),(539,140754468184116),(540,1031424930250530868),(541,55616048501530842670792756),(542,1126035161940902037),(544,77078319285472674971369662),(546,828760198239723581),(550,139100570230836),(554,508963389251969103),(556,47834259382294),(558,103366375186484),(561,8892371076208741384232),(562,990907379897016372),(567,631425893670518148126872502461),(576,103366442246196),(580,6789226047682825166935),(581,121508518387858),(584,1842020079102009364),(595,1837537375027994711),(597,572025878663061551),(600,1139540462795194525),(604,8892375604550803234868),(605,2751758353),(606,391851654649405462),(607,7564011834922329342097),(609,8322490455),(612,136904835899432),(616,72846303856306410151280680),(626,609123930094064865856539369559),(627,1677901829),(630,842263300809064500),(634,8388976681),(635,100616321048628),(636,8560320677882342178868),(637,1085494519158644788),(640,125908712800453),(647,14832746653),(651,38388006886672702141603886),(653,311994743623349231121865490508),(656,132506789388328),(661,8892393618947298459688),(665,563017030140936269),(669,70126147029240944149037108),(670,37936372719621),(677,128108608659496),(679,4685972942113311342617),(681,4685864840877907877913),(682,132506789404712),(683,47830702170131),(688,16577388670),(690,77077913371533558714646569),(693,68727664648261),(697,2039904),(700,1823973793681522694),(706,1002769819828053696521164931116),(715,15717548459156403866714118),(717,38388006963242143821783062),(723,34088551653398),(726,1031427681042202664),(738,14161658060),(753,22541666254853),(754,1148557009911996468),(755,1148550411231813822),(763,1761304),(771,828760199582089268),(797,9408969982263881269300),(801,633901471333126026384050061423),(815,69827176546359),(831,572025879736934487),(834,572025878663061559),(837,1153061708313116862),(849,631422266376505425373113540633),(854,391858252256043033),(856,218254266122244),(857,2576168110887034289502884068704300),(858,213858904293420),(859,222652312633348),(860,1126035161940942995),(861,224851335888900),(866,3252501),(867,8389361709),(868,563017030543646797),(872,3252503),(874,69826370789398),(875,1918587496001439842308),(877,1843286),(878,3350811),(884,69827176439887),(886,3252519),(887,563012083211083817),(889,3350823),(892,217707194990636),(893,216060075294796),(894,222105241501740),(895,9408668240540568223894),(900,56631426146372),(902,43985028849689),(903,1148557009375502524),(906,3318085),(912,222657145061452),(913,1801492083522560018),(914,217709342736460),(915,6752197450447744041001),(916,224307217989731),(917,9335174032860353331240),(919,4990047223805073543605530114949160),(921,69827377815599),(929,572025879736582199),(941,76170812957718852141391897),(944,4169369527510876241969),(1004,76473745654672370307825840),(1007,6913040431),(1009,76773504727881966606950425),(1050,69827377741886),(1052,8389402701),(1057,1677901841),(1063,69827377725500),(1076,74356870952069440016293913),(1078,9445872508393927114780),(1080,3320765255823988736044),(1089,833250047327371304),(1092,2617450503),(1095,572013783363805209),(1097,140200551833772),(1100,1148557009912398008),(1103,69825498669118),(1105,140204712927420),(1107,218254735982601),(1109,100615582834820),(1112,3691192327),(1113,7674552683927042113669),(1115,7583809577),(1117,1121498015665127448),(1118,8523276336),(1119,69822679760934),(1125,7584096350),(1126,69826572460119),(1128,33854018585810625662386222),(1132,4685936918815998140457),(1135,83572547723273),(1145,391851654179504153),(1146,563012082606932016),(1150,62129655382057),(1154,136905774383158),(1157,7584096348),(1167,508960088904769561),(1174,594266229667752448791673356313),(1175,6510190621),(1176,68727664943149),(1188,8892402629997260054577),(1194,9408924972111030304974),(1202,1143993478645817425),(1217,83019436843078),(1219,9999425558),(1233,7583793193),(1234,2751668244),(1239,572019281996005463),(1242,117657945956485),(1247,60480052568102),(1260,105011884302430),(1261,56631157809239),(1270,1080981565830127687),(1277,69827377856604),(1282,60480052453414),(1303,69827377872958),(1304,1135033560404377661),(1307,250093509938992619872183500836),(1308,77078245480472634096861318),(1320,7047444454062500708488),(1323,62128917086216),(1325,31131979875570177766735876),(1332,22541934731269),(1337,3173083187703512612868),(1340,34088551653395),(1341,69825498669085),(1342,391851654649405465),(1345,463924642386993193),(1347,1823973793681547270),(1351,69822679752751),(1355,441397847553171511),(1363,4161134633),(1366,10847149437785720930344),(1374,55531578957860),(1386,454889953395154949),(1388,26391030824985),(1391,90712930852872),(1396,572024229395554366),(1400,77078097884011393944436902),(1403,33854018585804027250196524),(1404,8523849787),(1411,8389091383),(1414,8523309085),(1417,9335115471767049961629),(1419,56631627382820),(1420,16980353230),(1424,9445872508951535780027),(1427,68725987065885),(1438,6510329873),(1440,8389115933),(1451,5838675975),(1453,68726255534157),(1457,56631426293839),(1464,4026900497),(1466,88255311515560969450618884),(1498,68725987041367),(1499,68727060832333),(1510,69827377741879),(1512,572025879736934455),(1513,9335137996365948010660),(1516,623994324093756122520821670036),(1520,69822679760918),(1524,1135039063399170237),(1525,62129789599785),(1532,1148557009375502556),(1540,30829748465705265861550086),(1550,8523251547150365376678),(1551,1148550411634647238),(1578,572025879535558743),(1579,68725986951197),(1583,423386197419933721),(1590,69825498677335),(1599,8523210793),(1604,463926292795285545),(1610,33539064520742),(1613,8117233976859939176518),(1625,88255274414892394825711620),(1626,56630687957060),(1632,563012082606833700),(1638,572017629976780822),(1639,38386900045993434027507756),(1642,136347495612440),(1645,463918594066292758),(1648,30829305680793252013326340),(1651,47831507476487),(1653,222108932603959),(1662,53332153065540),(1669,2039832),(1675,572025879736934462),(1681,1148550411634647206),(1691,4827785482278566801817606686490711),(1695,572010484828921881),(1701,572013783833829438),(1704,463922444504588329),(1709,69827377856572),(1711,4169428084752130580505),(1718,55531914207237),(1719,62126568210473),(1726,572024229798355023),(1737,68726725271643),(1740,1253472),(1742,62129789599789),(1744,222105442828317),(1745,391843405828792327),(1748,30829748429675369062522886),(1751,222109872152620),(1755,240189082819664412155060797484),(1765,906210194052786850746367066150),(1770,2515254027570674695224633979879428),(1771,68727664844845),(1775,8389492795),(1778,55617340012335922936791142),(1779,222109872562236),(1786,9408695262138332397718),(1793,9445881521099398504638),(1795,824242854582960260),(1800,222105577119788),(1812,88520953921552),(1814,8389115963),(1829,7583752239),(1833,572024230469156911),(1841,38085258954455229361668140),(1848,47832447000596),(1851,572024230469533743),(1867,131398552559703),(1877,56825601668094157741260933),(1879,100061396803607),(1887,1843224),(1916,1843320),(1922,222109872128044),(1941,123707272921142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x229c093801303ed 0x29ec1cf87250dba 0x28c1a78331125e 0x1dcc384806f001e) (w 0x4543ce87eb00b2 0xbf418a807f0fde 0xd541b2802300c2 0x181430586130a06)) (q (w 0x14840198bd30a56 0x5ec01084690b0e 0x142009c009085a 0x36846f340238012) (w 0x4943ce8237001a 0x100c35384f1086e 0x14600487f109d2 0x18ac02884690fd5))) (q (q (w 0x1660108115000a 0x1efc03380130046 0x4e3df8017008e 0x1e9200bc01b0efd) (w 0x30c22683d10322 0x18ac16f89a50522 0x11e2868009054e 0x244d283d10521)) (q (w 0x143402388230322 0x240128016808f 0x4ec6d08f0480c3 0x1e72006cc7f001a) (w 0x9400482df089a 0x6f4023862b001a 0x1efc0098005002e 0x1fda033c0090036)))) (q (q (q (w 0x6f4023806700c2 0x5c00287bf0036 0x295c3dd40478026 0x1e5c00482e706aa) (w 0x21b2030c0690186 0x34353862910d2 0x14216862b00b2 0x36004806109d2)) (q (w 0x242c01e83cf1ba9 0x24bc4d282911196 0xd5417380e114d2 0x34062891f14ae) (w 0x1a43df8021008e 0x360048013002e 0x56416f844d0f41 0xf600482a70c56))) (q (q (w 0x147c386894915b1 0xd5428085c102ba 0xb9c2588b130546 0xc9c2c384c105a6) (w 0x2c3405740478012 0x11c3d08a690276 0x269408b80bb014a 0x2024002881100d2)) (q (w 0x241358469037a 0x2024063803d0fd6 0x6c23481bd1022 0x140098017001a) (w 0x11a401e40478f7e 0x4c00b87bf0036 0xc044d1403d801a 0x202440580a5015e))))) (q (q (q (q (w 0x269408b8c7f14d2 0x16409d805508d2 0x18ac042800900d2 0x5c006803d000a) (w 0x4e02387bf0026 0x34009846900c9 0x132006c7bf0042 0xb8c186833314d2)) (q (w 0x268c1ce83510f3e 0x18ac16f8243089a 0x2415380210f0e 0x8400687b28027) (w 0xf60b1800d8f7e 0xe0a006c00d0f79 0x16b41dd872f034a 0x3dc0bd861d04d6))) (q (q (w 0x13600484c9008f 0xe540c4805303a1 0x1a74044405991e6 0x18600484c901ee) (w 0x34c23783e91631 0x161c2ae870f17f2 0x1cba033c6910c32 0xeec11383150446)) (q (w 0x5ec30e826b0b5a 0x1be00484c901ee 0x13344d7836f1259 0x202a03fc4cd043a) (w 0x184037807f0402 0x1ecc00b80030036 0x1efc0068471007a 0x241658b208037)))) (q (q (q (w 0xfc412685f280df 0xe1c59e84f10ee6 0x1fc0d487ee80ff 0xe1c3f5407f899a) (w 0xb64037807f1012 0xc2c3869d0aba 0x1ed2037c00908e2 0x5c00d806f041a)) (q (w 0x34238803d0f66 0x1f8c411401b8f7e 0x1574030806705b2 0x18600480030d3a) (w 0x2264414840300b1 0xe1c0bd80f70992 0x166004836f00c2 0x1643e085e50f61))) (q (q (w 0x1ecc3df80170036 0x166004800d007a 0x1fac1c380f70365 0x204430c86910bca) (w 0x5c00d847100b2 0x3401e87b30f7e 0x3400187b90012 0x5e2fb87b2801b)) (q (w 0x148406b84b90655 0x1a14006401b8012 0x3afc3da403d802e 0x149a01ec03d00b3) (w 0x19342a58181010e 0x186004817b001a 0xe84136801b0f75 0x5ec19182a50c9a)))))) (q (q (q (q (q (w 0x2400682c301ba 0xe5402e80d080cf 0x115465a806b0156 0x99c3dc840306de) (w 0xbf43d9850d00ce 0x18423684730f6a 0x19341d0826d0036 0x5ec19182a5001a)) (q (w 0x17600482c301ba 0x1d9437d80790155 0xaac19985b30eba 0xdbc50284cb098e) (w 0x38a033c1911aa2 0x15b4329865100f2 0x18cc10d82070bda 0xf1c1ed8a39035e))) (q (q (w 0x13c2b2861f0b6e 0x13ec4aa8c1f1a46 0x1ee43e080090aa2 0x26422582a700ce) (w 0x3d2027c5cd001a 0x1c9439080631c22 0x326a031ccfd14ae 0x132c1fb836b092a)) (q (w 0x15d4031853d01a2 0x100c133823b11fa 0x37428687bb0486 0xf402e8099009e) (w 0x1ef46cc8009001a 0x17d42b5404f8efe 0x354465a8a830812 0x336a02ec40306de)))) (q (q (q (w 0x1c54137406f87ba 0x23f470881870aea 0x1fe197823b17d6 0x8b40ff8e2d0165) (w 0x3431a833506a2 0x8ac06a828a810b 0x18d46be8084810f 0x13a042c7b5001a)) (q (w 0x202a044c0850406 0x21404488090066 0xcc10187f88067 0xd42019c04f010a) (w 0xcd41168ae90096 0xcc04c404b8c6a 0x2165e882028067 0x13c01987b5001a))) (q (q (w 0x125c04883448113 0x242c4658839092a 0x242018c5701c2 0xcc044806508f2) (w 0xce006804f021a 0x22600686850f69 0x139c02b81690e49 0xdc41c8221022e)) (q (w 0x22402bc0f3004e 0x2460278033001a 0x202c01d83591011 0x13c04480911022) (w 0x1e4675403b8066 0x10a422c84a70e42 0x45c2738da30dae 0x23c0898e4b176e))))) (q (q (q (q (w 0x9e00480f3004e 0xec0278033001a 0xee36d80338f6a 0xac4132837107b1) (w 0x197c5f084bd045a 0x3cc31a888f066a 0x1f0407887b88113 0x148404484e906b2)) (q (w 0x13c01d87bb001a 0x3fc518403b8066 0x9742b682a30302 0x1c8c26a86011b26) (w 0x16a40ed87490e52 0x394c17e830300f2 0x197c4988d1714f2 0x18d419a8743179a))) (q (q (w 0x340bd864d0a1a 0x1c67540918012 0x13a40488098800f 0x6040308bd88123) (w 0x5ec006864d0a12 0x4ac3dc800901fe 0x3cc4218797096e 0x342e6808906b2)) (q (w 0x1a044c4e90122 0xec00680890622 0x1e3de804f0066 0x2bda019c009010d) (w 0x2dc5178e2d080e 0xf440c8818b0552 0x13d403489a5022e 0x1acc5e6403b8012)))) (q (q (q (w 0x21e31a8c7f15f2 0xf440c48d230f81 0x21c03489a5022e 0x143401d852d09ea) (w 0xea044c009001a 0xd3c18780870a5a 0x143404480c5066a 0x22f404c403b801a)) (q (w 0x13c003803b0486 0xfe01f820e8077 0x1c02781a90075 0xee0048596800f) (w 0x2a2003c0070f79 0x2ab446840238046 0x12ac07184970de6 0x315429984ef0442))) (q (q (w 0x342027c635099a 0xe5465a80ab0032 0x100c22a826706de 0x6c03087f10fde) (w 0xc8c3da826d05fa 0x11cc27b83a1054a 0x193428680dd1106 0x1dfc004817b001a)) (q (w 0x4200cc0230f66 0x1dfc004862901ba 0x1ecc00287b10023 0x1c3d8401b800e) (w 0x125c393801e8047 0x12244278533092a 0x18d462a84ab099a 0x117417e82c701ba))))))) (q (q (q (q (q (q (w 0x33c703401f8012 0x7c3e086230dfe 0x13dc21c82c702fe 0x11e4004826b001a) (w 0x8c22580190f6a 0x6675f801b000e 0x3ea00dc0090089 0x1b1436880cd0002)) (q (w 0x2be408b86f9014a 0x1a44d284f518fe 0x4d4006801f8012 0x1c01180990036) (w 0x7c07040458032 0xdcc0248cb2803f 0x29a43dc8a731112 0x269408b80a5003e))) (q (q (w 0x1434022800900d2 0x8c00d8055001a 0x1e00480070032 0x143402a80290f71) (w 0x6400380230036 0x11ac003c7bd0012 0xd7c5f485248033 0x34326853b0646)) (q (w 0x643d9401b8012 0x3fc62b877c8033 0xd1c3c7801b0806 0x1e143da803d0f2a) (w 0x5ec27c8475001a 0x1c23880f70992 0x92c021401f8012 0x8e00482eb0592)))) (q (q (q (w 0x73412a896518ad 0x204401187ab0782 0xc006864d068e 0xcc007847109f2) (w 0x3dc264829902f6 0x6a014c009000e 0x3cc04e8029130e 0x13e400f82fd0032)) (q (w 0x1c07b84c902f6 0x8c3ce401f8012 0xa4c26687f1164e 0x100c62b879c8047) (w 0xa400d87f101fe 0x7c3f787eb0046 0x13e414c8471001e 0x5ec07b84c90066))) (q (q (w 0x1c0018019001a 0x1bc3c6401b8012 0x1c001801908ea 0xa4400d401f8036) (w 0x6600c801f01e6 0x36ba00dc14d01c5 0xe7c03c834f09ea 0x2ed441c85af0e42)) (q (w 0x7e31a8c551afa 0x1a00cc0190f61 0x11c00340239a16 0x7c3e040298012) (w 0x157423580290f66 0x1c00c82a10846 0xc3dc8009001a 0x1340034029800e))))) (q (q (q (q (w 0x2456f83ee807b 0x100c62b87970087 0x8c03487bb0486 0x64014803d001a) (w 0x15cc003400d800e 0x2410f4007801a 0x66004828a801b 0xa92011c0090545)) (q (w 0x2407f40298012 0x11600480d4807b 0x8aa023c00901c9 0x240b640498012) (w 0x156004826a809b 0x9b2030c0090519 0x2414a406f8012 0x22600482da810f))) (q (q (w 0x22ea048c00905d1 0x24175409b8012 0x28e00482f6813b 0x181a054c00905b1) (w 0x2417d40ab8012 0x2be0048314815b 0x18ea058c0090639 0x2413440b78012)) (q (w 0x30600483628173 0x1b5a061c0090631 0x2408d40c58012 0x326004837e818f) (w 0x542065c009071d 0x2412d40cd8012 0x34e00483ee819f 0x10da06ac0090829)))) (q (q (q (w 0x2421d40d78012 0x386004831a81b3 0x1192072c00905b9 0x2424040e78012) (w 0x1ee004807a81d7 0xe0a078c00916e9 0x2427b40f58012 0x3ee004844c81f3)) (q (w 0xb1a06ec00901b9 0x2415040fd8012 0x40600484ec81ff 0xb0a07bc00901ed) (w 0x2401241078012 0x43e0048148804b 0xb1208dc00902f1 0x240b941238012))) (q (q (w 0x4a6004845c824f 0x10ca095c0090e4d 0x24082412d8012 0x37e00480de820b) (w 0x8a004c0090221 0x1bc0f1411182ba 0x126024800e80df 0x1ec2097c3c10361)) (q (w 0xbbc35d404b8096 0x2a5c19c842b0a62 0x141402d80c3192a 0x227c5478a790f72) (w 0x3bc1a8834f03d2 0x1c3db83350b4e 0x31c02587b10336 0x5e3da8017000e)))))) (q (q (q (q (q (w 0xd4419b85851b5d 0x375c37481ff0166 0x12e31a883915f2 0x16e41c85850df9) (w 0x3a008c6690021 0x92059c0eb019a 0x4406387b70096 0x46c00c404b800e)) (q (w 0x12c00b40c3808e 0x40c03d40178f66 0x414061800f008a 0x11631480550246) (w 0xd200bc0170f69 0x2be402d4035810a 0x8dc01a80510fea 0x100c4658125047e))) (q (q (w 0x173433485f7018e 0x1ed43d98007002e 0x1140638010802f 0x1ecc00b87b5000e) (w 0x11c08d80288023 0x4200bc0eb001e 0x4dc008c7b308d6 0x1a1400840298f7e)) (q (w 0x1bc06440358052 0x1162aa8463025a 0xd4008804f0051 0x6940578016806b) (w 0x1e32025c123033e 0x133423a83351a96 0x34fc01a80110006 0xcb46a5404f8022)))) (q (q (q (w 0x14602a861d09ca 0x133440c87f51042 0x16e00380f70006 0x1dcc12a8e970fb1) (w 0x1fb42788b3d07e2 0x16c395861d120a 0x4407b84cd05e2 0x260c160405b800e)) (q (w 0x15430e804b13da 0x16c40e88270fe2 0x13c07b8003099a 0x12e00880350896) (w 0x315202dc9d909c9 0x2ac316824b0c86 0x193407b86090192 0x1be003803d05e2))) (q (q (w 0x35f407186f31559 0x31b431a84cd0fde 0x67c4ec82bc810b 0x2be26680c9010a) (w 0x1bc05780550109 0x1e8a037c0f70006 0x1e92042c007164e 0x18740428b2700b6)) (q (w 0x1334037810900aa 0x16e00880f70006 0x205440e80510fe1 0xc00884cd00b6) (w 0x13c025803501ee 0x2a9c37c4035800e 0x12e09d85530602 0x14cc25584f50391))))) (q (q (q (q (w 0xd400884cd0c6a 0x2ac0c240298052 0x26c0288784809f 0x11d43c5878d11b2) (w 0xc01a8011099a 0x42028c0070052 0x943fa405b8352 0x2d46d7804a80df)) (q (w 0x2d5c2ab813b0af2 0x26d40c2404b8f3a 0x28c042c0e10156 0x154086844b0cd2) (w 0x28e00380ff0c3a 0x6141a782fd0121 0x110c06580d5065a 0x12c051804701ea))) (q (q (w 0x834003869d01ae 0x44028805b00de 0x1fba023c029006a 0x1e92025c685003e) (w 0x7e2668b27003e 0x7c01e808501a5 0x12c02a861d01fe 0x112c3348051021a)) (q (w 0xa400180350022 0x1e4200fc007008e 0x233400f4029835a 0x4ac3f640118022) (w 0x61200fc0070f16 0x443da40359d56 0x18042138a368023 0x1adc05c816715aa)))) (q (q (q (w 0x12e0768290808f 0x1eda028c4690021 0x1443d9405b800e 0x14c11884d080a3) (w 0xb04074811706a2 0x189c0d382bd065a 0x42037c0550246 0x11cc008408588e2)) (q (w 0x14c453e40918efe 0x1b5419a854f0b36 0x3abc02d87b10147 0x2ae02884c300a2) (w 0x14c40ea85550271 0xcd466682b114fa 0x2be225802f01e6 0x16c02880f30145))) (q (q (w 0x14401280ae8147 0x9ec05c8600815f 0x21c466786f9084e 0x1414364873306ea) (w 0x2ac0378af90f72 0x14431a8dd70146 0x1ef404880af00b6 0x2ae261805080df)) (q (w 0xdd4667827b008d 0x18d402d85050d92 0x11e37e86f900a2 0x17c08c80b50075) (w 0x11c0258c090d62 0x11e0288ce70df2 0x12c358803b0bc5 0x12e67386f91812)))))))) (q (q (q (q (q (q (q (w 0x375c63f8af9008d 0x244051805b0c6a 0x612023c06f0156 0x54c06f802303fa) (w 0x185402fc007007a 0xd4011406f8182 0x13c00c4035800e 0x11c3de404f800e)) (q (w 0x45a008c01108e2 0x443dd40479d5e 0xaf409780b28023 0x3fc02a80030196) (w 0x1b7c02640918c3a 0x36a445f404d8d6a 0x144c02685fd0002 0x16ac667856b157a))) (q (q (w 0x28bc41a8303061e 0x1442b789fb1ab6 0x2ac0088bd10c6a 0xcd445b805b066a) (w 0x177a000c7b10022 0x145c41a834b0712 0x330428a8abd0bf6 0x2ac2b786351cee)) (q (w 0x222026c01100a2 0x356c17e804d02ba 0x48c02d856f13f6 0x13600080ab0022) (w 0x3f43be803d0045 0x1bb40df815d0112 0x31fc33f86f90096 0xd4c17e83110606)))) (q (q (q (w 0x1540268243075a 0x1440088001054e 0x604287bd0156 0x460008dcb137d) (w 0x130c011c0010131 0x8c3de404d8f7a 0x21c403c8b7080a3 0x36da03cc49701c6)) (q (w 0x100403c84ef0d8e 0x141458387df16c6 0x146c0b889da80f3 0x1e403583f30806) (w 0x164000850516b6 0x1ec402d8051009a 0x4013803680d7 0x1ac3d8800106b2))) (q (q (w 0x1ae201bc051009a 0x13607a800f016e 0x374455856100f5 0x48c02a80c30efe) (w 0x94028c0370002 0xd0413e406b806e 0x1e6311812300aa 0x132042c0010f81)) (q (w 0x261c056404d8c46 0x69416082bd01d2 0x188c03c80c9009a 0x30c035864d010a) (w 0x48c02a852d0a16 0xde0038051006e 0x224c09382b90111 0x69416082bd0082))))) (q (q (q (q (w 0x15406180c9009a 0x13603c86230246 0x9e000802700ad 0x33c0d1814102d5) (w 0x5c007809d023a 0x114029807500e2 0x37408385550b6e 0x3a415940178c3e)) (q (w 0x23d424e81210ec2 0x3646ef807702aa 0x15bc09e840304ce 0x1c08387b70f76) (w 0x1efc01b87b9002e 0x214011802101ba 0x5e3bf8d990f2e 0x1efc00b808f00b1))) (q (q (w 0x116a00bc0230042 0x1a8c2628c5f012a 0x3672022c0f30aaa 0x1d7c37c84030b6a) (w 0x9c1978169104e 0x8840ce82e109ce 0x9e00080f31162 0x10a43a08d930749)) (q (w 0x139c0628169014e 0x15bc07988b11ce2 0x1c3db87bb0002 0x1ee402280270f7e) (w 0x8c04280370042 0x11440a4027802e 0xe2c0788813002a 0xabc2fe85ff0d5a)))) (q (q (q (w 0x24c5438ce10dca 0x45c17084e7017a 0xdc07980270226 0x1c00b80850046) (w 0x9da00bc7bd0f62 0x9e24c849f0442 0x4285804d1045 0x10407a4045800e)) (q (w 0x49c00680190572 0x379460e80851126 0x15401b8045034e 0x3600080170246) (w 0x6a00bc77f08ea 0x8d43dc40198ec2 0x11ac3d980031d5e 0x3400b80850f7e))) (q (q (w 0x2ed4159851a8037 0x2d6c23587ff01e6 0xc40a881d0a0a 0x3201bc0070002) (w 0x242a020c7b308d6 0x23cc0ca8b070032 0xacc282836f16b6 0x5c00d80f3176a)) (q (w 0xdc001805b0f72 0x3407b8085068e 0x1ec400b801b0082 0x21200bc00d0ae6) (w 0x34001850b009a 0x2c5a006c007002e 0x6dc52d8119003a 0xcb41a88e2d0376)))))) (q (q (q (q (q (w 0x13d402a81891bea 0x3406380ed01d2 0x12443b24017800e 0x1f7c00b803b0022) (w 0x31c3db80ed19ce 0x31a008c007001a 0x52c22040178352 0x39c3228367005a)) (q (w 0x37428783a70b8a 0x2340f14019800e 0x10441f0809f0106 0x6e12684170032) (w 0x1cc0368033001d 0x1714073400f823e 0x27c1b384110a1e 0xd0c52882290102))) (q (q (w 0x93400784170036 0x3e00380dd0202 0x641f584111165 0x191c25f81850882) (w 0x48400d808703be 0x66003800d01ba 0x1cc0368049009d 0x122a00dc00d023e)) (q (w 0x17c0c282f30016 0x184043841d006a 0x3406e81210032 0x43c0c2400b800e) (w 0x3c00d800b0216 0x37410b8e290ede 0x19c3bf87970f72 0x843df808f000a)))) (q (q (q (w 0x1c00687b5051e 0x2e04287b10002 0x3e006800700dd 0x25a005c00b0395) (w 0x8c4112876f1c52 0x4740158353057a 0x32422284bb1126 0x5740fd807b009e)) (q (w 0x15407c80fd0252 0x3401e81350c46 0x660fa87bf0efe 0x1e5a00dc6930161) (w 0x4a400d87bf011e 0x1ed400c877f01fa 0xa42005c0850016 0x66002800d04f2))) (q (q (w 0x1c0348047018d 0x3200dc7b5001a 0x2a00bc007002e 0xda4578401b8036) (w 0xbbc0c487b90a06 0x31401d80111ada 0x31c67380250f6e 0x1a408b80a50c46)) (q (w 0x23c003800d134a 0x6c04287b5004a 0x3afc005c7bb0016 0x93446f81c28023) (w 0x6ac0f184130462 0x191c2628d370312 0x380c34583a70c16 0x1a6c02a85b70142))))) (q (q (q (q (w 0x3200dc00d0bce 0x6436d8f2b0352 0x6600580850022 0x943dc82f50f6d) (w 0x760038001054e 0x38b41a882330095 0x9419684f51682 0x8c00e852d0036)) (q (w 0x2141538011021a 0x3be4006800b0032 0x1efa005c7bb0016 0x1406380130012) (w 0x460068007021a 0x44032803f0071 0x452008c001001a 0x443f5802f0012))) (q (q (w 0x46000800d000a 0x406380090539 0x192009c007001a 0x40068007018e) (w 0xeb419288068033 0xd4417182a70012 0x3400c89a30486 0xc2004c0070002)) (q (w 0x1e543fb882d08da 0x343da800b0b9a 0x2fc40b40198002 0xc200dc001000e) (w 0x1efc66a800d000a 0x4543f9401d8b9a 0x3200ec001003a 0x9c27940219912)))) (q (q (q (w 0x4dc00e40238806 0x1efc00587b50032 0x7600082728033 0x26c3c580210f19) (w 0x11ac44c8475048e 0xc31581b5003a 0x2c2e687bf0032 0x20b200cc00d000e)) (q (w 0x4e00088110026 0x7600980110f79 0x3400380c701b5 0x202401187a48043) (w 0x1fba011c00d070e 0x8c3f580279abe 0xc010875b01ca 0x340058019003a))) (q (q (w 0x268c17e81288033 0x64005800d0efe 0x6a00cc019004a 0x1ed4201824311ea) (w 0xfdc068401d801a 0x18c6b7853d0c9e 0x1fb402e857500fe 0xbb411d88f50bbe)) (q (w 0x3400584030486 0x1ed400c801d000e 0x23d400f401d8016 0x3400584030486) (w 0x643da801d054e 0x90c47a878a803b 0x1e24003800d0806 0x2c00c801d08ea))))))) (q (q (q (q (w 0x1ef40048010803b 0x7400580190026 0x31c00b80268013 0x36a008c007001a) (w 0x443f58809070e 0x2b2008c00d0006 0x10c0488679087a 0x187407f80a90d4a)) (q (w 0x142c0da801100aa 0x7403480090006 0x90c2e680190c9a 0xe003800d0016) (w 0xa003c4b7001d 0x62c00a40099d7e 0x3ec0e187ab031e 0x1a4121882f0fee))) (q (q (w 0x4006810d05be 0x14045807c801f 0x11a440040058002 0x1600780050023) (w 0x14225808b0f7d 0xefc73186ee800b 0x5840c8818b1bbe 0x90c08a81c50386)) (q (w 0x34000856f00d2 0x6002801b0022 0x34274803f0f61 0x2c00480050002) (w 0xa43c340018006 0x11a445180b101fa 0x1a002c7bf0d2a 0xc443b6877d02ae)))) (q (q (w 0xd4c239824505fa 0x1e42003c00d0486 0x21400280070256 0x3400080030016) (w 0x2ec17e8110800b 0x1a44d28353038a 0x1402a8243001a 0x6006800b0002)) (w 0x84710005 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h36 h44 h52 h53 h58 h59 h64 h79 h96 h106 h108 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4130,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1110 85),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z284,Z1305,(R u37 Z2284 37),Z3253⟩,⟨Z548,(R u32 Z1503 32),Z2485,Z3545⟩,⟨Z929,Z1811,(R Z2776 u53 53),Z3922⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4152,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1159 85),(R Z2062 u100 100),(R u121 Z3037 121)⟩,⟨Z405,(R Z1338 u122 122),Z2345,Z3307⟩,⟨Z612,Z1543,Z2586,Z3661⟩,⟨Z968,(R u101 Z1889 101),Z2806,Z3952⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1199 32),(R u108 (R u106 Z2154 106) 108),(R u121 Z3137 121)⟩,⟨Z465,Z1391,(R u106 Z2374 106),Z3357⟩,⟨Z707,Z1597,Z2636,Z3753⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2842,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1242 57),(R u108 Z2205 108),(R Z3206 u122 122)⟩,⟨(R u106 Z503 106),(R Z1446 u96 96),Z2420,Z3489⟩,⟨Z896,(R u106 Z1756 106),Z2688,Z3823⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),Z2886,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),Z2031,(R u121 Z2938 121)⟩,⟨(R Z298 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3260⟩,⟨(R Z560 u79 79),(R u32 Z1512 32),(R u121 Z2516 121),Z3557⟩,⟨Z936,(R u36 Z1819 36),Z2791,Z3931⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨(R u1 Z420 1),Z1358,(R Z2354 u42 42),(R Z3316 u96 96)⟩,⟨Z650,(R Z1547 u96 96),(R Z2592 u122 122),Z3668⟩,⟨Z972,Z1905,Z2814,Z3959⟩⟩,⟨⟨(R u65 Z127 65),Z1205,(R (R u106 Z2168 106) u122 122),(R u121 Z3150 121)⟩,⟨Z476,Z1423,Z2385,Z3418⟩,⟨Z718,(R (R Z1604 u79 79) u96 96),Z2643,Z3757⟩,⟨Z1030,(R u37 Z1959 37),(R Z2855 u117 117),Z4025⟩⟩,⟨⟨(R u36 Z161 36),(R Z1256 u17 17),(R u108 (R u106 Z2250 106) 108),Z3211⟩,⟨Z512,(R u21 Z1458 21),Z2435,Z3498⟩,⟨Z901,Z1765,(R Z2698 u100 100),Z3866⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),Z2906,Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R u21 Z1141 21),Z2047,(R u121 Z2942 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1319,(R u101 Z2322 101),Z3291⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u32 Z1516 32),Z2560,Z3632⟩,⟨Z945,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2795,Z3937⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R u121 (R u106 Z2100 106) 121),(R Z3100 u122 122)⟩,⟨(R u65 Z437 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2365,Z3321⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1557 32),Z2613,Z3706⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),(R Z2829 u53 53),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1221,Z2185,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z491,Z1430,Z2394,Z3425⟩,⟨Z722,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2674,Z3810⟩,⟨Z1039,(R u37 Z1970 37),Z2863,Z4031⟩⟩,⟨⟨Z175,(R u121 Z1274 121),(R u108 (R u106 Z2261 106) 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,(R u85 Z1482 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3505⟩,⟨(R Z908 u17 17),(R u36 Z1774 36),Z2765,Z3900⟩,⟨(R u21 Z1083 21),Z2011,Z2910,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1154 u151 151),Z2057,(R u121 Z3026 121)⟩,⟨Z401,Z1328,Z2333,Z3296⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1525,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3642⟩,⟨(R Z957 u17 17),(R u37 Z1873 37),Z2799,Z3943⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1193 32),(R u108 (R u106 Z2144 106) 108),(R u57 Z3112 57)⟩,⟨Z455,Z1384,Z2370,Z3326⟩,⟨Z690,Z1566,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3746⟩,⟨Z992,(R u101 Z1932 101),Z2838,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1230 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3192⟩,⟨(R u106 Z498 106),Z1440,(R Z2408 u15 15),Z3445⟩,⟨(R (R Z824 u79 79) u96 96),(R u36 Z1725 36),Z2680,Z3817⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4040⟩⟩,⟨⟨(R Z189 u100 100),Z1288,(R u108 (R Z2274 u100 100) 108),Z3241⟩,⟨(R Z533 u15 15),(R u85 Z1493 85),(R u108 Z2474 108),Z3521⟩,⟨Z923,(R Z1791 u33 33),Z2769,Z3914⟩,⟨(R u85 Z1106 85),Z2020,(R u57 Z2925 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4131,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R u36 Z2028 36),(R u121 Z2935 121)⟩,⟨Z287,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3257⟩,⟨Z554,(R u32 Z1504 32),Z2488,Z3546⟩,⟨(R Z930 u81 81),(R (R Z1813 u97 97) u100 100),(R Z2777 u53 53),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),(R Z2063 u100 100),(R u121 Z3038 121)⟩,⟨Z406,(R Z1339 u122 122),Z2349,(R Z3312 u96 96)⟩,⟨(R (R Z639 u5 5) u15 15),Z1544,(R Z2588 u122 122),Z3663⟩,⟨Z969,(R u101 Z1891 101),Z2811,Z3953⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1200 32),(R u108 (R u106 Z2156 106) 108),(R u121 Z3138 121)⟩,⟨Z470,Z1392,Z2379,Z3412⟩,⟨Z709,(R (R Z1600 u79 79) u96 96),Z2639,Z3754⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2849,Z4017⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1245 57),Z2211,(R Z3207 u122 122)⟩,⟨(R u106 Z504 106),(R u21 Z1449 21),Z2425,Z3491⟩,⟨Z897,Z1757,Z2691,Z3824⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),Z2887,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4137,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),Z2035,(R u121 Z2939 121)⟩,⟨Z333,Z1315,(R u101 Z2311 101),Z3261⟩,⟨(R Z564 u79 79),(R u32 Z1513 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3602⟩,⟨Z941,(R u36 Z1822 36),Z2792,Z3932⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4165,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R (R Z2086 u33 33) u42 42),Z3052⟩,⟨(R u1 Z421 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2355 u42 42),Z3317⟩,⟨Z651,(R Z1550 u96 96),(R Z2593 u122 122),Z3670⟩,⟨Z980,(R u37 Z1906 37),Z2815,Z3960⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2170,(R Z3155 u117 117)⟩,⟨(R Z481 u42 42),Z1424,Z2387,Z3420⟩,⟨Z719,(R u32 Z1608 32),Z2644,Z3769⟩,⟨Z1036,(R u37 Z1960 37),(R Z2856 u117 117),Z4026⟩⟩,⟨⟨Z162,(R u121 Z1265 121),(R u108 (R u106 Z2252 106) 108),Z3226⟩,⟨Z515,(R u85 Z1475 85),Z2437,Z3500⟩,⟨Z903,(R u36 Z1770 36),(R Z2699 u100 100),Z3868⟩,⟨(R u21 Z1079 21),(R u101 Z1999 101),Z2907,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4141,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1142 21),Z2051,(R u121 Z2943 121)⟩,⟨Z388,Z1320,Z2325,Z3292⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1518,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3635⟩,⟨Z946,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2796,Z3938⟩⟩,⟨⟨Z88,(R u32 Z1187 32),(R u121 Z2102 121),Z3105⟩,⟨(R u65 Z440 65),Z1372,(R u106 Z2366 106),Z3322⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1558 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3742⟩,⟨(R Z988 u81 81),(R u37 Z1911 37),(R Z2830 u53 53),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z141,Z1224,Z2188,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z492 106),Z1434,Z2399,Z3427⟩,⟨Z723,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2675,Z3813⟩,⟨Z1040,(R u37 Z1971 37),Z2869,Z4032⟩⟩,⟨⟨Z178,(R u121 Z1277 121),(R u108 (R u106 Z2262 106) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z522,(R u85 Z1487 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3506⟩,⟨Z920,(R u36 Z1775 36),Z2766,Z3902⟩,⟨(R u21 Z1085 21),(R u36 Z2016 36),Z2911,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R Z2058 u100 100),(R u121 Z3027 121)⟩,⟨Z402,Z1331,Z2339,Z3298⟩,⟨(R u108 Z598 108),Z1532,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩,⟨(R Z959 u17 17),(R u37 Z1875 37),(R Z2802 u117 117),Z3944⟩⟩,⟨⟨(R u1 Z102 1),Z1195,(R u108 (R u106 Z2145 106) 108),(R u57 Z3117 57)⟩,⟨Z459,Z1388,Z2371,Z3327⟩,⟨Z691,Z1571,Z2626,Z3747⟩,⟨Z995,(R u101 Z1934 101),Z2839,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z152,(R Z1232 u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3193⟩,⟨Z499,(R Z1441 u96 96),Z2411,Z3447⟩,⟨(R (R Z826 u79 79) u96 96),(R u36 Z1728 36),Z2682,Z3818⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),(R (R Z2882 u52 52) u184 184),Z4041⟩⟩,⟨⟨(R Z191 u100 100),Z1293,Z2276,Z3246⟩,⟨(R Z538 u15 15),Z1496,Z2476,Z3522⟩,⟨Z924,Z1808,Z2770,Z3917⟩,⟨(R u85 Z1107 85),(R u36 Z2022 36),(R u57 Z2926 57),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),(R u36 Z2029 36),(R u121 Z2936 121)⟩,⟨Z288,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3258⟩,⟨Z558,Z1507,(R u57 Z2490 57),Z3547⟩,⟨(R Z932 u81 81),(R (R Z1814 u97 97) u100 100),(R Z2778 u53 53),Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4162,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),Z2064,(R u121 Z3039 121)⟩,⟨(R u1 Z408 1),(R Z1340 u122 122),(R Z2351 u42 42),(R Z3314 u96 96)⟩,⟨(R (R Z642 u5 5) u15 15),Z1545,(R Z2589 u122 122),Z3665⟩,⟨Z970,(R u101 Z1895 101),Z2812,Z3954⟩⟩,⟨⟨(R u65 Z118 65),Z1201,(R u108 (R u106 Z2158 106) 108),(R u121 Z3143 121)⟩,⟨Z471,Z1393,Z2382,Z3415⟩,⟨Z711,(R (R Z1602 u79 79) u96 96),Z2641,Z3755⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1957,Z2850,Z4018⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1248 57),Z2214,(R Z3209 u122 122)⟩,⟨(R u106 Z505 106),(R u21 Z1452 21),(R Z2430 u79 79),Z3495⟩,⟨Z898,(R u106 Z1758 106),(R Z2696 u100 100),Z3825⟩,⟨Z1076,(R u101 Z1996 101),Z2889,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z2045,(R u121 Z2940 121)⟩,⟨Z336,Z1316,(R u101 Z2316 101),Z3262⟩,⟨Z565,(R u32 Z1514 32),Z2541,Z3610⟩,⟨Z943,(R u36 Z1825 36),Z2793,Z3933⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4166,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2093 106) 121),(R u108 Z3084 108)⟩,⟨(R Z429 u137 137),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3318⟩,⟨(R (R Z665 u69 69) u79 79),Z1553,Z2594,Z3689⟩,⟨Z982,(R u37 Z1907 37),Z2823,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1218,Z2181,Z3158⟩,⟨(R Z484 u42 42),Z1428,Z2388,Z3422⟩,⟨Z720,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2645,Z3773⟩,⟨Z1037,(R u37 Z1961 37),Z2859,Z4027⟩⟩,⟨⟨Z172,(R u121 Z1268 121),(R u108 (R u106 Z2253 106) 108),Z3231⟩,⟨Z516,(R u85 Z1478 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3501⟩,⟨(R Z904 u17 17),(R u36 Z1771 36),Z2753,Z3895⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),Z2908,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4144,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),Z2052,(R u121 Z2944 121)⟩,⟨Z393,Z1325,Z2329,Z3293⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1519,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3639⟩,⟨Z954,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2797,Z3939⟩⟩,⟨⟨(R u1 Z90 1),Z1189,(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨(R u65 Z441 65),Z1373,(R u106 Z2367 106),Z3323⟩,⟨Z671,(R u32 Z1560 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3743⟩,⟨Z989,(R u37 Z1913 37),(R Z2832 u53 53),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z149,Z1227,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z495 106),Z1435,(R Z2404 u15 15),Z3428⟩,⟨Z814,Z1712,Z2677,Z3814⟩,⟨Z1041,(R u37 Z1972 37),Z2875,Z4033⟩⟩,⟨⟨Z181,(R u121 Z1280 121),(R u108 (R u106 Z2265 106) 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,(R u85 Z1488 85),(R u108 Z2468 108),Z3517⟩,⟨Z921,Z1782,Z2767,Z3910⟩,⟨(R u85 Z1103 85),(R u36 Z2017 36),(R u57 Z2923 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),(R Z2059 u100 100),(R u121 Z3029 121)⟩,⟨Z403,(R Z1336 u122 122),Z2343,Z3301⟩,⟨(R u108 Z600 108),Z1533,Z2580,Z3649⟩,⟨(R Z962 u17 17),(R u37 Z1879 37),(R Z2803 u117 117),Z3945⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1196 32),(R u108 (R u106 Z2147 106) 108),(R u57 Z3118 57)⟩,⟨Z460,Z1389,(R u106 Z2372 106),Z3328⟩,⟨(R (R Z692 u16 16) u142 142),(R Z1579 u15 15),Z2627,Z3749⟩,⟨Z1001,(R u101 Z1937 101),Z2840,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u36 Z154 36),Z1235,(R u108 Z2201 108),Z3199⟩,⟨(R u106 Z501 106),(R Z1443 u96 96),Z2414,Z3449⟩,⟨Z883,(R (R Z1737 u33 33) u42 42),Z2684,Z3820⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4042⟩⟩,⟨⟨(R Z192 u100 100),Z1294,(R u37 Z2278 37),Z3251⟩,⟨Z541,Z1500,(R u108 Z2479 108),Z3524⟩,⟨Z925,Z1809,Z2771,Z3918⟩,⟨(R u85 Z1108 85),(R u36 Z2023 36),(R u57 Z2927 57),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4133,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1129,(R u36 Z2030 36),(R u121 Z2937 121)⟩,⟨Z293,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3259⟩,⟨(R Z559 u79 79),(R u32 Z1511 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3551⟩,⟨(R Z934 u81 81),(R (R Z1815 u97 97) u100 100),Z2790,Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4163,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨(R u1 Z414 1),Z1341,(R Z2352 u42 42),(R Z3315 u96 96)⟩,⟨(R (R Z644 u5 5) u15 15),Z1546,(R Z2591 u122 122),Z3666⟩,⟨Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813,Z3957⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1202 32),(R u106 Z2161 106),(R u121 Z3144 121)⟩,⟨Z473,Z1422,Z2383,Z3417⟩,⟨Z714,(R (R Z1603 u79 79) u96 96),Z2642,Z3756⟩,⟨Z1020,Z1958,Z2851,Z4024⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1251 57),Z2222,(R Z3210 u122 122)⟩,⟨Z506,(R u21 Z1456 21),(R Z2434 u79 79),Z3496⟩,⟨Z899,(R (R Z1761 u97 97) u100 100),(R Z2697 u100 100),Z3854⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),Z2896,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4139,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1140 21),Z2046,(R u121 Z2941 121)⟩,⟨(R (R Z350 u69 69) u79 79),Z1317,(R u101 Z2317 101),Z3263⟩,⟨Z567,(R u32 Z1515 32),Z2551,Z3613⟩,⟨Z944,(R u36 Z1831 36),Z2794,Z3936⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4167,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R u121 (R u106 Z2096 106) 121),(R u108 Z3097 108)⟩,⟨(R u65 Z434 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2362 106),Z3319⟩,⟨(R (R Z666 u69 69) u79 79),(R u32 Z1554 32),Z2610,Z3703⟩,⟨(R Z983 u81 81),(R u37 Z1908 37),Z2824,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1220,Z2183,Z3178⟩,⟨Z488,Z1429,Z2390,Z3424⟩,⟨Z721,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2646,Z3774⟩,⟨Z1038,(R u37 Z1969 37),Z2862,Z4030⟩⟩,⟨⟨Z173,(R u121 Z1271 121),(R u108 Z2255 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,(R u85 Z1481 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3503⟩,⟨(R Z906 u17 17),(R u36 Z1773 36),Z2764,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1081 21),Z2009,Z2909,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4145,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2053,(R (R u121 Z2945 121) u122 122)⟩,⟨Z400,Z1326,Z2332,Z3295⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1520,(R (R Z2564 u52 52) u178 178),Z3641⟩,⟨Z956,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2798,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1191 32),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨(R u65 Z443 65),Z1375,(R u106 Z2368 106),Z3325⟩,⟨Z688,(R u32 Z1562 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3745⟩,⟨Z990,(R Z1931 u166 166),Z2837,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1229 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z497,Z1436,(R Z2406 u15 15),Z3430⟩,⟨Z818,(R u36 Z1724 36),Z2678,Z3816⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4034⟩⟩,⟨⟨Z184,(R Z1282 u81 81),(R u108 Z2268 108),Z3240⟩,⟨Z532,(R u85 Z1490 85),(R u108 Z2472 108),Z3519⟩,⟨Z922,Z1785,Z2768,Z3911⟩,⟨(R u85 Z1104 85),Z2019,(R u57 Z2924 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1158 85),(R Z2060 u100 100),(R u121 Z3036 121)⟩,⟨Z404,(R Z1337 u122 122),Z2344,Z3304⟩,⟨(R u108 Z611 108),Z1536,Z2583,Z3651⟩,⟨Z967,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117),Z3951⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1197 32),(R u106 Z2152 106),(R u121 Z3132 121)⟩,⟨Z462,Z1390,(R u106 Z2373 106),Z3352⟩,⟨Z700,Z1592,Z2630,Z3752⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2841,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z155,(R u57 Z1239 57),(R u108 Z2204 108),(R Z3205 u122 122)⟩,⟨Z502,(R Z1445 u96 96),Z2416,Z3488⟩,⟨Z894,(R u106 Z1755 106),Z2686,Z3821⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4043⟩⟩,⟨⟨(R Z193 u100 100),Z1296,(R u37 Z2281 37),Z3252⟩,⟨Z546,(R u32 Z1501 32),(R u108 Z2480 108),Z3525⟩,⟨Z927,Z1810,Z2773,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1109 85),Z2025,(R u57 Z2928 57),Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
