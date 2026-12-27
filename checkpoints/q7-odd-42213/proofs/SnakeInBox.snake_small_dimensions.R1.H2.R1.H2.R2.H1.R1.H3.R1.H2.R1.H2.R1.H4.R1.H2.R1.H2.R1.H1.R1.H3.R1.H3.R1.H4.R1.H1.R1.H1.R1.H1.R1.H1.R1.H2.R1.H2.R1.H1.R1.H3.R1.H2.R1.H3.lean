import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2739531 : Store4 := (node (node (node (node (node (lf 57349) (lf 131953275027628) (lf 14832853147) (lf 1153060609606779068)) (node (lf 112711552868493) (lf 11658900734477227950124) (lf 1153045214430625952) (lf 3227943)) (node (lf 18143619768341) (lf 44535120453641) (lf 13429788193594314162220) (lf 1179664)) (node (lf 3288653861) (lf 62127843418185) (lf 1007667) (lf 136354877866086))) (node (node (lf 9463472261) (lf 32988906012708) (lf 139103322218701) (lf 9445881521099734106334)) (node (lf 1204243) (lf 2089151) (lf 130307497435301) (lf 3350935)) (node (lf 14698111123) (lf 181425459019852) (lf 62129856897103) (lf 131951596797976)) (node (lf 3288703013) (lf 132505178579145) (lf 17114800375) (lf 3288703013))) (node (node (lf 4764917767) (lf 12416508055) (lf 15101321435) (lf 1157564759124410608)) (node (lf 1243006692703223812) (lf 13758963909) (lf 127008828350631) (lf 3293515)) (node (lf 6509830161) (lf 15906480325) (lf 140203773452463) (lf 125356405981236)) (node (lf 15906218125) (lf 1728659) (lf 2056315) (lf 15906218125))) (node (node (lf 40133852209157) (lf 12685107355) (lf 53332689952801) (lf 3227913)) (node (lf 10268893331) (lf 56630687883271) (lf 136905372803273) (lf 3318163)) (node (lf 10773348927599370608644) (lf 14027448519) (lf 132507192107241) (lf 126458199326806)) (node (lf 16040583343) (lf 47834259308566) (lf 68726792364093) (lf 16040583343)))) (node (node (node (lf 1106053) (lf 3959857203) (lf 16846119067) (lf 69826438225983)) (node (lf 11745239183) (lf 138551150198964) (lf 15504023779) (lf 3195179)) (node (lf 17593863946260) (lf 43985364615176) (lf 132507057823917) (lf 125353990062096)) (node (lf 3221536804) (lf 62127843385361) (lf 67076786634802) (lf 138554572243056))) (node (node (lf 10000375941) (lf 103916265447589) (lf 53332690034775) (lf 9445881518900173848766)) (node (lf 5570224147) (lf 4228259873) (lf 1062975421309026468) (lf 3260741)) (node (lf 14966841505) (lf 14631420108) (lf 69826438291535) (lf 1474612)) (node (lf 7315234853) (lf 132505178579089) (lf 17114783975) (lf 7315234853))) (node (node (lf 13355786375) (lf 1107986675349635222) (lf 15101321423) (lf 1157563659344281824)) (node (lf 12147925139) (lf 125907571875973) (lf 9076843046387410583718) (lf 3260753)) (node (lf 15100813457) (lf 15906480269) (lf 1144046262788145326) (lf 138550545711156)) (node (lf 4228259887) (lf 14161584277) (lf 8523833435) (lf 4228259887))) (node (node (lf 4899086345) (lf 16845889723) (lf 53332622835744) (lf 3326229)) (node (lf 14429659287) (lf 113812943986823) (lf 1117024664621465800) (lf 3260781)) (node (lf 98967590576260) (lf 14966972615) (lf 132507057856721) (lf 125359358771296)) (node (lf 401455) (lf 999917328870719638) (lf 68726725247036) (lf 401455)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 68725987057741) (lf 69826371108926)) (node (lf 13892968591) (lf 8523341883) (lf 59930162274341) (lf 3326251)) (node (lf 101715631349909) (lf 936859236700815496) (lf 139104127590605) (lf 139647641436176)) (node (lf 385069) (lf 101553901350691461298487312) (lf 2023603) (lf 139654889193596))) (node (node (lf 13221666949) (lf 846777897163571364) (lf 69825498701903) (lf 141304359002337)) (node (lf 14161191059) (lf 4161142816) (lf 60480052543558) (lf 3211591)) (node (lf 999903581619568790) (lf 7315529805) (lf 13503584176538181550126) (lf 1867876)) (node (lf 12685025453) (lf 132506252353681) (lf 2023655) (lf 12685025453))) (node (node (lf 13355901063) (lf 16711622837) (lf 17114587355) (lf 3227907)) (node (lf 12147925125) (lf 1026932878649892996) (lf 136904835916005) (lf 3178845)) (node (lf 3557138469) (lf 6376005711) (lf 62129856946225) (lf 125357748158536)) (node (lf 7449600047) (lf 14094467220) (lf 16980598971) (lf 7449600047))) (node (node (lf 110510650499207) (lf 1548349) (lf 141302345490593) (lf 3293463)) (node (lf 1237139) (lf 127008023109831) (lf 62129722662989) (lf 3244399)) (node (lf 6912598055) (lf 14966972559) (lf 9445818464107210014928) (lf 138553498501216)) (node (lf 7583703085) (lf 9076798001593970114710) (lf 139105067180253) (lf 7583703085)))) (node (node (node (lf 2483200005) (lf 1482805) (lf 139103322218715) (lf 141304358887647)) (node (lf 7674638247921714299016) (lf 17114325179) (lf 59380406452260) (lf 3277117)) (node (lf 828746454143238280) (lf 1044949476249731208) (lf 1080994217999302828) (lf 117657945423896)) (node (lf 1532077) (lf 132506252353743) (lf 1859795) (lf 1532077))) (node (node (lf 1543577607) (lf 846777897163456660) (lf 12913288357932669026382) (lf 141304224751857)) (node (lf 7748434236364146507923) (lf 55530236715013) (lf 128108608643271) (lf 3162443)) (node (lf 1318945) (lf 14027432133) (lf 140203907735759) (lf 2064508)) (node (lf 11611185293) (lf 5839151123) (lf 1153058410315186360) (lf 11611185293))) (node (node (lf 1677795335) (lf 4228358203) (lf 17114587343) (lf 3318163)) (node (lf 47830433718279) (lf 56630687899719) (lf 136904835915977) (lf 3342685)) (node (lf 6778429477) (lf 5302181903) (lf 62129789829168) (lf 138551887888456)) (node (lf 12819226791) (lf 47834326425623) (lf 1144052860663316666) (lf 12819226791))) (node (node (lf 110511187370117) (lf 4094074925) (lf 1013431976714698912) (lf 3326241)) (node (lf 14429642887) (lf 963883583378350214) (lf 62129722466349) (lf 3252619)) (node (lf 15503581351) (lf 53331750412361) (lf 9445818464106941382832) (lf 136354743648356)) (node (lf 7583703057) (lf 8255152219) (lf 141304224522429) (lf 7583703057))))) (node (node (node (node (lf 155653) (lf 131953275027600) (lf 16846151899) (lf 1139548160517701820)) (node (lf 112159850864772) (lf 139100906021045) (lf 1859683) (lf 3309863)) (node (lf 13745439023113) (lf 43985364631620) (lf 13429788191944442740780) (lf 98965710602256)) (node (lf 2617548809) (lf 62128917192781) (lf 811091) (lf 138553901154406))) (node (node (lf 10000343173) (lf 32988906012692) (lf 16980353229) (lf 9445881521099734106302)) (node (lf 1543675923) (lf 17114325167) (lf 1062977070778040516) (lf 3178821)) (node (lf 119859250946194) (lf 1695949) (lf 62129856897071) (lf 136349643374616)) (node (lf 4094042157) (lf 114912724066449) (lf 16712130791) (lf 4094042157))) (node (node (lf 4765048839) (lf 855785096216887446) (lf 140202833862871) (lf 1157564759124410592)) (node (lf 1243022085866012676) (lf 125907840344261) (lf 131407143297191) (lf 3342667)) (node (lf 1297089471455625232) (lf 13758931085) (lf 131407143362735) (lf 126455917625396)) (node (lf 8707709976289488437388) (lf 14698602707) (lf 8523849851) (lf 8707709976289488437388))) (node (node (lf 4899020805) (lf 16845873339) (lf 53332555735073) (lf 3178773)) (node (lf 118207768879251) (lf 12027736546106405347334) (lf 1117024664621465828) (lf 3342691)) (node (lf 125906229502117) (lf 14966989007) (lf 141303419363565) (lf 131955757547606)) (node (lf 16040452239) (lf 51682885550102) (lf 68727664902236) (lf 16040452239)))) (node (node (node (lf 1204357) (lf 3557187603) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 13892722831) (lf 138551150198956) (lf 15436906723) (lf 3244331)) (node (lf 13745371906056) (lf 114912455614601) (lf 139104396091597) (lf 131951059927056)) (node (lf 2550431752) (lf 62128917192721) (lf 2056439) (lf 139654083887216))) (node (node (lf 11074117765) (lf 103916265447573) (lf 69825498701915) (lf 9408965512754617893054)) (node (lf 10134659219) (lf 4094042145) (lf 1062977070777794724) (lf 3293509)) (node (lf 14966513807) (lf 1679437) (lf 69826438291503) (lf 1638472)) (node (lf 4094009357) (lf 132506252353737) (lf 17114783959) (lf 4094009357))) (node (node (lf 11208351879) (lf 1107989974287171734) (lf 17114603743) (lf 3162371)) (node (lf 99516071190661) (lf 15369609413) (lf 9076870068535266164902) (lf 3293521)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 1144045712428351662) (lf 139650057355316)) (node (lf 7449485359) (lf 14832672917) (lf 8523833403) (lf 7449485359))) (node (node (lf 4899151881) (lf 12550824091) (lf 53332488618016) (lf 3211543)) (node (lf 10268893319) (lf 127008023060679) (lf 1117024664621449416) (lf 3309933)) (node (lf 125355869642884) (lf 16040714439) (lf 132507057856689) (lf 126458870415456)) (node (lf 7583703087) (lf 1108007568553951382) (lf 141304224768237) (lf 7583703087)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 1567305453124927564) (lf 141304358985967)) (node (lf 44532435656713) (lf 8523341871) (lf 59380406698052) (lf 3227955)) (node (lf 6789122479188201341064) (lf 8560226109437932765320) (lf 139104127590573) (lf 1245208)) (node (lf 483373) (lf 123709085573321) (lf 2056419) (lf 483373))) (node (node (lf 13221798021) (lf 846777897163571348) (lf 69825364451415) (lf 141304358969585)) (node (lf 12013723795) (lf 4026925088) (lf 60480052543526) (lf 3227975)) (node (lf 999903581619568782) (lf 6241755205) (lf 140203907735783) (lf 1884262)) (node (lf 11879686285) (lf 8855446076609906966672) (lf 2023639) (lf 11879686285))) (node (node (lf 13356032135) (lf 16711622809) (lf 140202699579599) (lf 3252619)) (node (lf 810731505810817156) (lf 1630279) (lf 128108608659657) (lf 3244381)) (node (lf 3020201989) (lf 7449747535) (lf 62129856716849) (lf 126457259802696)) (node (lf 11879702695) (lf 120960373522580) (lf 17114816731) (lf 11879702695))) (node (node (lf 110511187370119) (lf 4094124085) (lf 141302345474257) (lf 3326231)) (node (lf 14429642899) (lf 118211393151111) (lf 62129722662957) (lf 3285391)) (node (lf 6912532487) (lf 16040714383) (lf 9445818464107210014896) (lf 139653010145376)) (node (lf 7583703085) (lf 1794139) (lf 139105067180221) (lf 7583703085)))) (node (node (node (lf 4630683653) (lf 33538661834789) (lf 16980353243) (lf 141304358887615)) (node (lf 7674638256168252850316) (lf 17114325179) (lf 130307766132933) (lf 3309885)) (node (lf 828750302635278472) (lf 647245) (lf 1135039063399170220) (lf 123155503644696)) (node (lf 1532079) (lf 123709085573265) (lf 1859763) (lf 1532079))) (node (node (lf 2617319431) (lf 12416606375) (lf 12913288357382577635406) (lf 141304224751841)) (node (lf 1220629) (lf 1459221259950293061) (lf 131407277777095) (lf 3195211)) (node (lf 2214797329) (lf 14832771277) (lf 140203907735727) (lf 2080894)) (node (lf 15906218149) (lf 1522266157846519826) (lf 140754200477880) (lf 15906218149))) (node (node (lf 40133852209159) (lf 4228341811) (lf 9371954918371161194702) (lf 3326211)) (node (lf 1252013892092182534) (lf 47833655336967) (lf 136905372803301) (lf 3162463)) (node (lf 6778298373) (lf 7449862223) (lf 508967238280806448) (lf 139651399532616)) (node (lf 11745419407) (lf 52232641372183) (lf 2072701) (lf 11745419407))) (node (node (lf 110511187435657) (lf 8389107765) (lf 1153045214564941984) (lf 3326245)) (node (lf 1761431) (lf 1035941177416278150) (lf 68726792429645) (lf 3187075)) (node (lf 127005338427527) (lf 62127843434569) (lf 9445818463007429755056) (lf 138553766936676)) (node (lf 7583703057) (lf 6376087579) (lf 139104127525053) (lf 7583703057))))) (node (node (node (node (lf 155655) (lf 131953275011216) (lf 14967070875) (lf 1153060608667254972)) (node (lf 112161729912964) (lf 139100905971885) (lf 6913040483) (lf 3326247)) (node (lf 18143619768329) (lf 40136872591368) (lf 139104396091621) (lf 109960827043856)) (node (lf 3288653833) (lf 62128917192777) (lf 811059) (lf 139653412798566))) (node (node (lf 11074084997) (lf 29140413874196) (lf 1135030266232520908) (lf 9445881521099733975230)) (node (lf 3422724115) (lf 4228358193) (lf 1062977070778040484) (lf 3195205)) (node (lf 10805764239) (lf 1794253) (lf 69826572574799) (lf 138548666662936)) (node (lf 7315267629) (lf 132506252353741) (lf 16712130775) (lf 7315267629))) (node (node (lf 10134560903) (lf 1107989974287270054) (lf 15101321431) (lf 1157564759124345056)) (node (lf 99516071190675) (lf 15369576645) (lf 9076870068535266394310) (lf 3178833)) (node (lf 10805780625) (lf 15906611405) (lf 140203773255855) (lf 131953475846196)) (node (lf 1433647) (lf 14430134419) (lf 8389615707) (lf 1433647))) (node (node (lf 1677860873) (lf 12819325107) (lf 53332622934096) (lf 3227925)) (node (lf 10268893319) (lf 118211393167559) (lf 1080992019110461640) (lf 3178861)) (node (lf 125905692565637) (lf 16040730831) (lf 141303419363537) (lf 138552827412566)) (node (lf 8781505959783715618958) (lf 122609976631495) (lf 68727664902204) (lf 8781505959783715618958)))) (node (node (node (lf 1204359) (lf 1378133375302656018) (lf 1810525) (lf 69827176546366)) (node (lf 11745222791) (lf 138551150149804) (lf 1876069) (lf 3260715)) (node (lf 17593863946248) (lf 128106595131529) (lf 139104396091565) (lf 136349106503696)) (node (lf 3221536776) (lf 101553310987325458780586000) (lf 2023651) (lf 138555109113976))) (node (node (lf 13221601413) (lf 101716973625493) (lf 53332690001999) (lf 141304359002361)) (node (lf 10403094675) (lf 4161241136) (lf 1892455) (lf 3342661)) (node (lf 855771900466610318) (lf 5436448837) (lf 13503521126143398363182) (lf 1753174)) (node (lf 7315365933) (lf 123709085524113) (lf 2089207) (lf 7315365933))) (node (node (lf 13355835527) (lf 1107989973884518550) (lf 140202699612375) (lf 3187075)) (node (lf 10268876933) (lf 13758931077) (lf 9076870067985174806694) (lf 3342673)) (node (lf 123156108083344) (lf 1695823) (lf 1974385) (lf 117661166649416)) (node (lf 4228243495) (lf 14765670596) (lf 17114833147) (lf 4228243495))) (node (node (lf 79791760533807327459983364) (lf 16845856923) (lf 141302345490653) (lf 3227927)) (node (lf 118207768879239) (lf 118210990497927) (lf 1941613) (lf 3342701)) (node (lf 125356406513796) (lf 13893165199) (lf 141303419347153) (lf 131956428636256)) (node (lf 7583703087) (lf 1108003719927611542) (lf 141304224768221) (lf 7583703087)))) (node (node (node (lf 2483101701) (lf 1532083) (lf 1567320846287716428) (lf 141304358985951)) (node (lf 114910844559503) (lf 1432213954964701230) (lf 59380406698020) (lf 3309875)) (node (lf 720660063086346376) (lf 1044945627757707400) (lf 130307497500845) (lf 98966247473176)) (node (lf 163831125229612) (lf 132505178595529) (lf 2056403) (lf 163831125229612))) (node (node (lf 7231862348606289805445) (lf 828761849185206420) (lf 69825364418639) (lf 141304358969569)) (node (lf 14161207443) (lf 1613893) (lf 56631426072614) (lf 3293511)) (node (lf 999903581619536014) (lf 7315497029) (lf 132507192058063) (lf 1966192)) (node (lf 15906250925) (lf 1728595) (lf 2039929) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 136901614280857) (lf 14967038159) (lf 3260675)) (node (lf 1237015) (lf 47834058006599) (lf 136905372803303) (lf 3277149)) (node (lf 6778363941) (lf 6375989319) (lf 62129722499121) (lf 131954818023496)) (node (lf 12819243183) (lf 14765555860) (lf 17114816699) (lf 12819243183))) (node (node (lf 84122371432581) (lf 8389107771) (lf 141302345474209) (lf 3195163)) (node (lf 14429642899) (lf 127007486173319) (lf 68727060930637) (lf 3309935)) (node (lf 1324114368627269638) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 126459138850916)) (node (lf 401425) (lf 6376104027) (lf 141304224653533) (lf 401425)))) (node (node (node (lf 4630814725) (lf 29140480991253) (lf 15101305037) (lf 140204578824415)) (node (lf 7674638256168252850312) (lf 1564847) (lf 130307766132901) (lf 3211583)) (node (lf 828750302635262088) (lf 745549) (lf 1957999) (lf 125354526933016)) (node (lf 12483674284) (lf 132505178595473) (lf 1728691) (lf 12483674284))) (node (node (lf 4764803079) (lf 12819308711) (lf 123710025195735) (lf 141304224686305)) (node (lf 29138736029715) (lf 1459208065542299652) (lf 131407277777063) (lf 3244363)) (node (lf 53328528744465) (lf 15906513101) (lf 132507191861423) (lf 109963242962996)) (node (lf 12684992653) (lf 1761491) (lf 136905708339384) (lf 12684992653))) (node (node (lf 4899020807) (lf 4501284810151336230938) (lf 1843297) (lf 3350935)) (node (lf 1252047976952643590) (lf 56629748359175) (lf 132506789388489) (lf 3211615)) (node (lf 55528894341157) (lf 7449731087) (lf 62129789599792) (lf 123159664394326)) (node (lf 16040452263) (lf 51682885648454) (lf 68727732019293) (lf 16040452263))) (node (node (lf 684626317392527492) (lf 8389107757) (lf 9445746397716005126304) (lf 3162407)) (node (lf 14429642887) (lf 1035945575865442438) (lf 68726792429613) (lf 3219847)) (node (lf 15503515783) (lf 62128917192783) (lf 1007715) (lf 139653278580836)) (node (lf 132503030849681) (lf 14967087323) (lf 1153060609606910172) (lf 132503030849681))))) (node (node (node (node (lf 141838207991812) (lf 1466419) (lf 14698569883) (lf 2089087)) (node (lf 9731956871) (lf 103916332548268) (lf 194620404039779) (lf 3162411)) (node (lf 18143619751945) (lf 43985364631560) (lf 132507057823949) (lf 117657408552976)) (node (lf 3288637449) (lf 53331750363153) (lf 679987) (lf 136355548954736))) (node (node (lf 13221568645) (lf 32988905898004) (lf 1826911) (lf 9445881521099197104318)) (node (lf 3422740499) (lf 4228358177) (lf 1044961022799544484) (lf 3227973)) (node (lf 14966595735) (lf 1794255) (lf 69826572574767) (lf 139648178307096)) (node (lf 4094009381) (lf 123709085556881) (lf 2040055) (lf 4094009381))) (node (node (lf 11208302727) (lf 1107989974287270038) (lf 140202833862863) (lf 1157564758855909600)) (node (lf 10268876947) (lf 13490495621) (lf 9076870068535266394278) (lf 3211601)) (node (lf 15100813465) (lf 14832738445) (lf 1080995317645164718) (lf 136351522422836)) (node (lf 3288719399) (lf 14832787605) (lf 8389615675) (lf 3288719399))) (node (node (lf 40133852274697) (lf 12819325083) (lf 53332622934048) (lf 3277077)) (node (lf 1253527) (lf 127007486189767) (lf 1117020816129425608) (lf 3195245)) (node (lf 125906229436549) (lf 14027448463) (lf 141303419347177) (lf 139652339056726)) (node (lf 1450033) (lf 1108007568553951430) (lf 68727664771132) (lf 1450033)))) (node (node (node (lf 9798992004) (lf 1482931) (lf 68725987057755) (lf 69827176415294)) (node (lf 13892706439) (lf 1564735) (lf 59930162520101) (lf 3309867)) (node (lf 17593863929864) (lf 1044949476249747652) (lf 132507057627309) (lf 138548129792016)) (node (lf 3221520392) (lf 101553901283135817486237712) (lf 2023635) (lf 139654620758136))) (node (node (lf 11074183301) (lf 103915996881045) (lf 69825498701911) (lf 141304359002353)) (node (lf 12013707411) (lf 4161241120) (lf 61029808136231) (lf 3162439)) (node (lf 999887088542466190) (lf 6241787981) (lf 13503584177088541343790) (lf 1835104)) (node (lf 11879686309) (lf 132505178546321) (lf 16577781975) (lf 11879686309))) (node (node (lf 11208417415) (lf 12416622745) (lf 14967070935) (lf 3195139)) (node (lf 12147957909) (lf 15369543813) (lf 132506789404901) (lf 3162451)) (node (lf 1351717) (lf 5436465223) (lf 62129856946257) (lf 123158724870216)) (node (lf 7449468967) (lf 14765670548) (lf 16980599003) (lf 7449468967))) (node (node (lf 84122371432583) (lf 9224227824150620029082) (lf 141302345490641) (lf 3277079)) (node (lf 14429659287) (lf 127007083520135) (lf 68727060930661) (lf 3211631)) (node (lf 1368103) (lf 16040845519) (lf 141303419117745) (lf 136354475212896)) (node (lf 401453) (lf 1108007568553853078) (lf 141304224768189) (lf 401453)))) (node (node (node (lf 4630585349) (lf 1466515) (lf 15101305051) (lf 141304358985919)) (node (lf 7674566190327676371080) (lf 1564859) (lf 55531914428452) (lf 3178813)) (node (lf 828750302635278484) (lf 1044949476249747592) (lf 1135039063399366860) (lf 109961363914776)) (node (lf 1433773) (lf 114912858284177) (lf 2056371) (lf 1433773))) (node (node (lf 1105927) (lf 846776247694688404) (lf 12913153249393756520526) (lf 141304358904033)) (node (lf 14161240211) (lf 55530505183301) (lf 60480052314150) (lf 3342663)) (node (lf 999903581216882830) (lf 7315628109) (lf 132507192058031) (lf 2031736)) (node (lf 12684992677) (lf 6107619411) (lf 140754200477928) (lf 12684992677))) (node (node (lf 1122313) (lf 136351858458776) (lf 17114587351) (lf 3293443)) (node (lf 47830433718291) (lf 56630151028807) (lf 132506789404873) (lf 3293533)) (node (lf 3557072901) (lf 7449731143) (lf 62129789829200) (lf 136352864600136)) (node (lf 16040468655) (lf 1761367) (lf 16846119099) (lf 16040468655))) (node (node (lf 110510650499205) (lf 68723570860085) (lf 1153045214564942032) (lf 3293473)) (node (lf 1237127) (lf 127008023044231) (lf 68727060930605) (lf 3342703)) (node (lf 11745419399) (lf 1712209) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 925745) (lf 6241869907) (lf 141304224653501) (lf 925745)))) (node (node (node (lf 2508919334607006007301) (lf 33538661720085) (lf 16980386013) (lf 140204578824383)) (node (lf 7674638256168252833928) (lf 17114325167) (lf 128108474179749) (lf 3326271)) (node (lf 155037179535378) (lf 745551) (lf 69826572574823) (lf 126454038577176)) (node (lf 1417261) (lf 123709085556937) (lf 1126035161941164210) (lf 1417261))) (node (node (lf 2617434119) (lf 12819308695) (lf 140202833862875) (lf 141303956250849)) (node (lf 29138736029701) (lf 1459221259950268420) (lf 128108608413863) (lf 3260747)) (node (lf 6509830169) (lf 14832738501) (lf 140203773452495) (lf 123157382692916)) (node (lf 15906349229) (lf 1794259) (lf 140754200363192) (lf 15906349229))) (node (node (lf 1677795333) (lf 12819341499) (lf 53332690051153) (lf 3178761)) (node (lf 10268893331) (lf 56630687948871) (lf 136904835899593) (lf 3293535)) (node (lf 55528894275589) (lf 4058707078566841466894) (lf 62129655382064) (lf 125358687682646)) (node (lf 12819226767) (lf 51682885648406) (lf 68727731888189) (lf 12819226767))) (node (node (lf 900803497552822404) (lf 68723570810925) (lf 1153045214564843680) (lf 3211559)) (node (lf 1253401) (lf 1646665) (lf 13429734148748914294828) (lf 83572547584016)) (node (lf 126455515504774) (lf 53331750395977) (lf 1007699) (lf 131956831289446)) (node (lf 132503030833297) (lf 16846135515) (lf 1153060609606910140) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf723c9c2d907b9 0x92a3cac2df085a 0x91a121c2430b22 0x170c307424b841e) (w 0x1e662bf860e8f2f 0x1e6e2d5845307cd 0x131a3cec2d907c5 0x18323cfc5910b36)) (q (w 0x165431047a18a3e 0xc416847a38b1e 0x17f41e683cf0a0a 0xca23d2c3bf0b9e) (w 0xf7a3d3c4490882 0x16541e747a98b0e 0x17342fe47ab8bfa 0x1ebe2d583ea8f5b))) (q (q (w 0x16bc17d47b181d2 0x3a3d9c3e907d6 0xfba06fc0df01ca 0xf421f4c3e90b1e) (w 0x48a1f7c0d1058e 0x12c23dac217042a 0x33c1e747b7890a 0x1eee37e86ba8f73)) (q (w 0x1802374c6f30dd1 0x51c08a47bd8b9a 0x173414286008f7f 0x18b42db47c18c62) (w 0xef422b87ae8f87 0x16b415082468f8b 0x1f2617583ec8f8f 0x182a3e5c44507d5)))) (q (q (q (w 0x1f3e1ee87cd8afe 0x17fa3e8c2c10799 0x18c43de47d38b9a 0x1b7437e86748f7b) (w 0x19ae33580da8ceb 0x1ca23eac4e10b7d 0x164411947d7819e 0x1f6e16083d48fb3)) (q (w 0x180a3eec3ab0901 0x1d1a3efc40d09da 0x141430247e1819e 0x196632c86708fc7) (w 0x1d12338c0cf0e95 0x1b8436047e5819e 0x1f9e0ca83210d1e 0x16ea3f4c5a50b75))) (q (q (w 0x84c11947eb8b4e 0x32400747ed8192 0xd641ae87ce8fdf 0x65432e869086b3) (w 0x1a461de83ce86bb 0x125a3e7c5ad048d 0x115c3d847f18b0a 0x19b637c866c8f63)) (q (w 0x19ce06d865d0ce5 0xfb23f9c1af0339 0x16c426547f585da 0xa6614c819c8fef) (w 0x183a3fcc4ed0c09 0x167412447fb8b92 0x1a3c0ca47fd8b1e 0x1ffe2d085ba8d1f))))) (q (q (q (q (w 0x11fa400c41f0f79 0x1842401c1470896 0xcfc19448058a3e 0x1d32404c3fd100f) (w 0x89a405c2f105ce 0x3443f7480d82b2 0x204603d8114901f 0x79c409c1390565)) (q (w 0x205e20685e6902b 0xf3a40cc3bd07d5 0x1762404c3d11012 0x206e0cd84030c2a) (w 0x1c5240ec5c30bcd 0x88240fc25304a2 0x17b41e7482182b2 0xb1425348238b3e))) (q (q (w 0x209e05d8226904b 0x16f2414c5810bcd 0x161c111482b84a2 0x20be21783dc905b) (w 0x3a418c38508d1 0xfac01888338156 0xffc20183cd079e 0x1eec3774835877a)) (q (w 0x20e629688378642 0x188241dc14108d1 0x1a437f483d8b9a 0x1a2c37c8650907f) (w 0x6ec28d4841800e 0x672421c4a3094e 0x5640c44845850a 0x2126276855e908f)))) (q (q (q (w 0x8cc422c2831089 0x213627685e49097 0x4da427c27b0bc9 0xb3c42148518246) (w 0x2156277855e90a7 0x8d242bc57d0929 0x7dc2af4859841e 0x217628884a290b7)) (q (w 0x196a42fc159092d 0x84c05c465b8cba 0xa5c0db819c8cbb 0x83c12582350466) (w 0x218e10a819c90c3 0x11aa432c5cf0b3d 0x6d42b84867870a 0x12fc2db48698af2))) (q (q (w 0x17540ce486b8b46 0x21be13d82b290db 0x7dc0c64871827e 0xc1a43ac06b10e7) (w 0xc1a43bc06b070a 0x13dc2f2487980d6 0x21f62d185b690f7 0x11a243fc1f710dd)) (q (w 0x194400348818716 0xddc2bc46518ca6 0x220e032810c8ca7 0x1bda442c06b0609) (w 0xcd42f1488786ba 0x222e035872a9113 0x218e0bc8863048d 0x167a446c20f0461)))))) (q (q (q (q (q (w 0x674431821504d2 0x21040ca488f82f2 0x224612888589083 0x652449c38708d5) (w 0x15f4249468b8d16 0x225e09c810e912b 0x1df235ec6bd0641 0x1e2244cc77b0c5a)) (q (w 0x1e2a44dc62d0c66 0x226e44d87910c72 0x8ca44ec1f7108d 0x6dc119489f805e) (w 0x9ac13281369143 0x2232132c5d10b3e 0x94412548a384a2 0x229e2c0860e914b))) (q (q (w 0x192e326864b000d 0x18aa326c0d507c5 0x188a454c5d308a2 0x21d43ad48ab8b9a) (w 0x14b41488886915b 0x22be305860f03a2 0x1eca458c0bf021d 0x1cb417582f1077a)) (q (w 0x14c2d185bd0482 0x21d43a647b3897e 0x2b409148758ec6 0xed409b82651046) (w 0xdb419382d3105e 0x9961eb82f906d2 0x17b41e682b51109 0x21d41f2872b0b3e)))) (q (q (q (w 0x5bc16982650f66 0x21ac31c84c100a6 0x8ec11e82410e26 0x99625f85a30b7a) (w 0x173c2f687d10651 0x1cb441783b50b3e 0x8ec13282eb05ce 0x12fc2d182d30b7a)) (q (w 0x18b439d886b0982 0x168c415426590d6 0x4fc23343e5897e 0x208e107884a8f67) (w 0x432425c2cf094d 0x98c145487580d6 0xa8431548b3837e 0x22de0ac818a916b))) (q (q (w 0xaca45cc28f055d 0x20a411148bb83f6 0x22fe2178464917b 0x20ba326c2d30c99) (w 0x10bc23348c18b0e 0x231610382469187 0x20ea463c38708d1 0x7dc159483b870e)) (q (w 0x232e13287389193 0x2ec466c06b021d 0x16f412083eb1012 0xbac17883bd0e56) (w 0x1c4c09f84bf0b46 0x1854201845a9013 0x205c1e6445b86d2 0x18562e085950582))))) (q (q (q (q (w 0x2ec162880d0e61 0xca41ff83cf079a 0x9ec02982f90c2a 0x2b409b46158b2a) (w 0x14c1e78031001e 0x205e13d8816919f 0x8f440b88cf0799 0x16542d185bd0482)) (q (w 0xdb422e845b0b82 0x12fc46588090c2a 0x117445a864488b7 0x79c42685748c2b) (w 0x170c09f827b0566 0x117413286450e76 0x12fc261871306c2 0x1ac45b48179196))) (q (q (w 0x18cc22d8614909b 0x99426185a3102e 0x85c2cf426586d2 0x99439446158782) (w 0xa6c315426587ca 0x996132886a902f 0x14c132880905f1 0x20261f2872884cb)) (q (w 0x1cd2467c5810445 0x234e15988d183ee 0xed4417873b0c66 0xb4c22d872d0b3e) (w 0x4fc11d82eb0982 0x16f42db827b0e26 0x202425f85a304ca 0x1d404b42659196)))) (q (q (q (w 0x202612985bc88b7 0x99613284bf0b46 0x167a465c0ad025d 0x1792135c26d04d6) (w 0xaca136c4f704fe 0x3541f048d583ea 0xc843dd86dc91af 0x205a46cc43b0f77)) (q (w 0x9542de48178baa 0x23760db828a91b7 0xa2614481990519 0x632146c2510b71) (w 0x22b43c548df80d6 0x14540b448ad82de 0xc6425184a7004a 0x210a470c39f0586))) (q (q (w 0x1df445688e1058a 0x130425f816f113a 0x18ec10c863f0f16 0x130643582650ee6) (w 0x168c26088090e4d 0xad41ea44c1897e 0x13041f2874a915b 0x1306276855887cb)) (q (w 0xf94470c6350e5d 0xf421f2c26510d6 0x39c123486b877a 0x161424a48e384a6) (w 0x12c2473c22511cb 0x182a474c3e10b06 0x122426448eb8a3e 0x672476c5a309a2))))))) (q (q (q (q (q (q (w 0x227c45148ef8a82 0xef41f6489f841e 0x15dc25e857a91e3 0x23d61df812291e7) (w 0x23de03580650e09 0x12ca47cc44b0c49 0x1bf435248fb890a 0x8c247ec6c70d4b)) (q (w 0x23fe0cc821102d6 0x240602880530491 0x1f9a481c36b0a91 0x12d2482c5290a56) (w 0x122426349078b06 0x242e26c85bc9213 0x91c486c1d902fd 0x48a487c59d0ffa))) (q (q (w 0x240448649118802 0x3bc1f68249048e 0x244e28f88fa921b 0x120248ac0cf0469) (w 0x24662108917873e 0x11fa48dc5c30c15 0x13bc2f2491d8732 0xfb425f8248923f)) (q (w 0x5bc06a82489243 0x46c01181169247 0x249e20683d4924b 0x24a62d184d10b79) (w 0x8d4119825f11b9 0x24ae067823291bb 0x24b603483890611 0x1812497c1790489)))) (q (q (q (w 0xad424b4931883e 0x24d628285fe9267 0x13223f9c1d50fe5 0x33c1e849378092) (w 0x24ee28f891a9273 0x1a49ec59b0469 0x170c2f1465b8cb6 0x133c2d784c8927f)) (q (w 0x1a418449418912 0x25160be82489287 0xa624a3c2d9096d 0x66c1454299853e) (w 0x252e0b382349293 0x188c4a6c1dd0489 0x253e2d685cd053e 0x83c12581d90491))) (q (q (w 0x162c2e8819d03b3 0x254e28f855c92a3 0x92a4aac5b1125d 0x228411a49578b62) (w 0x5bc14782429143 0x256e28f855892b3 0x1c2e0fb81f50e15 0x157a4aec4750239)) (q (w 0x121425a495f8712 0x8024b1c2d912c3 0x7644304965835e 0xdd6045837490c3) (w 0x253e107894f1089 0xf444b3c2c502d5 0x13c1224969846a 0x25b620f83ce92d7))))) (q (q (q (q (w 0x25be28382c30945 0x17f24b8c0e7022d 0x170c30649738936 0x189429d886c92eb) (w 0x39c3e349778c52 0x164c2544979841e 0x18924bec5fd12f7 0xa6e436819d0536)) (q (w 0x189e313858b0c51 0x18a601581b902d5 0x16da452c5a71149 0x169c146497f8b4a) (w 0x26062d285bc851b 0x25e22f9c5f31165 0x94444f48b3849e 0x238e2d388e2913f))) (q (q (w 0x218a485c5a31215 0x163c48748638b62 0xd6621a8358921f 0x1a447c5b1111d) (w 0x193c00346578cae 0x1e32a80068c9f 0x65232ac6870329 0x1a340ca46878d12)) (q (w 0x1a26349820c832b 0xc82106c6950419 0x1aec190468d8d72 0x1a5635f83208d27) (w 0xc8235cc6c10641 0x1b3c1dd43218d86 0x121e37184868777 0x1aba33ec6fb0cf9)))) (q (q (q (w 0x1bec36d46af8df6 0x195637d86548d77 0xeea346c6fb0d19 0x1bf437343bb8df6) (w 0x193e37e864e8d7f 0x1a4a343c6fd0d0d 0x1be433046938dfa 0x199637c86648cc3)) (q (w 0x1a9a340c6f90d01 0x1be435946a78df2 0x1a2637c86888d67 0x1b22354c6f30d51) (w 0x1bcc00346c18de6 0x6563798194800f 0x19da34ac6f30d29 0x1b8435546778dc2))) (q (q (w 0x1ad637086b48d57 0x1b5a361c6e10d95 0x1b8436f46c98dc2 0x195e37086568d97) (w 0x1a7a35cc6e10d71 0x1a8433d469f8d42 0x1a1635086848cf7 0x19e2334c6a10cd1)) (q (w 0x218c12146798d42 0x1b3e19287a48d43 0x243236bc58b1069 0x56447346db8b66) (w 0x1b8627684a88dbf 0x882371c1590931 0x3a373c1590fe2 0xf54379c3c1058e)))))) (q (q (q (q (q (w 0x1ce237cc41f079e 0x82442046fb84f6 0x88c0ab86fd8416 0xb1418c47a5844e) (w 0x5aa41ac3ab09ba 0x218e11a88a1004a 0x882473c0e1001d 0x16c426448e591ca)) (q (w 0x14640df8600921b 0xf541a0859512f3 0x260e20f87ab079e 0x261639e82d90e85) (w 0xee44c3c2db0ca1 0x1d0a4c4c3df07c6 0xac24c5c7450a3e 0x9ec394498d83f6))) (q (q (w 0x25e64bc85fc931f 0x2646223839908ed 0x21fa4c9c2b507a5 0x16044104995827e) (w 0x14743064997923e 0x26662c985c1099a 0xaca433c13f10cd 0xbc118499b84e2)) (q (w 0x23fe47f8211133b 0x1a340ad86a30579 0x178a4cfc4950926 0xc224d0c4950afa) (w 0xe0c23549a3870a 0x269e0dd8518934b 0x21060b881731081 0x15624d4c5cd0c49)))) (q (q (q (w 0x26b627689ab8a3a 0x23fe10888ff0465 0xc823fdc42b0ff5 0x180a4d7c37d0706) (w 0x16541f649b18b2e 0x11ac3ef855e9367 0x1a1c34e82948fbf 0x26de003866e936b)) (q (w 0x1bd429849b981ba 0x1ae437585029377 0x26fe0ba8188937b 0x11ac2af840d0ff1) (w 0x270e28e855c9383 0x18024e2c057031d 0x65434c49c78ba2 0x1c33349c98502))) (q (q (w 0x272e1a18084800f 0x124c24a815b0579 0x5bc4898732939b 0x3ec1f6824d05d6) (w 0x1cc439585b3041e 0xcc16849cf877a 0xac414789ce93a3 0x191c4e083850e76)) (q (w 0x270609f854d08ba 0xfaa4e7c1ad1391 0x16ac1de845701f6 0x270639689c113a7) (w 0xca44eac2e90621 0x27661a2860093af 0xf3a4edc4230fa1 0x113c19449dd81a2))))) (q (q (q (q (w 0x147c25849df88aa 0x157a4f1c48513c3 0xc244f2c18f0922 0x266a4f3c06b070a) (w 0x42a4cdc9c1027e 0x147c2ab49c18186 0x266e0fb899a93d3 0x247a4f5c4ef0925)) (q (w 0xd6c23449ed8b86 0x27be4d783210aba 0x267e2be85c5133d 0xaf23fac0f90fe9) (w 0x27c60c7849900be 0x14c41ae82590f2d 0x27cc0e882b093e7 0x273424289f102aa))) (q (q (w 0x1a3434986a30dde 0x103c231845f13de 0xe0c4cf891f0bc6 0x279c2af855906fa) (w 0x171c2f3499f89de 0x1ce44cf8730939b 0x18aa4cdc99b03ee 0x5c4259499f9356)) (q (w 0x3e400749e78a46 0x72c30640f381e6 0x2ec08741c98392 0x27ce107823693df) (w 0x164086803f0315 0x1a34372850093eb 0x12624fcc1a513ef 0x1a3436249fb8036)))) (q (q (q (w 0xf9a4ffc38f13fb 0x1402500c5af05d6 0x196c3564a03834a 0x2062502c01b057a) (w 0x61c08680d50b66 0x282615089a8940f 0x282e2d980fb1031 0x6c0874a0d884e)) (q (w 0x28462d58818941f 0x284e09f8a0d08cd 0x126406e82b9136d 0x43408780a313ea) (w 0x1a2434549b780d6 0x14b43064a1584b6 0x28662428588942f 0x273250dc1a30bd1))) (q (q (w 0x406e4a1d84ea 0x22542f14a1f8186 0xe3a510c4fb065a 0x123c2c448fd91fa) (w 0x1e00380c29447 0x28443c285af1031 0x289e0a789f2944b 0x23ea514c0410969)) (q (w 0x1252515c1cb038e 0xd6c2584a2d890a 0x17c5074a2f86aa 0x28a601f8a28941f) (w 0x124a518c32d0579 0x56c4fd4a33890a 0xc7c18e838e93f7 0xccc19b8498863b)))))))) (q (q (q (q (q (q (q (w 0x1a5436a8414946b 0x16cc07d824c946f 0x28ee19b89f89473 0x281e213813f140d) (w 0x1a4c14886ef142d 0x1254516857d0fce 0x28ec5038a17946a 0x284c4cd83f50862)) (q (w 0x1bb2503c1ef03d2 0x28fe5018a3d86ba 0xa440ca86670185 0x28c4f98271055e) (w 0x56c086810f0176 0x7a410c814f030e 0x1fea0cac13f03de 0x28ee51f8a3b0522))) (q (q (w 0x1254516857d115d 0x28fc24a4a3b9476 0x184430582910afa 0x6541978a3b06a6) (w 0x284c4cd8a0708d2 0x6560f781e9027e 0x281e14885cb0c1d 0x105246cc3f511b1)) (q (w 0x1b4e15e86a70da6 0x284c05d840d0d21 0x28ee09f8187021e 0xad451fc3bd07a5) (w 0x28d446c4a41910a 0xaf4501849891b3 0xe3c36386a50d7e 0x236651a88d908d2)))) (q (q (q (w 0x290e086805f00d6 0x280c37586c90829 0xc7c3698499148b 0x434035805f1486) (w 0x28b40ba46d3946a 0x193c376867f1406 0x62c08780a30cb6 0xbac1d783129487)) (q (w 0x1d6c3c2871109ae 0x9c41574a478f16 0xad422b8a469493 0x28d45058a450932) (w 0x2834234834f12c2 0x1ac0c288d9063e 0x28d44fa8a4300ae 0x4fc0fa81e90da6))) (q (q (w 0x1b9433e8174830b 0x126424b8a03090a 0x61402f8a0f0316 0x266c51d89f5146a) (w 0x7a409f81951426 0x65627685fc830b 0x5d4341865901b9 0x182a369c497090a)) (q (w 0x2366218846906a6 0x280e27e81a30bc9 0x28c061868d0cc5 0x61c0ad810d021e) (w 0x283614882ae9417 0x282c50b87e70bc2 0x104410c813f11b2 0x170c50181c9081e))))) (q (q (q (q (w 0x17762ee8a229407 0x177244ac8950bc9 0x9d4157889504b6 0x290420882bd0caa) (w 0x199c02083bb0d52 0x28c06180070cc6 0x7a4086810f0176 0x6840c3815b027e)) (q (w 0x30e206840f0432 0x3a1ddc0a3000d 0x178424c46678066 0x1a8c14a82bd055e) (w 0x195634386550d3a 0x190c1bb88f30499 0x16cc107878b0f0a 0x2894213845708d2))) (q (q (w 0xabc14785db08ba 0x17942768a1904ea 0x29c32a82750b8e 0x10444cd89b90152) (w 0x2a606a813f13ea 0x17c50786d30315 0x233405440038006 0x27d410c80030776)) (q (w 0x2ec3484003827e 0x4fc20680030212 0x280c0f381e903de 0x266c50981850186) (w 0x640c540038e62 0x30e0d28a1a8153 0x1a1c34e88d90529 0xac412c81858fce)))) (q (q (q (w 0x1f1439d46438566 0xac406a86430526 0x73451381888c87 0x190c08480bb030a) (w 0x9f4158825904e2 0x104420785df0566 0x9644e441858566 0x1ab22efc2b10566)) (q (w 0x28b44f881750d0a 0x62451a89f5136e 0xacc2ef8155035a 0x56c02f818e8bbf) (w 0x195615a83cc8c87 0x1aa61fa831d08d1 0xc6c197843b08d1 0x1b0436486a9082a))) (q (q (w 0x1a5c34c869b0d76 0x274c3c5469b8502 0x1ac032869a8d53 0x64414981cd031a) (w 0xacc15882590432 0x266c10c81850bbe 0xfc1dd41858006 0x177e0c6810d021e)) (q (w 0x289a34dc14f031d 0x1b4e087818f0176 0x183a0c2c13f0309 0x1bc42964895851e) (w 0x26de0ff857691e7 0x35408480bb13e5 0x6240a7873b1422 0x9f43438293039a)))))) (q (q (q (q (q (w 0xacc1588a1d04e2 0x1b1c0018467084e 0x119c1a88a21071e 0x1944cd818508d6) (w 0x1a2c33680dc93e3 0xfc1588a1d039a 0x43408780a3031a 0x27c24fac18f02aa)) (q (w 0x61400189f500d6 0x28c419688fc93e3 0x12640e689ce91fb 0x27224e7c2590312) (w 0x1b0418e843b0526 0xa0434b86990d76 0x9641a889cf02aa 0x10ee3408174863b))) (q (q (w 0x1b4c03288fd0639 0x86415982b104e2 0x11ac23383510c86 0x27c40c280031336) (w 0x61403585de830b 0xe00186430432 0x10920c2c5cb0c19 0x26da18ec3d1067e)) (q (w 0x4fc00145df8a3a 0x1bac27f40038e62 0x1bdc29646998d72 0x1b0613a8a0c8d77) (w 0x1b4e0f481ef0d1d 0x23f629b8179098d 0xc22001c0030e59 0x26de15a899b80d6)))) (q (q (q (w 0x84c06488a112d1 0x16cc3fa496987de 0x27c650387e6939f 0xca24fac5950799) (w 0x1bd42964a038846 0x283619885e29417 0x182a500c3bd1401 0x49404c4a0f8a3a)) (q (w 0xb4c1f44a11813e 0x94426a89809427 0x1764131889e942f 0x3f407a86d7001e) (w 0x18e431983eb0b3e 0x83c2d287e9077a 0x285e50b848b04a2 0x100c2ec826311fd))) (q (q (w 0x18cc26a848b0b3e 0x1fa41de89810c72 0x83c1288a170b4a 0xf4419f82d091ff) (w 0x285e00580c9079e 0x17fa50cc3270849 0x23fc0014a1b8ba2 0x223444f816a91ff)) (q (w 0x55424c4a2384a2 0x289e2068466944b 0x201c1e84a3b879a 0x10ac35c4807879e) (w 0x10ac35e4a418862 0xde42344a438862 0x14d440584ca948b 0x202e1de8a3a8997))))) (q (q (q (q (w 0x3c36b80d1100d 0x12e407e82f10b3e 0x285c1f583e709ca 0x83c2d283bd1302) (w 0x18b43e944b984a2 0xc47f84b88daf 0x199c06888908973 0x202c49080fd001e)) (q (w 0x83c128898109ca 0x109c2d283bd142e 0x12e647f80030972 0x24fa405c42708d1) (w 0x4fc25c48ff881a 0x28ee17283288973 0x178a523c3bd07dd 0x9f41594a4b8b8a))) (q (q (w 0xb9422a83e6949b 0x29461288002949f 0x16943fa8969001d 0xc52383bd14a2) (w 0x3241e840038972 0x1fd64ce82328973 0x1b5a4b4c1e10a8d 0xffc2ec499d93b2)) (q (w 0x23ec0c0855893b3 0xc3964181892a 0x142c21187ac8007 0x294e0fb885494a3) (w 0x288e128894f1445 0x228a497c29d125d 0x253c51185ff0376 0x288e128862d0b9a)))) (q (q (q (w 0x29562d086330b6d 0x1f0a1e5c3cb046d 0x147c0c04a578b42 0x16c0864181890a) (w 0x28ae51582b094b3 0x11a252dc34105a1 0xd3c2584a2f945e 0x28be5178a5d86a6)) (q (w 0x26a52fc6ef0a5d 0xf9a530c09d0042 0x15fc2f34a63889a 0x13141f284c694cb) (w 0xbea1f2c5a10c0e 0x9a42ec4a6786d6 0x8404246178c2e 0x11fa010c09b013a))) (q (q (w 0x16ea534c4490726 0x18d43ff4a6b8c76 0xa41a380848fff 0xa604b809d0366) (w 0x15621a3c36905f9 0x16b44554a6d89de 0x29c623a83d494df 0xf72539c63d0bf9)) (q (w 0x169c5354a75884e 0x29de20f83d494d7 0x25e253cc5050bf9 0x16c44a24a7b8936) (w 0x29f602482fa928b 0x46249bc047126d 0x3a53fc249008e 0xda417d4a8180e6))))))) (q (q (q (q (q (q (w 0xf14541c3ed07d6 0x39408d4a858b4a 0x12c2543c06f028a 0x5aa544c52105ae) (w 0x472545c033093e 0x259a546c117008a 0x22840b54967858e 0x180a548c235151f)) (q (w 0x172c3f34a938a26 0x184430783570a4e 0xefc1e94a9587ba 0x241e4838792952f) (w 0x2a6628481630949 0x131a54dc5a30b71 0x129254ec4c504ca 0x12242514a9f8912))) (q (q (w 0x7844a64aa189a2 0x259e4b383d4929b 0x2292551c17d11d9 0x25ae10785a712d6) (w 0x90a027c04f02fd 0x122454e4aa582de 0x182a553c5a309a2 0x36432d4aa98a4a)) (q (w 0xc844c48aab81ae 0xd641af4aad8d7a 0xd7e29282d506b3 0xf324f5c48513d5) (w 0xb141e64aaf877a 0x2ace4b382349563 0x92255ac0fd11e1 0x119a55bc16f01ee)))) (q (q (q (w 0xaca55cc40f0852 0x167a061c27d0186 0x9ec4cb4abb8912 0xf3401883ce957b) (w 0x8cc1098666957f 0x4fc0844ac18472 0x2b0656083d29587 0x2b1631e83b108f9)) (q (w 0x1ec2563c2e70989 0xddc23c47b1877a 0x2b2e22386269593 0x18dc4014acd8a72) (w 0x2b462d783ec959f 0x1f22569c1bb02d1 0xb141e847c98b5e 0x14e422c862695ab))) (q (q (w 0xfac1b483ec95af 0x2b6e2d283ea95b3 0x2952408c1451021 0x136443e4a5589c2) (w 0xf3c19f83d095bb 0xc7618e83ce95bf 0x12c2570c27b0441 0x13542db4ae38a3a)) (q (w 0x134443e4ae58b46 0x2b9e206847890fb 0xf9a574c14908fd 0x1441f54aeb877a) (w 0xd0428c4aed87ce 0x3e417983e895df 0x16941de8aec95e3 0x2bd631f85b695e7))))) (q (q (q (q (w 0x2bde1bb842708ed 0x16da57cc44908ed 0x1eac53b858f0936 0x18844b4862495f7) (w 0x2bf61de89da8c43 0x1802179c2f307e1 0x10041e74aff8b2a 0xbbc18a4407880e)) (q (w 0x162c2ca8aec9603 0x2c1616283d49607 0xef43e44b07819e 0x286e2828a1a9613) (w 0x102a585c3c115a9 0x189a586c43f0ba6 0x17f2587c36306ca 0xce419e83cd0b2a))) (q (q (w 0x2c460a384808673 0x2ba243dc27d10f5 0xe242ae4ae98896 0x6fc28d4b1383f6) (w 0x2c5e1e18aec962b 0x157219cc33b0671 0xf143e44b1983ee 0x2c6e162830e8f93)) (q (w 0x2c76172839509ba 0xfa403983630621 0x1cc08a4b1f81da 0x2c8e17d83e69643) (w 0x932592c2c5155d 0xf0c1f54b27851e 0x16cc07788189653 0x2cb62cc84a29657)))) (q (q (q (w 0x16642538ad30945 0x2cbe0638b0a95a7 0x29fa598c0730235 0x21243014a7f81d6) (w 0x2cce150824c9093 0x2cd6213837708f9 0x93259bc63d0fc5 0x18bc2fe4b398b66)) (q (w 0x14ba59dc5cd0a0a 0x18b42dd4b3d839e 0x2d0626a85bc967f 0x1eb25a1c41f0799) (w 0x45a5a2c41f0c62 0x169c4044b47828e 0x2d2e21384789693 0x2d362d384df1011))) (q (q (w 0x22aa5a7c8630231 0x5a25a8c5ad0a3a 0x16b445a4b538372 0x2cce2d68b32916b) (w 0x9125aac0770621 0x16a42624b578b62 0xcdc1fa832096b3 0x2d76019816896b7)) (q (w 0xdd25afc4a3036e 0x70404d4375872e 0x32432e41b5836a 0x9ec2814b618782) (w 0x2ac4654b6382b2 0x2114549819c9197 0x48a549c29d052e 0xe7c194426784ce)))))) (q (q (q (q (q (w 0xa645374b658726 0x6fc12f819c94df 0x90a5b3c6010bfa 0x1bf41114b6981ce) (w 0x16ac1e18a628dfb 0x2dae133812e94c7 0x1f425b6c5150951 0x6a42f447d1883a)) (q (w 0x78c1b9854696df 0x9fc5b7822096e3 0x2dce1a782e296df 0x24ba5bac1450225) (w 0x24cc1e9492f8b62 0x24260bc89089267 0xf7a5bbc4ed0929 0x1940874b798f9a))) (q (q (w 0x2df62ce823496f7 0x22aa5bfc3bd15a9 0x180a5c0c5330b52 0xacc20684ed04e2) (w 0xe2c0a0846b0abe 0xcd418141fb83f6 0x170c217860a9707 0x2d062d18b40970b)) (q (w 0x29aa3fcc2710ff1 0xb6443b4b8784a6 0x22b605d88ac9713 0x2bfe20f8aff12d9) (w 0x10525c5c3630901 0x10bc3d94b8d865e 0xd3c2bf882e8f67 0x16c44844b8f91b2)))) (q (q (q (w 0x2e4609f82b29213 0x25b2071c0e30f91 0x9444b547c9877a 0x2b6e1de8ada92d7) (w 0x2cfa5c0c62f1701 0x18dc4c84b3f8b42 0x2a762d18a9c9323 0x2ad25c9c5a31575)) (q (w 0x106c3674ab58b66 0x2a160068a848d9f 0x2d8a4cec5cd1339 0x162c4cc4b63834e) (w 0x24862d889209333 0xd7a50cc3231431 0x2284559435f886a 0x80c0cb82049567))) (q (q (w 0x8161e08a168407 0x28824cec62d1339 0xdec1af4a17865e 0x217e242885e86bf) (w 0x20fe47b883f0e2d 0x1af415ec6a70579 0x28860af822491ef 0x2e560b980590315)) (q (w 0x15ea5cbc6311079 0x18125ccc50d03fe 0x9443f54b9b8682 0x2e7609f88748fd7) (w 0xf82329c51d0ca5 0xb645cfc3b901ae 0x28262d68a089743 0x127e019849f05a1))))) (q (q (q (q (w 0x12145d1c2d90961 0xc0c1da8992974b 0x16b42cf4ba787ba 0xa143024ba98b9a) (w 0xeac23b4bab8a1a 0x2ebe06b83de975b 0x10e634986dd0871 0xf3a36ec2d907c1)) (q (w 0x2a3c48a4bb1901e 0x10bc3ce4a8f819e 0x16a447784cc9767 0x2e2e5c5847a91df) (w 0x2ed60e381cf0ab9 0x1f9a554c57f1551 0x125c24a833509e6 0x2d561638b54976f))) (q (q (w 0x2ee62e484330c15 0x1f9a5ddc6b705c5 0xca25dec433086a 0x28221d3c3a70736) (w 0x16641e94bbf8c62 0x11a419784669783 0x2f1631c85b69787 0x14a43bf4bc78b4a)) (q (w 0x1a5436a4bc98a4a 0x19443784bcb971a 0x20bc1ab82db0a5a 0x9043fb4bcd8f26) (w 0x1d7a5e7cb0905d6 0x2f3c4854bd182b2 0xdcc04c4bcf89b2 0x2f4e28681b90aea)))) (q (q (q (w 0x15d60dd81af0ae9 0x15725eac64b0cbd 0x196c1904bd7870a 0xde416a830297b3) (w 0xcfe19f8b9a97b7 0x7625cdc1590449 0x2dc47a4bdd849e 0x1a343688412816f)) (q (w 0x10d416a83dc91eb 0x19ae327866a97bf 0x2f8621684290d79 0x252a5f1c1cb0a59) (w 0x18aa065c0cb049e 0x3341ea4be58532 0x3441e94be7858e 0x1e862e187a097d3))) (q (q (w 0x1e5a5f5c159031d 0x133c2634bed885e 0x1af435982e297df 0x2bcc1de8b228d67) (w 0x284c25b4b238b4a 0x2fc627b87e69427 0x91a5f9c17f0489 0x11aa027c245009e)) (q (w 0x196c5dd4bf5827a 0x2fde13889ec9777 0x1334326c64d0499 0x2d742514bf98b62) (w 0xb3c2544b5d894a 0xc4056800e97f7 0x2ff612789148063 0x93c5474bff841e))))))))) (q (q (q (q (q (q (q (q (w 0xef45a14a8f841e 0x107c1de8abe9803 0x30163fe83ea9807 0x301e0d381ad0929) (w 0x1e4a604c27b0559 0x82c4204c0b8f32 0x4fc1584c0d8412 0x9ec0ab8220981f)) (q (w 0x21c07b80549823 0x55c0c74c1380e2 0x241e16c8906982b 0x23e25eacbd500d9) (w 0x8c247cc5ad0542 0x1ac0c742318b22 0xfb453e8114982f 0x3066420818894fb))) (q (q (w 0xaca60dc05305f5 0x94c2dd4c1d843e 0x5645164c1f8b4e 0x1792611c4ef1843) (w 0x53c1134c258b86 0x30a616c89e2984f 0x125a45fc385117d 0x2da2615c15b0572)) (q (w 0xa3c6074b69851e 0x13cc27887e6985b 0x30c602682fa985f 0x5a2619c1f70559) (w 0x103c2324c35805e 0x30e61048220986f 0x182a61dc0d507bd 0xafa61ec4310a52)))) (q (q (q (w 0xf7261fc65b0d5a 0x310616c83b70866 0x310e0aa81ef031d 0x25824fec9fd0721) (w 0x612622c17305c2 0x2aa41ee4c478522 0x1941c64aa9869e 0x312e1d684789893)) (q (w 0x178a34dc06b0d35 0x26ba626c5c507ea 0x313e2338469081e 0x31462e382770bc9) (w 0x1a2a629c3310a05 0x111440c4c558a4e 0x1a2a62bc5b301f6 0xcbc2ab46618cc2))) (q (q (w 0x1a3a2f1c4f50bc6 0x47262cc2930522 0x1bc08a4c5b804e 0x317e431811298bb) (w 0x23ac630c57d0965 0x10a43f34c638a3e 0x192c33180c098cb 0x7340e884b28cc7)) (q (w 0x31a651383d498cf 0x1a3a635c04d025d 0x42a636c6b902aa 0x2632637c05901b2) (w 0x112c5df4c718276 0x196c17083e0977f 0x76c0bf4c739556 0x2ccc39d4c758096))))) (q (q (q (q (w 0xc842198a0698ef 0x31ee1fc858898f3 0xf7463ec3571235 0x5242404c7f886a) (w 0xa8431b86269903 0x3216299844b1907 0x17925c0c2a11701 0x71c0ba4c8789fa)) (q (w 0x62a644c18b031e 0x170430540438086 0x1792646c6031917 0x173439d4c8f8b8e) (w 0x63a649ca791923 0x12bc4234c95834e 0x1f1e3e3874a992f 0x1d2439f8bbf0e95))) (q (q (w 0x83632b820c8e93 0x326613c815d044d 0x1d6a643c27d190d 0x5840c44c9b977e) (w 0x327613a8c8e82c3 0x327e16f81710fcd 0x201221dc43b0d15 0x13224accc6312b2)) (q (w 0x22541234ca182fa 0x2a2651c58b0b82 0x640c740a98026 0x19fc6444ca58026) (w 0x54413c8226994f 0x32ae0d2818e9953 0x1b7c11381ad0a01 0x144c254450182b2)))) (q (q (q (w 0x32be0438054995b 0x7ac0c681cf0ab5 0x14cc2448b588ab7 0x7ac3454b59899e) (w 0xcdc2814cb183e2 0x141426e84aa9967 0x9e41398c18996b 0x30e613b8c389833)) (q (w 0x25f265bc04b02fd 0x14143f18271184e 0x32e62e78328984f 0x62a021c03d0085) (w 0x10c1f0803f0072 0x12a40158b528087 0x32ee13c82ac96a7 0x2fba4d8c5131361))) (q (q (w 0x2fbe2d484890a66 0x32f616d805d0609 0x32fe39f863d0e89 0x2e5e2d48541172d) (w 0x5a2660c4cf0945 0x12246604cc38a26 0x26fe0d389be9983 0x62a662c0a30cd5)) (q (w 0x22cc39d4aa5954a 0x73c0e68974998f 0x332e5df87269993 0x4d2666c039060d) (w 0x23e072808f16d6 0x1a3a5b5c5810441 0x179a667c27304f2 0x4ec3804cd196d6)))))) (q (q (q (q (q (w 0x33565b8813499a7 0x1c0266bc1470e5d 0x13bc24c4cd9828a 0x151c193885099b7) (w 0xa5c0ce454796e2 0x11641944851853a 0x52c3804cdd88a2 0x3386291855c99bf)) (q (w 0x3a671c0110cb5 0x339e0788ce581ee 0x882674c5270c19 0x15441564ceb8352) (w 0x17941368c590c1a 0xab2676c5c304f6 0x11f25f1c60d17c6 0xab2677c63d0732))) (q (q (w 0x149c2ac4cf18392 0xcbe197830299e7 0x2d1a67ac0d51665 0x3c40074b4781ce) (w 0x33e629b84c699ef 0x33ba67dc4490651 0x11441944cfd8892 0x340631e8a7899ff)) (q (w 0x1e4a681c5130339 0x19445f04d05884e 0x17f419e8b109a0f 0x14742634b1192f2) (w 0x13d45f84d098c1a 0x31ae0288c6a97e3 0x342e2af83530ab1 0x12aa686c5450c55)))) (q (q (q (w 0xca2687c5070586 0x10841944d1185d2 0xa4c6784d138832 0x33ce0f68cf299e3) (w 0xf724d5c9ab098d 0xd8417e4d1585a6 0x129a68bc3150632 0x24040074d198b1a)) (q (w 0x28f651e84fe9a37 0x22ea68ec3990651 0xa7412648bb8276 0x34861d284809a3f) (w 0x238a691c0e10491 0xb7c5ec48e38542 0x166c26642e185c2 0x26360a0898c9a4b))) (q (q (w 0x2202693c2f90999 0xaac2af48818282 0x34ae5078a9c9a53 0x34b630284ed0dc5) (w 0x34be1ef80d512b1 0x1dd2698c3871285 0x26a2699c4d509b6 0x34d62e6862306de)) (q (w 0x2dea441c13d1105 0x5bc4764d37827a 0x77412148ed85a6 0x34ee28e8a9c9a73) (w 0x1fe611387f90dbd 0x26a69ec4df0b6d 0x6dc0b441b98372 0x128c66184a69a7f))))) (q (q (q (q (w 0xb240b384a69987 0x4b422087b49a83 0xb0c42e47b5826a 0x350e29a832890bb) (w 0x23f4302850d0339 0x351630085930ba2 0x351e26a84d70ead 0x15ca563c535158d)) (q (w 0x14ec5374d4983a6 0x14f629e85708a77 0x28220eec1dd1a91 0x15845374cdd99ba) (w 0x23f40ce45618a1a 0x4526a4c5930ba2 0x133c54f4d4b81ce 0x353660f8720953f))) (q (q (w 0x34ae2c985c11a55 0x2822645cc8b0c01 0xe4c57c4d4f884e 0x354e42886a09aa3) (w 0x94c6aac0e70235 0x19409d810e9aaf 0x356e32b8cce9ab3 0x35762fe859316b9)) (q (w 0x26f26afc2930f49 0x1046624d618662 0x359602c810c9ac7 0x344c23d89190f4d) (w 0x4fc466491994d2 0xcf619e89789acf 0x17f212fc25f050d 0x5e468f433d867a)))) (q (q (q (w 0x32f615a8cbc9a3f 0x333a6b4c1b70951 0x15044844d6b83da 0x39c66a88b48a83) (w 0x5441104cd58542 0x306610f8c189adb 0x63268fc5b11a3d 0x5443474d6f80ba)) (q (w 0x2340f18d269ae3 0xb44e5408d8122 0x32e10780ca83c7 0x23f24e5c4dd1a1d) (w 0x135c56348fd8b62 0x343e2d68be4958f 0x1582602c5b31809 0x3404745618ace))) (q (q (w 0x2360ed808c811f 0x328a0edc1ff17a5 0xd4455445678b2e 0x2f4e6528c189553) (w 0x76a047c327011d 0x288c3c541db873a 0x306631d8adc9447 0x26a64d48b9716cd)) (q (w 0x2d9e220841908ed 0x2f62534c14714d1 0x35842ae4b9780c6 0x4ec033810e9947) (w 0x173c20c8b1080cf 0x162c2cb824c9a4f 0x35d603983169ae7 0x35de292851f1775))))))) (q (q (q (q (q (q (w 0x2ef26bcc1ad0ab1 0xdd26bdcb190702 0x14c26bec4590a7e 0x55c1124887910e) (w 0x360609f87129aff 0x343622c82a31a19 0x1224268853f07c9 0x36161cd847c9b07)) (q (w 0x93c10780e718bd 0x344c3d3891c98bf 0xe943d344218842 0x1086210848108f6) (w 0x189a689c14718bd 0x18e457241d583aa 0x233e15388ce9b0f 0x106620c844108f5))) (q (q (w 0x2a7a67cc58b19f1 0x18425afc48916be 0x166c28e824d051e 0xb4c06a84c90fee) (w 0x10bc2d8882f07be 0xf7c020866a9b13 0x6726c5c42f105e 0x18024e3c845138e)) (q (w 0x21441264d8d8b26 0x16c45e287369b1f 0x310c4574bc589ae 0x364e6b3872a9b23) (w 0x1cda6cac5b70ead 0x1dba6cbc5b10b6e 0x364c6cb86390c7a 0x366609f810e9b27)))) (q (q (q (w 0x107c3fcc1590ff1 0x359c3b7863d1b37 0x13546a387470ef2 0x2f163898bc51b26) (w 0x303a6a3c20b0449 0x9e46c9c6d318b2 0x17c32b4d9d84e6 0x20340878d9d00b2)) (q (w 0x367609f81591a8e 0x303c32b8ca918b1 0x367e02f80591a8e 0x4226d0cc590561) (w 0x195c6d04da381ae 0x16402f8d9f02a2 0x367e09f8da303ee 0x43a6d2c2791b41))) (q (q (w 0x36743bb8d9f9b3e 0x1bf26d3c13f0e76 0x326664c822702be 0x1ae45b983f707b9) (w 0x35ac6d246b58d6a 0x369606c83de96e7 0x36a635c86b507ee 0x369e39b862d1b4d)) (q (w 0x31640ba81550311 0x195c3418c0f0526 0x7dc256805900be 0x36a26d5c74b0e8a) (w 0x36ac0874dad86fa 0x1d04316813f1b46 0x2f146cb8da70e8e 0x368e6b387549b2f))))) (q (q (q (q (w 0x1db26d3c88b021d 0x2dca6d5c7871832 0x20343b98b738cae 0x30645b9878e9b5f) (w 0x43c02c805f1b5e 0x2dce0ac880d1a8e 0x36be3bc8c190ed1 0x227430885270875)) (q (w 0x89c1398279054e 0x7dc0c7815900b2 0x30643974db182b2 0x11e42138db09b67) (w 0x1e3c386841f075a 0x2dcc09c8db30ede 0x1dba5b9cd59095a 0x36bc5b987c3177e))) (q (q (w 0x16da3e1c5b11b56 0x1e1c3b68b738c76 0x1d3c31d8d949ab3 0x36560fb8159182e) (w 0x5646ca8c170ead 0x2dcc3b44d9583ee 0x1f0c6ca4dab8ef2 0x1f0e2d88dab1ab2)) (q (w 0x1f0c3a38b730e7d 0x1f0e2d88bc51b2e 0x1cdc09f84d91b4d 0x2e2c19c83289b2b) (w 0x366a20cc4190902 0x1ddc3b68d978c76 0x7dc60b874e9b37 0x365e6cd8d9702b2)))) (q (q (q (w 0x366e20f81390831 0x18ec6d3c06b021e 0x13646cb87690ea2 0x1cf26cbcd950e6e) (w 0x1cfc26c863b1b4e 0x1f0c6ca8d970e8e 0xec0ba47c3978a 0x19fc44e818f178b)) (q (w 0x9e415882930d0e 0x7dc0ac880d04e6 0x365e2e789789b2b 0x259a3e1c7c30e25) (w 0x330c0dd85f5005e 0xb1441285b70946 0x13442d184891b4f 0x21dc47688de9b57))) (q (q (w 0x361c6d1872b03ee 0x2dcc39748ed9b56 0x1f0c26885a311da 0x36ae1df832891db) (w 0x2094661802f14ed 0x36be24484d3058a 0x133c2828b5f166d 0x36ce1cd84789b63)) (q (w 0x270a476c8ed0e6d 0x270e55381f7070a 0x1c5c6c3871b0e42 0x168c2688da716e6) (w 0x1f0c24488ed0e46 0x23b60388cae8f87 0x2a9e0be82ef1825 0x212c609c02f07a9)))))) (q (q (q (q (q (w 0x21a46a94caf859e 0x1e2a434cd4309ae 0x20f43ad4db59a9e 0x108c6da8d4310d2) (w 0x11ac21383770836 0x16c420687b308ce 0x350e3698da090d3 0x61e1598187044d)) (q (w 0x36862d884d71a89 0x1e2a6dbc42f0acd 0x17346db875b1b42 0x21a40c382710c02) (w 0x43c084806b01aa 0xebc5cc8d5290d3 0x34dc084870301aa 0x1cf4434874509ae))) (q (q (w 0x3192434c8cd10d2 0x10342ac846703a2 0x18041c1837d09da 0x67c2cb87df0bfe) (w 0x96406a86a1048e 0x9c46078109051e 0x16c443481f70566 0x4fc3e185b504ae)) (q (w 0xa8429f862a8bff 0x1ecc233873b084e 0x108c20d85b10652 0x1b4a350c40d0bda) (w 0xabc607865704e6 0xa3c2cb8db70f8e 0x1d1436f87768f8f 0x5f455f800e90d3)))) (q (q (q (w 0x91c121859d042e 0x29243014b998b62 0xa843e386470a1a 0x1a846a98b99051e) (w 0x17c63785ff08ba 0x42406a80d7021e 0x17fe3e185b504ae 0x1a86111828f1189)) (q (w 0x23b23e3cb8f08d1 0x2de2462c17d05de 0x23b621783e31aee 0x6722ffc13f0bfd) (w 0x153c6464a4982f2 0x10c3354b9989da 0x17fe2ff871298cb 0x1c4420f83ad1901))) (q (q (w 0x1cba640c7730eb6 0x1ef43974c8d883e 0x350a646cc8d0e76 0x32a40c3865704e6) (w 0x9c40c34c8d991a 0x36406b805f191a 0x35ac1584187821e 0x61a646cc59055e)) (q (w 0x7dc65f41878bfe 0x52462c89190562 0x19402f87030cae 0x354c39e819f021e) (w 0x61c39f8749119a 0x176c06a80d701b2 0x1f0c2da82570bfe 0x2efc39d41878212))))) (q (q (q (q (w 0x216c43449198e5e 0x11f4286851306ee 0x159c1248427111e 0x180427685950b2e) (w 0x107c2d889311b1a 0xab40f486fc8acf 0x81c0ab8247051e 0x159c1388223044e)) (q (w 0x4e465489190e5e 0x91e2da82570b62 0x5bc39889b10491 0x7dc0c7818d02b2) (w 0x159e2d88d530e6a 0x1bf4434c29319d1 0x89c39a858102ae 0x1cec2b382710446))) (q (q (w 0x1cbc20f86310c7a 0x159e2da82571952 0x91a447c1571911 0x41463785ff0ace) (w 0x1ca43e180d5030e 0xf841aa8bba820b 0x91e2c3820b0f52 0x159e3958daf0e61)) (q (w 0x1cbc123822502b2 0x17c0358c6f0bfe 0x1f0e25681050216 0x1e9c1ef83b513b5) (w 0x107c1d68479084e 0x1f0c39f873d0e06 0x414085806b00ca 0x4160c381390bfe)))) (q (q (q (w 0x11240c3c08b0269 0x12242698824875b 0x144416584a88bff 0x19de33b81428e07) (w 0x280a082c1050e25 0x22e412647c38836 0x1f740938bac9173 0x26c61c08556824f)) (q (w 0x103439787b30e75 0x350e0f98c58997f 0x14743fb879f0c99 0x15fc3cc860b051e) (w 0x19362d8842f1b12 0x125c24a83351779 0x161410d88a719d2 0x89c11282090b02))) (q (q (w 0x89617a83288437 0x326614982a71931 0x33a61578d430565 0x2ee419084f11361) (w 0x288415c87f09363 0x1654539415f82be 0x26a23f8c50b13b6 0x17342d486310896)) (q (w 0x33a40c88cce9353 0x323632b8a21991a 0x10bc510837d0d69 0x35ae07b8d1e9a87) (w 0x35de14c82150499 0x212613882ab1091 0x2d5a6c4c2090445 0x147414784cd0b36)))))))) (q (q (q (q (q (q (q (w 0xf8c5bc879905a6 0x26a22cdc5b107be 0xd744d849a9883e 0x164c2e08d089b43) (w 0x283c5fc4d098b16 0x22542c985970b82 0xe042ae48958b82 0xab462c86090d72)) (q (w 0x1ac0c7821f02a2 0x7dc4c1848d0ace 0x10d421980bb0e6a 0x1c040a48ac4941f) (w 0x564035818f03ea 0x2392562c7310e56 0x7d40c74bf982b2 0x36c45d68ac49b6f))) (q (q (w 0x107c0828427141e 0x166c08082b2941f 0x237c0c7816f043e 0x260c246856700d6) (w 0x36e605d873503ee 0xca26ddc1f717d5 0x22542fe4dbd8596 0x22dc194816f0a16)) (q (w 0x2b1403584490882 0x90a562c7310e56 0x1be4093812902fa 0x36c45628bad0fba) (w 0x95c5078db9083e 0x3232093c1050176 0x2f405f810700b2 0x49e093872e8fbb)))) (q (q (q (w 0x2f0c51088311b59 0x4fc39a87b308d2 0x1cc2507c4ad085e 0xad427685050dc6) (w 0x181c65f83d50f56 0x4fc1574a2188ba 0x2ec5108a0e958b 0x3232093c127020a)) (q (w 0x2f405f80d90202 0x26241ab88f29443 0x35ea479c3e316f2 0xab414982910c12) (w 0x1f740c7821f02a2 0x1f7639a872b03ee 0x288446f816f0b35 0x1f7439a872b03ee))) (q (q (w 0x2eec46b87fc8b37 0xed4256803702fa 0x235e05d86f88fbb 0x235c194834d0fb9) (w 0xf544b682c1077e 0x2fc05d859b05fe 0x181c323841f017a 0x166e0938257020a)) (q (w 0x1cba3eec1591911 0x166e093859b0c7a 0x2de41ab803d1775 0x2f405f810307c6) (w 0xa4c5e6403d885e 0x2ab41db8bb90ff6 0x11a45e188d786f2 0x2fc217813f0e56))))) (q (q (q (q (w 0x67c6c94a21817a 0x35406c8d530cae 0x10bc09f8a07021a 0x12b451082ff007a) (w 0x191c2a680bd017e 0x235a01ec60708ba 0x95c01e48d7885e 0xf608281270b36)) (q (w 0x1af41e98381136d 0xf7c4c483b5076e 0x166e3278ca6824f 0xc124dbc6a3057d) (w 0x3646b24a21865a 0x296606c8a58979b 0x1e6201ec03d0e51 0x23cc5bc83df03a2))) (q (q (w 0x18ec43e898291e7 0x307660e818e96f3 0x41405d8b790e5d 0x323601e8d87007a) (w 0xc641e782ef0de5 0x3a379c4d9062e 0x9c2cc83c1126e 0x136437983cf07aa)) (q (w 0x283c64646f38b46 0x2de201ec03d1b0e 0xa443694a0f9b0e 0x1ca25bcc2b3055e) (w 0x26a4397403d807a 0x260a4d4c03d0e76 0x3236318841f160a 0x62402c81cd1ab5)))) (q (q (q (w 0x303c159821f031e 0x1cd405e80bf03ee 0x14fc6de4ca7827e 0x356e0fb8c1c997f) (w 0x4164d48ca70209 0x41401e8b810e75 0x1ac09f8d5a807b 0x26a628e88b4820b)) (q (w 0xa1a5c0c03d0e51 0x2e043894ca784c2 0x356e0d489bc9703 0x10cc6b2c3b707bd) (w 0x23cc6b183dc9af7 0x31526b1c433076e 0xe042af855d09f2 0x198a27cc6bd1962))) (q (q (w 0xf7c4d180a30026 0xf5416d83b5056a 0x22fc2068ba7079e 0x315621780bb070a) (w 0x1c72476ccc511d9 0x364e0a781590bfe 0x21ca6d6c5870441 0xb6c02e83e3007e)) (q (w 0x33141dc83de85b7 0x10b417146638cc6 0x28c35783df07c2 0x1b45ea865f0772) (w 0x32940c4818f0076 0xca232fc1fb03ee 0x212435c85cf0656 0x149c15682b1199e)))))) (q (q (q (q (q (w 0x23c1bb8b190c12 0x109c2198cd708f2 0xddc42d46af83ee 0x2f562fe848109da) (w 0x183c3cc85c91529 0x2a5642482a70702 0x357e6548d5f0559 0x93438080870f69)) (q (w 0x13b41478cd712be 0x9c454a86030562 0x32a435788951abe 0x3ac0be835f03ee) (w 0x1cec0078735006e 0x55c33546af8b62 0x2ec20f86ae912b 0x86a357c0cd018e))) (q (q (w 0x2e6c0ac8207164e 0x3ac0be85671952 0x2e0439d800f0e6a 0x33439786af0b62) (w 0x86e5c080bb018e 0xca422d837108f1 0xf54166802d074e 0x3172016c3cf077e)) (q (w 0x337c016800f01be 0xf0439a892d0e02 0xb61ea82b5079e 0xddc6de836f08f1) (w 0x12418484eb099a 0x5f408a8057126e 0xad417f85b101d6 0x107c01642cd87aa)))) (q (q (q (w 0xb610d8b810e5e 0x133402a83730651 0x1cc17782c102fa 0x29dc2d8872b001e) (w 0x25b41df83c10b32 0x1545f3872a80ab 0x2e0401680e7083e 0x36f2016c72f0436)) (q (w 0x34244cc84eb05ea 0x33400740558b9e 0x262427c421b818e 0x2e021b8c3df076e) (w 0x9c3df43738fae 0x29dc4b683c1001e 0xb3439e40279702 0x7dc15881391642))) (q (q (w 0x9c0be824d051e 0x25b42ce8599077e 0x107c3a285b106e6 0x39c016873f1702) (w 0x9c437340279702 0xb361d28328805b 0x51c1b9c63d0841 0x9e5c08027074b)) (q (w 0x1434210cd1f0339 0x180430285970ba2 0x1b9c05d899288b7 0x10c5ec44eb8ff2) (w 0x6c15b8d6317be 0x1b9c11385870416 0x89a2b3c1591042 0x1abe0ac86e7115a))))) (q (q (q (q (w 0x6c021866b048d 0x159c11385870416 0x91e0ac88210dce 0x2a7a2b3c35d0d75) (w 0x9c39746bb8a0a 0xb461688b428f7f 0x120458883390b2a 0x3064066811109a2)) (q (w 0x29ac5b9841f0c76 0x22b66c385a3141e 0x56407389c50235 0x94c268876903ee) (w 0x335c6c3876d1692 0x2e043df88ad0e7e 0x180c0468d028237 0x9346b982150f6a))) (q (q (w 0x108239fc4890b62 0x180428985970ba2 0x134c18a44218c0a 0x1cac162807b05ce) (w 0x108420687c3117e 0x216a3dac70101ce 0x1bb41c288bf1966 0x5442ff835d0e56)) (q (w 0x23b23dfc48d029e 0x82c62a8ca50076 0x884113818f0312 0x13b461048ed83ee) (w 0x13745968ad4925b 0x8da49bc505058a 0x163c2c883ef02d6 0x89c1058a0492bf)))) (q (q (q (w 0x106c1df83cc9313 0x2666063800e9327 0x2a5628284cf16bd 0x24ca588c58307b9) (w 0x12a2499c3b50b06 0xefc2cf43cb8796 0x14340d885769643 0xf32596c3630a1b)) (q (w 0x2d7e2fe8abf14b6 0x2f7e122816f12c5 0x2d7a610c4e10b6d 0x1b8a5afc58b0b1e) (w 0x165427683d3056a 0x16145bb8a728dc7 0x107c27588210b2a 0x1b8c3004c5582b2))) (q (q (w 0x2ec62a82711262 0x21e2371c41f0ff2 0x1d0c4c28ba50ca6 0x194e39e874109ce) (w 0x309e1e980bb184d 0xf4a62ac36f0aed 0x337262ec4a9186a 0x2cb441e4ca994a2)) (q (w 0x14e629c85ad14de 0x1df421f8bad0d9d 0x2642596c41f0dc6 0x1b8c3be4991883e) (w 0x2cb41948991175b 0x1eb45d649918a16 0xdca4c8c991083e 0x1a439387110296))))))) (q (q (q (q (q (q (w 0x309c15a830500d6 0x1d2c3c2875b05b2 0x16545588db11676 0x24521b9c41f14f2) (w 0x16741278a8f0066 0x107c06787b914ee 0x2eac29d89c6965b 0x8d229dc73b083e)) (q (w 0x16742858ab313a2 0x107c4b687ab14ee 0xf8c491896293a3 0x2e9438b492385b2) (w 0x142c1944bad8e3e 0xb42367c6cf0f56 0x329a168c41f157e 0x1ef41df8b0d0f72))) (q (q (w 0x32e44bc4b0d883e 0x1e8c3dc825e92f3 0x111c23b8365161e 0x5ec17a84cc961f) (w 0xedc5ec417b8a86 0x173419e880285eb 0x2ac0694803883e 0x329e1cf847697b3)) (q (w 0x2d0a168c59505a1 0x180452d8cd78b2a 0x337611580d11262 0xed41cc8d0508ed) (w 0x1b3e20f896d0d9e 0x337257cc39915f1 0x27bc3674cdd883e 0x1c74367cd9b00d6)))) (q (q (q (w 0x2d7c2db8d33074a 0xb42681c751083e 0x341620f833d0672 0x136c53c858b16e5) (w 0x2bec4b64d09883e 0x25cc4c94afb883e 0x126c66b49738b9e 0x126e20f89310c02)) (q (w 0x28b415b8c0713ed 0x12140ac885f1042 0x271e5d589c6980f 0x6c36980430cad) (w 0x89c2c382090416 0x335e0ac88210dce 0x161c1db8529180d 0x4d2603c793174a))) (q (q (w 0xca4428812d080a 0xe740ff80950752 0x1c9c38880e7028a 0xddc0c7887900d2) (w 0x13b42b9857103ce 0xb645d28a2d0a3a 0x1caa04ac75b02b2 0x139c04a842f180e)) (q (w 0x15342da85db095a 0x6240e787e6812b 0xa9c15587fb0c22 0x1194233834d06fe) (w 0x39c22d840d0f86 0x3fc123827904e2 0x8642a687331702 0x1cac0ac842f140e))))) (q (q (q (q (w 0x1cbc65480950e76 0x7f401040958e62 0x7a41584247832e 0x17243c988ae880b) (w 0x51462f445b876e 0x4452d4573819e 0x2ec00383d50f56 0x233408680d901ae)) (q (w 0x1c042b9871300d6 0x11a42338387081a 0x33c62f4387885e 0xe1c09c813f0e26) (w 0x32a404a87290e76 0x1a46db40958e56 0x25604a872e870f 0xf3c08a83c11501))) (q (q (w 0x28142068d2c98bf 0x2392696cbc308ce 0x18043d6827109da 0xb2472c5cd02b2) (w 0x10c0518d2d140a 0x1fe405d893307be 0x5645e18467081a 0x24ce5f38c5e805b)) (q (w 0x2a3a502cbe701be 0x282439d4a8f97ce 0x317e3e1873b08b2 0x180429c8cff1411) (w 0x1c4a29cca510b9a 0x317c29c4a09998e 0xaac66b45398e76 0x198e6528662998f)))) (q (q (q (w 0x198c5cd8c99114d 0x331c423818f0076 0x10bc0ac802d027e 0x17c621402d85fe) (w 0x331e50a820d1933 0x1ccc06b84850b12 0x2a3c1078d1f0e26 0x10406a8729138e)) (q (w 0x1fec41783df0526 0x2e3c5e583b70b92 0x11a42338bc3081a 0xb42178a070bb6) (w 0x1ca4547871299ff 0x1ca42b98712951f 0x33fc09f81410e02 0x1cc404a8539005a))) (q (q (w 0x2561638be8805b 0x1012016c02d0e5d 0xa46a544058526 0x33fe045853980f6) (w 0x34b604d81bd0041 0x182a096c2610259 0x286c2e0819d0bbe 0x60c6d64261926a)) (q (w 0x2720c1c9070f26 0xacc0a2808b03ce 0x1ac393818308c2 0xc14388837700ae) (w 0x1d6c16c8d310606 0x79c2bb41838f0a 0x177e23482b306ee 0xe7437f80e70269)))))) (q (q (q (q (q (w 0xa1a1b3c36706c6 0x4fc0a083670a1a 0xa3c28e85df0272 0x60c217860f0c16) (w 0x309c15a82c51b7a 0x141459d8219152a 0x173c2e885c10b2a 0x60e3f1827114f2)) (q (w 0xd9e4be822f07a5 0x271a0c1c1830e51 0x4fc38980e717ba 0x10bc305851d0bbe) (w 0x17041388c930306 0x141453c87e30b16 0x4b2286cc5f0307 0x7fc143825f01ce))) (q (q (w 0x91c13082191a5a 0x1f0c38987010116 0x119c1bb81390282 0x143421787b308ca) (w 0x60c211840d0a0a 0xe740fe8d2c825b 0x1f0c38088450122 0x230c09c81410e52)) (q (w 0x672048c423081a 0xe740458163048e 0x1ca43e187010796 0x165c46181390282) (w 0x24449a8a1b0b26 0x1034211812d0a1a 0x1cbc01685050306 0x1df4275874a805b)))) (q (q (q (w 0x40400d8c648123 0x89c2c3820b0f52 0x4b637381591042 0x1ec1da8d150621) (w 0x335c3a2418393b6 0x234a0ffc1f70eee 0x1e2a123c02d04e2 0x97e3bb874511ca)) (q (w 0x1d2a130c9db0e55 0x163c455877d17f2 0x15641c2851d04c2 0x13b40df851910b6) (w 0x242130c25f04e2 0x9843d685fd0b2a 0x9c40ff82ad051e 0xb4123813f1412))) (q (q (w 0x2ee435c409198be 0x1cd41598ce90aa6 0x10bc2348bc3171e 0x986547873c83ff) (w 0x10bc130812d0e61 0x15cc3804261827e 0x1ca21e5c713050f 0x5041e58731025a)) (q (w 0x24421781ff027e 0x119a048c02d04e2 0x1734300840d1b6a 0x3244300450d8f16) (w 0x15ce233840d0aa7 0x26f43f381d10ab1 0x1f4c4d686268bbf 0xa3c2b984270e76))))) (q (q (q (q (w 0x14342b9c1f70562 0x22c1bb81b48a1b 0x1c043e1885b0a32 0x1f4c30084ed068a) (w 0x50439a873b0b9a 0x26fa0dac50d0272 0x350c35a89c90d06 0xedc41783df0082)) (q (w 0x20c44758bcb0a1b 0x170430782a50e6a 0x2f0c2068b8f0c02 0x7fc202846708d2) (w 0x6d42178a070bb6 0xa9c1e5826083ff 0x170442d860f070a 0x10bc302860109da))) (q (q (w 0x14e2130c141027e 0x1cac389808b06ee 0x1c043e188bf08ca 0x50439a8261081a) (w 0x10bc0ff8139027e 0x2460168091036a 0x8020dac08b0265 0x17040ca41ff8362)) (q (w 0x23ac2bf8d2e84c3 0x14e61da8c3a8797 0x1f8e475857f0f25 0xca2455c9f50c01) (w 0x22cc3a248d382f6 0x26b60168734926b 0x1b0c35c845b071d 0x11a45e18c59171e)))) (q (q (q (w 0xacc0f781f5055e 0x9c4464445b885e 0x13b45a885588d87 0x317c0fb873b0f5a) (w 0x9c40fb82ad051e 0x256c629855c8f5b 0x1efc39949bf8a3e 0x5441ae86ed137e)) (q (w 0x281c24685db11da 0x2443d68293085e 0x91c09f81f7055a 0x1efe3948271135a) (w 0x90c399816f18c5 0x83c12780e71a3e 0xab414787bf108a 0x9c40fb87ad085e))) (q (q (w 0x91c09f8713135a 0x8040eb81d4848f 0x75e0e889b483ab 0x75442d83770041) (w 0x1f4c22c84ed0a26 0x1f0c380873b0116 0x4e40a085530846 0x91c048802d0ae6)) (q (w 0x256c2864021935a 0x10341be8b991796 0x20c42338bc308d2 0x7dc2ed88c9080a) (w 0x1cca016c42f140e 0x322c28f87130f6a 0xb409f842f1102 0x45429c8ad483ab)))))))))) (q (q (q (q (q (w 0xe5c045807b0052 0x1c0445f87130e56 0x4fc0ea840d0f86 0x10bc440802d0272) (w 0x24412389ad0042 0xb606783d28043 0x246475826112b5 0x165427482c518b9)) (q (w 0x13b42fe8d5d0b26 0x7562da84ad12b6 0x13ac5fc85950329 0x5c45dc8bb6832b) (w 0x2182123c51f090a 0x986067824f01ce 0x24ca010c0210e5d 0x1b9a275c3cf0a72))) (q (q (w 0x14360ac88211312 0x44a29cc2091041 0xae44d1406f80de 0x17c555455380c6) (w 0x1b9e02f88b08ae7 0x1eb629082df0f6d 0x56c32189f90931 0x4f44ff8aad0572)) (q (w 0x4f651b846708ca 0x211c0c7803b0cc5 0x1ca2280c1590a02 0x1b4c2808287850e) (w 0x1b940a0873b140e 0x28dc34686b908ce 0x18bc2a680ff0bb6 0x1cea331c45d0042)))) (q (q (q (w 0x1a145e246e58c5e 0x55462186f70312 0x8323dac8af0a5a 0x16240c480a702b6) (w 0x4b43da8485095e 0xf7402082a9054e 0x3642053c29307be 0x1ad2096c7930602)) (q (w 0x116c66782a5192e 0x56e23484670526 0x56c106ca8f0e55 0x119c234840d025a) (w 0x17243fd8bb9014e 0xf7c02086e5140e 0x8433183b707ba 0xa962a680ff08ba))) (q (q (w 0x5542be8485115d 0x28d4199849308b7 0x116c24c4663866e 0x1194198832d0926) (w 0x153415286e50cc6 0x1f5a152c45d0042 0x3fc16a8ba70a02 0x1404106445b8636)) (q (w 0x1b2437486d308b6 0x119420684150daa 0xc6c2a680ff0bb6 0x18bc39d8a07063e) (w 0x836152845d0042 0xd3c1a987cd105d 0x18bc152873b041a 0x622106c45d0042))))) (q (q (q (q (w 0x96c0ba8589091e 0x1bbc37b86870d0a 0xf7c02082d90a62 0x96e27981d107ba) (w 0x1f5c152c4eb0e55 0xab412d850d08b7 0x7dc4248b1910b6 0xf741ef80410e6a)) (q (w 0x176c51b83b707f2 0x11a409c85cd0c0e 0x1cd212dc465081a 0x119412d833710b6) (w 0x1b7c257865e84b7 0x7dc2ac889d02b2 0x28b435a89ba891f 0x74424789c902aa))) (q (q (w 0x180c02084ed0ab2 0x9c412c83dd07be 0x2f2c46482b1076e 0x7dc2ed840d08c6) (w 0x2ec36f4463870a 0x9c430182a509da 0x5640c7803b0a1a 0x173422d81f7113a)) (q (w 0x1cac67f87c28077 0xe2c66c803b0e02 0x96c1bb8735070a 0x117401085b50c8e) (w 0xe0c39a42a5841a 0x191c12d82a508b7 0x117401085b5041a 0xf741dc865a84b7)))) (q (q (q (w 0xec1ab82db0aa6 0x105436c87351632 0x11a42328139081a 0xee18f831b0bb6) (w 0x96c01d837d0e69 0x842da820d0c8e 0x10bc372403b88ba 0x30bc6678538841b)) (q (w 0xa1c42d889d176a 0x1ae423581410e6a 0x10a421685db146e 0x1174010803b041a) (w 0xa1e278885a84b7 0xec106825b0e6a 0x333a12dc45d0042 0x267a152c89d039a))) (q (q (w 0x13cc394872b12be 0xa943eb8281033e 0xac41388259051e 0x1cd40fb83851192) (w 0x176c34686b90d2e 0x1734214842d084e 0x842da820d0c8e 0xec12d846108ba)) (w 0xec106825b08b6 0x1dc45d0042 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051161),(3,234198726703366148),(16,1153060607861137495),(19,628950013665689320725053964375),(20,66800826099900788803485832),(22,990907379897245849),(24,108312298430598),(29,76472970495040177075658839),(30,76473081297118850762317849),(33,47834259030023),(39,9076834016645348737198),(42,344407464882989339507764375013049402122302),(51,40133852299281),(55,55616491349509745386070151),(70,74357461319992925010387087),(71,999912927468396679),(72,633901772789344737757850484784),(74,990907380232790149),(83,1416263396513195526004816695702520842651385889),(84,2550308869),(91,14161494171),(97,68725651120160),(101,125906229338245),(111,10268893316),(113,1040449724912705683),(121,14429642884),(130,4169401049957944991765),(141,9372085527155850346583),(147,36556771960509388797419113993956671492),(150,172883715394652427316345681682945261772871),(158,20605305814635012872262219471449063449),(173,778591553250056572003825112439489149920818052543795167238),(175,454903698095767557),(176,88255274414896243519307780),(189,9076838540037728886919),(192,572019282331623525),(193,5131964674745080064610038390177879),(194,69826370846779),(195,8191286718314249896081),(202,9445872497398072705077),(218,8191286718314249928849),(220,62870636653088118829883534),(228,69827176046639),(234,2854839791048728841936334587344971256426192944),(235,567514580172357676),(236,1107986675551035542),(237,626470506219255790949660500104),(238,9445818463007429484711),(241,13221855373),(253,1139548152262303761),(255,131954080358574),(257,16107577488),(258,125357748822163),(262,9482765997090095751255),(269,10268876934),(274,1040451374381850759),(280,1112492474403037348),(289,104465954029718),(291,2576145825246207129019071120859172),(293,1107989974287294614),(303,633901773527669423097636700272),(304,16510263449),(306,1121523314164293729),(307,119859586490514),(309,1108009767241474203),(310,563017031214342189),(323,62129185620045),(324,16912982196),(326,140754200363189),(332,17114325164),(333,9445881518899099713708),(338,14905478173844776132661),(350,1787970838340345860),(358,1085491219885859022),(360,9335183030162929844424),(368,31133160660864922755940356),(377,74357129229057803783684231),(378,26297199087456973920190468),(398,1135030266031128724),(400,224306412503116),(407,418877101442646084),(412,140754468610253),(414,77380587633869427754893521),(415,1153060606586691772),(419,1035950524204638342),(428,38387453479846891496267846),(430,224854020571180),(431,572019280922140745),(435,5192923327529778987905855465693365),(440,2576145822525607485516946184781828),(441,633901773564567417593462243415),(442,8781650092015966797969),(451,4899242001),(466,139104395993241),(467,123709689569425),(470,8301967182756507205777),(477,234199826416320516),(485,6788973838407111000151),(498,9408961004756541432034),(500,122060220711062),(503,115462211281029),(514,8523210784),(515,14698111124),(524,1153060607929057440),(528,77380587548294986983768214),(540,4649011904371877331020),(541,3763397025106856566790),(561,23112782404965809044345464653984198505036748783640),(579,224307217989731),(589,9445872504553489572028),(591,1049450876786745509),(604,115461875736723),(608,130299712094256),(613,609139345669368572183893950536),(636,119688342123799251673227322),(646,3726584616047455150086),(669,9445872508951267287166),(670,77380144848956864553672879),(672,1148545463832322223),(675,4868370109736605151514842136494226),(685,508966136889860104),(688,1148557009375568105),(691,33854018585804027250196524),(697,1842020078028251145),(698,8892402627796626940069),(717,3763297930519475437572),(750,37782953708079925550268453),(751,20605326094566620234818683318875586604),(753,563017031214809165),(761,16846266557),(767,127008962584740),(778,137455464104083),(779,1157563659545428159),(784,633902378359595187678180262094),(787,1153061708313116862),(788,15302172813),(801,55528558632965),(805,213856219611140),(806,8560329672983143260247),(807,216055242866692),(808,218254266122244),(809,348490354683540554792830689534783064014873),(810,14765670469),(811,222652312633348),(812,3318039),(813,224851335888900),(814,7748447747163028619411),(816,145689183371308),(818,3252501),(819,108312969494662),(820,3350805),(821,108099036648620036),(822,3252503),(824,1143998427991883828),(825,1841985443277717510),(826,2875675),(827,1824010627857973264),(828,3350817),(829,3350821),(830,3186983),(832,3252519),(835,216057927548972),(836,1787960941393371154),(837,217707194990636),(838,213861052039244),(839,222105241501740),(840,14765711508),(841,216060075294796),(842,220458121805900),(844,33853944789827131569438764),(845,90714608631833),(847,3350847),(848,74355726983693402108239892),(850,3219781),(851,3252549),(852,131955824771184),(853,3318085),(855,120953057542197),(857,30830929165428868883472390),(860,222657145061452),(861,1139543212379906212),(862,217709342736460),(863,3219821),(864,69827377455136),(865,12684501024),(868,3318109),(869,3318111),(871,5192923329040788598340728522350617),(873,27112456241),(875,1148557009912430780),(877,8486470663287348805785),(878,463918595878494230),(879,59380406329364),(880,1031448572636463213),(881,9445872508951266631733),(883,29139205824517),(889,9187519001181518635156),(892,1139534414272954502),(893,16911933493),(894,18135842856281024290144260),(897,1139536614974398628),(901,16107307057),(927,2821358726574874240806849203814270311114997910),(932,810717210481524788),(969,463922444504809545),(970,463924093772251215),(971,69827377741886),(972,69825297276990),(973,1148536116574019782),(974,463922444504735766),(975,1071984270166614182),(976,572025879736934462),(977,1153061708313116883),(978,2213848004917117222918),(979,15101321420),(980,51682885394454),(981,1153060608667254932),(982,508963389520404559),(983,1148539965200285846),(984,17114521753),(985,572010485164728345),(987,60480052568134),(988,120960373399705),(989,192970331111500),(990,1148557008301686972),(992,9408979012007419617453),(993,16980353230),(994,17114521750),(995,4685909895568966672416),(996,139103322169492),(997,1108009217821393046),(999,1148522370933604502),(1000,123709152665801),(1002,1153058409979388088),(1003,10268876852),(1004,1112492474403037332),(1005,120960038019220),(1006,10847144938032102178822),(1007,626473224678613065226743316512),(1008,1116976830227611700),(1009,4685981958111276752969),(1010,1080948033208582196),(1011,3320765255823988736044),(1012,140754200223928),(1013,17181909173),(1014,103366442524819),(1015,99515802632324),(1016,9335137992517053161673),(1017,105015844151461),(1018,846777897163571333),(1019,1071984270166769830),(1020,9445872497398072647700),(1021,69825498669118),(1022,116010826121366),(1023,140204444491960),(1024,140204712927420),(1025,77380661434356521475252377),(1026,572019281996005438),(1027,119860861976724),(1028,136905708339353),(1029,122602056712224),(1030,55529364168724),(1031,12147925126),(1032,905307647808536721),(1033,10805018672),(1034,11879587900),(1035,1148553160883421371),(1036,135254830145686),(1037,1157563659545469103),(1038,69827377725500),(1039,136901613223960),(1040,55529364168754),(1041,1139511872942620820),(1042,1044961022799585444),(1043,81917643235364),(1044,68725651243059),(1045,136905708339381),(1046,45633759518740),(1047,572010484829143110),(1048,508960090515644448),(1049,83023128215684),(1050,1085493419378811016),(1051,201766424133708),(1052,33854018585810625662386222),(1053,53332622778385),(1054,9445881522749001547998),(1055,109961364504585),(1056,3800290512154428325892),(1057,76171182117838041390874820),(1058,139100905971886),(1059,55528894365734),(1060,76473782453516195873660961),(1061,1044961022799282309),(1062,454903698095915033),(1063,68727664902197),(1064,1564844),(1065,76171182117838041390874757),(1066,563012082606932016),(1067,67627213692964),(1068,101167217803412),(1069,7584186448),(1070,9335097462319832735945),(1071,56631627382837),(1072,1107986675550830740),(1073,8412544059460740612233),(1074,9335160511064878760114),(1075,508960090381426713),(1076,69827176570927),(1077,14430011540),(1078,140204578291884),(1079,68723033899040),(1080,563003283292422169),(1081,7583612936),(1082,40134322102294),(1083,508960089106333721),(1084,43985364631577),(1085,68727664943149),(1086,140754200355045),(1087,68727060471840),(1089,53327991848977),(1090,40136872591385),(1091,38085258954455229361668140),(1092,563017029805252677),(1093,13421977609),(1094,103366442524836),(1095,10847144911640803196933),(1096,136901345706132),(1097,436899746289025041),(1098,1955521518195108364294),(1099,88512363921416),(1100,9482747975546707083364),(1101,1157562001888608368),(1102,62129185398822),(1103,136901815607429),(1104,828761849185280148),(1105,136901815607460),(1106,136901949825174),(1107,69825297104947),(1108,1148553160883396798),(1109,1153060607593316540),(1110,1139547610426384537),(1111,38387896282777701094899756),(1112,238708374114467845),(1113,17114243225),(1114,140204511707358),(1115,55528894283784),(1116,9076599816268303269920),(1117,62126433706001),(1118,563000534983155732),(1120,572010484829044787),(1121,572010485164728352),(1122,1040442024908693639),(1123,436900845800652817),(1124,7583793184),(1125,999887088206897294),(1126,40134322102292),(1127,553977392339886100),(1128,1966129),(1129,74357461319995124302078087),(1130,4026794001),(1131,21103766303147813216090664335554265092),(1132,572024229395554336),(1133,1121531562716209305),(1134,9298019301845659697300),(1135,40135395950617),(1136,141304358969440),(1137,140204444106905),(1138,9445881522747255595061),(1139,84122774061188),(1140,495452589698629654),(1143,77077544414117043620905126),(1144,135254360244374),(1145,314470623664994976676645617668),(1146,432396697558696012),(1147,3320765255824928448516),(1148,140754603163873),(1149,60480052568102),(1150,1085495069049110703),(1151,121504558719084),(1152,1107994922089595015),(1153,1144046262788087982),(1154,38387490413869084560539692),(1155,463922444504735782),(1156,1071984270167023791),(1157,136904701452472),(1158,1044962122311188646),(1159,1035943925121204358),(1160,121508518387858),(1161,572019281996062758),(1162,828761849185206425),(1163,9445746396615486808224),(1164,16979574880),(1165,69827377872990),(1166,9445818456959444705440),(1167,563017031214735420),(1168,70428452356703584194543766),(1169,609122116483614184726271287369),(1170,828750302635278469),(1171,13154549853),(1172,136904701681848),(1173,846777897163571353),(1174,130299040931893),(1175,127005942497455),(1176,1153060608667295932),(1178,1148549856643383348),(1179,1139543212245459092),(1180,115461875736729),(1181,572025879736934494),(1182,1022418282630906004),(1183,69827377856604),(1184,8892371100950437871782),(1185,43985364615185),(1186,1040432680938946695),(1187,495452589698654246),(1188,138551150108844),(1189,8449437547608159715461),(1190,1108016912322150575),(1191,9445881522745175900341),(1192,9335183005970720981142),(1193,572019281995890736),(1194,1040435979876712623),(1195,1040435979876737174),(1196,6789077428895793078366),(1197,572019282331623472),(1198,77681785940469776760602760),(1200,56631627399206),(1201,463926292795432998),(1202,131953275027621),(1203,990902430484177044),(1204,1080995317645164735),(1205,136901949825159),(1206,139103322128532),(1207,8892375604550803497161),(1208,101165808427156),(1209,9445872504553489531099),(1210,69827377872958),(1211,77380661402831873436532908),(1212,77380587588826833874436300),(1213,1130533264211607716),(1214,77380587570812985120686244),(1215,140754200363223),(1216,136904768676024),(1217,9445872508401713160340),(1218,8486403092793753395252),(1219,14647106647829904506884),(1221,8855473082259450224692),(1222,62128917037073),(1223,12080619581),(1224,77380587593330433836695605),(1225,16980336836),(1226,563012082338275353),(1227,563012082606768181),(1228,84122639843460),(1229,43985364615193),(1230,1148557009912176828),(1231,631424986976067842365536960560),(1232,563009333827960868),(1233,508960089106317320),(1234,508960090381459488),(1235,1080994217999302821),(1236,140204511576175),(1237,609136625549358410579149946928),(1239,1837530776884428881),(1240,1010197459621102680942528020553),(1241,1130538760830238870),(1242,567488191557648428),(1243,1747451636101980164),(1244,387322213545590788),(1246,37480722248671019093557292),(1248,83417800127395165368287236),(1249,9187519006122944766025),(1250,9194307620),(1251,9445872508950931742894),(1253,1085493418036633764),(1254,68725651243067),(1255,118211594494087),(1256,633901773564562913994103758996),(1257,2089175),(1258,7674777890300112208007),(1259,65894131933376791251583111),(1260,1144052860663341242),(1261,139102315454665),(1262,120960373399685),(1263,14967038156),(1264,572019281996038214),(1265,572019281996062790),(1266,4169419068205819101192),(1267,62129319985199),(1268,572019282331623504),(1269,563012082741321796),(1270,572025879736918076),(1271,81915763957768),(1272,38386863166017186210103340),(1273,103366241058964),(1275,37480832969667857997201452),(1276,37480832969667857997201457),(1277,59380406067205),(1278,33853465129440271045066768),(1280,127008492937417),(1281,139103053758670),(1282,990902429678772372),(1283,8523595835),(1285,14905473675745324285998),(1286,563017029805285453),(1287,1139547610426384532),(1288,7674638251220450508936),(1289,8191322725117680476198),(1290,2324523968508660645906),(1291,68726255394893),(1292,138553499295951),(1294,8389361723),(1295,84030527453283572114432018),(1296,364833905914200072),(1297,76473745650163269699092592),(1298,59380406452269),(1299,121502545199136),(1300,56631425687559),(1301,463926291117498400),(1302,59380540940324),(1303,463924644199129120),(1304,1459210814321369092),(1305,59380540940356),(1306,55531578957860),(1307,558497487125069900),(1308,118210252128422),(1309,981902929958609095),(1310,33853944789819433645621292),(1311,120960709066900),(1312,1824027674583752780),(1313,1783495277937418316),(1314,436900846203641888),(1315,118210990350469),(1316,127006076666023),(1317,68726725247067),(1318,68722698330144),(1319,1108003719927685321),(1320,1153061709319905485),(1321,68727060865104),(1322,140204444623049),(1323,140204713124072),(1324,391853301903335431),(1325,1067478469435760772),(1326,56631426162767),(1327,14462814868921438027822),(1328,7674638256168252850309),(1329,140202431144134),(1330,68725651431484),(1331,1076486768202145926),(1332,1153045213558153369),(1333,139104932864184),(1334,563012083211083824),(1335,1153061709319880876),(1336,1157548812446998676),(1337,9335178533710866424028),(1338,122601385640006),(1339,139103322013844),(1341,5192923331761425261500518847054021),(1342,40878426356972696075192227474720342164),(1343,9076626844463339307143),(1344,905307647540011140),(1345,74357424376962982666748038),(1346,9187514494832574906515),(1347,101165338599559),(1348,508963389319012425),(1349,128106326491301),(1350,828750302635262087),(1352,8412544059460740612228),(1353,9335178527112722636981),(1355,120960977502356),(1356,8892375604550803300525),(1357,1153058409375654072),(1358,9187550532977523703905),(1359,1085497268072390820),(1360,1121526065091354820),(1361,1121523316177813639),(1362,855785094336774152),(1363,127007083077767),(1364,572019280922157135),(1365,1842020078028251140),(1366,232759931426677612220204130308),(1367,14765711556),(1368,125908847050953),(1369,8117472717124522098836),(1370,14430027911),(1371,1107986675349381159),(1372,563003285842878496),(1373,9224480049372071608498),(1374,68727060865077),(1375,14765670533),(1376,66498668558093459783843974),(1377,53327991848980),(1378,53330475188249),(1379,9076883578784056991945),(1380,1013431976714305617),(1381,9445881514501254799550),(1382,9445881516150522241214),(1383,1148550411231821977),(1384,1040449725517054102),(1385,8560320690527531335812),(1386,125908175888532),(1387,1153061708514320574),(1388,1108003719927685270),(1389,136904097587350),(1390,140754200355017),(1391,14094540948),(1392,68723033915428),(1393,131398552535110),(1394,140754200436967),(1395,1013431975908999261),(1396,1153061707440586897),(1397,135254830145734),(1398,1108007568553951367),(1399,1080994217999245484),(1400,122060220784775),(1401,136904097587335),(1402,1121531563320606945),(1403,1153045214429700177),(1404,1153054010859290831),(1405,9445872513349582594196),(1406,139102650998985),(1407,1153060607928795284),(1408,8560329692229227577479),(1409,138003609215111),(1410,125908846977172),(1411,1031445274437263513),(1412,127008023060630),(1413,125907571474579),(1414,9408979012007352434841),(1415,633902377437140872257697317017),(1416,54432134520902),(1417,62129789542417),(1418,1135039063399170237),(1419,1108007568822427783),(1420,7584202832),(1421,1044961021591625926),(1422,1085493418707771593),(1423,64987400661665223802036359),(1424,1126035161941237938),(1425,9187514498681872695496),(1426,125908847091913),(1427,1107983376009314367),(1428,1108007568822427798),(1429,14899929241),(1430,1139536065151279257),(1431,125907571515539),(1432,7416419867933875028103),(1433,140199679279254),(1434,9445746396612466040913),(1435,9335137994716412084412),(1436,968378385436033174),(1438,13503584177088541343783),(1439,140204713124024),(1440,136905372786872),(1441,139103322128580),(1442,140204713017569),(1443,123707407409300),(1444,16712007833),(1445,1013430876397371487),(1446,136904567234713),(1447,68915560935102387431063700),(1449,8707894651363544957069),(1450,936859236700397701),(1451,1040435979876712614),(1452,1148550411634647238),(1453,1837528577726980174),(1454,8707908163813707776172),(1455,9445872512250003816648),(1456,99516138307731),(1457,13429720619805472890917),(1458,123709689569481),(1459,1153060607929049296),(1460,101166211080255),(1461,67623992074276),(1462,8449626711987856973988),(1463,563000534513369133),(1464,131957436235919),(1465,1139547611433074913),(1466,6789090952341408063624),(1467,130298906689572),(1468,222109872128032),(1469,17593863929873),(1470,950360688592978068),(1471,125908511432852),(1472,1139537711398584407),(1473,490936345016475718),(1474,572025879535558743),(1475,139104932864153),(1476,4169428084752130842649),(1477,1153045214430617760),(1478,1567320846287716433),(1479,4685909891720273322016),(1480,53330340872217),(1481,9224493560170953719986),(1482,56627264954375),(1483,27203708975718360183545862),(1485,55528894382100),(1486,53331213099030),(1487,47833453633555),(1488,463918595274121235),(1489,495452590436966473),(1490,495452590638293065),(1492,1148557008368713906),(1493,9445872508950931742893),(1494,69520614010078284644802584),(1495,423386199231766547),(1496,120960373399686),(1497,4685936918815998287894),(1498,62127776063527),(1500,69826371084375),(1501,30830486416546749686530052),(1502,38386900045993434027507756),(1503,17114833121),(1504,124809335308436),(1505,53332622811168),(1506,1324114368627269641),(1507,1139547611097530583),(1508,1080990362929848399),(1509,4575211414528773963852),(1510,47830903496711),(1511,1121527164602867913),(1512,1026938368556441637),(1513,3800304027901716766738),(1514,77380587633861180880322673),(1515,508967237542551600),(1516,810731505945059460),(1517,436896997912944708),(1519,609123930094042306626582143049),(1520,1783478785128718412),(1521,906210496653181138926179958844),(1522,9408965512754617893036),(1523,120959769190533),(1524,990907379897245829),(1525,55528894365704),(1526,572025878663061566),(1527,1148550411634647206),(1528,37783101318059662709833774),(1529,74357424264358696855126150),(1530,436899746758729745),(1531,851250156950921317),(1533,1062975421308764293),(1534,99517749035161),(1535,12148048025),(1536,139103322169540),(1537,139103322169477),(1538,999917327125627030),(1539,2576173062647228351553522205532213),(1540,68723637919792),(1541,4685936917166730846270),(1542,3800267998004917886980),(1543,53330475089945),(1544,68723033915397),(1545,120959433744517),(1546,29140279427077),(1547,40135395934233),(1548,1139547610426384585),(1549,1035941177416278183),(1550,238717170677358600),(1551,17181909145),(1552,1153058410315260105),(1553,563012082741321781),(1554,69827377856572),(1555,633901773564567414846697013301),(1556,4685981958111746515017),(1557,55531914469381),(1558,105009870405657),(1560,1035941177416278159),(1561,7583809596),(1562,98967590576277),(1563,563003286044237904),(1564,68723436593188),(1566,572024229798355023),(1567,3689691126247949647876),(1568,572013783632502857),(1569,6778363912),(1570,56631627538439),(1571,8523726907),(1572,831924723608170158330560585737),(1573,8302034753246343725201),(1574,68726725271643),(1575,15053106176229332729888),(1576,68726724976693),(1578,77380144848951916751347888),(1579,1843415),(1580,222109872152620),(1581,7268845915344198598789),(1582,584376917884791655969253130412),(1584,67627347927078),(1587,56631426015279),(1588,882786897335402528),(1589,999908529421893767),(1590,30528697710525210650066981),(1591,47830433693703),(1592,62126567923729),(1593,123616465476733266517180420),(1594,15436406927),(1595,97867676172414),(1596,15053115169133661093947),(1597,441403896880578610),(1598,572025878461669447),(1599,572025877991931983),(1600,77380624540805693033742352),(1601,1148550412104376542),(1602,140203907670241),(1603,68727664844845),(1604,1324114367955927046),(1606,9408979020254092533908),(1607,68726724984891),(1610,33538326241288),(1612,55528357306373),(1613,1139534414205665352),(1614,8389492795),(1615,255042852133805447219348078631),(1616,9076843046387410583687),(1617,2515298598551167508531403343396908),(1618,3221397509),(1619,9445746397716005101769),(1620,140754603188465),(1621,59926403907592),(1622,9335083949869669654692),(1623,1044961022799741061),(1624,217710886076465),(1625,13429788191944442880044),(1626,9335137994714801275044),(1627,126455515504783),(1628,139105066926284),(1629,34088417624109),(1630,108307734405127),(1631,9408915964911775596741),(1632,1085497268072390852),(1633,76473118411324069168709764),(1634,108099036849946628),(1635,2048679367945111746237969937350662),(1636,69827377356839),(1637,1139534410984439832),(1638,360328107061862407),(1639,222105442885678),(1640,563000534983155748),(1641,9663946777),(1642,77078245453459833968918681),(1644,10805780496),(1645,563012082606833700),(1646,633901773084934043534945067157),(1647,123705863905296),(1648,508963388110798895),(1649,224859053506566),(1650,10134634628),(1651,1237124),(1653,490925348289396781),(1654,1819524076835577909),(1655,76473450434700800018735264),(1656,69827176136751),(1657,69826572550191),(1658,140199679279127),(1659,10134536324),(1660,75868987556423631027691686),(1661,123710025187532),(1662,9335137992517053178016),(1664,9335178533710396661980),(1665,5192923331459230659548212936605783),(1666,77380587588826834210005192),(1667,29319956398883712532529156),(1668,9445872513350387933409),(1669,62129655373872),(1670,1148555360443424943),(1671,1148555359906676908),(1672,981896882443313287),(1673,1026944422246555796),(1675,70126184003803232857030790),(1676,1112516666678870180),(1677,9076694401757962453124),(1678,1085491219885859020),(1679,127005539819670),(1680,9445818456959310471328),(1681,9076626844464211763347),(1682,9076870067983295602854),(1683,77380587588826834210087065),(1684,508966136889974817),(1685,75869282704328803736100958),(1690,9445881522749001294014),(1691,53327991832593),(1692,1076464776895651990),(1693,9187523510829667180641),(1694,1153058410315161801),(1695,103915929772164),(1696,8560320698774204096645),(1698,633901773749088905377800224956),(1699,29139474219027),(1700,76473819464168312550514860),(1702,1153058409911549976),(1703,140754603188319),(1704,1153045214430617801),(1705,127005942448278),(1706,101165808427144),(1707,136899936329864),(1708,76473634969701022371283040),(1709,37480722248671019093557285),(1712,37480722248671019294900268),(1714,51683154124822),(1715,53331213099028),(1716,8707894651363545030829),(1717,127005539819655),(1718,32988906012717),(1719,40135395950599),(1720,1819486138852032549),(1721,138001461330070),(1722,8560226109437932413063),(1723,9408947465916085747862),(1724,508967235126427693),(1725,69825095983126),(1726,9408879922918737887377),(1727,29140413743109),(1728,10201341985),(1729,1148554809681158351),(1730,77379554490089513927573649),(1731,139104932995303),(1732,32989308690452),(1733,38386973832973025118666756),(1734,1153060608063275196),(1735,1107983376412098710),(1737,8523301069145355100184),(1738,38387564196347825541611540),(1739,77380587588826833874542796),(1740,53327991832584),(1742,4685927911614461452308),(1743,314470925711950895705003073556),(1744,21103786617748089350919562718278434860),(1745,8855337936885219794964),(1746,423386199231766535),(1747,626472924587516475052981297332),(1748,67294236325151776657194310137004228633),(1749,14161658060),(1751,9335092958720138223796),(1753,8302034753246746378385),(1757,62129185398792),(1758,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739531,get4 s2739531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c086806b071d 0x28dc3628aab08d6 0x1c4a12dc68d0642 0x153401d85db027a) (w 0x183c50380a6827b 0x4fc1fc87270c16 0xb6e1db846908ca 0x1cea22dc03b0e25)) (q (w 0x282a096c3dd025a 0x331c2c484851b52 0x1fec5dc840502b6 0x35c096873b140e) (w 0x10423383f908b6 0xb6c1db83dd07be 0x1174010862f027a 0x2ee2096c03b0a9a))) (q (q (w 0x281c2e487fb014e 0xedc096813f0e4e 0x18bc2a6803b027a 0x1cea053c45d0042) (w 0x843178469171e 0xec6c080a708ba 0x29c6c08bc2814f 0x27e44fd40a78076)) (q (w 0x96c02f8643021e 0x4f6217873a825b 0x1174010862f014e 0x28ca0adc735014f) (w 0x35c3568bbb1462 0xf7c55584ed0082 0xedc321860307ba 0x103451b846304e2)))) (q (q (q (w 0x119c23488311192 0x56c6c081f70bb6 0x191c2e686070076 0x117401085b5014e) (w 0xdf46c0846882b7 0xe0c143425b8e6a 0x2f0c09f8721050f 0x29c01d825b02b6)) (q (w 0x1c8409f812c82b7 0xa042798a24825b 0x1a9c34b82a51462 0x10b45f0868d0d72) (w 0x190c1c282590852 0x2324158846b0e26 0xec0968a3703ee 0x56c21480a7085a))) (q (q (w 0xee01d8d810bb6 0x29c01d82870e69 0x10bc3e3403b8e62 0x32940f788ae814f) (w 0x29c46688d70f26 0xf7c06b813f08d2 0x2f9c661412d885e 0x14b20adc2c5160e)) (q (w 0x1e6412dc60b03a2 0x18c15f42818afe 0x271418942878606 0xb142ff84d3029e) (w 0x12ac24484e8854b 0xad4276814f0952 0x1a44a1855f031e 0xc1216dc2ff03f2))))) (q (q (q (q (w 0x1e4c16c83b50caa 0x60e1d1818288b7 0x2a7a231c5990951 0x2a04188448f829e) (w 0x2ac41da83dd05a6 0x11a4206837717ce 0x124e59782c508ce 0x1cd224cc4d319a9)) (q (w 0x13ae22e80210c5e 0x22bc0f78c950565 0xf743c983010e76 0xde45e583b707f2) (w 0x11a42338bc30bb6 0x13ac09e84eb0e56 0x4f4418872a827b 0x28dc19b885a89d7))) (q (q (w 0x1cac2ed838508d6 0x4f4275842d0852 0x2c1c24c8ad2827b 0x33641628be71562) (w 0xac23183d08933 0x1ec00780970052 0x1c041cb808f0116 0x336424c85f50f86)) (q (w 0x1734317873503f6 0x124c213842f0e76 0x8409e82c5165e 0x2ea209ec03b08ba) (w 0x17c64441fb841e 0x364555814f145e 0xf8c1628cb50b06 0x19f4393875b07ba)))) (q (q (q (w 0x1b643e38379069e 0x176c5c68a370da2 0x1cea231cbc308d2 0x1c4c3958bc3025a) (w 0x119c23183b707f2 0x43c1138714825b 0x180c05d8271045e 0x53c2c98bc100ae)) (q (w 0x137465a84a30626 0xf74169812d058a 0x18bc2828463076e 0x11a41bb8467081a) (w 0xec22e80210e6a 0x1984036412d827a 0x6340c48015034e 0x1c5c152871f095e))) (q (q (w 0x329400f401585a6 0xaec0d581a700be 0x1a7435286870c9e 0x74400a80d7052a) (w 0xf7427680410ab2 0x9641db860307be 0x23241588bcb04e2 0x191c30385cd03ee)) (q (w 0x1534418838b06fa 0x2f0c2068377025a 0x16d42ed846708d2 0xec246845d0042) (w 0x83439a4015827a 0x64434f8294803f 0xe0c12c85df135e 0xac413885cd0fbe)))))) (q (q (q (q (q (w 0x15340fb88c90c8e 0x10bc2168429003e 0x842da85db002a 0x5601d848d08ba) (w 0x5c1dc805d0c95 0x2f6c36883dd060e 0x7e51b841505aa 0x284326817d001d)) (q (w 0xf642518d8b059e 0x1ccc47984cf0912 0x18c036c2d90e76 0x7c19983030612) (w 0x5409f85db08ca 0x84317803b0a0a 0x123c0c7412d88ba 0x4f616c83010e66))) (q (q (w 0xee41408a2901b5 0x4f41ee83e30b06 0x1bd439d8a070da6 0xdfc35c86950cde) (w 0x5409f812d06f2 0x84317803b0a0a 0x54c0c740db88ba 0x183c45780630552)) (q (w 0xc7c09f873b00da 0x14141db879307ba 0xec06d873b0b92 0x1174010862f002a) (w 0x76c194406d8e56 0x5a438089db00e6 0x33c0668599001e 0x32d449b89930946)))) (q (q (q (w 0x1b41628b2f09ba 0x540a0803b0a0a 0x64c14a406d8e6a 0x1bdc35f869f1966) (w 0x7443c985310dde 0x7c156831f076e 0x216c20683371092 0x176c1c28bd708ca)) (q (w 0x60c194401f83ee 0xb1424c899308b2 0x5042e6872b0e02 0x191c30385cd003e) (w 0x117401085b50a9a 0xec246801500da 0x8042c78d0c81b7 0x27404b8ad50366))) (q (q (w 0x22c1cb807b0052 0x36c3e187010e56 0x191c30385cd003e 0x842da806d0a9a) (w 0x4e401d848d08ba 0x4fc38980150282 0x26a458c401f802a 0x191c2e684270e6a)) (q (w 0x5400f8461041a 0x5622e80210b6a 0x297a00fc51f1771 0x2e944b18693039e) (w 0x1b60f3857a8077 0x2f8206dc287060d 0x196a096c0db0d4e 0x195a09ec0bf017a))))) (q (q (q (q (w 0x1b8c38e41539162 0x1b8c3a841838c7a 0x60c38a41a78c7a 0x6ae16c88848307) (w 0x8820edc0150e5d 0x160c1dc8a29112a 0x8363c9879d0b0e 0xe4415f81f51829)) (q (w 0x1a4c35e86c70d4e 0x8be1828307065a 0x1eaa140c4350866 0x245453b89d10942) (w 0x18f420f824f019e 0x29741174287841e 0xa043c98583076e 0xb640358879045f))) (q (q (w 0x5437181a71322 0x21020d3c63d0a9a 0xae415687490522 0x2584621888503ce) (w 0x1d04329806b1742 0x176c0d3873d130a 0x60c31e80150b6a 0x60e13881db074a)) (q (w 0x18f43a186e30ee9 0x180428582d0834f 0x107c0d381831262 0x20fa0c1c1db0c7a) (w 0x36f467781a78292 0x309c16c84270502 0x1c5438b871f041a 0x123431e854d002a)))) (q (q (q (w 0x173c2ca8b3704e2 0x1c12106c41f1a02 0x4e40a482b303ea 0xad46de81ab19fa) (w 0x34042e78b3704e2 0x35a462e4281883e 0xa061408732852b 0x164c2ca820d052a)) (q (w 0x141459b8d0106e6 0x18f420f83a50306 0xa1c389418383b6 0x31e2106c1db0306) (w 0xae452e88410cb6 0x121462289631886 0x21e43988295865a 0xb640358ba10356))) (q (q (w 0x14ec399872b054b 0x76c0c1863d041a 0x33f40d38304841b 0xa0438b871f05b2) (w 0x173c1b382b51b7a 0x141459b8d010b2a 0x107c0c18287041a 0x1fc20c1c1db0c7a)) (q (w 0x2d9c19441a7883e 0x69c31e841f15f2 0x76c0c181a78756 0xc846718cc28307) (w 0x2e8c25b848302e6 0x21e415a832d06be 0x2ee416c81ab1742 0x1a466f420d8a3e))))))) (q (q (q (q (q (q (w 0x120423b842708b6 0x1c9a140c41f1a0a 0x1c8438a8c2911ca 0xa0620f82810e3a) (w 0x1eb413982470eb5 0x22740ac819511ca 0xa043aa873d0ea2 0xa5412f4281883e)) (q (w 0x5643a4425f8eee 0x196c35682bf1852 0x6340c78173003a 0x21e4196825f03ee) (w 0xb640358ba10356 0x2f4a12fc0150bb6 0x7dc3fc8195017a 0x97c3aa873d0ea2))) (q (q (w 0x76c20f81830502 0x97e3e08a6e832b 0x1c9a140c0cf1305 0x2eb4614851d04be) (w 0x97e38e87210e2e 0x1cac143c2a51231 0x540ca828104be 0x6560ed841f0306)) (q (w 0x97e20f81470831 0x1ef45ea82711025 0xa960fb82818b9a 0x12045ea83391971) (w 0x358215dc41f1716 0x2c645dc8339833e 0x147c1af81d512b6 0x97c39081f71996)))) (q (q (q (w 0x97e246841f0bb6 0x2c645dc84350671 0x2440eac1d512b6 0x7dc152875b0a3e) (w 0x107c2ed825f0eaa 0x8bc3c5425f891a 0x8be16c8745177e 0x1d240b98157187d)) (q (w 0x7dc10688df031e 0x6ac43c832d045e 0x176c16c8ba100d6 0x16d424684e9002a) (w 0x60c0ed819504be 0x147c0ea83ca841b 0x8343aa81f71936 0x176c12f80ff04ae))) (q (q (w 0x76c20f81830b6a 0x2ff20eac195091a 0x1eac53b859d0942 0x107c39087e50f72) (w 0x204c15d420d8432 0x7dc0678aff04e2 0x8bc1408726845f 0x204a117c1f7083e)) (q (w 0xddc4de847d035a 0x2c645dc84270662 0x147c1af87e312b6 0x176c10681f7045e) (w 0x356a106c48d083e 0x147c4ad818f1772 0x1cd448c81f706f6 0x1ac0d58879065a))))) (q (q (q (q (w 0x542ed82d9041a 0x6540ea872b091a 0x27da0cac1db0306 0x10cc30489f91976) (w 0x301c51682b71792 0x1e2c0ac885f174a 0x2e6a0eac7450eee 0x13cc53b8c0d0176)) (q (w 0x217c6158a2d056a 0x1d2c44e848502b2 0x51c564420d8efa 0x1f8c58c871d084e) (w 0x754106851f1852 0x54143841f0bb6 0x76c0c181950c62 0x91c28f8c4683ab))) (q (q (w 0x7dc42381590f5a 0x1d5439e87510eb6 0x654318818303aa 0x33c68941d583b6) (w 0x6ac14a8878841b 0x8343908ba100d6 0x83616c87770f16 0x5459682870e4d)) (q (w 0x76c0ca863103aa 0x6a460b871c848f 0x2ee419889bd165a 0x30a41af895b1632) (w 0x8340fb82470a3e 0x65431881830bb6 0x327a0eac1d503b6 0x12cc5dc820d988e)))) (q (q (q (w 0x60427984f113c6 0x1d443ad84850a3e 0x18c40c181d50eaa 0x1e4a0c0c1db032a) (w 0x160c1bb814b1696 0x2c4c5d18b190e22 0x128c2cc8b4283ab 0x216c18184ed056a)) (q (w 0xee45148b96848f 0x1e7422d8583076e 0x52c23c84270f26 0xddc1c083890e22) (w 0x107c0ea8521048e 0x7461f414b85b2 0x237c0c7838102e6 0x2e8403581ab10f2))) (q (q (w 0x52c39341d585b2 0x12343c581f703aa 0x91e0668ad28297 0x19e40d681430565) (w 0x2c641988321137a 0x256c0ea8b131772 0x1cd40fb835f0a3e 0x18c400a85db0296)) (q (w 0x24c0c74143891a 0x6b40d4838d0566 0x2aa434989bd0d8e 0x2ee44ad8b190662) (w 0x1d6c049c51f03ee 0x60424681430eaa 0x542ed81950c62 0x76c2da818309d2)))))) (q (q (q (q (q (w 0xad44be41438e66 0x52e42d899b09da 0x31643638c710719 0x13cc27886b90d26) (w 0x63a0c0c5590aba 0x1a4c0d486c71892 0x15741988aa9137a 0x65628f8bb912b6)) (q (w 0x1ddc39087f90fc9 0x2d946ba41d58176 0x349c4f1800f05a6 0x107c5f38671018e) (w 0x2bdc58c425f9306 0x1c9c048c51f0122 0x2ec3fc82a504be 0x107c4c181d503ee))) (q (q (w 0x76c2da84e30e62 0xc620eac1830286 0x15c4c9825f96ca 0x56442f818f056a) (w 0x13cc278820c8503 0x256c4f188fb1772 0x7dc3a5898b041b 0xacc09c8a04850f)) (q (w 0x28cc276860304e2 0x1ee453b8595056a 0xa560fb841f019e 0xa54393851f0419) (w 0x60c0a18281050e 0x1cc40fb81db0c62 0x60c27181d50e6a 0x12418741d58b6a)))) (q (q (q (w 0xb04007820d8632 0x25e406480d1073e 0x1ddc3fc8d510e8a 0xa064c180bb083e) (w 0xaec640813916f5 0xa040fb82a50122 0xbfc00a89830176 0x60c39a4091883e)) (q (w 0x147c5dc81808503 0xbfc00a87ad0e76 0x138c0ea80910c62 0x76c0c181430b6a) (w 0x1df20c0c28103ee 0x18c414081810126 0x176c27181d50122 0x50c17f80150b6a))) (q (q (w 0xca2048c1db0306 0x264c2fe85111aa2 0x107c5588595058a 0x6060a181db0122) (w 0x12a430181b71869 0x86439d895b09da 0x1c9a0dbc1f7058a 0x1cd40db80930ce2)) (q (w 0x123417f80150bb6 0x2ac42cc8595160a 0x3dc1264093883e 0x75600a8918836f) (w 0x24c39a81f7032a 0x24424681810c62 0x60c00a85db03b6 0x246399814305fe))))) (q (q (q (q (w 0xca2049c3b9175d 0x1ef43188b0f161a 0x2d142898511083e 0x6062be8ba28287) (w 0x7cc13c8ceb12b5 0x7b46518cf28307 0x18c440141918322 0x7b62a48d24832b)) (q (w 0x16d41d28195004d 0x76c0488b81002a 0x180c4d38236804f 0x1be44698844832b) (w 0x76c59680268503 0x11f214ac713050f 0xe641b48579102a 0x9c452d800905f2))) (q (q (w 0x35143fb8a731782 0x107c1eb8d4911fa 0x5e429b85b10c7a 0xa7409581e4854b) (w 0x792095c1791a3e 0xabc147824d024a 0x4ac23e41258272 0x15a42b58271024a)) (q (w 0x16c431e8a730c02 0x1caa092c1790a6e 0xf4c16982b5110a 0x4942c98595099a) (w 0x14dc0bc8295054a 0x2442d88bab138e 0x76c20f863d041e 0x8ac4974125804e)))) (q (q (q (w 0x894007412b841e 0x36342e7850b099a 0x5e409586010c0a 0x3442d889c70a6e) (w 0x24431e81250192 0x4960ed8027083e 0x8ba093cb35024d 0xdc2112c7270c62)) (q (w 0xa4406a8da10c12 0x190c15681c51a3e 0x310c0fb835f108a 0x9c403587310e6a) (w 0x1c82117c72b041e 0x73c0ba4225844a 0x195c32d86831362 0x7dc1af864311be))) (q (q (w 0x42c06b87310e6a 0x180a152cc6f00d6 0x167411781950682 0x107c4b68a770b2a) (w 0x49414a81d5004e 0x1caa117c09103b6 0x75411780bb054a 0x49404884ad052a)) (q (w 0x6561408194824b 0x69e09281a703b5 0x16641df82c10329 0x29dc2c785950b3a) (w 0x6da0cac41f12da 0x4ac42241b782fa 0x203c46287008257 0x43c084806501aa)))))))) (q (q (q (q (q (q (q (w 0x2a9c380422f8176 0x654117813b101e 0x9c04881a70e26 0x9e0ed8125050e) (w 0x49630184a1046d 0x2a4c02a85eb0951 0x6561168055851e 0x545c081430235)) (q (w 0x211208dc0270122 0x36f4092800f02f6 0x16741e083bf059e 0x1ee453b858f0b2a) (w 0x49620f8489019e 0x133c28281dd19f1 0x4ca0a1c4891a02 0xdc41e98427016e))) (q (q (w 0x3dc0078011059e 0x23468f80d501e2 0xab409c828f0522 0xd7c2d8820f0566) (w 0xf5c390822503ee 0x50c08d81250912 0x24401381db083e 0x4e400c8126811b)) (q (w 0xacc0c7814b0216 0x7dc1af822901aa 0x246439a892f1a3e 0x50c046806b041e) (w 0x244013841f002a 0x46c422828304e2 0x59c5fd401583b6 0x2366b5800e8033)))) (q (q (q (w 0x12242d8820f0c2a 0x64048811b004e 0x211400a85f70bde 0x9c0ed811b0912) (w 0x28404640158122 0x7145e2867f0c9e 0x12744d5408d895a 0x6742e8860309da)) (q (w 0x18c02e816f011a 0x16c4107818f0312 0x244244872103ee 0x59c0a7841f166e) (w 0x17608d802702c6 0x17403588d1031d 0x5459b89f3029e 0x76c08d8125083e))) (q (q (w 0x24200ac091004e 0x932031c11b0256 0x5f407b842100aa 0x17400785b1041e) (w 0x34406484890b6a 0x540318b3703aa 0x107c048811b024a 0x1cfa02ac1db004e)) (q (w 0x16c41078249032a 0x354407842102fa 0x1ac466810b0272 0x18c59b81d500aa) (w 0x16d41eb80150176 0x76c08d841f0912 0x563958091004e 0x36bc0ad85f50041))))) (q (q (q (q (w 0x122416284a31702 0x54013809109a6 0x2d94177830e8043 0x259c4c980c9001e) (w 0x840b381db083e 0xb1426984a30a26 0x9c24480150bfe 0x8639b80158122)) (q (w 0x18e460f40279692 0x9c27384e500ab 0x17621787e2804f 0x4fc23483850e69) (w 0x9c65487131a9e 0xbd441740638e5e 0x11a41bc837f0e76 0x2fc05e813f05b2))) (q (q (w 0x2364b181731ace 0x194435e837f060d 0x5cc046842d0852 0x359c4b180bd017e) (w 0x1c4c398806b05b2 0x195c34187dc811b 0x2f405f88f301b2 0x1c7c6b3842f00d6)) (q (w 0x153404687750f0a 0x1c9c02e8720811b 0x28443b87348143 0x4146ce40b785b2) (w 0x1dd43c2871f0efe 0x3562046c08d016e 0x1cba05bc4e51852 0x18e0138063011a)))) (q (q (q (w 0x1c8c31686390141 0x28631c8736811b 0x21dc3c3411b802a 0x195c6218c58824b) (w 0x10bc05e80bf1816 0x258c0b9878b1b46 0x18b443b877700d6 0xb64046811b024a)) (q (w 0x46e0318027002a 0x1e143bf81051b29 0x1c7c3168639027e 0x5408d87810eea) (w 0x1dca013c063004e 0x18b431c85a7016e 0x9c3b587690ede 0x1ca4395801500c6))) (q (q (w 0x1e3c6148786804f 0x16da05bc77900c7 0x1b8c3bc411b96be 0x340a092c63d002a) (w 0x9c092863d0dc6 0x2efc614878e824b 0x543bc8787002a 0x2da08dc41f0236)) (q (w 0x139408d863b0c62 0x2de0138015024a 0x2d7c5b986e309c9 0x1e043ba811b8c76) (w 0x9c20f8015016e 0x1d5c08d8750816f 0x9c20f8015016e 0x1394367881e816f)))))) (q (q (q (q (q (w 0x18ec5358b5f16e6 0x2dc3a387430e7a 0x9e00a8027083e 0x2de01387eb0041) (w 0x1c8a050c0150142 0x191c1c288b310f2 0xb64013876f0f0e 0x46e0508015016e)) (q (w 0x163c3ec85f9079d 0x496067825511b6 0x288a046c08d0e35 0x49e16c842f10ee) (w 0x11a449183850eed 0x94410785a7024e 0x30a43b94127827e 0x23409387690eda))) (q (q (w 0x139408d862d024a 0x9c00a80b70142 0x1fac3ab408d8e66 0x2860468027002a) (w 0x1d5421782510795 0x28431686390eb6 0x2343ab87530e9e 0x1e02013c027002a)) (q (w 0x18c43ab877900c6 0x9c05b863b0c7a 0x18e45728027802a 0x27944d140638042) (w 0x1c02046c38503ee 0x307c5c040a18282 0x16ea05bc0270042 0x2dc12880270b46)))) (q (q (q (w 0x227c3f740b78042 0x9140bc88451046 0x168c128820f12d6 0x46e013828f1702) (w 0x46c6c088d10561 0x1d44cc81168237 0x4965438d5701ce 0x20ec380825319b2)) (q (w 0x1d44734127885e 0x2a1c10d811d022e 0x18b4093873a80eb 0x2dc031872f0236) (w 0x2e02031c72b0042 0x29ac5078cdd115a 0x8403180270c76 0x90c30d8a9a804f))) (q (q (w 0x3444a540638f3e 0x2f3c30c8adc816f 0x306c121411b9402 0x6ec2b08518824f) (w 0x228c36b899d093a 0x1842095c28d129e 0x90c602828f084e 0xe842a585748287)) (q (w 0x213a0a5c1970646 0x105c23c415b89da 0x111456d417b8882 0x91c1e6419581d2) (w 0x11246d941a787aa 0x1dec41a875883ab 0xd4458841db8ee2 0x14c12641dd94ba))))) (q (q (q (q (w 0x8be1b58576844b 0x91e2448a490999 0x26ca12ac3610651 0x3d400742818b16) (w 0x4340098108850f 0xa360f78a4c8027 0x9d45de4295827e 0x287434542a584fa)) (q (w 0x14c5f740c38186 0x9fc6b642bb96b2 0xce62ce8ade85eb 0xb6a1b3c40f0641) (w 0x1bb428142db8712 0x1f5c119437186ba 0x129a1b9c21904e2 0x4ec46a438989a2))) (q (q (w 0x35405d8860871b 0x12aa1c8c10d021e 0x88c0a7858102b6 0xca20adc27b044e) (w 0x2b921cfc453089a 0x6940c443cb8c7e 0x2c620aac155145a 0xfd41ee43f9870a)) (q (w 0xccc1974415876e 0x13bc2aa80da865f 0x108619b88f48833 0x29b2222c7bb086d) (w 0x10342f4445b83ee 0x118e15a849107aa 0xbea23bc3550fcd 0x107448b447986c2)))) (q (q (q (w 0x12465208c58891f 0x2321fcc51f07f1 0x16cc1f3449380d6 0x12762078a4a8933) (w 0x1a250c41708f5 0xed41dc83d3197a 0xedc2198da48967 0x2fc05e84130cae)) (q (w 0x18b44bf44e98d92 0x13c605d892689d7 0x1b7a279c4df1085 0x203c1e9450189de) (w 0x147c5d14503881a 0xedc62683dc8a17 0x148621484648a33 0x23e2248147011d))) (q (q (w 0xbc42cf84090651 0x133c58a452d8912 0x59c00c89f3094e 0x12a2298c489059e) (w 0x9aa29bc2290be6 0x2c8229ccb610782 0x3341e8453b8ba6 0x12146338a2a8a97)) (q (w 0x2b7c24f83d08aa7 0x15864148820893f 0x260a0a0c14111a9 0x29ec2db456995f6) (w 0x1eac2c785950682 0x21d22b5c3cf07aa 0x1044235457581aa 0x33422bcc37f0aef))))))) (q (q (q (q (q (q (w 0xcc609457b84f6 0x162e1628ad28aff 0x136c2efc5070945 0x162e2c58ad48bdf) (w 0x15fa2f9c44f1651 0x336066802512ba 0xf8a2fbc1f71811 0xbc1e845fd885a)) (q (w 0xf9a302c3bd0066 0x18262d784c506de 0x18f61b5836f07d1 0x191e02d803f0219) (w 0x1074325c4170651 0x107469046538afe 0x6b40d282b28cab 0x12e61e084b8835b))) (q (q (w 0x11ac2338351071d 0x197e13d8560871f 0x1f2a330c32d057d 0x2ca2331c3bd0b66) (w 0x12241c4443d887a 0x19be2278dbc8713 0xf3a2a5c2c70a95 0x2f1a338c3c10192)) (q (w 0x684113467989c2 0x2bc007467f8346 0x11d462d4683805e 0x2452342cabf07a2) (w 0x3c18680b3093e 0x11d408b8a8d023a 0x29c2059c3cf1272 0x228448a8a8d1516)))) (q (q (q (w 0x2cc2ce83c1001e 0x3345be86848167 0x137c58d40b38166 0xc363eb83ce819b) (w 0x11fc23d83990c95 0x51c325c6550f4e 0xb1427946858c7e 0x1a1e2c7858d0fa2)) (q (w 0x16ea34ac635183d 0xf3234bc0ff103e 0x1a766de83290846 0x1a7e3e182a11a69) (w 0x20642278a3b07d9 0x3082227c3bd15fa 0x3ec22746a58c72 0x1ad600480d2889f))) (q (q (w 0x15a2166c3990599 0x18ec601866317b2 0x198e17b8ab48733 0x157a35fc4db0b6d) (w 0x100c2cf41f183e2 0x2be05580af07d6 0xbea201c5071981 0x1942283ca63162e)) (q (w 0xbe202dc06100b6 0x11aa030cb590576 0x21c09742bb827e 0xb142cc84f28d8b) (w 0x1a9c06d44f395aa 0x1b1e22a83288d4f 0x113a367c0e91021 0x1e4540444f8b66))))) (q (q (q (q (w 0x96e12d860e8da3 0xde430583570605 0x18bc52843578862 0x1b5617b8ad08863) (w 0x16cc10b80f50491 0xfae40583ea8db3 0x1b7e579883315b5 0x102a35ac00d0d69)) (q (w 0x1882018c3cd0062 0xb3c51f440b8ba6 0x2afc36f86908c43 0x3e417946e3877a) (w 0xbce0f0854881f3 0x1b9616380f31611 0xbd20eec34f03b9 0xd2a1a7c87b0b02))) (q (q (w 0x76c3c4434b96a6 0x16c41778ca083b7 0x8cc120865c85df 0x784126465d841e) (w 0x16c40bc890903c3 0xca44b782f88dd3 0x9341b5890301ea 0x175c006890d098e)) (q (w 0xf042cf886d04d2 0x66c2d88489041e 0x32432e45d78332 0x167c13582630bae) (w 0x83c24485b10782 0x6fc064823684d7 0x5e40ce8163094a 0x175e135820f0912)))) (q (q (q (w 0x187c252850905e5 0x9242cf819d045a 0x2ac05886e9049a 0x24341b5826b041e) (w 0x16c424485d7098e 0x12940df82368a13 0x217465c465d82c6 0x1bd44ec8bb08deb)) (q (w 0x3d405a82f90b3e 0x19740ce85410dd2 0x2434263836b0a12 0x16c4006826b0bae) (w 0xca205ac20f0912 0x167c1df8dbd0bbe 0xbe4028824d04d2 0x2a640ce820f0986))) (q (q (w 0x14d42d8848911fa 0x130e0b3800e84d7 0x212c007450982fa 0x14260be85090baf) (w 0x122405a826b0992 0x59c2eb426b8b62 0x142426344c9801e 0x14262d880b50912)) (q (w 0x58c32e83c9094d 0x240c30f82990b3e 0x243402886e9049a 0x83c24484c902fa) (w 0xf2628485b1016a 0x9ac1778d41001d 0x2d424485090792 0x122405a84c884d7)))))) (q (q (q (q (q (w 0x16c417b8ca0816b 0x122413580b505df 0x144414c85d8816b 0x9ae19282690a2a) (w 0x1bfa1e1c3c310c9 0xedc1f043c985b6 0x1a8c356868d1556 0x74330838106f6)) (q (w 0x7dc4428c1710f2 0x93c6918d1a894f 0x1d32264c20f0196 0x33da284c719110a) (w 0x58c428824d00a2 0x1cd2288c20f02ce 0x1c4a2ebc0b5099e 0x134c246872b094e))) (q (q (w 0x2d425f84c905a6 0x2702253c5d70b62 0x73c0ba8005007e 0x13b433e86690ab2) (w 0x198425486a30d5a 0x305c43c814f003a 0x7dc03582b511be 0x129c38c874d0a12)) (q (w 0x86424484ad091a 0x16c426482d309a6 0x162eb80b5097e 0xca2253c5110951) (w 0x188400c83ff068a 0xb2c13584a68a13 0x3d45b08b390a5a 0x203c2cf8509001e)))) (q (q (q (w 0x1417b82f1077a 0x83c24485b1097e 0x115c2ec4005816a 0xef416583d30846) (w 0xfc420486c70812 0x1407a8b610a72 0x122410783bd0b3e 0xd1458a40f58b62)) (q (w 0x59c00c82370be2 0x1874179426b8c42 0xfc42668b3906de 0xbde2d880fd02fa) (w 0x3d2135c0d104d5 0xbdc135800f0192 0x12242d883bd0b3e 0x1405a84cf041e))) (q (q (w 0x58c142823681eb 0x91c0bc81e084d7 0x1410785b1033a 0xa1645d870083c3) (w 0xa1614283c90e2d 0x27c14285e70f11 0x1924206847308ea 0x14fc22c86270ce2)) (q (w 0x1fc2548dbd0542 0x9c40df81b1037a 0x9ac11b824f0bb2 0x10240f081631142) (w 0x134c1078b610a72 0x2c05a84d1099e 0x18542e080c9001a 0x91a005c4890b62))))) (q (q (q (q (w 0x27e131819d129a 0x23ba005c0f10015 0xc9c2a442858baa 0x174c65f42f78bb2) (w 0x3c0be84cd05ee 0x8dc0df85370032 0x16c40cb819902c6 0x2d4267820f0912)) (q (w 0x33921e4c00b000a 0x7842ec83250a62 0x1224107859f0016 0x59c67244098b62) (w 0x9a411b824d094f 0x14142840904c6 0x1224107859f0016 0x130c11b42698b62))) (q (q (w 0x12f40be824704c6 0x1405a83c904d2 0x1224107859f0016 0x108c1e942638b62) (w 0x6742a18dbd0652 0x173c2e8826b048e 0x83c2cf800504c6 0x8ca131c5b10912)) (q (w 0x167c13188a1013e 0x1410784890b62 0xa2c3818328813f 0x180a114c3bf0452) (w 0x129c11b42638846 0x6744a685430452 0x12242d8824703c2 0x27c0058005041e)))) (q (q (q (w 0x12a41a283d4813f 0x6da114c2cb0912 0x21cc3b141b78b62 0x3c0b38228848f) (w 0x8a6005820f036e 0x6da134c16316d9 0x8a2142c5490532 0x1224165826910a2)) (q (w 0x83c0cd82848453 0xa1407b81e0850b 0x344007817d099a 0x2d426785b10452) (w 0x9a4191800b000a 0xbca0f0c4890596 0x1ce2114c3290a76 0x91a134c73b12ea))) (q (q (w 0x1ac0c8868102ea 0x543a6876309f2 0x311c30685c904d2 0x1cda0bac73b12ea) (w 0x14fc0ba80b509a2 0x12341478229069a 0x784267820f095a 0x5f4266851d006e)) (q (w 0x3d400284890b62 0x83c0db80b509a6 0x14fc29d832882eb 0x25d414781b68323) (w 0x1c6439380150e4a 0x2d426881750e46 0x13340c8851d01ea 0x83c0f0800502fa))))))))) (q (q (q (q (q (q (q (q (w 0x2512002c5b10912 0x83c002824f01d6 0x144c141809e800b 0x59c00c8531046e) (w 0x784002800f01a2 0x16005820f0912 0x262005c1631959 0x98a045c08b0736)) (q (w 0x128a04fc7031a7e 0x3ae28a80b59b7a 0x240207acd770339 0x16c412984d100c6) (w 0xca2031c05102fa 0x150407a848901d6 0x3c028817d0b62 0xd241a18c5c81d7))) (q (q (w 0x11c4237846d012e 0x3d4381864881eb 0x8540ce81e50406 0x93431586230b3a) (w 0x16c40b482991ae6 0x12419480050912 0x5f40288063009a 0x3d607584bb001e)) (q (w 0x14540028489013d 0x5f46b9832901ea 0xd2a04fc00f00a2 0x1924237846d0596) (w 0x35cc3158623013e 0x18c00284890b62 0x3ac25d817d00a2 0x3c19480f50a2a)))) (q (q (q (w 0x1ad419c40638542 0x95c28a8aa0813f 0x27c1268d1b0532 0x5f400285b11b7a) (w 0x18c00780510652 0x3ae31a87ea80c7 0x15441ad83f51071 0xab4307860d0396)) (q (w 0x20742e1884f066e 0x48405c40f584f6 0x18fc5f6871a82eb 0x149c50b82a48323) (w 0x7862e18a53123e 0x8c54e859907a1 0xc541d7856500fa 0x5ea03ec4d7061e))) (q (q (w 0xe8418c41e5828e 0x207439d42298582 0xcdc41b4247881a 0x170c40e85e517c6) (w 0xd6c2e185e707ea 0x1ba126c9750f2e 0x2cf43db406f81ca 0xae4181426392c2)) (q (w 0x1ae41af835309fe 0x24fc1988b8284d3 0x33343284283865e 0xee43f3826906a6) (w 0x246c1f183dd076e 0xd743458bbd0dda 0x74448d42698d1e 0x51c6ab42858f2e))))) (q (q (q (q (w 0x246256809085e7 0x329a1a1c1490759 0x18ec2b44349883a 0xe6e20d8972869b) (w 0x1822095c62d0255 0xb542fe43ad85e2 0xf4e05e8d468793 0x100a204cad914f9)) (q (w 0xa644bb42c38586 0x1439e44038b5a 0x11c60cb894888df 0xfd62e283f50bcd) (w 0x246a253c35518f9 0x1ce21a8c35306a2 0x74425b40918122 0x198418244bb839a))) (q (q (w 0x110425044bd860e 0x12fe07b89448943 0x242a261c63511f1 0xb3c43544cd84a2) (w 0xefc20b8ab0899f 0x174c228862489f3 0xefc20b87b888a3 0x1be0a2806e8a13)) (q (w 0x43a288c0ed1661 0x15da289c1090ae6 0x10b42148321135e 0x10bc142452d989e) (w 0x16c51083068a63 0x14bc37786f10d26 0x7446368494860f 0x247c156857d0b8a)))) (q (q (q (w 0x7dc5368353191e 0x263c277885b142e 0xadc50b830886a7 0x2b4c0128824856f) (w 0xa3c5ef45378b32 0x296432d45398f2e 0x15062168a448a77 0x150e40e84211849)) (q (w 0x16541da8a750c55 0x15a62e686488acb 0x12da2b9c1dd0641 0x12ec15881c70396) (w 0x104450684648aef 0x5c00e818e8afb 0x7c627b81f0802f 0xdf61be842d08c9))) (q (q (w 0xe0427a8d290bc9 0x102e193840a88cb 0x24722cfc36d1861 0xccc44445d1888e) (w 0x2a605480068ba7 0x21822eac5331905 0x1d322ebc58f049e 0x1b5400745df802a)) (q (w 0x17f613b89cc8be3 0x1f6a304c40d0ac1 0x1876067860f883a 0x1b6a30fc2e9061d) (w 0x3c10b80e3078a 0x14460778511124a 0x1262310c0150f11 0x11c188465d88aa)))))) (q (q (q (q (q (w 0x114121405380a6 0x5c4204045808e 0x30940d482268cc3 0x2f0c51b467184fe) (w 0x1a4e00a87608cfb 0x1d7a351c0150eb9 0x209c1e746c7802a 0x333c5bc46d5877e)) (q (w 0x1ba632b86db880a 0x2d2377c0bb1acd 0x9ec2bd840d0daa 0x12940a780050e52) (w 0x1ce443e85630912 0x13442448a9d0a6a 0xb3c1a28aa08ac7 0x13442448caf10a6))) (q (q (w 0xd122bdc00f068b 0x1ad420346d58ac6 0x1340288063026e 0x1b5430a800f1546) (w 0x18640028b490b46 0x122454e86130c36 0x21f43228d8309a2 0x15ea031c45d0ac6)) (q (w 0x158e24485a30c2a 0x2d722bdcb490e49 0x270c3a646198a36 0x1854657800e8c37) (w 0x65c5ae85eb0bea 0xbbc1de83ad0a92 0x1224268800512fe 0x186c3b143ad8b46)))) (q (q (q (w 0x152600280631702 0x369c2a484eb0759 0x2a7400285a31692 0x361c03184d10912) (w 0xf145c9406380c6 0x12241778667042e 0x9041f642ef89a2 0x6ec3028168875b)) (q (w 0x13ae0028aa10712 0x152627582cf01e5 0x36f41e1843d0c89 0x13ac43e89290476) (w 0xbc41f284c70a92 0x122426885a3098a 0xa0430989028787 0x12945ae82ef032e))) (q (q (w 0x21f400284d10912 0xd042f983288503 0x15241e1863d0502 0x158a140c5a309d6) (w 0x66448182f71546 0x18ec30c82ef832e 0x21f400284d10912 0x1d745c0864485ef)) (q (w 0xbde1a082f68787 0x18ec17b82ef16b9 0x2d2443e84890786 0x213a177c00509a2) (w 0x238417742f78b02 0xd140b442ef90fa 0xe240028aa10376 0x2e0431d875c8683))))) (q (q (q (q (w 0x6642ec8562868b 0xbe419183270c32 0xb1426880050912 0x13141f2817d0682) (w 0xd141a082ef098e 0x12242d18b4910fa 0x18c140800509a2 0xbbe1e5872e8503)) (q (w 0x14ea031c0630502 0x2ca140c0bf017a 0x23fc2bf40b3819e 0x94427788911522) (w 0x33e0758727041e 0x83c06784bf101d 0x1fac2d185bd0166 0x33e1a9806304a2))) (q (q (w 0x7b217cc27d06b9 0x5f44a28049011e 0x65c49280c7001e 0xbcc6a98147168e) (w 0x39c12987ff0b46 0x23e03180cf0e3a 0x8ca063c2f70445 0x33e128820f17ee)) (q (w 0x7b61078251097d 0x33c04588bb0e11 0x2594314873b0ca6 0x9c4238889110c6) (w 0x7b4007889f01a2 0x83c2ed820501d6 0x23c03182511216 0x33e55e8730811f)))) (q (q (q (w 0x23e047872900c6 0x18ec3f58b870731 0x3ac3fc875e81d7 0x9c3f580bb0e52) (w 0x306431d834d083e 0x23e031808f0e72 0x2e1c5c080eb0ec5 0xbce30486ae81d7)) (q (w 0x3ac39c82f784f6 0x632075c7770e52 0x914045816f0e16 0x237443186290ca6) (w 0x1ac23881ff1122 0x3c390889f01a2 0x16ec2de81ed0166 0x83c2d18a6b040a))) (q (q (w 0x3ac128890b0eaa 0x2552045c063011e 0xa04289408f853e 0x2f0c20783790642) (w 0x17c2059c46708d2 0x85c49040eb81e6 0x1d620f6c0f301d6 0x7fe4ca877b0926)) (q (w 0x2e043a684930ebd 0x94c39a872903fe 0x1c920ffc06304a2 0x1c7438c8abd1702) (w 0x1cd403181ff0503 0x7fe128872904a6 0xd0632d8059031d 0x11a420683770de5))))))) (q (q (q (q (q (q (w 0x28d4235434588ce 0x10a421689af0642 0x4fc0fb8341068a 0x56405e80bf0176) (w 0xd06128872d0e52 0x1d7c01e887f0ef5 0x1ca409f82530682 0x1bec406434184a2)) (q (w 0x1ca401e83458ef6 0x14b201ec25104a6 0x21fc01e43538a26 0xf6128813f0e52) (w 0x4fc0848d471371 0x2f446cc805900be 0x1cd40318341007a 0xa040ff82510e52))) (q (q (w 0x1ca4129873500c6 0x94c389403d84a2 0xca41b787f680b3 0x7fe1f683e70482) (w 0x7fc26c88670e55 0x103421187c305e2 0x125c15a8993079a 0x1cc40ac8b9b0b0a)) (q (w 0x1ca439a80630b46 0x16401e83bd04a2 0x1b94082872a83ff 0x1cd40ff80bb10d6) (w 0x16401e82510e52 0x1d4455e8758820b 0x7fa140c86703ff 0x1a4405d813f119a)))) (q (q (q (w 0x41408d8281081a 0x944394803d00b2 0xfaa08dc0630e6a 0xbc61c282818aea) (w 0xef456e813f03fe 0x1ca439a80630b46 0x191402c803d04a2 0xf6082808b0236)) (q (w 0x3ac007817d0ff9 0x3ac1e281ec81d7 0x2afc56c8a0281d7 0x168c2de80eb077a) (w 0x2b6c22b864481d7 0xc39441058fd2 0x17cc07581048007 0x3ec01e808b0b46))) (q (q (w 0x9e013872c81d7 0x3ac0138abd0e71 0x18c398873500c6 0x1caa013c03d1216) (w 0x98439887130926 0x9c39485a31216 0x9e39a8063007a 0x9e013808b0e5d)) (q (w 0xf603d81451aad 0x1c6203dc2ef004d 0xeb2045c253170a 0x3ae03d85a304ca) (w 0x166a082cae5004d 0x1ac45b811b8c8e 0x22bc16a826883db 0x30e446c856683ff))))) (q (q (q (q (w 0x10140ac8b85190e 0x98639485c3027e 0x359c05181530db5 0x1ca409f8a59021a) (w 0x5f4326415380d6 0x9a626a8b4882fb 0x3ec2f98827100d 0x1ca4265827b02b2)) (q (w 0xef44c0825101d6 0x18c2d187510e9a 0x7b2075c02709aa 0x56408780bd017e) (w 0x201a0f6c06b027e 0x3ec2f98ad90dde 0x1c4c03d85a3077a 0x7b400142ef81d6))) (q (q (w 0x12b4177875f0e32 0x9a4075807b00c6 0x18e439c40eb804e 0x3ae0758027020a) (w 0x166a177cb41004d 0x5641e98d67017e 0x296417782510e52 0x1d642bd813f00d6)) (q (w 0x135403184ad0ef6 0x3ac01381050c72 0x8640a942ef80f6 0x1c4a0a9c07b01d6) (w 0x54c01384d51692 0x9c134871682a7 0x54c3a8826102a6 0x153403184ad0432)))) (q (q (q (w 0xbbc075802700f6 0x21844a2880e82a7 0xf244574261841e 0x1cc4643826101aa) (w 0x1cac2e1842f095a 0xbbc0a9872904a2 0x153403185a301d6 0x1334075c02700f6)) (q (w 0x198c372807c82a7 0x2d24082807b05d6 0x1cb4130c02709aa 0x13540be426981d6) (w 0x5f603d8269004e 0x9a401384d50c99 0x70c0ce42ef80f6 0x2b4144808304de))) (q (q (w 0x15bc2b6832902ea 0x5d61e08395075e 0x2e605c84070639 0xb1c00783c108ba) (w 0x8ec5a4817d00fa 0x18e42d185bd0482 0x1ec1778265020a 0x27bc075802709aa)) (q (w 0x34ac0ba831700ae 0xb1c160816d001e 0x8f4120823b00fa 0x5f4177817904ca) (w 0x41431c8063027e 0x13542de8b4902a6 0x10bc2d180eb004e 0x22a03ec26900f6)))))) (q (q (q (q (q (w 0x1ec1e885991a76 0x9ec11380bb04c2 0x364c08286390e4a 0x168c07585bd00fa) (w 0x1ca401384d51692 0x3c405c408b82a6 0x22c163800f0782 0x208405d8207036e)) (q (w 0x9ec0c8828f044e 0x1f4392871d1b26 0x54c3948b4904d2 0x1ec22e84d500c6) (w 0x3ac01381050c72 0x153417b889a80f7 0x168c2de82510e52 0x18cc031877d09aa))) (q (q (w 0x9e03d8027020a 0xa02031c4291ac9 0x4e4464407b827e 0x22e29f8aca80fb) (w 0x213a05cc2e71af9 0xa8c09940eb90ae 0x70c14d41058112 0x3442bf8b7c8267)) (q (w 0x6cc042415393ba 0x1112042c09d012e 0x10a461b40978b92 0x5d62928bf0813b) (w 0x17920bcc68d136d 0x1d320bec27f19d6 0x9ec40e419198ae 0xb1427c825e8367)))) (q (q (q (w 0x4e46258cd28387 0x345c004858a8477 0xf442c786d111b6 0x2cbc16284df004e) (w 0x9061638d16847b 0x173c20d8031079d 0x97e63582fc8063 0x102a130c3251b2d)) (q (w 0x99601385a1087e 0x2aba130c41b04c1 0x20f2134c7c31b7a 0x16ac229879b06d6) (w 0xa06281872884df 0x61a151c7f50e51 0x16541e8418788b2 0xb961728b1e85df))) (q (q (w 0x33020d3c2c5034d 0x11c402743419b7a 0xdbe2708644809f 0x141a1bcc8a50e51) (w 0x1ca2193c327089a 0x94c53f42138426 0xe6620784668713 0x16a0bec58702f9)) (q (w 0x18cc56b405b9742 0xf0e44f8728875b 0x15721e2c2a108a1 0x256a1e4c5270392) (w 0x6845b541a98352 0x9e40d682b3109e 0x174c1c083088343 0x8d611a8728835b))))) (q (q (q (q (w 0x1ca2125c24b0e51 0x94439442338466 0x8de11b872884a3 0x34a11cc2390e51) (w 0x31439440d38432 0x3260648728818b 0x1ca2115c22b0e51 0x8b439440d181a2)) (q (w 0x93e1278728845b 0x1ca2107c20f0e51 0x58c39442118422 0x59e0b3872882c7) (w 0x5a212bc21904ad 0x8640b641698432 0x9e610c828882db 0x1ca2144c7c10e51))) (q (q (w 0x228c3944309911a 0xf9643087288797 0x1ca21f5c8910e51 0x24e439443ed9166) (w 0x102e4508728880f 0x1ca2214c8dd0e51 0x253c3944445908a 0x7660ec8728889b)) (q (w 0x1ca2229c94b0e51 0x218c3944497927a 0x8161028728894b 0x1ca21f7c3ef0e51) (w 0x25ac39444bf901e 0x131e5838728898b 0x1ca2265cac10e51 0x2d3c39444cd9566)))) (q (q (q (w 0x135610c8ad289a3 0x1ca226cca470e51 0x2fa439444eb90b2 0x8c611887288a07) (w 0x1ca2065c0cb0e51 0x255c394450792a2 0x14ee3ec87288a4b 0x1ca22a4cd410e51)) (q (w 0xe4439440198032 0xdce1b987288723 0x1ca2095c12b0e51 0x8645ec455d8fd6) (w 0x15be49587288ac7 0x1ca2016c02d0e51 0x1fb439444b98972 0x7ee0fd87288aeb))) (q (q (w 0x27a002c0050e51 0x8641a5409f8432 0x9ae13587288697 0x1ca22bdc2190d69) (w 0x2dc39444c98992 0x2e0058728816f 0x14da284c5090e51 0x2df439445378432)) (q (w 0x168e5ff87288b03 0x1ca22ddc82b0e51 0x25439445bd8bae 0x162e10c858a812b) (w 0x1ca22e7c61d0e51 0x8640d3415382a6 0x8660a88226834f 0x134c0a78c170e99)))))))) (q (q (q (q (q (q (w 0xb2c24480b50952 0x13b43af85510ec2 0x30944f6891b1276 0x2f0425440b58652) (w 0x176605f8d7e8baf 0x16a431585690c4d 0x16a61a687388ad3 0x16a62d48c8d0f19)) (q (w 0x16a42ed84f30e6d 0x1c400745e58c1e 0x1e8c1b58b550622 0x20c0b681328bd7) (w 0xbbc31382c70a8a 0x168410184c30542 0x183c1328329088e 0x1dfa041c6350aba))) (q (q (w 0xad4067877710be 0xf441e085ea8267 0x157413c80830266 0x99419484470726) (w 0x145c39b80270c6a 0x16a42ed860f0bca 0x2ac576800e8107 0x16ac1de8c0312da)) (q (w 0xbe2099c7c50886 0x8c007416d84ea 0x70c58283c10af6 0xfd421041c39562) (w 0x1d92101c81d184a 0x36f213cc77118ae 0xef46008ad9087a 0xbe62c8823485df)))) (q (q (q (w 0x5a21c9c1511955 0xf4401781bb8376 0x16342c78d190946 0x10f619b84fe8843) (w 0x1a5a223c8d90fcd 0x127a261c25305f2 0x2c62261c4c30b1e 0xe1c38344ff8a3e)) (q (w 0x3c56a806f0e9a 0x15d40a781670b3a 0x8e63eb82390466 0x5143ae81410e0d) (w 0x9c43eb8117028e 0x145e0b380df0472 0x51c20688930eb9 0x1c1c08b83cf0272))) (q (q (w 0x1d3406f800f00de 0x6fc2fd828a80df 0x1bc16780190a06 0x8d456a82110426) (w 0x8e428b84970b02 0x17ec28d406f8fae 0x31440ac843c822f 0xd20dfc1931872)) (q (w 0xd60b284a90382 0x76c3c1858513c1 0x12a40a78cd10442 0x123400a882f0a36) (w 0xcc40c1837082cb 0x311c2c2895b0526 0x7dc619881d1632 0x1d843b1851f0962))))) (q (q (q (q (w 0x1bea0b2c48d02ca 0x10340b2872d002a 0xed417f87370e76 0x2c1419182d309ba) (w 0x3c2cc80351a1e 0xdac17483690436 0xc4418c84df09a6 0xef459786d1058a)) (q (w 0x45c11b41658b2a 0xd40b281670032 0xba410d800f160a 0xc442cc859d0646) (w 0x2cbc368831909ba 0x163c2644019858a 0xef400c82fd00a6 0xb14188831909a6))) (q (q (w 0x22e201acb2f0da2 0x108c08a81390df6 0x14c2ce858f078e 0x134c1de82fd00a2) (w 0x1b4416283110632 0xefc00c8329006a 0x1446c74115965e 0x4541a5851505fa)) (q (w 0xca417e8053006a 0xc6418884d30032 0x16642ce858f058a 0x2cbc36883bd077e) (w 0xd619d84248033 0x14e1df801916ca 0x55c2c289e70df9 0x456113822302a2)))) (q (q (q (w 0x2fc208bc1eb19c1 0xca20b2c5e10a42 0x1c041958167872e 0x157c04e81f90fce) (w 0x1cb43ca811702ca 0xed408a827704fe 0x1cbc399873506ee 0x1e0c37d8114813b)) (q (w 0x134c01b809d0f12 0x69c00780bb09ba 0xef40298be7160a 0x2cbc1df801916ca) (w 0xc5442e8254806f 0x5439640538b32 0x4561de8737013b 0x1e0438681f912a5))) (q (q (w 0x137c08a41838f0e 0x1b44162803700a6 0xde59783bf0032 0x2c0c18be50f1d) (w 0xd2005c377006a 0x93c0374053802a 0x134c005805300df 0xe5c1b08363062a)) (q (w 0x8f4194839506ca 0xdc26387d70676 0xef4368801916ca 0x163c2ca8599077e) (w 0x2862005cb2f058a 0x6619d83b3013a 0x7e408b81650abd 0x1cd4380837d0716)))))) (q (q (q (q (q (w 0x1ce445e82770e66 0xba43e1872d0e5e 0x6620680190622 0x13e420e8b6513ad) (w 0x3c0398ab1058a 0xde005854b165e 0xa2029c39713a9 0x1b12014c311009a)) (q (w 0xd41fe840101ca 0x14c3e181450052 0x6603980bb0032 0xd2014c4d31601) (w 0xfa418887c307fa 0x1cc07682ed05ca 0x44409740198032 0x2b5400c840680a7))) (q (q (w 0x3c01b80730052 0x2c558854b165e 0x14c5434019858a 0xecc19483fd0802) (w 0x2b541b08051009a 0x152c597800f006e 0x1360058ab10676 0xc54029c4df0e6d)) (q (w 0x3c00c8073009a 0xb14005854b165e 0x1340298318809b 0x2cbc00780730032) (w 0x66005854b058a 0x97a026ca810631 0xbb4397846b0272 0xa418a83fd0802)))) (q (q (q (w 0xddc20680730652 0xe541d58ab10676 0x2cbc2a584dd009a 0x3c162800b0032) (w 0x2e597800b0a96 0x1cbc3898bf50e01 0xc3c1bb83ab075e 0x103426e800b058a)) (q (w 0x1a0c2d88aba8033 0x10941df83ff15aa 0x286417e85ff0586 0x117400c83d7002a) (w 0x1f0c0ad87388053 0x2ec58e84dd058a 0x264c194404d96fe 0x14e58e82c515fa))) (q (q (w 0xa6014804d0e59 0x1cba026c41f0d45 0x11d409740e58052 0x128c01281ba81db) (w 0x1374162858d1a32 0x2b1c1944111906a 0x225c23f41158912 0x2ec02b83ab01da)) (q (w 0x3c58580ad0156 0x45417e836d068e 0x20d427c841d0222 0x2b52055c01901ca) (w 0x3b616280230a6e 0x2c2c39280bb02b5 0x20d4076800f0156 0x2c162804d01ca))))) (q (q (q (w 0x1cba026c02909ba 0xa402680ab98ae 0x15b44bf87368053 0x8c01783190956) (w 0xbe5bf84dd058a 0x2dfc01786df0e6d 0x29540a58168805f 0x9439b89cb09ba)) (q (w 0x109401a89cb0632 0xbac029802f07fa 0x6426e82c518ae 0xa439b402f8052) (w 0x18fc2108c208053 0x15c201ac4dd058a 0xd450c85050c72 0x345c17e830b06d6))) (q (w 0x640178029004e 0x162a00cc4dd058a 0x2c00c80090af6 0x32bc069401989ba) (w 0xf341ea85990782 0x137400582c50032 0x33 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026874047126208537),(2,15504023604),(3,234198726703366148),(5,15369576601),(9,17593863946245),(10,16979533911),(11,4630904837),(12,132506520723509),(15,572019281995980887),(16,16980574295),(19,2040039),(22,990907379897016372),(24,1139532766213980294),(27,125909182521497),(29,2555860939762476901350322098241609),(30,136902687793297),(33,47834259030023),(34,104465953792135),(39,76171403469738283690819762),(42,139104932995225),(44,16711622680),(45,14647178713120658104329),(46,4685981958111478079561),(48,77077913371533560258347208),(49,53332421566486),(51,40133852299281),(54,9445818463007429754929),(55,1031441972680376372),(58,101165808427153),(61,74356870952060642782683161),(62,10805452860),(65,9408920465210988462200),(66,62871669612198455084646532),(69,9445881510652964102334),(70,508962289740226568),(71,1148544910921973935),(72,68177841938519),(73,51682885181459),(74,990907380232396852),(75,38387933104204405648506956),(78,16980295801),(79,923336340103290933),(80,9664471073),(83,572010484829118496),(84,234208072753627142),(85,1761376),(87,74357276821027540949966995),(89,309514329740850462642976063513),(90,36225803830863823186643881707249827865),(91,1031425481684066356),(92,1148544912465666193),(97,1783494178089844768),(98,84122639949876),(99,563009331076177940),(100,10000425012),(101,125904350126132),(102,1121522215256924358),(103,125352715100213),(104,10000310324),(105,684629066775560245),(109,11953940563712092479558),(111,10268893316),(113,1040449724912705683),(117,563009333827641380),(121,14429642884),(122,572025878998401077),(124,9076798001593970188423),(130,9408839372927153684625),(139,62129319837743),(141,2068986530606561099707629623640068),(146,1121497473023680657),(147,69520835587228885514125462),(149,1148557009912004660),(150,247617327813474940895273492550),(153,140204712927447),(158,1842001386330562566),(160,6510051345),(161,7932928705296075841646),(169,120958628175924),(170,56631627194406),(175,454903698095767557),(176,88255274414896243519307780),(177,125905692565556),(179,981899631423725713),(182,224858516987950),(186,314474553079813667132507897902),(188,3689754181594427990020),(189,123709756670112),(190,563017029201076269),(192,554003234219024457),(194,69826370846779),(195,9408771827179080302737),(200,123708480602184),(202,136904298913945),(208,68723033874464),(212,4685981958108189401125),(213,463918595274473497),(214,4612235519709502054408),(217,69827377725493),(218,8191286718314249928849),(219,127006345150599),(220,62870636653088118829883534),(223,13429792697192867651637),(225,70126147159865127035142197),(228,69827176046639),(234,1013430876330262673),(235,567514580172357676),(236,1107986675148177460),(238,56630687965263),(240,38388006967750691251806295),(241,13221855373),(242,123709756670105),(246,3763590707930326278169),(248,68727060693037),(253,1148557008368713780),(255,11602063208965356537582268313438129229308526706732),(257,4686035997458581536828),(258,125357748543540),(262,1044949476249731207),(263,1466420),(268,32988905971732),(269,10268876934),(274,9076694405056497369223),(276,1085495067304075400),(277,103916265185332),(278,101715899752500),(279,77380144848943670346965168),(280,1112492474402897972),(281,846777896961998900),(282,828760198978109492),(283,846774597487591476),(285,8302034753246342684697),(288,70126184003803228830482565),(289,104465954029718),(291,139652808810556),(293,1107989974287040564),(294,4686036006255144190012),(295,12416393268),(296,16711622708),(299,136351858229301),(301,110621398517234025747955790),(304,1153060608935755995),(305,110621361578704934185582662),(306,9445881520549575532763),(307,119859586490514),(308,1139536614437609678),(309,9335083923479846879284),(310,563017031214342189),(311,9445881522746920943823),(316,138546787385430),(320,945863682880675892),(321,572025877320769606),(322,69827377741871),(323,118207634522244),(324,9408979012007419551796),(326,8388976672),(330,68725986664473),(332,17114325164),(333,9445881518899099713708),(337,846777896961876020),(338,38388006886672702141603886),(347,563005483926495240),(349,53332488618009),(350,1787970838340345860),(358,132506252427473),(360,9335183030162929844424),(365,9150666050372171800593),(368,31133160660864922755940356),(375,9335160512714548895894),(376,609131486839352852615627276313),(377,68726255222837),(378,68723033915437),(379,8389435445),(380,1112490274037334068),(387,20937612838337926415639070233078210578),(388,103366442385460),(390,120960373170228),(398,1135030266031128724),(400,224306412503116),(403,9408947489558740263112),(407,51132458672198),(412,13758783636),(414,77380587633869427754893521),(415,1153060606586691772),(416,8892393620049026040014),(417,1013423728363749521),(418,1135032458744864788),(420,1153045214564819145),(422,1139547611030364308),(423,68727060471853),(424,69827377635407),(425,37783101264014814826668052),(427,4686022487208381456452),(428,38387453479846891496267846),(430,224854020571180),(431,572019280922140745),(435,15053106167432971141196),(439,77682855991273379860316361),(440,37480722248663321169739820),(441,828760198239199284),(442,8781650092015966797969),(444,136901949571124),(451,4899242001),(452,9187586532082493587591),(454,4026736657),(455,831929559901807477600748306448),(456,9076626775185985576968),(457,59926940852232),(460,563003286044237856),(461,1153060608466002139),(463,140202699579596),(466,139104395993241),(467,123709689569425),(470,1148554810352066750),(477,234199826416320516),(481,136901815214132),(482,140754603131099),(484,572024230469304367),(485,136901815468084),(489,29139474259987),(498,1107986673470439476),(501,136900204724276),(502,17114013748),(503,115462210887732),(506,68725852823612),(508,572019281996030025),(513,1153061708514443436),(514,8523210784),(516,4990042279903893536822650238845076),(517,828760199582089268),(522,51133398310982),(524,802222928558244470100425490481),(532,9298019301845458124852),(536,140204713058509),(540,4649011904371877331020),(541,3763397025106856566790),(546,139100905914420),(547,2576168106353119658521862110281760),(550,9445881522745175900212),(551,16980304073),(552,1153061708849963198),(553,8449437545956878884916),(557,68727060938853),(561,5460799251301416796197),(562,4612235519709502054433),(567,1040457421426327604),(568,16912982191),(571,28715308972093318854197292),(572,1035942826683719814),(579,224307217989731),(583,1153045213423935648),(584,4685909896117984157740),(585,508962289740226585),(588,122060220809414),(589,9445872504553489572028),(590,68726725288027),(591,1049454175321366676),(592,140752589643936),(594,8412544057809459814452),(595,69827377619015),(601,544738350751000369965276766212),(604,13154541620),(605,56629546967087),(606,11953940559863398596612),(607,10000318516),(608,130299712094256),(609,633900564860126732501604532276),(610,136901949448244),(613,66498668558093457569136692),(614,8117472717124320526388),(615,125908510998661),(616,68915560921577844452261940),(618,8560320690527530942517),(620,118210989957172),(628,8214690355266556165292223898001429),(629,101166076821556),(632,13154099221),(633,76171514195260163705348244),(636,125909182669001),(639,69826572509264),(640,563012082606710804),(643,9335183005970116821044),(644,123709756219444),(645,4685981958111545188425),(646,3726584616047455150086),(648,968384433152589977),(649,1842020078498029588),(652,563009333156831302),(658,1040435979876483124),(662,15053106176229332672544),(664,572025878663061551),(668,40877493274498276991668160458895581257),(669,1112492474402766900),(670,77380144848956864553672879),(672,436896997912944672),(673,4686035997458245992508),(675,4868370109736605151514842136494226),(676,8560320698774203703348),(681,56631627210784),(685,508966136889860104),(686,17181909044),(688,563005484933021749),(689,684630166488514613),(690,77078097870489597529219142),(691,33854018585804027250196524),(692,631424382291869186307911303358),(693,9445872513350320750740),(695,846777896962039860),(697,15053007084392475664460),(698,103366442246196),(699,56629546836000),(700,563003284903239712),(701,83572884037685),(702,563017030140936269),(703,14765301893),(704,950360687451996212),(717,3763297930519475437572),(719,126457260597391),(721,11007107124),(733,136905708339252),(734,950343644082241588),(743,1013422629590343732),(744,9445881516150522241184),(745,68727664648261),(746,1148550411634614494),(747,8707894648065009942676),(748,29140413784069),(750,37782953708079925550268453),(751,1139528366891671624),(753,563017031214809165),(759,9187564042126802657476),(761,135254628819094),(763,68727060545589),(766,68725651234869),(775,123708817088660),(778,137455464104083),(779,1157563659545428159),(783,8560226112736668975239),(784,1080932088410931287),(787,1153061708313116862),(788,15302172813),(798,131406069620886),(801,55528558632965),(805,140753663434912),(807,216055242866692),(808,218254266122244),(809,123708883902597),(810,1153054010859167904),(811,222652312633348),(812,3318039),(813,224851335888900),(814,118211594543302),(815,68726255484981),(816,31132385766994042786471954),(817,15503908999),(818,3252501),(819,108312969494662),(820,3350805),(821,108099036648620036),(822,3252503),(823,1031446924644434117),(824,572025875709927444),(825,1841985443277717510),(826,2875675),(827,1824010627857973264),(828,1139547611097391305),(829,3350821),(830,37480279499793302372859936),(831,29140346839060),(832,3252519),(834,136905372737689),(835,76171514226791410088812745),(836,1787960941393371154),(837,217707194990636),(839,222105241501740),(840,14765711508),(841,1139537163924217958),(842,140204444491929),(843,1153058410314539060),(844,33853944789827131569438764),(845,90714608631833),(846,1139536614437568718),(847,1153061709319946461),(848,74355726983693402108239892),(849,1139533865389334624),(850,1139547611433148617),(851,14647165198473687015494),(852,131955824771184),(853,3318085),(855,120953057542197),(857,30830929165428868883472390),(860,222657145061452),(861,1139543212379906212),(862,217709342736460),(863,1153058410315260133),(864,69827377455136),(865,12684501024),(867,1139536064412590180),(868,3318109),(869,3318111),(871,968384431072116881),(872,110511187443849),(873,27112456241),(875,1148557009912430780),(876,118209849376915),(877,222109872070688),(878,463918595878494230),(880,1031448572636463213),(881,136904097628375),(883,29139205824517),(884,4685711703095870799876),(892,1139534414272954502),(893,16911933493),(969,463922444504809545),(971,69827377741886),(974,463922444504735766),(976,572025879736934462),(977,1153061708313116883),(978,2213848004917117222918),(980,51682885394454),(982,508963389520404559),(983,1148539965200285846),(984,17114521753),(985,572010485164728345),(987,60480052568134),(993,16980353230),(996,139103322169492),(999,1148522370933604502),(1000,123709152665801),(1002,1153058409979388088),(1003,10268876852),(1008,1116976830227611700),(1011,3320765255823988736044),(1017,105015844151461),(1021,69825498669118),(1023,140204444491960),(1024,140204712927420),(1026,572019281996005438),(1027,119860861976724),(1028,136905708339353),(1030,55529364168724),(1035,1148553160883421371),(1037,1157563659545469103),(1038,69827377725500),(1040,55529364168754),(1046,45633759518740),(1047,572010484829143110),(1048,508960090515644448),(1053,53332622778385),(1056,3800290512154428325892),(1059,55528894365734),(1062,454903698095915033),(1063,68727664902197),(1064,1564844),(1066,563012082606932016),(1071,56631627382837),(1076,69827176570927),(1079,68723033899040),(1080,563003283292422169),(1082,40134322102294),(1084,43985364631577),(1085,68727664943149),(1087,68727060471840),(1089,53327991848977),(1090,40136872591385),(1091,38085258954455229361668140),(1093,13421977609),(1095,10847144911640803196933),(1100,9482747975546707083364),(1101,1157562001888608368),(1107,69825297104947),(1108,1148553160883396798),(1109,1153060607593316540),(1114,140204511707358),(1117,62126433706001),(1118,563000534983155732),(1120,572010484829044787),(1121,572010485164728352),(1123,436900845800652817),(1124,7583793184),(1125,999887088206897294),(1126,40134322102292),(1127,553977392339886100),(1128,1966129),(1132,572024229395554336),(1135,40135395950617),(1137,140204444106905),(1140,495452589698629654),(1144,135254360244374),(1146,432396697558696012),(1147,3320765255824928448516),(1154,38387490413869084560539692),(1155,463922444504735782),(1159,1035943925121204358),(1160,121508518387858),(1161,572019281996062758),(1165,69827377872990),(1167,563017031214735420),(1174,130299040931893),(1175,127005942497455),(1176,1153060608667295932),(1178,1148549856643383348),(1181,572025879736934494),(1184,8892371100950437871782),(1186,1040432680938946695),(1187,495452589698654246),(1196,6789077428895793078366),(1197,572019282331623472),(1201,463926292795432998),(1204,1080995317645164735),(1208,101165808427156),(1210,69827377872958),(1213,1130533264211607716),(1215,140754200363223),(1217,9445872508401713160340),(1219,14647106647829904506884),(1222,62128917037073),(1226,563012082338275353),(1227,563012082606768181),(1231,631424986976067842365536960560),(1232,563009333827960868),(1234,508960090381459488),(1242,567488191557648428),(1255,118211594494087),(1257,2089175),(1263,14967038156),(1267,62129319985199),(1268,572019282331623504),(1269,563012082741321796),(1270,572025879736918076),(1272,38386863166017186210103340),(1278,33853465129440271045066768),(1283,8523595835),(1288,7674638251220450508936),(1289,8191322725117680476198),(1290,2324523968508660645906),(1291,68726255394893),(1292,138553499295951),(1294,8389361723),(1295,84030527453283572114432018),(1299,121502545199136),(1300,56631425687559),(1302,59380540940324),(1305,59380540940356),(1308,118210252128422),(1309,981902929958609095),(1310,33853944789819433645621292),(1311,120960709066900),(1312,1824027674583752780),(1313,1783495277937418316),(1319,1108003719927685321),(1322,140204444623049),(1323,140204713124072),(1324,391853301903335431),(1328,7674638256168252850309),(1330,68725651431484),(1331,1076486768202145926),(1332,1153045213558153369),(1333,139104932864184),(1334,563012083211083824),(1343,9076626844463339307143),(1345,74357424376962982666748038),(1346,9187514494832574906515),(1348,508963389319012425),(1350,828750302635262087),(1355,120960977502356),(1362,855785094336774152),(1363,127007083077767),(1365,1842020078028251140),(1366,232759931426677612220204130308),(1367,14765711556),(1370,14430027911),(1371,1107986675349381159),(1372,563003285842878496),(1374,68727060865077),(1375,14765670533),(1377,53327991848980),(1378,53330475188249),(1382,9445881516150522241214),(1383,1148550411231821977),(1386,125908175888532),(1388,1108003719927685270),(1389,136904097587350),(1391,14094540948),(1392,68723033915428),(1393,131398552535110),(1395,1013431975908999261),(1396,1153061707440586897),(1397,135254830145734),(1398,1108007568553951367),(1399,1080994217999245484),(1400,122060220784775),(1401,136904097587335),(1402,1121531563320606945),(1406,139102650998985),(1409,138003609215111),(1420,7584202832),(1425,9187514498681872695496),(1426,125908847091913),(1427,1107983376009314367),(1429,14899929241),(1433,140199679279254),(1436,968378385436033174),(1439,140204713124024),(1442,140204713017569),(1443,123707407409300),(1444,16712007833),(1446,136904567234713),(1451,1040435979876712614),(1453,1837528577726980174),(1457,13429720619805472890917),(1458,123709689569481),(1460,101166211080255),(1463,563000534513369133),(1464,131957436235919),(1465,1139547611433074913),(1466,6789090952341408063624),(1467,130298906689572),(1471,125908511432852),(1474,572025879535558743),(1475,139104932864153),(1476,4169428084752130842649),(1480,53330340872217),(1482,56627264954375),(1485,55528894382100),(1486,53331213099030),(1487,47833453633555),(1488,463918595274121235),(1497,4685936918815998287894),(1498,62127776063527),(1500,69826371084375),(1502,38386900045993434027507756),(1503,17114833121),(1505,53332622811168),(1510,47830903496711),(1519,609123930094042306626582143049),(1523,120959769190533),(1525,55528894365704),(1526,572025878663061566),(1529,74357424264358696855126150),(1536,139103322169540),(1537,139103322169477),(1540,68723637919792),(1541,4685936917166730846270),(1542,3800267998004917886980),(1543,53330475089945),(1544,68723033915397),(1546,29140279427077),(1547,40135395934233),(1549,1035941177416278183),(1550,238717170677358600),(1551,17181909145),(1552,1153058410315260105),(1553,563012082741321781),(1554,69827377856572),(1558,105009870405657),(1561,7583809596),(1564,68723436593188),(1566,572024229798355023),(1568,572013783632502857),(1569,6778363912),(1570,56631627538439),(1571,8523726907),(1576,68726724976693),(1578,77380144848951916751347888),(1579,1843415),(1580,222109872152620),(1584,67627347927078),(1587,56631426015279),(1588,882786897335402528),(1591,47830433693703),(1593,123616465476733266517180420),(1594,15436406927),(1595,97867676172414),(1597,441403896880578610),(1599,572025877991931983),(1602,140203907670241),(1603,68727664844845),(1612,55528357306373),(1614,8389492795),(1618,3221397509),(1620,140754603188465),(1624,217710886076465),(1627,126455515504783),(1632,1085497268072390852),(1634,108099036849946628),(1636,69827377356839),(1639,222105442885678),(1641,9663946777),(1644,10805780496),(1645,563012082606833700),(1647,123705863905296),(1651,1237124),(1654,1819524076835577909),(1656,69827176136751),(1658,140199679279127),(1659,10134536324),(1661,123710025187532),(1667,29319956398883712532529156),(1668,9445872513350387933409),(1669,62129655373872),(1671,1148555359906676908),(1672,981896882443313287),(1678,1085491219885859020),(1691,53327991832593),(1692,1076464776895651990),(1694,1153058410315161801),(1702,1153058409911549976),(1706,101165808427144),(1707,136899936329864),(1715,53331213099028),(1719,40135395950599),(1720,1819486138852032549),(1724,508967235126427693),(1725,69825095983126),(1728,10201341985),(1730,77379554490089513927573649),(1732,32989308690452),(1743,314470925711950895705003073556),(1749,14161658060),(1757,62129185398792),(1758,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa619483950c3d 0xb1400c84b9001d 0xa41d0820c805f 0x15242cc83ee8053) (w 0xb14014802e806b 0xa626e8019006a 0xddc38982bb0e5d 0x3c1e6840d041a)) (q (w 0xd401484f9077e 0x2c16280190972 0x144112401989ba 0x17e429e84448053) (w 0xd613d80c6805f 0x1360a786e10ab1 0x3a028c4ed0bad 0x14e5bf84d90192))) (q (q (w 0x3962898bcd0279 0x4aa076c05f021d 0x18dc566411184a2 0x4ae6d583ce822b) (w 0x111a0a5c5c303fd 0x104420781a50d82 0x213c09f8cf10566 0x56e2e1827b103a)) (q (w 0x9a20b2c42b0731 0x169c610416984de 0x6962d386a48307 0xf2a0d3c5a70b75) (w 0x764222819d02c6 0x9cc6c441bb84a2 0xa642e0899e8383 0x67c43d84f703e6)))) (q (q (q (w 0xf245da8c60833f 0x71c63041d98a3e 0x11246c241c78392 0x180419f82d083b7) (w 0x16f20f9c41f1156 0x1f5c186857f01be 0x1b9c37441f98b46 0x1db443887888423)) (q (w 0xa4c5de42138e42 0x1e8449d85e3188e 0x8962e1887b0a3e 0x8e635e89fd0d4d) (w 0xd44294843506b1 0x5dc14e8b38847b 0x1e8c3d740fd81fa 0x18d43ff8443047e))) (q (q (w 0x8fc31e896882ef 0x5de01387ff02ee 0xde211fcb950421 0x3a12ac4c519ee) (w 0x476546811d004a 0x612075c15901d5 0xc451d418584b2 0xc617683bd15fa)) (q (w 0x1ffa12fc4f513d1 0x13c151426f84a2 0xfb4389404f841e 0x4d40448cb68517) (w 0x334c63b844b0542 0xa2c3038139041e 0x226145813f0e5e 0x11cc5b8820114c1))))) (q (q (q (q (w 0x67414d88170c6e 0x6d2100c44b0b5a 0x107420b83290246 0x244408241998332) (w 0x66410041058336 0x3c150844b020a 0x1b74259810a820b 0x34411d872b00d6)) (q (w 0x1cb40078011020a 0x112c07d80f701e2 0x3543978cd30e66 0x4e4145813f0112) (w 0x66404a872a8023 0x73c0ce859511be 0x221c40b88b5038a 0x327422d8d0b0a3a))) (q (q (w 0x1cd427781f7033e 0x4e466987310e72 0x1425685ad0c0e 0x175410781b7001e) (w 0x441508bbf0896 0x2560eb845a8113 0x3c4044c0890e25 0x3604397410581ce)) (q (w 0x41608283ed0333 0xca4307888b0319 0x5bc0448121015a 0x4e4098820f1666) (w 0x112c2ea873503ee 0x1c4c66983430022 0xfb408282a10332 0x53c4288aa48023)))) (q (q (q (w 0x15c10784eb0816 0x169c1f24089849e 0x93c0448112815b 0x2263eb813901ce) (w 0x20404d87f30611 0x99c09784490652 0xa5c42880f7001a 0x6bc0dc400d810e)) (q (w 0x21402382490462 0x24107800d064a 0x36043885101ee 0xddc1d884ff0e69) (w 0x6c40de809a808f 0x1ccc0438047001a 0x66409c8cd30e76 0x83c4a2801110a2))) (q (q (w 0x224389808901ee 0x1cac15488de801b 0xca404887d10f2e 0x110439d87330e5a) (w 0x1c4c09a84270892 0x16cc39b816f0096 0x92c1bc82430b1e 0x83c07b8945001a)) (q (w 0x2240cc80110272 0x11c425f84ca801b 0x11e121890f02fe 0x13c17c869b0e55) (w 0x3c400784bf099a 0x83c40e840d008e 0x12fc29d40478bb6 0x92c121817f08e2)))))) (q (q (q (q (q (w 0x28440f380468097 0x129431482710762 0xa8c39a804f05f2 0x3c11284bf08a6) (w 0x12c07d80f10e5a 0x11e2ed820f0e66 0x27b40c482a90499 0xa8c11a8271029e)) (q (w 0x3c40b7800f097e 0x142928b570e62 0x6641078047095a 0x1cec669800d0112) (w 0x3ec12540478022 0x11c39c809d0b66 0x27425f8428808f 0x664107804718ae))) (q (q (w 0x224389800d0112 0x12e25f80ac808f 0x12fc5358429009d 0x3c2d38027041e) (w 0x340cc804b01e2 0x3604480470e6e 0x11e0448c570331 0x1124173853506e9)) (q (w 0x12fc0bd860f0652 0x3092025c3b1154e 0xa14503814b054e 0x73c46f404f8f2e) (w 0xa9c15582a50c1a 0xadc02784350406 0x1cd4025872b00d6 0x6646698d810272)))) (q (q (q (w 0x1ccc0028731190e 0x170c04480470e5a 0x1e5a025c0110e76 0x247c22d81e1054e) (w 0x1ccc00287310096 0x1cec023872d0b86 0x174c519404b8022 0xa94101404f89f6)) (q (w 0x18343cb852b0a52 0x24c32840818b86 0xa445de868b0c86 0x13c04082930552) (w 0x2162e18c45190e 0x8e415384151039 0xb64141823d0102 0x21439880190e56))) (q (q (w 0x1cb402582250e6a 0x1cec09d8d81008e 0x272008c0890022 0x44023c73918ae) (w 0x3412887370332 0x3604487130112 0x180a008cc570ee5 0x5944f8404b92f6)) (q (w 0x16cc593408191b2 0x21e3e183cc810b 0x992044c0d307a1 0x1154578409b8c6a) (w 0x3de2d683c4815b 0x2c8a082c0271509 0x16ac1934113804e 0x4be0a481d48243))))) (q (q (q (q (w 0x1a1a098c14903b5 0x6427941498032 0x5962d383888297 0x2ba0bdc27b06e5) (w 0x72c0e340af8162 0x66601385688163 0x15920bac52702e9 0x170c678419d8b1e)) (q (w 0xbe2fd802e833f 0x10620d7c2df0479 0x153416d41b189ea 0x9fc1c98c24836b) (w 0x83c127856e8373 0x71613d88bc837b 0x88428685870085 0x71e6068ae08087))) (q (q (w 0x30a0e5cbcd0421 0x195c32886d3037e 0x1b9c37687a5017a 0x30e13d80e5179a) (w 0x98c1db8c730ded 0xee5d082d90076 0x12f2072c0090481 0x5439241d58d5a)) (q (w 0x23c456c812683b7 0x166a093c5b3077a 0x42c1058c0d007e 0x1ac0ac8b9b02be) (w 0xa7c0bf403f909a 0x38c10b86d90f9e 0x46403c8073001e 0x3bc093407381de)))) (q (q (q (w 0xf040b2800e80f3 0xef40b440e38b3a 0x10a42388bf28233 0x93c10781bd14fe) (w 0xbea093c7d70b5a 0x57e1918adf0af6 0x50c213816f1425 0x16fa0a1c51f12b2)) (q (w 0x94c34b87d70986 0x168c071849e82d3 0x32e06581a70fae 0x23c2071c3bd1505) (w 0x9c1de8a830092 0x93c1f240498b4a 0x29b40e7884683c3 0x9dc6c441e783d6))) (q (q (w 0xf841aa83de83d7 0x7c444385568403 0x83c0bd88c883e3 0x30520bdc00d049e) (w 0x319c23b420380be 0x241430687b71236 0x1252110c5c3090a 0x8ba0aec4fd02ba)) (q (w 0x31541f8422f86c2 0x10fc23e422f845e 0x34c19c4231882e 0x1764556423d842e) (w 0x9063c98587076e 0x2d92121c4a119f5 0x92623f847b082e 0x31607080c507c9))))))) (q (q (q (q (q (q (w 0x16545818a6707cd 0x3862d586250c4e 0xca2125c3f718f5 0x98e31b811508a2) (w 0x9960f58a3d0069 0x65c14f8d391a1d 0x99e20889a4832f 0x5820f8c55b03e1)) (q (w 0x32940e881cd08b6 0xd4c13e867b02da 0x303c09f8b910a5a 0x34464416183ee) (w 0xac2142c34f04fa 0x30a145c5f7001a 0x56402140c383d2 0x30e0d080c28087))) (q (q (w 0x2baa0d0c13f1722 0x16ac57e839f0062 0xa6e35580da8063 0xa760c9869918a1) (w 0xa7e0358c1d1199 0x1842152c6690d59 0x17da15bc60b119e 0x229a0ebcb1903ae)) (q (w 0x28f2042c207010a 0xd5a103c2f51042 0x55c34c86ab057e 0x6fc61c88210dd6) (w 0x64c1048c5104ee 0x55e20784110b86 0x2ba0c9c53f0331 0x1c82057c3290916)))) (q (q (q (w 0x115433741999276 0x1ccc42f87310577 0x9c3718aaf056a 0x1cca15fc40d0e6e) (w 0x2d22161c737004e 0x2ad2168c02709ca 0x13941cd826906d2 0x1da2134c02712fe)) (q (w 0x2ba16dc63b0576 0x38c56c8b250582 0x2afc2bd856301a6 0x9c1de8aaf0d22) (w 0x9fc10c40af8b4a 0x9426084aa8433 0x1a2a164c2c90632 0x2ce213bc27704fe))) (q (q (w 0x167c24c859d18ea 0x2b642f9869c84ff 0x9fc09a42df877a 0x2c40c6413581f6) (w 0x2bcc14340b182e2 0x2b7c6de839f15b2 0x71405d84cf07a2 0xa1e39285a5077a)) (q (w 0x1ea08cc62d0231 0x1cd41c285a5077a 0x169407d82de80f7 0x295c1fc872685cb) (w 0x9c38f82e509ca 0x1e82172c07b0e42 0x27a427b81990922 0x9c38f872704be))))) (q (q (q (q (w 0xb943928721070a 0x57c194419980f6 0x9c090828682bf 0x66603d82e50332) (w 0x1c940cc8c230e39 0x1c84013871f05ca 0x1cac39b82bf00f6 0x295c08c84e480f7)) (q (w 0x115c08941198242 0x44e39b80af1432 0x2413482db0111 0x3ec56d810501c6) (w 0x12341de85a5004e 0xa404f89de8013 0xa3c4788adb01c6 0x1db43b987a101f6))) (q (q (w 0x1ce42d280270ed6 0x1cdc03d8c570012 0x1db46dd87688013 0x1ec0048c5700d6) (w 0x315c3a740098e26 0x462004c07b0012 0x1cdc0048113004e 0x18d40bb80e080f7)) (q (w 0x2403d80270886 0xb7c32240098e6e 0x3bc5a48c1f09ca 0x240ca80270b4a) (w 0x2600487b10e6e 0x169452787c3015d 0xafc0d98739077a 0x274c39d87370012)))) (q (q (q (w 0x226004800b00f7 0x1dd455e844f0f05 0x1cea04fc0270efe 0x27c12980e90286) (w 0x1cdc004807b0112 0x21fc1a2409f8e6a 0x144459f80bb0272 0x1e22039c25300e6)) (q (w 0x1cc3bb80310cbe 0x2403d8089013e 0x57a004c737057e 0x3ec47885f315b2) (w 0x1cdc2d28027077a 0x206c0bf8b3880e7 0x34c11e86150c2e 0xca418e82290046))) (q (q (w 0x3ec5278adb0be6 0x642458c210cf2 0x169427089cf004e 0x240398c57077a) (w 0x4a403c40738e6e 0x2b6c02482531aae 0x2d22024c0e9004e 0x1cc024807989c2)) (q (w 0xf8a004c7370012 0x12605f80bd05c2 0x2e1455585290641 0x1ee3178ca880e7) (w 0xdfc190813d1199 0x10bc52c84691882 0x8fa044c13f0a82 0x27e09f80bd02b2)))))) (q (q (q (q (q (w 0x2b3c32a84a11a39 0x1caa057c1470c6e 0x1cd4399873b00ba 0x24396802701c3) (w 0x1cca074c72f0e6e 0x2439680271712 0x22d2082c7350e6e 0x85410b81970a8e)) (q (w 0x238c15080e70b2e 0x44e1298027084e 0x20c409c80750141 0x41438982530226) (w 0x1cac07487370e6a 0xb2426a40758e5e 0x1cc426f82c515aa 0xddc6cf80bb013e))) (q (q (w 0x7dc217851f08d2 0x1b5a04fc0270e66 0x1214406827116ee 0x1a7c2b540e982b2) (w 0x34f439880e90176 0x1ce404f873b0c5a 0x1cd42d380270e66 0x2da204fc73510fe)) (q (w 0x7dc42382b102de 0x1c4c5a6873104a6 0x1cb403a8737013e 0x28204fc7350012) (w 0x27c09f8713007a 0xf639780750e6e 0x18d404d83a715d1 0x1f603e848080eb)))) (q (q (q (w 0x34f420f826116ca 0xf439b85a70c76 0x27e0a48d3c8137 0xdb401188cb01a5) (w 0x33418c814b0652 0x2d942368475083a 0x13e4162809f0386 0xe9c03e402389be)) (q (w 0x139424d839b04e2 0x19c2d3870116e6 0xd3405d841f0c76 0x19e013872b0e6a) (w 0x9c4398892d1261 0x19c2d3809b1a7a 0x1ce431d8b870e26 0x1cd439b80270e66))) (q (q (w 0x7c2a14067807a 0x1d439d407d86be 0x117445d870100fa 0x1d601387330e6a) (w 0x3554022821b168d 0x23243d08139051e 0x1c4c12987ff0e76 0x1ccc39a827b00ea)) (q (w 0xdc0114045804e 0x2439680450e56 0x19c01e80cf0bb6 0x119a011c7370e6a) (w 0xf4c11f40378cfa 0x10cc2a1403d82b2 0x87c2f44045886a 0x2439640679342))))) (q (q (q (q (w 0xe640248ac280eb 0x12621788c30822 0x1f61948dbd0bdd 0x26e3ad80190ef9) (w 0x1cdc31c85a70d7d 0xb0c01e87310046 0x2861d48328813f 0x27c09c864b0e5d)) (q (w 0x22439b80230c72 0x84204fc0750586 0x21d4066c0d701b2 0x3a60cf87a481a7) (w 0x9ec080882d0f25 0x9ec069804507c6 0x22416c809f0e72 0x1afa022c0750586))) (q (q (w 0x1a9439540898c7e 0x27e39b85a70046 0xe64373841100e5 0x4fc3ac80491186) (w 0x3340244073885e 0x11404f4049827e 0x6401e877a813f 0x8c024809f00e6)) (q (w 0x1d409f80450586 0x136c57a874e807b 0x18fc61040498032 0xbdc02487510ed2) (w 0x1ce401185a7008a 0xf639b803d013e 0x1b9c022caab03a9 0xb6409f806b173a)))) (q (q (q (w 0x2082024c0750586 0x195c6678c43181a 0xf4c0b88173017e 0x1240ac8963119a) (w 0x1d4161813f00d6 0x1df404487728093 0x120c571862280e7 0x3dc1d6807d0b26)) (q (w 0x1cc431985a70542 0xb642d3803d00e6 0x12401180750586 0x73c25a40498e6e) (w 0xae40f781c680e7 0x10c439c885f17d6 0xa8407b83ad0652 0x1cec319896302b2))) (q (q (w 0xf403582c30092 0x12639b802300ea 0x26c35282f70f21 0x169c01e80490eb6) (w 0x1caa01ec7370046 0x169c01e86331842 0xf602480230e6e 0x1c4a024cb490e4d)) (q (w 0x2ecc3964075807a 0x3044335407d8012 0x2240b989068113 0xb64217882f0772) (w 0x1f4004803d0e5a 0x514092407d9182 0x307c12986390e1e 0x10bc41d87370046)))))))) (q (q (q (q (q (q (q (w 0xb6403e80090e5a 0x1d4004872d0586 0x153444d8c1e8013 0x1cdc01e87270046) (w 0x22622f812c80fb 0x12426d82f30ef9 0x1cdc004807d04f6 0x1d2004c03d0046)) (q (w 0x240118633183e 0x6438e40098e6e 0x69439240498e2e 0x1cdc011803d0e2e) (w 0x8c004805500eb 0x1e43ac40558e6e 0x8c39b807500aa 0xbcc02440558012))) (q (q (w 0x126011803d04f6 0x2d2426d84e10ea1 0x15413d804905e6 0x2600480230e6e) (w 0x1c72024c63f1a11 0x7cc138803d0d5e 0x8c31f841f0092 0x1ce41d2873705fe)) (q (w 0x1c72024c72f0046 0x169c2db84db05e6 0xf4011863f04f6 0x8c02486850e6e) (w 0x126004872f0e6e 0x12434281830e2d 0xf4004872f0c7e 0x35e2004c0230e6e)))) (q (q (q (w 0x234414f40238346 0xf6389872f027e 0x1ce2024c6930f05 0x13c42fe4055813a) (w 0x2f4683407583d6 0x23342bc8bcd0166 0xedc21c40798dce 0xb541bd887880fb)) (q (w 0x35416988f08137 0x2ec15a810b110a 0x16bc03587c91802 0xf4399809d8e5a) (w 0x27e01e845d04f2 0xd742538b5b1235 0x207435581b10aa2 0x213c43786c1033e))) (q (q (w 0x170c136827b19da 0x33662b87670167 0xfcc1fa81310169 0x1c1c3648413081a) (w 0x33b42328641103a 0x170c066827b0276 0x11742da8c570ece 0x27c01e85db0012)) (q (w 0x2d64da85f6813f 0xdec1c080971009 0x25e0ec829310d2 0x8c33f81a9044d) (w 0xb740b984b6819b 0x33628f80cc81a7 0x2c644ad838116c5 0x1bb406e83d303ee))))) (q (q (q (q (w 0x614347835d0cb2 0x1ac08580cd0f4a 0x117404b851f01a6 0x311c6b88c16819b) (w 0x2fc05e865703ee 0x34c22e8097019a 0x27c01e873b0a3e 0x25c4e9872c812f)) (q (w 0x27e00a8738812f 0x1942066c009012e 0x3022069c681111e 0x1a2c65888df039a) (w 0x31bc08580d701a6 0x34e0f5806b0432 0x2a2428584390f25 0x13d420a85850b0e))) (q (q (w 0x9ec01a81c50446 0x117406680d305b2 0xc1201ac097007a 0x3760bc86bd130e) (w 0x13a440e4105835a 0x9ec67680b308ca 0x13d40f840b38b86 0x41406e85c70702)) (q (w 0x1cea082c09b00d6 0x33401e845d0166 0x121a01ac097006a 0xfd41ef85891556) (w 0x87408285c5076e 0x1ac60b8beb043e 0x34c0fb80bd017e 0x33404b80350c0e)))) (q (q (q (w 0x11608180448167 0x15542fe8661128d 0x146420a826d0a9e 0xe0412084390b8a) (w 0x2e840d5809b10f2 0x181c06680b305b2 0xf422e8097006a 0x13a437540358e6a)) (q (w 0xf662881bf066e 0x309462c833709d1 0x9ec07a881d0372 0x1f9c25d8974812f) (w 0x31041418671120a 0x26e0f582d9035e 0x161c2fe8b6f0441 0x16c63988f501ba))) (q (q (w 0x26c35e8321017e 0xb640d78c410506 0x3cc177405b9742 0x30ca04dc5b31806) (w 0x19dc67640b38d42 0xf8403e83e2819b 0x6346b78301198a 0x26d41bd8381039a)) (q (w 0x32942fb834f03ae 0xd4389407d83ee 0x5bc1698940806b 0x53c15a818b110a) (w 0x1ac28286bb1982 0x1ac373811a81a7 0x3760ac83d3109a 0xd406981ed0e61)))))) (q (q (q (q (q (w 0x27439687330e5e 0x2404f87390e66 0x1bc4521825a813b 0x724664818c81e7) (w 0x55c2fe41038b86 0x2fac15480dc820b 0x207419b8291147a 0x40c13d884f01ea)) (q (w 0xd42a6806b0372 0x1cea06ec09d0b86 0x274c3b940f593a6 0x3d439641038eba) (w 0x1e2089c0dd01eb 0x321439d4079827e 0x44c39980790e5e 0x1e601a809d01ba))) (q (q (w 0x1aac32b82dd0979 0x2ae055872c813b 0xedc1ad8073060d 0x1e7436e88e90b06) (w 0x305a039cba105b2 0x10da06ec1510cfe 0x12bc15b860d0b92 0xa9c15586cb11be)) (q (w 0xb7416b87a5199e 0x1ac05880dd119a 0x161451441139ace 0x12f208cc7a50446) (w 0x333c15586ab002e 0xfc4668113110a 0x42c06e80b10232 0x5e03c80f500d6)))) (q (q (q (w 0x2104347884d0139 0xfe05e80bf00d6 0xfec21b8675023d 0x311c562825d0a52) (w 0x82450382910b96 0x7bc60b409d84e6 0x2c404e803f02a2 0x5c07a80bd00d6)) (q (w 0x16c048401780f2 0x6ac1968241085e 0x2416c887903ba 0x10540e28090807f) (w 0x90446684610872 0x21e40ee81ab065a 0x16e004803f05b2 0x16c05f803b0089))) (q (q (w 0x774196803f00e6 0x5c16c81ab10f2 0x5e01a854d00f2 0xd62e18bbd03fd) (w 0x22201dc48502b9 0x1e7436e8a65065e 0xcd42f4403f85b2 0x16e1bf84110606)) (q (w 0x1ce2e1817d105d 0xd200bc0170e25 0x20740cf8291066e 0x1a3a01ac24d184a) (w 0x1f9a03cc531020a 0x8e414e80690162 0x30e411040898506 0x1ae403c808902b2))))) (q (q (q (q (w 0xb6462081af0506 0x36c28c857280f3 0xd7435682d9147a 0x1bac0ee829a8113) (w 0xcbc20a81bf0d32 0x24616c85fd18a2 0x6e403980690471 0x6bc14180790076)) (q (w 0xab201dc2d91882 0x602039c1e90976 0xcbc37b85e70a5e 0x244044835d0636) (w 0x303203cc03b05b2 0x217c4b188210572 0x1aa43b1407980f2 0x2464288a388113))) (q (q (w 0x72a04ec3a302cd 0x2c6217813f0126 0x2f600b844f0e55 0x2f605e80550011) (w 0x4206dc09b0ea1 0x2f439c401193a6 0x9242478242817b 0x1d344e9875a81bb)) (q (w 0x42e2088366820b 0x44e21681dd08d1 0x35ec1ee80d905c5 0x36618f8433076e) (w 0x7dc159813901b9 0x1d7c00c87630c82 0x176c2da827b05ee 0x2f462b80090c0e)))) (q (q (q (w 0x1cba06ec0170322 0x53c028411982b6 0x17f461c8c51081a 0x2f406e811880a3) (w 0x3a613d80e881bb 0x3a208cc21904c9 0x46e2e1826d18de 0x3a6637821901d1)) (q (w 0x161c6bd8c7f0a85 0x40636d82070202 0x8944648107012d 0x13a4080409784f6) (w 0x213c0cf803d066e 0x56c2e1827b103a 0x25c08d403d81d2 0x2f406e80b1007a))) (q (q (w 0xd2408a8328807b 0x18dc22580f70542 0x2fc19982bc812f 0x140466d827700ce) (w 0x265c0ac81e709de 0x2c601e80f480cf 0xbdc39880190e69 0x158419b8042817f)) (q (w 0x2fc395404381d6 0x71205fc0bd002e 0x8ec0c6840d020e 0x2d439d844b039a) (w 0x9ec0fb88c91866 0x1cc41628075069e 0xf405e80bf157a 0x1ea41008b5a817f))))))) (q (q (q (q (q (q (w 0x161c10580d50cb6 0x22f411180b30406 0x7dc13d8c6f018e 0x5c05f872a8167) (w 0x10e13d8042817f 0x31e13d81a10ed1 0x1db4109813f0185 0x5c02180c70032)) (q (w 0x2fc05880bd0bb6 0x2d2021c0170e56 0x41c028818d039a 0x16b416280b30176) (w 0x265412b87730ed2 0x9ec0fb88c91866 0x2fc033834f0b6a 0x10c00480b1007a))) (q (q (w 0x5c3958017017a 0xf605d8050802f 0x30200bc0170e25 0x401c84bd054a) (w 0xbdc38740018146 0x1b3c37d81410e12 0x2c4e7821b089e 0xa201cc017077a)) (q (w 0x2cac20483390252 0x17cc19480e311e2 0x16cc07783bd15b2 0x1bec15d80868087) (w 0x2ec5cd82230e62 0x23c460d80850086 0x16cc07783bd15b2 0xe400b8b2b084e)))) (q (q (q (w 0x86c2f988068073 0xef456c80390cc6 0x1cbc2d9801701de 0xe662b83d701ea) (w 0x42a021c00900aa 0x20bc63f80410ce6 0x81c2c3820b0f52 0x15f4148840f02ea)) (q (w 0x2e14217881d184a 0x3fc29885c317da 0x4aa020c27b002e 0x2ec20682cb025e) (w 0x1460f585fd00ea 0x1c02033c0390e59 0x1cbc021827b0282 0x32940008cc480eb))) (q (q (w 0x16c03c811903de 0x9ec16c803f00e6 0x6033801701fe 0x39c150818700c1) (w 0x1cac0008cd90e66 0x9ec0a0848d0016 0x10439d873500ea 0x5c01c872f0086)) (q (w 0x10c17b873100ce 0x75c01e81c08003 0x39c0c383851b7a 0x1cec39585ad08a2) (w 0xd3c03a80410016 0x542da854d0c92 0x232409c85f7051e 0x19c00b872f0002))))) (q (q (q (q (w 0x1cc4021827b0012 0x1cea000c04305ee 0x7340578079006a 0x1a4156818d02a2) (w 0x9ec03381f5070e 0x1cac39a80010086 0xca201ac0170016 0x18dc2e886550462)) (q (w 0x4bc0f283408073 0xec20684ed0e66 0xe439d881d184a 0xd466f87010762) (w 0x19c00587350e56 0x5c000804304f6 0xd602182f70e62 0x112c1bb8ae71179))) (q (q (w 0x14439d81d700fa 0x1cac0da8701019a 0x232409c80cf0016 0x422e8035069e) (w 0x3fc2da804304f6 0x60048067002e 0x1f5c2d980ef03c1 0x5403740098002)) (q (w 0x5e00080090e72 0xd6000863902d1 0x1cdc000800b0195 0x6c022400b802e) (w 0x6ac46682d9021a 0x2b43e1401780d6 0x459280530037 0x78c04c814c8073)))) (q (q (q (w 0x11e403f817f03a6 0x126409a827f0052 0x16cc1de82cf0576 0x83c048885101f6) (w 0x17b430a40298002 0x74c2418123045e 0x5fc25a81370336 0x3e41bb82d30b3e)) (q (w 0x1f0c235865d08aa 0xa451f840d0836 0x9ac428809102de 0x141410785b3077a) (w 0x2bb2014c00101f6 0x34400783bd0576 0x3a01dc0010192 0x406480d10036))) (q (q (w 0x58c11685068037 0xec00d804b0c06 0x34400780fd088a 0x3407d80290192) (w 0x16cc3a9874f0a0a 0x11bc24680db041e 0x439c800b0072 0xe0c01183708037)) (q (w 0x2c6420288c912b6 0x147c00681f7188e 0x1d4c00d87550002 0x41406d846f0e9e) (w 0x1ce400a848d0072 0x2c389401b8002 0xbfc00580288047 0x2ec39c80d308ba)))))) (q (q (q (q (q (w 0x6c011813f119a 0x6c01180d30e66 0xbc439a400b8e72 0x2c1de813f0b66) (w 0x1cba005c01b0046 0x15439c800b0136 0x120c02681888017 0x26d44f381cd0a46)) (q (w 0x2e00587368037 0x382011c001034d 0xa601382ff0c0e 0x339c1bc82970375) (w 0x169c1078251016e 0x2e00087390016 0x1c4a01cc0010151 0x1c4a01dc001049e))) (q (q (w 0x49c12340098012 0x176c0de827103f2 0x14389803d8002 0x287a01fc0010016) (w 0x1a2c05186650cda 0xa3420286c1021a 0x4035800d119a 0x6600c872a8083)) (q (w 0x316449d82671481 0xa2c07a87330156 0x3439a81f7050a 0x6400080050016) (w 0x10c02080f48087 0x1cd2020c03f0016 0xb1400d40198032 0x1cac3998275044a)))) (q (q (q (w 0x640fb88c90516 0x2c002800d051a 0x1cca005c0410002 0x2c000800d002e) (w 0xfc002848d0082 0xa5462c40058002 0x1ae4190816d055e 0x30f455c85790a56)) (q (w 0x2e2e1813f170a 0x5e0388077001d 0x8ca00cc0010469 0x411b401b8002) (w 0x10600080c8807f 0x342021c0010455 0x410740458002 0x13600082888097))) (q (q (w 0xde2028c0010fc1 0x41f540538002 0x18600083c280b7 0x102a033c00107d9) (w 0x422240698002 0x1c6000844c80df 0x812039c0010d11 0x450a40758002)) (q (w 0x1e000800680ef 0xa03cc0010775 0x426240038002 0x1fe00082a280fb) (w 0x24d2042c00109a1 0x41c840878002 0x26e00081108123 0xb2054c0010ab9))))) (q (q (q (q (w 0x4140402d8002 0x2b600085748157 0x1602058c00103f5 0x42d140b38002) (w 0x2de00085ce816b 0x1f5a05ec0010a11 0x412740bf8002 0x30e00082508183)) (q (w 0xba063c00102a5 0x412a402f8002 0x36000800c8193 0x7e2065c00104dd) (w 0x40de40cd8002 0x346000817a819f 0x49a062c0010189 0x40b040d38002))) (q (q (w 0x36e0a7803e8003 0x26604c839d0141 0xba050c47102fd 0x1fc007402f873a) (w 0x114007407f815a 0xc00440418082 0x2dd43834009800a 0xacc01281f501ce)) (q (w 0x304034827102d6 0x12c05f80b5019e 0x1c62056c005001a 0x1400480ad0006) (w 0x1b0c06740098e5e 0x12c2d38538815b 0x2f7c1478c0a81bb 0x38e5138be681c3)))) (q (q (q (w 0x163c04c81df17bd 0x304025802d152e 0xbc3e1402d83fa 0x231c273870d005a) (w 0x33c0378779095a 0xb600280150eae 0xb4017c92f0f01 0xcc015802501c6)) (q (w 0x2d4034806f02d6 0x12c060800d019e 0x543c3872300a2 0x14004842f0e72) (w 0x12bc0aa80768057 0x1fec5dc824b07ba 0xb6242842f076e 0x1942019c13f006d))) (q (q (w 0xb407985671932 0x2f0c01985c91772 0x24c50380a70f66 0x10bc3bd8405179a) (w 0x240108005027e 0xa3404040218056 0x10bc2e1857d0a62 0x84015c009001a)) (q (w 0x18e412987d48043 0x5aa016c7130e6a 0x1674059803780d2 0x17e40028be7079e) (w 0x1d5401a871680a3 0x26627280228103 0xd60028027006a 0x16402585a701c1))))))))) (q (q (q (q (q (q (q (w 0x20401a871d0e3e 0x242178739005a 0xb60028021004e 0x31a01ac4e10045) (w 0x1a400d816b0bf2 0x2a4061804b00b6 0xd439a401b800a 0x30c0358090806b)) (q (w 0x16e09f87590b4e 0x1d52040c6390151 0xd402d80810052 0xa60108009005a) (w 0x8c27086451a99 0xa42ed80210c0e 0x5943338c68805b 0x1d4025800d016a))) (q (q (w 0x1c5a01ac005017e 0xd438e871f01ba 0x24217802d00b2 0x140148021004e) (w 0x2a41b78022805b 0x1cca011c5db0c0e 0xb4011872b0016 0xa401080270012)) (q (w 0x860ed87228017 0x1dea011c6210f0d 0xa600287790d8e 0x17427180e50ead) (w 0x142a683d7095a 0x1bc0b58025005e 0x2d4060801500d2 0x8439c80bf019e)))) (q (q (q (w 0x362012c0050096 0x193c01986b1003e 0x2f343218093014e 0x7dc1eb80291062) (w 0x2c0068025085e 0x1439840098012 0x260158008803f 0x9600280d10e39)) (q (w 0x33c60f80bf00a1 0x1402c871d05a2 0xb605f801a8057 0x6c0208ab71225) (w 0xb438f804b0b4e 0x15340158059004e 0x1914054402b8e72 0x11414780c8805b))) (q (q (w 0x4fc0fb801b0562 0x1534303802d0056 0xb200dc0090016 0x6c303854d0bb6) (w 0x26397800b0012 0x434100806b05c5 0x2f3406b83b9173e 0x6e01c80ec8017)) (q (w 0x22015c0c314d5 0x18fc054402d98ae 0xce02086f8805f 0x25c2016c02d0e59) (w 0x162201ac147017e 0x1a2c1db809300e6 0xb2022c7e7177a 0xd43894051813e))))) (q (q (q (q (w 0x11201dc0090076 0x7c242804f035e 0x1942022c02d0b86 0x10ec35b800b0036) (w 0x2e5e6835d0d16 0x2a00dc27101b5 0x3420286c1008a 0xb400f85c3190e)) (q (w 0x62005c0510076 0x1cda00cc005006e 0x24017800b8016 0x7e12980348013) (w 0x1f412280a100fd 0x169c061804b004e 0x260048734805b 0x3c400786c300c1))) (q (q (w 0xac4147805300fa 0x3400481f70016 0x1c644e987268013 0xf541608daa8017) (w 0x2e004800a805f 0x1cea01ac32d11ed 0x1c4c03380378012 0x11623a808a8077)) (q (w 0x220c0fa8ca500f1 0x15dc347404f9a6e 0x119c50e865707b6 0x144c087810b00be) (w 0xa345e681130072 0x1400180d7027e 0x14e50b846a80a3 0x171c1ae87e70216)))) (q (q (q (w 0xa3424285530b12 0x1acc208805280b3 0x27c001405380b2 0x67202cc0050076) (w 0xe3c18980ab05a6 0x22a4194832b0582 0x6dc05c86cd00ae 0x144c087853309ae)) (q (w 0x5bc02880390e66 0x12c06a80d718ee 0xebc01b82a10b5a 0x4fc5e6804f0e02) (w 0x14004803b0006 0x2e7c1008052809f 0x4c00383b9014a 0x1cc4027810900c6))) (q (q (w 0xc09f8bcd00b2 0x1cbc39a80050076 0x295403d878c800f 0x1e1c04d87888027) (w 0x295439b40138026 0xa84016404f806e 0x176c027878700a3 0x1cac01b80070026)) (q (w 0x1c04b8036800f 0xe2003c72b0e6a 0x4340518003179a 0x4e00288cd00d6) (w 0x287444283d90bb9 0x40c3b88463193a 0x26d403b80130ed2 0x53c01f8271055e)))))) (q (q (q (q (q (w 0x237c0c581ef03d2 0x28c03d8b3302de 0x233405d810d01aa 0xec003806b006e) (w 0x14004800d0096 0x202401384e48077 0x1e2c0438720807f 0x5bc67a404f8012)) (q (w 0x12c3c58013021a 0x13c07f8d8100d6 0x24003803b0eda 0xdc05787128027) (w 0x1b40c6403b8026 0x98c166816f0a1e 0xa8407b8b330806 0x12c31b84e70896))) (q (q (w 0x43406a82ff0b5a 0x3214002806b001a 0xdc06580070076 0x13942db403b8026) (w 0x1401385a10c6a 0x194c14c8044809f 0x1a400c80cd023a 0x2d406080c5007a)) (q (w 0x662d6804b017e 0x354599816f0071 0x43c0868bcd0146 0x3400c872100d6) (w 0x13c04480230096 0x1c01d82ff0f16 0x1d5a003c0090026 0x16840028717007e)))) (q (q (q (w 0x39406f40138eae 0x1b4405f80c1010a 0x177c30a800b0047 0x16b402585cd002a) (w 0x138c245803713a6 0x142da80070a9a 0x127400e80348073 0x13bc4f58a2d10aa)) (q (w 0x33c38e800b0f5a 0xe439c82b304e2 0x3400381f7095a 0x23c037401d800a) (w 0x5400580c1019e 0x274c02587390092 0x342c0e88886806b 0x13bc13a85590073))) (q (q (w 0x94464828d0562 0x7dc397801d006a 0x2401b800d000e 0x138c30a8022803b) (w 0x26c2e680310e46 0x1424585ad0096 0xc606987128047 0x1c8a011c54d0046)) (q (w 0x4c011802700ce 0x1c2a68037003a 0xca43208a688027 0x1d9c05e80b7002a) (w 0x1c2a6875b0e4e 0x4c22e80110b6a 0x2bbc10640118012 0xcc2e6804d067a))))) (q (q (q (q (w 0x14318841f168a 0x138c008872b0062 0x16d4003854d095a 0x2a00ec0050026) (w 0x18c400a8983017e 0xe422d4015800a 0x33c145871d09de 0xacc142827104ea)) (q (w 0x153400a8739001a 0x74009800703ee 0x4600280090022 0x24393801f0f1d) (w 0x1c4c34a8736802b 0x460098011002a 0x2400280030205 0xdc4e980548007))) (q (q (w 0xa1404a87688027 0x7dc15882590002 0x24001800d1192 0x1c0098001800a) (w 0x1443c640138022 0x3a00ac0370026 0xc6416382c11a22 0xefc00b809d062e)) (q (w 0x122c27180b10c2a 0x1404d85ad0b9a 0x1f0c01783ce801f 0x26d412c838c802f) (w 0xe2c6218117131a 0x12b4007870d00ca 0x26c3bc876f0a9a 0x64a007c0050012)))) (q (q (q (w 0x6dc020801708b2 0x1534150800f0f02 0x4c00a809b0096 0x3e0088007006e) (w 0x3c3ab809b0eb1 0x29b2007c013006e 0x96413e89b503a2 0x7dc3bc88c90562)) (q (w 0x34003800f0026 0xb2009c0050012 0x440fb8013185a 0x1cbc003800f0bb6) (w 0x1c2008c047001f 0x20c31888010086 0x44004878f0e72 0x46003800f0a9a))) (q (q (w 0x177a009c02b0e71 0x1d6c3ac87570266 0x2400780130022 0x7445368730801f) (w 0xac41598259136a 0x2400281f7051a 0x3e0068007001e 0x2e00680ad0015)) (q (w 0x26c00580670041 0x2e0038739006e 0x3c035808d000d 0x1dc4351876e8023) (w 0xc1eb80290022 0x1dcc04d87708007 0x13942dc88990926 0xc01385a70186))))))) (q (q (w 0xbfc003854d0016 0xe0028009001e 0xe140fb88550049 0xc397800f000e) (w 0x1c00080028013 0x9c04c40018012 0x30401087188007 0x18c4099880100e2)) (q (w 0x6438940098e72 0x600080370012 0xacc0c780bb0035 0x12c0fb806b119a) (w 0x1c0078001001a 0x400280028003 0x1c2a6800f05fe 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  intro h14 h20 h27 h28 h32 h44 h52 h58 h59 h64 h78 h79 h91 h96 h106 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2739531 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1230 u84 84) u96 96),(R u101 Z2311 101),(R Z3207 u122 122)⟩,⟨Z289,(R Z1525 u14 14),(R Z2487 u108 108),Z3501⟩,⟨Z566,Z1825,(R Z2777 u53 53),(R (R Z3896 u14 14) u78 78)⟩,⟨(R u20 Z990 20),Z2023,(R u57 Z2925 57),Z4151⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2369,Z3258⟩,⟨Z406,(R u91 (R u79 Z1598 79) 91),Z2586,Z3613⟩,⟨(R u79 Z657 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2812,Z3936⟩,⟨(R u21 Z1077 21),Z2049,(R u121 Z3026 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1375 91),(R u79 Z2412 79),(R Z3312 u96 96)⟩,⟨(R (R Z481 u14 14) u42 42),(R u106 Z1749 106),Z2636,Z3668⟩,⟨(R u32 Z797 32),(R u101 Z1937 101),Z2850,Z4042⟩,⟨(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),Z3105,(R u85 Z1112 85)⟩⟩,⟨⟨Z156,(R u85 Z1481 85),Z2444,Z3353⟩,⟨(R u91 Z541 91),Z1785,Z2690,Z3756⟩,⟨(R Z908 u17 17),(R u101 Z1985 101),Z2886,Z4126⟩,⟨(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3178,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1242 57),(R u101 Z2322 101),Z3231⟩,⟨(R u79 Z334 79),(R (R Z1549 u78 78) u96 96),(R u121 Z2516 121),Z3519⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2792,Z3910⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),Z2030,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4163⟩⟩,⟨⟨(R u65 Z66 65),Z1325,Z2383,Z3262⟩,⟨(R u1 Z421 1),(R u32 Z1614 32),(R Z2592 u122 122),Z3637⟩,⟨(R u79 Z760 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2823,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u21 Z1083 21),Z2053,(R u121 Z3036 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1391 91),(R u79 Z2417 79),(R Z3316 u96 96)⟩,⟨(R u106 Z495 106),Z1754,Z2644,Z3692⟩,⟨(R u79 Z812 79),(R u101 Z1941 101),(R Z2856 u117 117),Z4048⟩,⟨(R u21 Z1131 21),(R u106 Z2152 106),(R u57 Z3117 57),(R u21 Z1131 21)⟩⟩,⟨⟨(R u20 Z160 20),(R u85 Z1488 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3420⟩,⟨(R u79 Z545 79),Z1798,(R Z2698 u84 84),Z3814⟩,⟨(R (R Z930 u81 81) u84 84),(R u101 Z1995 101),Z2897,Z4133⟩,⟨(R u32 (R u20 Z1187 20) 32),(R Z2218 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u32 (R u20 Z1187 20) 32)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),Z2343,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),(R u32 Z1557 32),Z2560,Z3525⟩,⟨Z603,(R Z1866 u108 108),Z2796,Z3917⟩,⟨(R u21 Z1044 21),Z2035,(R u121 Z2938 121),Z4167⟩⟩,⟨⟨(R u65 Z70 65),(R Z1336 u122 122),Z2390,Z3293⟩,⟨(R u65 Z441 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3644⟩,⟨(R u79 Z773 79),(R u37 Z1908 37),(R Z2832 u53 53),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1104 85),Z2057,(R u121 (R u91 Z3040 91) 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1424 91),(R u79 Z2424 79),Z3321⟩,⟨(R u106 Z505 106),(R Z1761 u97 97),Z2675,Z3742⟩,⟨(R u20 Z894 20),(R u37 Z1960 37),Z2863,Z4106⟩,⟨(R u21 Z1144 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3138 121),(R u21 Z1144 21)⟩⟩,⟨⟨Z174,Z1500,Z2471,Z3428⟩,⟨(R u91 (R u79 Z550 79) 91),Z1808,Z2765,Z3821⟩,⟨(R u20 Z943 20),(R u101 Z1999 101),Z2906,Z4139⟩,⟨(R u20 Z1195 20),Z2222,Z3192,(R u20 Z1195 20)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1288,Z2358,Z3245⟩,⟨Z402,(R u91 Z1592 91),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3602⟩,⟨(R Z615 u108 108),(R Z1870 u108 108),(R Z2802 u117 117),Z3930⟩,⟨(R u85 Z1062 85),Z2045,(R u121 Z2942 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1340 u122 122),(R Z2406 u15 15),Z3301⟩,⟨Z455,Z1728,Z2623,Z3661⟩,⟨Z777,(R u101 Z1932 101),Z2840,(R (R Z3959 u14 14) u78 78)⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),(R Z3100 u122 122),(R u85 Z1108 85)⟩⟩,⟨⟨(R u20 Z149 20),(R u21 Z1449 21),(R u79 Z2428 79),Z3326⟩,⟨Z521,Z1773,Z2681,Z3749⟩,⟨(R u20 Z898 20),(R u37 Z1971 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4112⟩,⟨(R u85 Z1166 85),Z2185,(R Z3155 u117 117),(R u85 Z1166 85)⟩⟩,⟨⟨Z182,(R u32 Z1511 32),(R Z2483 u108 108),Z3475⟩,⟨(R u79 Z556 79),(R Z1813 u97 97),Z2769,Z3854⟩,⟨(R u91 Z980 91),Z2016,Z2910,Z4145⟩,⟨(R u20 Z1201 20),(R u37 Z2284 37),Z3200,(R u20 Z1201 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1233 u84 84) u96 96),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨(R (R Z295 u69 69) u78 78),Z1533,Z2488,Z3505⟩,⟨Z567,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2778 u53 53),Z3901⟩,⟨(R u20 Z992 20),Z2025,(R u57 Z2926 57),Z4152⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2372 106),Z3259⟩,⟨(R u1 Z408 1),(R u79 Z1599 79),(R Z2588 u122 122),Z3632⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1889 101),Z2813,Z3937⟩,⟨(R u21 Z1078 21),Z2050,(R u121 Z3027 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1388 91),Z2414,(R Z3313 u96 96)⟩,⟨(R (R Z484 u14 14) u42 42),Z1750,Z2639,Z3670⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1938 101),Z2851,Z4043⟩,⟨Z1128,(R u121 Z2102 121),(R u57 Z3106 57),Z1128⟩⟩,⟨⟨(R u20 Z157 20),(R u85 Z1482 85),Z2450,Z3412⟩,⟨Z542,(R Z1788 u33 33),(R Z2695 u84 84),Z3774⟩,⟨Z927,(R u101 Z1986 101),Z2887,Z4129⟩,⟨(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),(R (R Z1550 u78 78) u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3521⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1851,Z2793,Z3914⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),Z2031,(R u121 Z2935 121),Z4164⟩⟩,⟨⟨(R u65 Z67 65),Z1326,Z2385,Z3263⟩,⟨(R u65 Z434 65),(R u32 Z1620 32),(R Z2593 u122 122),Z3639⟩,⟨(R u79 Z768 79),Z1905,Z2824,(R (R Z3949 u14 14) u78 78)⟩,⟨(R u21 Z1084 21),Z2054,(R u121 Z3037 121),(R u21 Z1084 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1392 91),(R u79 Z2418 79),Z3317⟩,⟨Z499,(R u106 Z1755 106),Z2645,Z3694⟩,⟨Z821,Z1957,(R Z2858 u117 117),Z4049⟩,⟨(R u21 Z1133 21),(R u106 Z2161 106),(R u57 Z3118 57),(R u21 Z1133 21)⟩⟩,⟨⟨(R u20 Z161 20),(R u85 Z1490 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u91 Z546 91),Z1799,(R Z2699 u84 84),Z3816⟩,⟨(R (R Z932 u81 81) u84 84),(R u101 Z1996 101),Z2898,Z4134⟩,⟨(R u20 Z1189 20),(R Z2219 u108 108),Z3186,(R u20 Z1189 20)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),(R (R Z2351 u14 14) u42 42),Z3239⟩,⟨Z371,(R u32 Z1562 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3557⟩,⟨Z612,Z1867,Z2797,(R (R Z3918 u14 14) u78 78)⟩,⟨(R u21 Z1046 21),Z2042,(R u121 Z2939 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1337 u122 122),Z2394,Z3295⟩,⟨(R u65 Z446 65),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3645⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),Z2837,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1105 85),Z2061,(R u121 (R u91 Z3041 91) 121),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1430 91),Z2425,Z3322⟩,⟨(R Z506 u78 78),Z1765,Z2676,Z3745⟩,⟨(R u20 Z895 20),(R u37 Z1961 37),Z2869,Z4107⟩,⟨(R u85 Z1156 85),(R (R u106 Z2168 106) u122 122),(R u121 Z3143 121),(R u85 Z1156 85)⟩⟩,⟨⟨Z176,(R u32 Z1501 32),Z2475,Z3430⟩,⟨(R u79 Z551 79),Z1809,Z2766,Z3823⟩,⟨(R u20 Z946 20),(R u101 Z2000 101),Z2907,Z4140⟩,⟨(R u32 Z1197 32),Z2276,Z3193,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1293,(R u106 Z2361 106),Z3246⟩,⟨Z403,(R u79 Z1595 79),Z2579,Z3603⟩,⟨(R Z616 u108 108),(R u37 Z1873 37),(R Z2803 u117 117),Z3931⟩,⟨(R u85 Z1066 85),Z2046,(R u121 Z2943 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1369 91),(R Z2408 u15 15),Z3302⟩,⟨Z459,(R (R Z1733 u33 33) u42 42),Z2626,Z3663⟩,⟨(R u32 Z794 32),(R u101 Z1933 101),Z2841,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1109 85),(R (R Z2086 u33 33) u42 42),(R (R Z3101 u108 108) u122 122),(R u85 Z1109 85)⟩⟩,⟨⟨Z150,(R u21 Z1458 21),Z2429,Z3327⟩,⟨(R (R Z533 u15 15) u27 27),Z1774,Z2684,Z3750⟩,⟨(R u20 Z899 20),(R u37 Z1972 37),(R (R Z2882 u52 52) u184 184),Z4113⟩,⟨(R u85 Z1167 85),Z2188,Z3158,(R u85 Z1167 85)⟩⟩,⟨⟨Z185,(R u32 Z1513 32),(R Z2484 u108 108),Z3496⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1814 u97 97),Z2770,Z3866⟩,⟨Z981,Z2017,Z2911,Z4146⟩,⟨(R u32 Z1202 32),(R u37 Z2291 37),Z3204,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1234 u84 84) u96 96),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨(R (R Z298 u69 69) u78 78),Z1544,(R u57 Z2490 57),Z3506⟩,⟨Z570,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2790,Z3906⟩,⟨(R u20 Z995 20),Z2028,(R u57 Z2927 57),Z4153⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2379 u78 78),Z3260⟩,⟨(R u1 Z414 1),(R u32 Z1608 32),(R Z2589 u122 122),Z3633⟩,⟨(R u79 Z755 79),(R u101 Z1891 101),Z2814,Z3938⟩,⟨(R u21 Z1080 21),Z2051,(R u121 Z3028 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1389 91),(R u79 Z2415 79),(R Z3314 u96 96)⟩,⟨Z488,(R u106 Z1752 106),Z2641,Z3689⟩,⟨(R u79 Z808 79),(R u101 Z1939 101),Z2852,Z4046⟩,⟨Z1129,(R u121 Z2106 121),(R u57 Z3111 57),Z1129⟩⟩,⟨⟨(R u20 Z158 20),(R u85 Z1484 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3415⟩,⟨(R u79 Z543 79),Z1796,(R Z2696 u84 84),Z3810⟩,⟨Z928,(R u101 Z1987 101),Z2893,Z4131⟩,⟨Z1180,Z2207,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1256 u17 17) u27 27),Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z343 79),(R (R Z1552 u78 78) u96 96),Z2541,Z3522⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1860,Z2794,Z3915⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),Z2033,(R u121 Z2936 121),Z4165⟩⟩,⟨⟨(R u65 Z68 65),Z1328,Z2387,Z3291⟩,⟨(R u65 Z437 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2594,Z3641⟩,⟨(R u79 Z771 79),(R u37 Z1906 37),(R Z2829 u53 53),(R (R Z3951 u14 14) u78 78)⟩,⟨(R u21 Z1085 21),Z2055,(R u121 (R u91 Z3038 91) 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1393 91),Z2420,Z3318⟩,⟨(R u106 Z500 106),(R u106 Z1756 106),Z2646,Z3696⟩,⟨(R (R Z829 u78 78) u96 96),Z1958,Z2859,Z4104⟩,⟨(R u21 Z1140 21),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3132 121),(R u21 Z1140 21)⟩⟩,⟨⟨Z163,(R u85 Z1493 85),Z2464,Z3425⟩,⟨Z547,Z1800,Z2753,Z3817⟩,⟨(R (R Z933 u81 81) u84 84),(R u101 Z1997 101),Z2899,Z4137⟩,⟨(R u32 Z1191 32),(R Z2220 u108 108),Z3187,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1274 91) 121),(R (R Z2354 u14 14) u42 42),Z3240⟩,⟨Z389,(R (R Z1579 u15 15) u27 27),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3560⟩,⟨(R Z613 u108 108),(R Z1868 u108 108),Z2798,Z3923⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2043,(R u121 Z2940 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z87,(R Z1338 u122 122),Z2399,Z3296⟩,⟨(R u65 Z447 65),Z1712,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3649⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),Z2838,(R (R Z3957 u14 14) u78 78)⟩,⟨(R u85 Z1106 85),Z2064,Z3052,(R u85 Z1106 85)⟩⟩,⟨⟨Z139,Z1436,(R u79 Z2426 79),Z3323⟩,⟨Z512,Z1770,Z2678,Z3746⟩,⟨(R u20 Z896 20),(R u37 Z1969 37),Z2875,Z4110⟩,⟨(R u85 Z1157 85),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3144 121),(R u85 Z1157 85)⟩⟩,⟨⟨Z178,(R u32 Z1504 32),Z2477,Z3443⟩,⟨(R u91 Z554 91),Z1810,Z2767,Z3824⟩,⟨(R (R Z962 u17 17) u27 27),Z2009,Z2908,Z4141⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u37 Z2278 37),Z3198,(R u32 (R u20 Z1199 20) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1296,(R u106 Z2366 106),Z3251⟩,⟨Z404,(R u91 (R u79 Z1596 79) 91),Z2580,Z3608⟩,⟨(R Z617 u108 108),(R u37 Z1875 37),Z2806,Z3932⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2047,(R u121 Z2944 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1372 91),Z2409,Z3304⟩,⟨Z462,(R (R Z1734 u33 33) u42 42),Z2627,Z3665⟩,⟨Z795,(R u101 Z1934 101),Z2842,Z4038⟩,⟨(R u85 Z1110 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3102 u108 108) u122 122),(R u85 Z1110 85)⟩⟩,⟨⟨(R u20 Z151 20),(R Z1470 u157 157),Z2435,Z3328⟩,⟨(R (R Z538 u15 15) u27 27),Z1775,Z2685,Z3752⟩,⟨Z901,(R u37 Z1974 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4124⟩,⟨(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3166,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z188 u84 84),(R u32 Z1515 32),Z2485,Z3498⟩,⟨(R u91 Z558 91),(R Z1817 u97 97),Z2771,Z3868⟩,⟨(R u91 Z982 91),Z2019,(R u57 Z2923 57),Z4147⟩,⟨Z1218,(R u101 Z2304 101),(R Z3205 u122 122),Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1235,(R u101 Z2320 101),Z3211⟩,⟨(R u79 Z331 79),(R (R Z1547 u78 78) u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3517⟩,⟨Z576,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2791,Z3908⟩,⟨(R u20 Z1001 20),Z2029,(R u57 Z2928 57),Z4162⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3261⟩,⟨(R u1 Z420 1),(R u32 Z1609 32),(R Z2591 u122 122),Z3635⟩,⟨(R u79 Z757 79),(R u101 Z1895 101),Z2815,Z3939⟩,⟨(R u21 Z1081 21),Z2052,(R u121 (R u91 Z3029 91) 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1390 91),Z2416,(R Z3315 u96 96)⟩,⟨(R u106 Z489 106),(R u106 Z1753 106),Z2642,Z3690⟩,⟨(R u79 Z810 79),(R u101 Z1940 101),(R Z2855 u117 117),Z4047⟩,⟨(R u21 Z1130 21),(R u106 Z2150 106),(R u57 Z3112 57),(R u21 Z1130 21)⟩⟩,⟨⟨Z159,(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3417⟩,⟨(R u91 (R u79 Z544 79) 91),Z1797,(R Z2697 u84 84),Z3811⟩,⟨Z929,(R u101 Z1988 101),Z2896,Z4132⟩,⟨Z1182,(R Z2217 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 (R u91 Z1265 91) 121),Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z344 79),Z1553,Z2548,Z3524⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1865 u108 108),Z2795,Z3916⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z2034,(R u121 Z2937 121),Z4166⟩⟩,⟨⟨(R u65 Z69 65),Z1331,Z2388,Z3292⟩,⟨(R u65 Z440 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2613,Z3642⟩,⟨(R u79 Z772 79),(R u37 Z1907 37),(R Z2830 u53 53),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1103 85),Z2056,(R u121 Z3039 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1423 91),(R u79 Z2421 79),Z3319⟩,⟨(R u106 Z501 106),(R u106 Z1758 106),Z2674,Z3697⟩,⟨Z883,(R u37 Z1959 37),Z2862,Z4105⟩,⟨(R u21 Z1142 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3137 121),(R u21 Z1142 21)⟩⟩,⟨⟨Z172,Z1496,Z2469,Z3427⟩,⟨(R u91 Z548 91),Z1801,Z2764,Z3820⟩,⟨Z936,(R u101 Z1998 101),Z2905,Z4138⟩,⟨(R u32 (R u20 Z1193 20) 32),(R Z2221 u108 108),Z3188,(R u32 (R u20 Z1193 20) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 (R u91 Z1277 91) 121),(R u106 Z2356 106),Z3241⟩,⟨Z401,(R u91 (R u79 Z1591 79) 91),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3598⟩,⟨(R Z614 u108 108),(R Z1869 u108 108),(R Z2800 u117 117),Z3928⟩,⟨(R u85 Z1060 85),Z2044,(R u121 Z2941 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z88,(R Z1339 u122 122),(R Z2404 u15 15),Z3298⟩,⟨(R u65 Z450 65),Z1724,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3651⟩,⟨(R u79 Z776 79),(R u37 Z1913 37),Z2839,(R (R Z3958 u14 14) u78 78)⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),(R (R Z3099 u108 108) u122 122),(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R (R Z1446 u84 84) u96 96),(R u79 Z2427 79),Z3325⟩,⟨Z516,Z1771,Z2679,Z3747⟩,⟨(R u20 Z897 20),(R u37 Z1970 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4111⟩,⟨(R u85 Z1159 85),Z2170,(R u121 Z3150 121),(R u85 Z1159 85)⟩⟩,⟨⟨Z180,Z1507,(R Z2482 u108 108),Z3473⟩,⟨(R u91 (R u79 Z555 79) 91),Z1811,Z2768,Z3825⟩,⟨(R u91 Z979 91),Z2011,Z2909,Z4144⟩,⟨(R u32 (R u20 Z1200 20) 32),(R u37 Z2281 37),Z3199,(R u32 (R u20 Z1200 20) 32)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1305,(R u106 Z2367 106),Z3252⟩,⟨Z405,(R u91 Z1597 91),Z2583,Z3612⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1879 37),Z2811,Z3933⟩,⟨Z1076,Z2048,(R (R u121 Z2945 121) u122 122),Z1076⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1373 91),Z2411,Z3307⟩,⟨Z473,(R (R Z1737 u33 33) u42 42),Z2630,Z3666⟩,⟨(R u32 Z796 32),(R u101 Z1936 101),Z2849,Z4041⟩,⟨(R u85 Z1111 85),(R u121 (R u106 Z2096 106) 121),(R (R Z3104 u108 108) u122 122),(R u85 Z1111 85)⟩⟩,⟨⟨(R u20 Z155 20),(R u85 Z1475 85),Z2437,Z3351⟩,⟨(R u79 Z539 79),Z1782,Z2687,Z3755⟩,⟨Z903,(R Z1983 u167 167),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4125⟩,⟨(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3168,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z191 u84 84),Z1518,(R Z2486 u108 108),Z3500⟩,⟨Z565,Z1818,(R Z2776 u53 53),Z3895⟩,⟨(R (R Z985 u81 81) u84 84),Z2022,(R u57 Z2924 57),Z4150⟩,⟨Z1224,(R u101 Z2310 101),(R Z3206 u122 122),Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
