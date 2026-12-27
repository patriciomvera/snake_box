import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2690513 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906349229) (lf 9076770979996205891734) (lf 3227907)) (node (lf 13758505101) (lf 846776247694688404) (lf 1153045214564909264) (lf 3227975)) (node (lf 14429642899) (lf 1564847) (lf 13429734148748914294828) (lf 131953610063926)) (node (lf 125906229502117) (lf 1695823) (lf 16980582645) (lf 125906229502117))) (node (node (lf 10000343173) (lf 12819226791) (lf 6376087579) (lf 3227927)) (node (lf 1204243) (lf 100617327796375) (lf 9003074085041039229124) (lf 3211615)) (node (lf 119307280490633) (lf 125907840311429) (lf 62129856897103) (lf 131956428636256)) (node (lf 10847144912193109417990) (lf 16040845519) (lf 1153058410315284712) (lf 10847144912193109417990))) (node (node (lf 11208302727) (lf 11879702673) (lf 16980386013) (lf 3162407)) (node (lf 29138736029701) (lf 16845889723) (lf 131407143526599) (lf 3285391)) (node (lf 120958896783500) (lf 5436399625) (lf 62129722499121) (lf 120958896783500)) (node (lf 26391030841380) (lf 101553901350691461298487312) (lf 68727664902236) (lf 26391030841380))) (node (node (lf 2751537157) (lf 11289668611578937106450) (lf 14967038159) (lf 3326257)) (node (lf 47832447000599) (lf 16980091061) (lf 136905372803301) (lf 125354526933016)) (node (lf 29140078370853) (lf 5436448837) (lf 2023669) (lf 29140078370853)) (node (lf 1532079) (lf 14430134419) (lf 8188051518) (lf 1532079)))) (node (node (node (lf 1106053) (lf 3288719399) (lf 123709622509721) (lf 3318163)) (node (lf 9731956871) (lf 9002857884217955877012) (lf 194620404039779) (lf 3195211)) (node (lf 14429905047) (lf 17248526513) (lf 132507057823949) (lf 1867876)) (node (lf 1026919682631049348) (lf 6375989319) (lf 16980549813) (lf 1026919682631049348))) (node (node (lf 13221601413) (lf 16040583343) (lf 14698569883) (lf 3195163)) (node (lf 1812127763) (lf 1107986125593821334) (lf 9003074083391570215076) (lf 3195235)) (node (lf 118757524684936) (lf 6912860231) (lf 7449927759) (lf 138554572243056)) (node (lf 127005875314855) (lf 1712209) (lf 1153058410180968664) (lf 127005875314855))) (node (node (lf 11208417415) (lf 11879686289) (lf 53332690034775) (lf 3326247)) (node (lf 99516071190675) (lf 1548349) (lf 9076870068535266394310) (lf 3187075)) (node (lf 12819062927) (lf 4698177544) (lf 62129655382064) (lf 12819062927)) (node (lf 26391030824968) (lf 132506252353741) (lf 141304224768189) (lf 26391030824968))) (node (node (lf 2751668233) (lf 12550856883) (lf 53332690051105) (lf 3326269)) (node (lf 10256777027746147745798) (lf 12685058221) (lf 1080992019110461608) (lf 98967321215016)) (node (lf 55528088969221) (lf 7315497029) (lf 2007219) (lf 55528088969221)) (node (lf 4094042157) (lf 52232641470487) (lf 17249050873) (lf 4094042157)))) (node (node (node (lf 1089541) (lf 3154436111) (lf 123159866687640) (lf 3260685)) (node (lf 13892968591) (lf 34638307680279) (lf 59930162520101) (lf 3342667)) (node (lf 13745439023113) (lf 140750240579760) (lf 139104127590605) (lf 2064508)) (node (lf 56628003282983) (lf 7449731087) (lf 16712130743) (lf 56628003282983))) (node (node (lf 1105927) (lf 26941189333009) (lf 68725987057741) (lf 3211553)) (node (lf 10134659219) (lf 4094124083) (lf 61029808365607) (lf 3178861)) (node (lf 1269907) (lf 56630687948871) (lf 132507192058063) (lf 1269907)) (node (lf 127005875298439) (lf 53331750412305) (lf 8389615675) (lf 127005875298439))) (node (node (lf 1122313) (lf 132503030800529) (lf 6376087639) (lf 3260715)) (node (lf 99516071190661) (lf 1423205656064114732) (lf 9076870068535266164902) (lf 123154966773776)) (node (lf 122058542629014) (lf 745549) (lf 9445818463007429755056) (lf 122058542629014)) (node (lf 8560081976655523119240) (lf 1080987069898670224) (lf 9445872513899808129212) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 1482805) (lf 53332622934048) (lf 3326271)) (node (lf 118207768879251) (lf 1564735) (lf 68727060930661) (lf 125355600674856)) (node (lf 10773348927599370608644) (lf 14832771277) (lf 2023603) (lf 10773348927599370608644)) (node (lf 7315365933) (lf 47834259308566) (lf 141303956250849) (lf 7315365933)))) (node (node (node (lf 2483200005) (lf 4058562945784431820814) (lf 6376104027) (lf 3227925)) (node (lf 792713258540826760) (lf 34088551858198) (lf 59380406698020) (lf 3277139)) (node (lf 13745371906056) (lf 6778626117) (lf 1135039063399170220) (lf 131955757547606)) (node (lf 56628540203047) (lf 16040730831) (lf 2039929) (lf 56628540203047))) (node (node (lf 2617434119) (lf 62125695639569) (lf 15101305051) (lf 3178789)) (node (lf 14161240211) (lf 4501284810151336230938) (lf 60480052543526) (lf 3162479)) (node (lf 12684796045) (lf 118211393151111) (lf 1974385) (lf 12684796045)) (node (lf 26940786663461) (lf 62128917192781) (lf 16980598971) (lf 26940786663461))) (node (node (lf 2751537159) (lf 3959857203) (lf 123710025162959) (lf 3211569)) (node (lf 30238247673875) (lf 139100906021045) (lf 128108608659625) (lf 100065759117336)) (node (lf 53328528744465) (lf 1794253) (lf 811091) (lf 53328528744465)) (node (lf 483373) (lf 5839151123) (lf 8255168575) (lf 483373))) (node (node (lf 756683911430455428) (lf 32988906012708) (lf 141302345474265) (lf 3293509)) (node (lf 100615582834823) (lf 12819325111) (lf 68727060930605) (lf 117659958689846)) (node (lf 99517145063557) (lf 13758931085) (lf 1859795) (lf 99517145063557)) (node (lf 12684992677) (lf 119311441649815) (lf 1157563659344281824) (lf 12684992677))))) (node (node (node (node (lf 155653) (lf 15906218125) (lf 9076798002144061472918) (lf 3252619)) (node (lf 11610988677) (lf 1098981675319574692) (lf 1153045214430691536) (lf 3293511)) (node (lf 118209782145171) (lf 12819292335) (lf 13429788193594314162220) (lf 138550679928886)) (node (lf 125906229436549) (lf 5436465223) (lf 16712114405) (lf 125906229436549))) (node (node (lf 11074084997) (lf 11745419407) (lf 4501428942933745877018) (lf 3277079)) (node (lf 1543675923) (lf 855784546461073558) (lf 9003074085041039229092) (lf 3293535)) (node (lf 84122707067016) (lf 13691822212) (lf 62129856897071) (lf 138553766936676)) (node (lf 100617059377319) (lf 14966972559) (lf 1153058410315284696) (lf 100617059377319))) (node (node (lf 13355786375) (lf 16174686383) (lf 16980353229) (lf 3211559)) (node (lf 1243006692703223812) (lf 12550824091) (lf 131407143526567) (lf 3309935)) (node (lf 120958896734348) (lf 5436383241) (lf 62129789829200) (lf 120958896734348)) (node (lf 216195324652584968) (lf 132506252353743) (lf 68727664902204) (lf 216195324652584968))) (node (node (lf 22541666230281) (lf 12282405043) (lf 1008928926708973774) (lf 3227955)) (node (lf 47832446984211) (lf 1548461) (lf 132506789388457) (lf 126454038577176)) (node (lf 55528357437477) (lf 6241787981) (lf 2056437) (lf 55528357437477)) (node (lf 12483674284) (lf 119861130453138) (lf 7382745150) (lf 12483674284)))) (node (node (node (lf 1204357) (lf 4228259887) (lf 136903762043033) (lf 3326211)) (node (lf 11745239183) (lf 1098981675319459988) (lf 15504023779) (lf 3244363)) (node (lf 118209782145159) (lf 12752224432) (lf 132507057823917) (lf 1884262)) (node (lf 1368103) (lf 7449731143) (lf 16443547829) (lf 1368103))) (node (node (lf 11074183301) (lf 16040452239) (lf 9224371956933029675162) (lf 3244315)) (node (lf 3422740499) (lf 1107989974220062870) (lf 9003074085041038983332) (lf 3228003)) (node (lf 118757524668552) (lf 6912925767) (lf 7449927727) (lf 118757524668552)) (node (lf 127004935774343) (lf 6510223439) (lf 2056315) (lf 127004935774343))) (node (node (lf 13355901063) (lf 16174686381) (lf 6510338139) (lf 3162411)) (node (lf 12147925139) (lf 68723570860085) (lf 9076870068535266394278) (lf 3219847)) (node (lf 14966841499) (lf 5369282568) (lf 9445818464107210014896) (lf 14966841499)) (node (lf 97318121824421) (lf 123709085556881) (lf 9445872513900345131228) (lf 97318121824421))) (node (node (lf 84122371432583) (lf 12282388627) (lf 53332689952801) (lf 3211583)) (node (lf 10256777044238822162438) (lf 139100905971885) (lf 1117024664621465768) (lf 1376296)) (node (lf 55528894341157) (lf 7315628109) (lf 2056439) (lf 55528894341157)) (node (lf 7315267629) (lf 47834326425623) (lf 141304224686305) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 136354006220952) (lf 3211535)) (node (lf 927837190414786694) (lf 30239992635415) (lf 55531981545509) (lf 3178833)) (node (lf 18143619768329) (lf 17181425840) (lf 139104127590573) (lf 123159664394326)) (node (lf 30239321546759) (lf 4058707078566841466894) (lf 16577781975) (lf 30239321546759))) (node (node (lf 2617319431) (lf 62125695688745) (lf 1567305453124927564) (lf 3244321)) (node (lf 14161191059) (lf 4094124059) (lf 56631493189671) (lf 3195245)) (node (lf 1532059) (lf 56630687883271) (lf 132507192058031) (lf 1532059)) (node (lf 819750800968704134) (lf 6510223437) (lf 1007707) (lf 819750800968704134))) (node (node (lf 1140924423) (lf 16174686353) (lf 6376054863) (lf 3309867)) (node (lf 12147925125) (lf 12685107381) (lf 9076870067985174806694) (lf 125353990062096)) (node (lf 122058542629006) (lf 745551) (lf 1007715) (lf 122058542629006)) (node (lf 1044928033423917192) (lf 1080987069898653840) (lf 9335178535360133824700) (lf 1044928033423917192))) (node (node (lf 92919001325701) (lf 33538661834773) (lf 53332622835744) (lf 3350935)) (node (lf 10268893319) (lf 4228341815) (lf 62129722662989) (lf 1474612)) (node (lf 99517413531813) (lf 15906513101) (lf 2056419) (lf 99517413531813)) (node (lf 11879686309) (lf 51682885550102) (lf 17249018097) (lf 11879686309)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 6241869907) (lf 3277077)) (node (lf 936845489248256140) (lf 30239925518358) (lf 55531914428452) (lf 3178845)) (node (lf 17593863946248) (lf 5167947781) (lf 1135037413527748780) (lf 136353804124246)) (node (lf 56628540137479) (lf 14966972615) (lf 141303956283609) (lf 56628540137479))) (node (node (lf 4764917767) (lf 11215841098488869093392) (lf 16980353243) (lf 3195173)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 56631426072614) (lf 3211631)) (node (lf 103364428988556) (lf 127008023044231) (lf 62129856946257) (lf 103364428988556)) (node (lf 22542605918217) (lf 7584096337) (lf 138555311210682) (lf 22542605918217))) (node (node (lf 1140924421) (lf 3557187603) (lf 15101321431) (lf 3244337)) (node (lf 47830433718291) (lf 16980091067) (lf 136905372803303) (lf 1245208)) (node (lf 158331889188880) (lf 1794255) (lf 811059) (lf 158331889188880)) (node (lf 163831125229612) (lf 6107586579) (lf 7449862207) (lf 163831125229612))) (node (node (lf 1207006484530044932) (lf 32988906012692) (lf 141302345441489) (lf 3342661)) (node (lf 118207768879239) (lf 1564859) (lf 62129722466349) (lf 123157516910646)) (node (lf 125906229469349) (lf 15906611405) (lf 1859763) (lf 125906229469349)) (node (lf 11611185293) (lf 9076798002144061571270) (lf 3162371) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 3260675)) (node (lf 918828891648401540) (lf 1098981675319574676) (lf 1859683) (lf 3342663)) (node (lf 12282159239) (lf 12819341489) (lf 13429788191944442740780) (lf 1753174)) (node (lf 810742502202318980) (lf 6376005711) (lf 16712114357) (lf 810742502202318980))) (node (node (lf 13221568645) (lf 16040452263) (lf 14967070931) (lf 3293463)) (node (lf 1812111379) (lf 1107989974220161190) (lf 8707908163813707907236) (lf 3318163)) (node (lf 972861642219094152) (lf 1630279) (lf 7584211023) (lf 131956831289446)) (node (lf 127005338443943) (lf 16040714383) (lf 1121531563521933528) (lf 127005338443943))) (node (node (lf 11208351879) (lf 11879686313) (lf 1135030266232520908) (lf 3227943)) (node (lf 1243022085866012676) (lf 16845856923) (lf 127008828350631) (lf 3342703)) (node (lf 10403111055) (lf 5369282628) (lf 62129789829168) (lf 10403111055)) (node (lf 22542538801160) (lf 123709085573265) (lf 68727664771132) (lf 22542538801160))) (node (node (lf 1677860873) (lf 12550840499) (lf 1843297) (lf 3178813)) (node (lf 47832446984199) (lf 16980091053) (lf 136904835899561) (lf 131951596797976)) (node (lf 29139809902597) (lf 7315529805) (lf 2007267) (lf 29139809902597)) (node (lf 1417261) (lf 1761367) (lf 141304224751857) (lf 1417261)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 136904298930329) (lf 3350935)) (node (lf 13892722831) (lf 1499191) (lf 1876069) (lf 3260747)) (node (lf 1253401) (lf 140750240579760) (lf 139104396091597) (lf 1966192)) (node (lf 30239724216359) (lf 5302181903) (lf 16712130791) (lf 30239724216359))) (node (node (lf 13221666949) (lf 8781505959783715618958) (lf 1810525) (lf 3326235)) (node (lf 5570224147) (lf 9076653868811560468630) (lf 1892455) (lf 3309923)) (node (lf 155037179535378) (lf 5839052807) (lf 7449731119) (lf 155037179535378)) (node (lf 100617059360903) (lf 7583965263) (lf 1024123) (lf 100617059360903))) (node (node (lf 13356032135) (lf 11879653521) (lf 6510338135) (lf 3195179)) (node (lf 10268876933) (lf 68723570810925) (lf 8781695141208057757862) (lf 100065222246416)) (node (lf 104463940632718) (lf 5369266184) (lf 9445818464107209818288) (lf 104463940632718)) (node (lf 792726454291169416) (lf 132505178579089) (lf 9445872513900345131196) (lf 792726454291169416))) (node (node (lf 92918464454791) (lf 12550824083) (lf 53332555735073) (lf 3277119)) (node (lf 10268893331) (lf 16980091061) (lf 1117024664621449384) (lf 117659019165736)) (node (lf 55528894275589) (lf 6241755149) (lf 2023651) (lf 55528894275589)) (node (lf 4094009381) (lf 51682885648454) (lf 17249050865) (lf 4094009381)))) (node (node (node (lf 2483101701) (lf 4228243471) (lf 136354476007576) (lf 3178773)) (node (lf 44533509529617) (lf 34638307581975) (lf 59930162274341) (lf 3162451)) (node (lf 18143619751945) (lf 17181409456) (lf 1135039063399366860) (lf 125358687682646)) (node (lf 56628540153895) (lf 14027448519) (lf 16577781943) (lf 56628540153895))) (node (node (lf 4764803079) (lf 26941055115281) (lf 1567320846287716428) (lf 3293473)) (node (lf 14161207443) (lf 8254890043) (lf 61029808136231) (lf 3309933)) (node (lf 1794203) (lf 12027736550504854511622) (lf 131407143362735) (lf 1794203)) (node (lf 1035923583082487942) (lf 7583965261) (lf 1007675) (lf 1035923583082487942))) (node (node (lf 22541666164743) (lf 1466419) (lf 12913153249393756520526) (lf 3326251)) (node (lf 810731505810817156) (lf 1548475) (lf 132506789404901) (lf 131951059927056)) (node (lf 122058542596238) (lf 181425459019852) (lf 1007699) (lf 122058542596238)) (node (lf 1044931881915957384) (lf 1728595) (lf 9445872510601273245884) (lf 1044931881915957384))) (node (node (lf 92919001391241) (lf 29140480991253) (lf 53332488618016) (lf 3178821)) (node (lf 12282175639) (lf 4228309039) (lf 62129722662957) (lf 123157382692916)) (node (lf 95119098552453) (lf 14832738501) (lf 2056403) (lf 95119098552453)) (node (lf 12685025453) (lf 119311441748167) (lf 17249018081) (lf 12685025453)))) (node (node (node (lf 4630814725) (lf 12819243183) (lf 8255152219) (lf 3162391)) (node (lf 936845489248256136) (lf 34088551759894) (lf 59380406452260) (lf 3195229)) (node (lf 17593863929864) (lf 6778560517) (lf 1957999) (lf 125359358771296)) (node (lf 10846928735012546469894) (lf 16040714439) (lf 141303956185305) (lf 10846928735012546469894))) (node (node (lf 4765048839) (lf 11216124826914795126800) (lf 139103322218701) (lf 3227941)) (node (lf 1220629) (lf 16845873339) (lf 60480052314150) (lf 3244399)) (node (lf 120956615032972) (lf 117661570228358) (lf 62129856946225) (lf 120956615032972)) (node (lf 26940786663433) (lf 6510223377) (lf 2072701) (lf 26940786663433))) (node (node (lf 22541666164741) (lf 3959873587) (lf 15101321423) (lf 3260721)) (node (lf 30238247673863) (lf 12685058221) (lf 132506789404841) (lf 117657945423896)) (node (lf 158336117121040) (lf 14631420108) (lf 679987) (lf 158336117121040)) (node (lf 1433773) (lf 1522266157846519826) (lf 8188182622) (lf 1433773))) (node (node (lf 9731940485) (lf 29140413874196) (lf 1153045214564942040) (lf 3162439)) (node (lf 118209782161559) (lf 12819292335) (lf 68726792429645) (lf 125356540198966)) (node (lf 125905424130181) (lf 14832738445) (lf 1728691) (lf 125905424130181)) (node (lf 15906218149) (lf 8191327264458147414166) (lf 3187075) (lf 15906218149))))) (node (node (node (node (lf 141838207991812) (lf 1433647) (lf 136904298930391) (lf 3293443)) (node (lf 1216014783430647814) (lf 1098977826827436180) (lf 6913040483) (lf 3162443)) (node (lf 14429642887) (lf 17248542897) (lf 139104396091621) (lf 1835104)) (node (lf 1026915284316102788) (lf 7449747535) (lf 16980549861) (lf 1026915284316102788))) (node (node (lf 11074117765) (lf 12819226767) (lf 14967070875) (lf 3326231)) (node (lf 5570207763) (lf 1107989974220161174) (lf 9003056068993060733092) (lf 3162467)) (node (lf 118757524684948) (lf 5839118407) (lf 7584210991) (lf 138553901154406)) (node (lf 100616656707719) (lf 8781650092566125265038) (lf 1153058410315186392) (lf 100616656707719))) (node (node (lf 13355835527) (lf 132503030833321) (lf 1826911) (lf 3309863)) (node (lf 10268876947) (lf 9224227824150620029082) (lf 131407143297191) (lf 3252619)) (node (lf 14966546583) (lf 43985163288584) (lf 62129789599792) (lf 14966546583)) (node (lf 26391030841352) (lf 132505178595473) (lf 68726725247036) (lf 26391030841352))) (node (node (lf 2751602697) (lf 12148170899) (lf 53332690051153) (lf 3309885)) (node (lf 10256632912558071889926) (lf 2072765) (lf 136905372803241) (lf 138548666662936)) (node (lf 55528894308389) (lf 6241755205) (lf 2007251) (lf 55528894308389)) (node (lf 3288703013) (lf 52232641470535) (lf 141304224751841) (lf 3288703013)))) (node (node (node (lf 9798992004) (lf 4228243495) (lf 136354476007638) (lf 3178765)) (node (lf 11745222791) (lf 34638307680295) (lf 59930162520133) (lf 3293515)) (node (lf 18143619768341) (lf 17181425852) (lf 139104396091565) (lf 2031736)) (node (lf 25841275035655) (lf 7449862223) (lf 16712130775) (lf 25841275035655))) (node (node (lf 13221798021) (lf 1450033) (lf 68725987057755) (lf 3178785)) (node (lf 3025491222364862709779) (lf 4228358203) (lf 61029808365639) (lf 3342691)) (node (lf 155037179789339) (lf 6912794631) (lf 13503521126143398363182) (lf 155037179789339)) (node (lf 127005875364007) (lf 62128917192783) (lf 8389615707) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 16174686377) (lf 6510338127) (lf 3244331)) (node (lf 12147957909) (lf 1423171021246464044) (lf 9076843046387410583718) (lf 1179664)) (node (lf 122056126677134) (lf 647245) (lf 9445818464106941382832) (lf 122056126677134)) (node (lf 1044931881915957412) (lf 1080987069898670284) (lf 9445872513900345000124) (lf 1044931881915957412))) (node (node (lf 92919001325703) (lf 837769598330101906) (lf 53332622934096) (lf 3309887)) (node (lf 100615582834835) (lf 16980091053) (lf 1941613) (lf 123156577386536)) (node (lf 10773348923201055662084) (lf 14027432133) (lf 2023635) (lf 10773348923201055662084)) (node (lf 7315234853) (lf 51682885648406) (lf 17249050849) (lf 7315234853)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 1794139) (lf 3195157)) (node (lf 2951623176328392572936) (lf 34088551858214) (lf 59380406698052) (lf 3227987)) (node (lf 17593863946260) (lf 1613893) (lf 1080994217999302828) (lf 126458199326806)) (node (lf 56627600613383) (lf 14966989007) (lf 16577650871) (lf 56627600613383))) (node (node (lf 1543626759) (lf 62125695672361) (lf 139103322218715) (lf 3326241)) (node (lf 12013756563) (lf 4228341811) (lf 60480052543558) (lf 3342701)) (node (lf 12550627475) (lf 127008023109831) (lf 131957436039342) (lf 12550627475)) (node (lf 1384489) (lf 5436448785) (lf 16980599003) (lf 1384489))) (node (node (lf 1677795335) (lf 3691421747) (lf 123710025195735) (lf 3178801)) (node (lf 1237015) (lf 16980091067) (lf 136904835916005) (lf 138548129792016)) (node (lf 999903581216882830) (lf 1695949) (lf 1007667) (lf 999903581216882830)) (node (lf 1044931881915941000) (lf 6107619411) (lf 8255299679) (lf 1044931881915941000))) (node (node (lf 684626317392527492) (lf 33538661720085) (lf 141302345490649) (lf 3227973)) (node (lf 14429659287) (lf 1432179320012849198) (lf 68727060930637) (lf 1490998)) (node (lf 125905692598437) (lf 15906480325) (lf 2056371) (lf 125905692598437)) (node (lf 15906250925) (lf 122610110881991) (lf 17248952545) (lf 15906250925)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 6376087635) (lf 3211543)) (node (lf 936845489248239752) (lf 105015642841255) (lf 130307766132901) (lf 3293533)) (node (lf 119307280507017) (lf 1459221259950268420) (lf 7584211047) (lf 126458870415456)) (node (lf 10847144907794660253702) (lf 13893165199) (lf 9445854497302812360920) (lf 10847144907794660253702))) (node (node (lf 10134560903) (lf 11879702697) (lf 15101305037) (lf 3309861)) (node (lf 29138736029715) (lf 12819325083) (lf 128108608413863) (lf 3260783)) (node (lf 120958896783508) (lf 126457663250566) (lf 62129856716849) (lf 120958896783508)) (node (lf 26940786647049) (lf 7583965201) (lf 68727732019293) (lf 26940786647049))) (node (node (lf 1677795333) (lf 3691405331) (lf 14967070935) (lf 3309873)) (node (lf 47830433718279) (lf 1548469) (lf 136904835915945) (lf 123155503644696)) (node (lf 1351717) (lf 1679437) (lf 67076786634802) (lf 1351717)) (node (lf 1532077) (lf 14698602707) (lf 8188182590) (lf 1532077))) (node (node (lf 11611021453) (lf 32988905898004) (lf 1153045214564942032) (lf 3211591)) (node (lf 12282159251) (lf 1564855) (lf 68726792429613) (lf 126456051843126)) (node (lf 99517413499013) (lf 15906480269) (lf 9224480056518695862450) (lf 99517413499013)) (node (lf 12684992653) (lf 9076798002144061571222) (lf 3195139) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaaa395c32b07d9 0xa2a151c2a30ae2 0xba4140c2810ad2 0xa9a155c0d302fe) (w 0x5e4140472d84c6 0x16b42f0472f81a6 0x1cce2aa85e08e63 0x17462ea85630ba1)) (q (w 0x12aa2eac32b07e5 0xa5a252c4a50aca 0x5bc0ed82f5031a 0x17f430186390c9e) (w 0x12ae00385fb0c02 0x1cd62b8857b0995 0xa6239bc51f0bbd 0x1cee2f087398aae))) (q (q (w 0xa6239ec55d07dd 0x344007473f84ae 0x32c09d47418192 0x3cc00747438262) (w 0x15bc201474581da 0x141c38443fd87fa 0x172a201c70d0e22 0xc040f145cb8ad6)) (q (w 0x121c25b474785f6 0x16a42b085a68e93 0x1d2e36586888b53 0x17723a6c597054d) (w 0x4c13e474f8b5a 0x1d4e2c085a28ea3 0x17723aac45b07fd 0x1d661f687578aaa)))) (q (q (q (w 0x18a23adc5ad0bbd 0x187c07346298d96 0x1d762b8828481cf 0x78a074c61f01d1) (w 0x95c13e461f848a 0x1d8600a80130ebf 0x84610a8211052d 0x189210ac5070ba1)) (q (w 0x147c2a346098c12 0x194c352868e8c4b 0x168a3b1c1db06aa 0x16442d147658b1e) (w 0x1da613382848ecf 0xe361c683910eb1 0x19521c8c1730501 0x100232ac1db0c1a))) (q (q (w 0x156c24d47598ace 0x1db62dc81e28ed7 0x1bca310c6c70c41 0x147c2f1476f819e) (w 0x1dce2b482a88ee3 0x78a313c60d0c4d 0x14342e8477583e6 0x1654268450d8886)) (q (w 0xbb414247778352 0x1dee28f85428ef3 0x16cc2f0477d89e2 0x15bc2be82a88eff) (w 0x1e0e2ab85e08f03 0x76a3c2c0c7001d 0x33c09546538ca6 0x1e262cb82a88f0f))))) (q (q (q (q (w 0x1de613185890ef1 0x1e123c5c2e70629 0x16b42e24785819a 0x1e3e2d685c28f1b) (w 0x1c242f984f10e19 0x86c18547918b86 0x1e1409347938442 0x1e5e066812a8f2b)) (q (w 0x5341cd842708c5 0x11341f6446382aa 0xd543a586ba8f33 0x1b1c300479b8a5e) (w 0x1e7e003864f0f3b 0x128425381fd0a31 0x7dc0fe81d68f43 0x1e7434547a38a32))) (q (q (w 0x9e23cec355000e 0x154c24c47a584ae 0x1ea616485c28f4f 0x1eae09a843b0855) (w 0xa5a3d6c55b052d 0xbbc0f147af84ae 0x59c24d42db85b6 0x182e306860a85df)) (q (w 0xd5430786c90d0d 0xaf4185460d80f6 0xfd4136857f0582 0x5f42d281e3001e) (w 0x3a0e5c1cb02ee 0xfe42d247b18196 0x32c3b447b382aa 0x1ed6397800f0ed3)))) (q (q (q (w 0x78a3dbc1670381 0x16b42e047b984d2 0x1ef61dd846e8f77 0x16823dfc5b70afd) (w 0x59c24e47c18b0a 0x1f162c685a08f87 0x11d23e3c2f9061d 0x3841f947c98776)) (q (w 0x1a41a547cb889a 0xc4c17187468f9b 0xb5418747cf862a 0x9143e8c1e30e8e) (w 0x1f560d287d38f9e 0x1bac0c5822f0f6d 0x1c243ea87cf0faf 0x16842c286f30b06))) (q (q (w 0x1a3eac4bf0b1a 0x1282300c6030c02 0x86c18646038b06 0x62c0e247d98442) (w 0x160c2d047db80d2 0x153c1b9851a8fbb 0x77c2dd451b8a96 0x153e09981508a97)) (q (w 0x46a3efc4650821 0x1a41a447e180c6 0x1f9632a86c48fc7 0x1ec23f3c3690b81) (w 0x1ee415347b18056 0x98c14147e9835e 0x9a4160857e8fd7 0x1fb60d781e30fd2)))))) (q (q (q (q (q (w 0xa143978267001d 0x1fc60d281e28fdf 0x1a43f9c3bb0695 0x1fde09981408feb) (w 0x17823fcc24d0615 0x1e7c0ed47fb889e 0x1ff60c087ea8f3f 0xd52327c64f03b5)) (q (w 0xb4c0f1468b8d16 0x1fbe3f787ff85d2 0xc8c3d1c0250f45 0x160c25184a706ee) (w 0x200e01582849003 0x1682402c1f90509 0x20262c088078bd2 0x81205bc0b704dd))) (q (q (w 0x1634404480b80fe 0x1f40a14809897e 0x12fc2c68806901b 0x203e28984a2900f) (w 0x17ee2fe85fb000d 0xc2a2fec0690389 0x1ec4142481185fe 0x6bc13187ff0fd6)) (q (w 0x204e034811c8f63 0x205611782c90615 0xfc240bc4110b49 0x13c42e0481981c2) (w 0x6ca40ec5ad1037 0x37408d47ef8fde 0x208633582f6903f 0xa6a411c269058d)))) (q (q (q (w 0xeec239482584ae 0x1ec63d881b2904f 0x20a61f8855d0535 0x46a415c2df0615) (w 0x384414482d80d2 0x6943ff87b49053 0xfdc3d947b58b0a 0x12fc2c685a50e0a)) (q (w 0x20a411082230b0a 0x62c19281af0dee 0x1ed43d847b38db6 0x1ec63d98585009a) (w 0x1c243d9c583102d 0xf94232858d09e2 0x1ed625f88090e22 0x1ece25f858d0f65))) (q (q (w 0x1ecc38487d71021 0xf9423285c30592 0x1c443e586f70352 0x1ec437983251012) (w 0x1c442d687b50db6 0x30408e47b19012 0x1ed62f9870c8f67 0x1fca3d8c7d50f62)) (q (w 0x7123ebc069064a 0x1f5c3da481782ce 0x20023dac7d50db6 0x17cc02685830396) (w 0x1f5e178830a8397 0x5240a048018592 0x27c04c83cf06e2 0xb24185874700fe))))) (q (q (q (q (w 0x1b3c2d6824d0f22 0x72c1a5805100ca 0x6942f9870d0776 0x1c1419b87b50dd6) (w 0xc9438887d50f62 0x131425f84650b1a 0x26a0e5c8090db6 0x1134237479180fe)) (q (w 0x1ed621684748f63 0x1fb23eac44d07e5 0x205a2a5c5750a96 0x113437647ed80d2) (w 0x20be09880ba9013 0x15fa418c0b907c5 0x35c091483387c6 0x20de20585a4906b))) (q (q (w 0x1c42403c8070e21 0xa6a403c8070b02 0x1340c5879501ae 0x20e612b859b0396) (w 0x1bda3cac59b0f29 0x3d43ca48399072 0x1e560e5804d1072 0x118c098829f1065)) (q (w 0xa7e1cf854b029e 0x2dc2dd88310afd 0xe7c231814f057e 0xa7a05bc33d06b6) (w 0x102c19e835b0736 0x12fc026858d0b4a 0x16f40e58465098a 0x2da14fc795100e)))) (q (q (q (w 0x119402685a50816 0x20dc19e40b784e2 0xa7c05b839b009a 0x72c26284bf0b1a) (w 0x2de40387950b7a 0xc9407b87d50e09 0xb0c2bf429f81ae 0xa7c0e542bf858a)) (q (w 0xb342e140b7816e 0x1d2c350429f89f2 0x88c04942c386aa 0x2de05b86f2858b) (w 0x1d0416f87930fdd 0xa122a5c585009a 0x152c13181af0ffe 0x72c05b85850e82))) (q (q (w 0xb8c0f140b7809a 0x1f4c0d9454b85aa 0x1772350c0b7009a 0x3d4153474b8a4e) (w 0x11342d685e105e2 0x169c2b4840b0e0a 0x72c25f858d0b42 0x1f3a0e5c0b7100e)) (q (w 0x2dc0e586a10436 0x72e1bb84a2816f 0x12622d3c4ef0945 0x1e4e13e86a18ab6) (w 0x10423cac069038d 0x156425b47d5866e 0x9043ff47ef87e2 0xa0a403c313061e))))))) (q (q (q (q (q (q (w 0x15ac2b885cd093e 0x127e2c285a90b46 0xa0a3b2c4070ec9 0x7dc2e6857703e6) (w 0x20ce28f85dc9063 0x163426b848b099d 0x1d962fa8764906f 0x11641fd48398b0a)) (q (w 0x98c40187ea9077 0xf7c22b83fa9007 0x20fe2a985c0907b 0xc5c2544841892e) (w 0xcac28f84bc9087 0x211e24384b8908b 0x77c13281870505 0x12c02682a89093))) (q (q (w 0x21361ce85369097 0x1d8a427c1fb0285 0x12ea428c5290a56 0x122c26548538ab2) (w 0x215e0ca84bc90ab 0x152a42cc51f096d 0x216e189831505fa 0x90c0f1854b0f8d)) (q (w 0x15123e3c85b0496 0x92c3a3485d8a3e 0x120242fc30f062a 0x1164240486188b6) (w 0x10e423e48638786 0x13c42e1486588ae 0x21a619284d290cf 0xbc4398486b8a3a)))) (q (q (q (w 0x21be278849c90db 0x21c60948021024d 0x135c439c5830b49 0x33c14048758b1a) (w 0x21e61df834c90ef 0x86c189487b80ce 0x21f616e87ff0e8e 0xc3c18a82490e8d)) (q (w 0x904045822c90ff 0xb743ff887d0e8e 0x92c0f1422d90fe 0xc3c18a82f905fa) (w 0x22060d782a490fb 0x173a441c85307e1 0xbe40f148858882 0x222609982c6910f))) (q (q (w 0x222e01080230501 0x1732446c09b00f1 0x147c385488f8a0e 0xcac1f848918e1a) (w 0x1dd610e87749127 0x1dd244ac043099d 0xc54142828b04ca 0x225e28f874e8517)) (q (w 0xa0a44cc4d309d5 0x1a44dc5650af6 0x7dc254460b8c16 0x227e033834c913b) (w 0xaa2450c2f1061d 0x22c0aa48a38362 0x162c0c18286914b 0x22a611282a4914f))))) (q (q (q (q (w 0x98c39682210551 0x18961df86248443 0xa1a455c5950e59 0xbc41514805900a) (w 0x88c0aa48ad8316 0xa8a457c3030546 0x121c25d421b8436 0x8e438648b18656)) (q (w 0x11404c48b38d9e 0x1d1c18948b58082 0xbf410d8312916f 0x22e628e84d28437) (w 0xc5245dc2ff0545 0x12a245ec2dd0496 0xa2c18748bf8ae6 0x7ec0c3428b85c2))) (q (q (w 0x11416248c1804e 0x203e2c3880e858b 0x1fa2175c2eb1061 0x114c1c647e98b2a) (w 0x181e3038006871b 0x1a2ffc5ff000d 0x192c0ed40078c0a 0x192e32681da8c0b)) (q (w 0x9820edc65103b5 0x1a1c1aa42618cc6 0x194634483548c9b 0xd52331c68d06a9) (w 0x1a441aa46878d1e 0x1a2634b83dc86ab 0xf72346c69907b9 0x1aac24443dd8d2a)))) (q (q (q (w 0x1a4635784888d1f 0x122234ac6a90911 0x1a9c24446978d5a 0x1876364861c8913) (w 0x19f2320c6c90c81 0x1b2435c467d8d92 0x181636486048d33 0xf72326c6c90c99)) (q (w 0x1b2424443dd8d92 0x185e36586168913 0x1a7231dc6cb0c75 0x1b2c359469d8d96) (w 0x17fe36585fe8d4f 0x1942325c6cb0c95 0x1b2c34a46518d96 0x186636386188d2b))) (q (q (w 0x191231ec6c70c79 0x1b1c33b46458d8e 0x1a0636386808cef 0x1a22130c6c704c1) (w 0x1b1c34746898d8e 0x1aa636086be8d1f 0x1972308c6c10c21 0x1b04003465d8d82)) (q (w 0x76e36081da800f 0x18d2331c6c10cc5 0x1a9433c46358d4a 0x1a0e35286828cf3) (w 0x1a8a34fc6a50d3d 0x1a9430346a38d4a 0x1a1e35286868c0f 0x18b2338c6730ce1)))))) (q (q (q (q (q (w 0x19cc324462d8ce6 0x19a633986688c93 0x198231bc6730c6d 0x161440146618ce6) (w 0xbae2c482ea8ce7 0x1e4a352c7e90545 0x9643cf46ab82ce 0x9ec0b286ad84b6)) (q (w 0x3bc00746af84fe 0x19c0e446b381f2 0x1afe2ca84ce8d73 0x95c13d46c18352) (w 0x7ac1b487628d8f 0x1802364c4990936 0xfcc1ec86cb865a 0xefc2a4479387de))) (q (q (w 0x8e403181c88fd3 0x20c60b382789007 0xc3c1208249110d 0xbf41894887862a) (w 0x221c16d82411187 0x219c2ab8830918b 0x232628e85de918f 0x232e10e82270131)) (q (w 0x994466c02b0505 0x23040a148499092 0x20fc24c48cf8502 0x23461dd834c907f) (w 0xa0c1bd81fd0a2d 0x15ac2b885cd0b9e 0x2356223840491a7 0x17442e781f70ed9)))) (q (q (q (w 0x6440cb879e8edb 0xac0fe818691af 0x173c2bb8283050a 0x2124142402b8ba2) (w 0x9040f1484984ca 0x36430048d98492 0xa6446c87d691b7 0x1bdc03181110d9e)) (q (w 0x57c12a82630392 0x204c05e8281050a 0x6dc2c482e11092 0x11d41d4809a8faf) (w 0x174c007842d0112 0x99c3a381fd02fe 0xa0414288c10aee 0x2376170830b0b12))) (q (q (w 0x14fc2a087a70bbd 0x156c12e86c88a7f 0x113c17f86f7052e 0x14fc23a84730832) (w 0x2f408e81bf037a 0x22cc18582f111ba 0x6dc3eb822f0466 0x14fe17087090a72)) (q (w 0x52c1ae84430281 0x10041fe8425072e 0x26404d8043082a 0x1d0c0078089020e) (w 0xc2c3a3807f0556 0x14fc0ac86cf11b2 0xb844248465021a 0x12e20a5c1b70b12))))) (q (q (q (q (w 0x1096243851f032a 0x165c2c986f70e16 0x1dfa0a5c7090296 0xee41aa453f8896) (w 0x2a409643af875e 0x150627985428153 0x1c123a1c5750801 0x3643ce414b8296)) (q (w 0x10b42d585ce8eff 0x1eaa3ebc46f0bc2 0x1eae2db845f07be 0x99c1f081010175) (w 0x236246ec0cb0262 0x1c31148df9092 0x1ad4282462381d6 0x97c14c45058d0e))) (q (q (w 0xa9a471c0d911c3 0x239e08488e585fe 0x157a474c59704c6 0x157414c48eb8926) (w 0x23be044815491db 0x61a478c0070c35 0x1a6c21a48f383e6 0x23de20c88f58c9a)) (q (w 0x72247cc1950975 0x35c39d48fb80d2 0x1cee1fd8401088e 0x23f6230845f06b9) (w 0x152242cc48710b1 0xd340e488ff892a 0xa5a480c0690776 0x64c14d49038aae)))) (q (q (q (w 0x236e06e88da920b 0x31408c49078536 0x5a4483829104be 0xc52148c619038a) (w 0x14e42fc8619845e 0x16b4433490988ca 0x243638887091217 0xb3a484c2df1211)) (q (w 0x2422167c6050cca 0x2404384414b8296 0x9742af414b8296 0x242623083fc9203) (w 0x3a487c5b10b89 0x177a488c101020e 0x178a489c20b041a 0x232248ac20b041a))) (q (q (w 0xe40e248c98b56 0x196248bc0550236 0x1a9e11e85030d4e 0x140a48cc1eb06ca) (w 0xc4248dc64d0d62 0xd7248ec50f0e8e 0x5fc39d800f0672 0x8142b585750886)) (q (w 0x143c03f85cd0ba2 0x1bdc20a82f10e8e 0x1eac2f683110d9e 0x162438688dd11d2) (w 0x1194086857585c2 0x246a39dc159045e 0x240c489491f83d6 0xcd2481c20b0412)))))))) (q (q (q (q (q (q (q (w 0x1b240e28487007a 0x240c11e81d903ce 0x112c32886590cfe 0xd2c18c89218712) (w 0x1772491c46b069a 0x154c24389258a5e 0x8f40ec81e70d92 0x249e32886590d76)) (q (w 0x8f4494c6050cad 0x17fc00d849c9257 0x46421186bb014a 0x64c14a85590a5e) (w 0x79c0e28499032a 0x14fc2ee82f31256 0xeac48c89270b66 0x240c491846f0766))) (q (q (w 0x1cec03488e90e06 0x1532052c14b02b2 0x1d1c28785cd1192 0x1c042f6831105e2) (w 0x153632686928847 0x1a4e12e82f3052d 0xa6a39dc2630509 0x472464c11b037a)) (q (w 0x162421149238036 0xc743f1442385c2 0x3741aa89210c16 0x1a408e811b0146) (w 0x24861d9844b070a 0x23a41d4822f0846 0x108e2388475077a 0x245c075862706a9)))) (q (q (q (w 0xadc130864e8c4f 0x2940a5842284c3 0x1c0c1de89208847 0x14bc2ef492191d2) (w 0x11c42118920925b 0x2960a580a508ea 0x8f4211c66106a9 0x170448981e909fa)) (q (w 0x16b43c6844b089e 0x82c104829c9243 0x24c61058296925f 0x2482499c1591241) (w 0x248623a814b077a 0x24d627f81e90b8d 0x210627e83611081 0x31249bc6790cbd))) (q (q (w 0x24cc49048f191e2 0x24aa490c0a50296 0x1e343988915055e 0x24d4490847102b2) (w 0x12ea052c14b014a 0x121c24c49218076 0x24d63ff82809267 0x2482491c05d1245)) (q (w 0x156c14c49218072 0x156c48c84989273 0x46c464892f037e 0x24ee0d085fc925f) (w 0x24d608e80bd1269 0x24f638185ed0e01 0x8f432c86170189 0x46c08e82070146))))) (q (q (q (q (w 0x79c0df8169126a 0x246a30bc27102be 0x1b2424c81d906d6 0xd9c1b5849c8d93) (w 0x24fe17b85de9237 0x244c11e852f03b2 0x154c33686610d86 0x126433183550d0e)) (q (w 0x185c48d891f1266 0x185e227841908d2 0xdc04b836d0c19 0x183605181690c46) (w 0x28c306891b0c4d 0x18c11a811b023a 0x119c20c844f0c2e 0x29c1ee460d88d2))) (q (q (w 0xd4c21a46178836 0x157c243852f069e 0xd3e34c81190c2e 0xadc1a780d70e59) (w 0x1a742f085dd05e2 0x24ac32c86570b6a 0x165c0f381bf047a 0x7ac353434f922a)) (q (w 0x98c2cb82a48c4f 0x154c2f082f10fb6 0xd3c48d86270932 0xd3e48a814b02b2) (w 0xe1c2af84870a5d 0x185c2f085dd04c2 0x195c2da80a30d32 0x8f4495811b023a)))) (q (q (q (w 0x245413881e7037e 0x1b14324893a84c3 0x154c2ee83870a5e 0x98448b89330932) (w 0x98623989151232 0x35c2cb82211269 0x1b2234ec0630236 0xbc429f85e10aa6)) (q (w 0x57c0e2818b055a 0xec408d80d70d3a 0xd3c239826100c6 0x165c131860d122a) (w 0x1a760a580a5127a 0x1a9e06e80d90bfd 0x5a411e811b0cb2 0x2322364c1e7037e))) (q (q (w 0x12742ad89230efe 0x245c48d891f0932 0x25c1b6807a8e5b 0x17ec309860f010e) (w 0x46c06e80d90bfe 0x79c0df81690d92 0x119c20c844f0e5a 0xa4414e408788d2)) (q (w 0x8f432d81b9037e 0x8f432c86a703ce 0xd2a148c1e702d2 0x14bc3618683066a) (w 0xdb41c5834a86db 0x6f614d81bd0326 0x6f408982950389 0x156c2a985e10bba)))))) (q (q (q (q (q (w 0x246c31389330932 0x240c0ac846d0522 0x1af41c3852e837b 0x154c49186010bba) (w 0x126424e891701b2 0x2464364892f1266 0xa5429f42919206 0x11cc1de82908c1f)) (q (w 0x1a744818087037a 0x184e052814b04e2 0x162417088a10fad 0x9c40de834f0e06) (w 0x11a423686130296 0x240c04341bd814a 0xa4413040878c1a 0x15dc2e7426188e6))) (q (q (w 0x11cc1de82608523 0x6f4052814b010e 0x6f62da85e0810f 0x2482130c2df0501) (w 0x2b408c434f890e 0x12442af83dd0c2e 0x24ac15b82af0b86 0x11a411e87310cae)) (q (w 0x16b4489842f02b2 0xec449242b783ce 0x1ec11e809708ce 0x186c34c86110cba) (w 0x31401b834f0c2a 0x46c08e80a311e2 0x79c0df8169056e 0xde2d689130862)))) (q (q (q (w 0x1774493838b0f99 0x10c40ac846d08d2 0x1ee2d68913085e 0x684323860901d5) (w 0x23c4491849b090e 0x71408d811d0146 0x25e48b85ad1226 0x113c23983870bb9)) (q (w 0x13fc0f485c2818b 0x65414a892c856f 0x18c0e2811b012e 0x194432b86bb047a) (w 0xdc03d80c50c9a 0x244c217843104e2 0x157a01bc5ad056e 0xd2a03dc5bf0922))) (q (q (w 0x28c47840978756 0x1246017800e8763 0xada2dfc3bd0699 0x21a15bc4ff0f4e) (w 0x1c240a580a5006e 0x21e02a881e806f 0x722052c0190389 0xa6a304c16900ba)) (q (w 0xe41d841bb8376 0x18360e3811b023a 0x722308c5890e21 0x111c398461382be) (w 0x1824034860c8c2f 0x982304c03704e2 0x1a408e80bd0c26 0xe2c1b6460d806e))))) (q (q (q (q (w 0x15d438885ad0bba 0x1bdc129818d032a 0xb7c3f5870d0d9e 0x1194086834b007a) (w 0x71c0e4815f08d2 0x52c0ac846d00d2 0x2f409f436d806e 0xfec06b81470232)) (q (w 0x159c20a82df0802 0xd2c192836d0ac2 0x10b4232810d00d2 0xff20a3c60d08da) (w 0xdb606b8325088e 0x12d429782af0fc9 0xeac2ee85e1042e 0x12541a4834d08d6))) (q (q (w 0x71c3c685ad0b82 0x183603481c902c6 0x177a309c6bd0a5d 0x94c2ba461b8b6a) (w 0x183438686cf0e22 0x4340a3860902b2 0xde01b814b08ca 0x51e34386b50a01)) (q (w 0x1c220a5c6c50a5d 0x6bc2654037806e 0xdc38245758a66 0xbcc17a82ce806f) (w 0x110c21d835c8c13 0x183612983108877 0x26a313c32507f9 0x16e42e6465d80fa)))) (q (q (q (w 0x113c22586868d33 0x113c225868a8d3b 0x1b2619283488d4f 0x1ffa396c4f10a91) (w 0x21fc11688070452 0x92c12181e2845b 0x1f5e1de84728eff 0x6dc424877f0629)) (q (w 0xdc2c285f305be 0x1f9633f83348fb7 0x201e06b83250809 0x22862028579099d) (w 0x3c083833b116a 0x23743a382ab00fe 0x152411788b30616 0x22d638684f10776))) (q (q (w 0x3c083833b07f9 0xc2c46e87470556 0x22d42a4859d045e 0x1c4427883bb0b1e) (w 0x1c2416f870d0bd2 0x1df245ac7db006e 0x1c4438588c98776 0x17a445a870d0e12)) (q (w 0x152245ac7db006e 0x1c341dd84f10c32 0x1c443da802a8c33 0x1c242c281b70c32) (w 0xb7c01b870d0776 0x1c32015c7db116a 0x1f6c0158447104e 0x237c436830a8057))))))) (q (q (q (q (q (q (w 0x5640db87110d9e 0xdc2c282df0bd2 0x1c3230cc02b08d2 0x186445a84470f7a) (w 0x1b3a01bc0370be6 0xb7c42f422d845a 0x56401b822c8c33 0x16bc2e0402b8056)) (q (w 0x132411281b2806f 0x233414247b5899e 0x211c0dc85448fb7 0xf8400741b98932) (w 0xc0e1818880916b 0x1c1204cc0890131 0x147c0dc402b8056 0xe6429b41b9890e))) (q (q (w 0x16fe03285be9103 0x233618c84fd092d 0x181c46d819b0535 0x12da46fc6530c9e) (w 0xf8a48bc3870706 0x102c2d14919816a 0x17cc2d4491f8b1e 0x1f5e0ac87d69247)) (q (w 0x24a492c0d70545 0x249e0a8814f044e 0x15123a9c5e70ea5 0x1624145492d89e2) (w 0x230a497c5ef0517 0x21f416b82db0efe 0x228e2ca88a290fb 0x1d5249ac043067d)))) (q (q (q (w 0x22523aac40901ee 0x131c0da48958082 0x21f249dc04d044a 0x17a42d1487d8bda) (w 0xe6c19f493d8b02 0x163c1f0840107fe 0x148419484b69283 0x49c01f812a8a43)) (q (w 0xa1c40281869287 0x25160fb85d2850f 0x62c429c8530e55 0x175417880d70546) (w 0x25261958731128f 0x252e26480b70995 0x16824a6c48b0945 0x122c301494f89c2))) (q (q (w 0x8a4454495189ae 0x20de0d888369153 0x1f3a4a7c5e5129d 0x3a16ac2d511b2) (w 0xa9c15280b10092 0x135c245894a8093 0x135c2d049538b1a 0x14942ee49558b1a)) (q (w 0x36c06f860a92af 0x1a2c1aa879312b3 0xe361c6839292b7 0x253a1c9c525064e) (w 0x172e2c185070b96 0xc2a16ac2d510fd 0x57c41f495d91b2 0x257e0328878907f))))) (q (q (q (q (w 0x25863f582f90ee9 0x15fa4b1c0d3114d 0x157a4b2c5830916 0x17d423e49678b5a) (w 0x1e5e039879692d3 0xa024b5c3a9068d 0xb9c2e8496d82f6 0x25c628885d292df)) (q (w 0x3340a1801f0249 0x25ce1e28480824b 0xe6e1ff839b0801 0xa124bac58d0b3d) (w 0x17d42d449778b0a 0x136c2cf4979881a 0x135c4ba459f8b1a 0xfec02583fe92f7))) (q (q (w 0x41c19c83fc92fb 0x25fe2c7893c8673 0x4a24c0c1070809 0x19408d498380de) (w 0x261e03781d4930b 0x1d6a4c4c7470615 0x141c34c498b8a3e 0x263610185188d33)) (q (w 0x223a4c7c48b094d 0x80428c488f8b0e 0x264e26f85a49323 0xf361e68081013d) (w 0x253a3e0c5f30f81 0xf7c1ff494f8b06 0x248e26d8922932b 0x265e2c085e50b41)))) (q (q (q (w 0xaa24ccc1a90551 0x136c4cb499b8af6 0x4de09b82c6932f 0x22d24cec73d0535) (w 0x164c1fe83ff0676 0x87e10f853687ff 0x22d60bd82650505 0xa9230fc23f0c3d)) (q (w 0x164c19e499f8b2a 0xd524d0c4cb099a 0x1d8a4d1c36b0832 0x6124d2c2f305ea) (w 0x84c0ce49a7805e 0x1b020cec4b70976 0xd9c1a249a98916 0x26ae27b83b50b82))) (q (q (w 0x26b617385ed0ba1 0x1cf6070873d0531 0x268a4d7c2bb03c5 0x9ec2e180190c16) (w 0x9ea4d8c2790b8a 0xb342e246ad8d5a 0xcdc1d184049367 0x103c09349b58126)) (q (w 0x26a626c89a8936f 0x15942b982e70b99 0x394482816e9373 0x194c32786070c7a) (w 0x9e40f785c69377 0x11344a445c7859a 0x26f62b380ba9293 0xfba42ac1af10a9)))))) (q (q (q (q (q (w 0x18c08e47578eae 0x27061b48344937f 0xc2a4e1c6630d19 0xddc19149c5845e) (w 0x16b422685dc938f 0x272e039812a9393 0x22d62c582d31169 0x2736265839d0679)) (q (w 0xa924e7c51d1391 0x16442d249d184d2 0xdfc101851693a7 0xe5e1cb84828a2f) (w 0x3141c185550f31 0x21562ca885493ab 0x15ec1f9886b0ead 0x165415182a501ae))) (q (q (w 0xbc191486b889a 0x1436173850c93af 0x14324c6c37f1319 0x16344a5450d8bda) (w 0xc0e2ca83029297 0x259234cc5870d31 0x17942e549658b1a 0x250600689408b97)) (q (w 0x2312469c56111a5 0x164c4da48c58bde 0xade0f382b6936b 0xf421c9c4530725) (w 0x13421e8c3d306ae 0x21021e9c4cd0ada 0xeb41c944cd86c6 0x13460b3875e8727)))) (q (q (q (w 0x50a177c48705dd 0x1e7a28bc5d10a2e 0x82c15780a31242 0xa6c0e0827d04f2) (w 0x21060ca82570f5e 0x21040e081e904f1 0x95c3a8819504ae 0x1d462438195038a)) (q (w 0x9f2420c6910abd 0x1540e249d982da 0x16442d049db832e 0x277e0ca829a93bb) (w 0x3844f0c0690231 0x275e1ba89d693c7 0x141c2e584a10946 0xf6406d83f093cb))) (q (q (w 0x104c23e49e78656 0xabc158829693d3 0x82c3d684b893d7 0xcac25b420b841a) (w 0x27b607081188f5b 0x156418c84f3092d 0x38c12f829a93df 0x5c60f3817093e3)) (q (w 0x27ce07880c9024d 0x1b524fac0e11339 0x219a36ac3bb077a 0x11f23d3c4f10f4e) (w 0x10fc23f4397872e 0x107c23748678792 0x84c2a349f78836 0x15544ab49f98412))))) (q (q (q (q (w 0x27ee20f868c92af 0x4fc11381ff135d 0x4f60a8814f027a 0x7fe01f804307f9) (w 0x89e2d984510bb9 0x1d8a39cc7390bbd 0xd724d7c45108a6 0x11c21e2c3cb078a)) (q (w 0x1d8a4fec47306c6 0x13944e949ff8756 0x1d8c18c84969403 0x1c1420586da892f) (w 0x181c323819e9407 0x281e39a82a8940b 0x28260b786070c7d 0x178a505c3bb0a8d))) (q (q (w 0x152c18a4a0d889a 0xa6c2ad84b8941f 0x66417a87ae9423 0x28560b3827c9427) (w 0x8e0ea8023039d 0x50a50bc4090905 0xa9a101c2030402 0x15be2be856f01fa)) (q (w 0x2866326869b0865 0x9e413d80191411 0x17741c285429413 0xc9c1f64a1b8a4a) (w 0x17fc0734a1d88a6 0x6ac19d84ce81cf 0x8342974a1f8b26 0x26662ca89989443)))) (q (q (q (w 0xb1e2b9857b058d 0xa62511c18b10d1 0x722512c25701c2 0x11343984a2782ce) (w 0x28ae021833c9453 0x134a4c0c33b1301 0x6544584a2d867a 0x28be07e82a89163)) (q (w 0xa5a518c4b1052d 0x282a519c257032a 0x147c4964a358a3e 0x28e60ca81c6946f) (w 0x49a51dc4f90ec5 0x18c0e34a3d81e2 0x28fe19283d280c7 0x1282520c02d0645))) (q (q (w 0x157a4d3c4a3134e 0x38c1f74a4387b2 0x291e07c833c948b 0xa5a524c04702a9) (w 0x34c0074a4b8f06 0x3844768818949b 0x7b40f88498949f 0x294e07b812294a3)) (q (w 0xa9252ac7330e55 0x96c46b4a578ad2 0x17fc0744a5984b2 0x214e195885281d3) (w 0x220e19980e51105 0xa8a31ec63d0c9d 0xbc44924a5b81fa 0x29761f3855e924b))))))))) (q (q (q (q (q (q (q (q (w 0x13c452fc1671265 0x298e1dd854294c3 0x1ef2532c42f10a1 0xf942084a67889a) (w 0x2166195885894d3 0x2112535c19510a5 0x15643d64845832a 0x111c3a74a6d8e56)) (q (w 0x3dc43883fe94df 0x29ce035812894e3 0x289253ac047067d 0x2fc46f4a7785e2) (w 0x10bc2374a798182 0x211e0c5884694f7 0x9e253ec0bf0f39 0x1a4c4954a7f84b2))) (q (q (w 0x113c29485dc8d27 0x2a0e00d83b09503 0x2a16305867b063d 0xfb215bc2b70f3d) (w 0x2a1e19583d708a2 0xf02544c6050d61 0xd9c23a43c18a9a 0x5722a6c3b3069a)) (q (w 0x6542fe4a8b8c6a 0x2a36034834c8bfb 0x1802547c20f038d 0x1702548c64f0326) (w 0x170a549c5af0832 0x1d8c54ac5b10596 0x2a66173830c952f 0x1d8a54dc5270c9d)))) (q (q (q (w 0x7ac2a14a9d83d2 0xc641a24a9f8a8e 0x2a8e32586429543 0x13dc2e083630a85) (w 0x2a8e551819e954b 0x25ba553c3bf13f1 0xa724b7c5ef0882 0x10b4533429d8316)) (q (w 0x2aae2a984b89553 0xb42556c51f1066 0x1802557c6050cca 0x66c4414ab181ca) (w 0x83c10b84b89107 0x2ad60f885489567 0x1012417c26b105d 0x62c3d74ab78086))) (q (q (w 0x37c08c4ab985e2 0xccc1f8405580aa 0x157a4acc9590c16 0xe2c3a7441d883a) (w 0x8240d04abb8712 0x27a255ec1c50392 0x15224f4c5ef0882 0x5c40e34abf83d2)) (q (w 0x4cc0a64171838a 0x2b0e0f48aae9583 0x1cc4157821705ed 0x1f641564ac58e9e) (w 0x173c188856b0eda 0x233a563c5870bde 0xc52564c0cf05be 0x157a565c2e10bde))))) (q (q (q (q (w 0x22b43b84acd856a 0x6c42674771955a 0xbe417e81e2915b 0x292568c2a7159f) (w 0x640e440a58026 0x190c55e40138026 0xe0c1c5854295a7 0x2b5e2d9835495ab)) (q (w 0xa4256cc1eb0391 0xc3a148cac70b0e 0xbcc0de4ac785fe 0x95c0b084aa837b) (w 0x2b6e28984a88957 0x13a255c1670955 0xabc2f0404f8112 0x1a1c34b4add8b6a))) (q (q (w 0x2b8634b855e95bf 0x2b8e11b82330c9d 0x68253fc2cb14fd 0xc9c19583550c92) (w 0x2b9628389ac8343 0xebc1aa83690a91 0x2ba61b4850495cf 0x2102575c0e3015d)) (q (w 0xa6c14c81950bb2 0x175c28f8ae09083 0x18fe33c863e8baf 0x2382570c4d50941) (w 0x144c0c248e181c6 0x2b862458ae095db 0x157a577c3630689 0x28c0734af1851e)))) (q (q (q (w 0x39419683f081cf 0x16c62d8890095e7 0xa8a30cc5f70c31 0x83c3ad4105820a) (w 0xb9c28b49018426 0x93c45e88b695eb 0x142c25148bd8bee 0xd2a57bc4e302ee)) (q (w 0x187c185405380a6 0x187a57dc74715f3 0x2bf618a830f05f2 0xb5c16d861f1185) (w 0x15843ae48c395fa 0x676490819c8ebb 0x263a57ec55704f1 0x263e2c5817b09b2))) (q (q (w 0x4fc03f813303c5 0x1faa57fc2db0286 0x2be2580c58b02f6 0x15a44444af98266) (w 0x2c16098813c9607 0x67a291c5230a8d 0x27c44708b07841e 0x2c2e0d4899e9613)) (q (w 0x4fc57dc13315f5 0xdf41268084961b 0x1d1c586813b0616 0x17bc461413b95f6) (w 0x1bc079812286fb 0x2c160768b0495f7 0xc3c18a82450e8d 0xb5c30f88b6961b)))))) (q (q (q (q (q (w 0x17bc587cb0d05ca 0x2c4e29385de9623 0x9e21b1c3630699 0xf0c23f4b1583de) (w 0x17dc3e3447f8bd6 0x2b3c2a781e28bd7 0x2be62a58af88a9f 0x73a58bc5270a89)) (q (w 0xc4258cc0230312 0x8fc2a54b1b8efe 0x137c4e684ce963b 0x2c7e42684ca939b) (w 0xb3a590c2291099 0x2c9610b8b2383e2 0x752442c5e71109 0xe740f182471456))) (q (q (w 0x1cd43608229109a 0x9a42bd82a309be 0x1f12123c5910552 0x5dc40747c589be) (w 0x1cbc1c8813a901f 0x14cc265413b85be 0xf0c21c835c8723 0xf0e240847d10ce)) (q (w 0x32c09889bd0509 0x117423f486784ce 0x11fe1b2834488bb 0x78a43bc2ed10ed) (w 0x271c25149bd8a26 0x1d4e20687529457 0x2c9e06782ed0eb9 0x264a58bc913162d)))) (q (q (q (w 0xb44e349938b1a 0x78a4e3c4a70946 0xa14140826502e6 0x28ea595c7ff1653) (w 0x7e418a4a3b89ee 0x10fc1ae4b2d916e 0x17a43e244398872 0x2cc64fc8a04965f)) (q (w 0x1e82599c13506b9 0x226c4e34b358646 0x10f41ae496d92da 0x15c08c443d886e) (w 0x2ce628e83d2966f 0x2732123c1a9048d 0x212c00749cd8352 0x2cf60c5829a9677))) (q (q (w 0x21ca59fc54b0615 0x2a24280487389ca 0x187c18389d09513 0x27362c889cc93a3) (w 0x1f725a0c4df0b51 0x2c743e74b4389ca 0x8a428d4b0d961a 0xc4c18a82e30a96)) (q (w 0x8c0c4451b849e 0x1e7e0cd879e963b 0x5ba59cc3251671 0x7b4557463d8c7a) (w 0xd2a5a3c2af168b 0x1d1c1874b49877a 0x12ae0b284aa9697 0x132a10ec21d0ed9))))) (q (q (q (q (w 0xcf23b6c5350fb2 0x35c3b84047808e 0xef444f4b4d87de 0xc3c1758746969f) (w 0x5643f042eb9596 0x26fe0ac89be8fc3 0x2b8a565c6551081 0x2d4655e81c90c8a)) (q (w 0x22121c8c7d90721 0x17323ecc2e70b02 0x16044f245cd923a 0x2b3c0fb896e910b) (w 0x2b2248ec30f062a 0x2bb425349e5885a 0x267a576c5870942 0x187c0ea4b5384d2))) (q (q (w 0x187c3f881ce96ab 0x122c45a817b101e 0x8bc0c581c2916b 0x86a0e1c30b0546) (w 0x16e44114b5781ea 0x2c7c26748238266 0x2d6634c877e963f 0x78a4b6c17b12d9)) (q (w 0x16545034b5b8a1e 0x269c0f984a2940f 0x2ce60c58b3896bb 0x1a924a6c4d51299) (w 0x16e44de4b5f959e 0x26f616d85cf0ba2 0x24576c32315d9 0x2d8e02c87f296c3)))) (q (q (q (w 0x9e24dec4411379 0x3344064b6582c2 0x2e421483e2901b 0x10a602c81c68173) (w 0x244047822b1459 0x25ee2c1897a8123 0x25822bac5950ae9 0x164c4504305860a)) (q (w 0x97e12f8aea9143 0x29c24b0c5871379 0x138444249bd88b6 0x22d626c88b4910b) (w 0x2424b6c58b12d9 0x66410540918446 0x160028b088417 0x1d42111c2f30c35))) (q (q (w 0xcb40d0475182ce 0x162417687688343 0x97e1ec825e945b 0x2c124dec4091379) (w 0x16344cb40c7818e 0x253c2b68884932f 0xed4030879c910b 0x17442dc8b5a8f3b)) (q (w 0x12924a7c2db0b9e 0x7c42a24a718646 0x2b3c452854e95d7 0xd143ce8348914b) (w 0x2c1609a81508f3b 0x167a584c16504f9 0x15ec1534b5b8bca 0x15942e74b678ada))))))) (q (q (q (q (q (q (w 0x96c13e45cf8ae6 0x2dae06f83ee96d3 0x2a621c8c5cf0721 0xf5c3cc4a9984a6) (w 0x17c1d5834112b6 0x202408e89fd08e6 0x21fa404c3e51026 0x1b36366887f85ce)) (q (w 0xb9c188882311b1 0x564411c2ff0d9e 0x1b3640481590d9a 0x2d424eac9d508e5) (w 0xc7a5a8c27f15ba 0x19d453388d106ce 0x2d440b281670bf6 0x17b4379870d089a))) (q (q (w 0x12b408980db00aa 0x9f2366c8090d9a 0x1b344f0480984b2 0x6bc0f146cd8dd6) (w 0x1b3636686da96a3 0x19045b6c1651579 0x1906318862f0bfe 0x1c225b7c08d02a9)) (q (w 0x25bc27786ab0522 0x35c17f844105ce 0x27842f786eb0de6 0x572148c6eb0e0e) (w 0x79c2a446418c82 0x1b3414846ab83de 0xc3c10e83148523 0x17bc366c2e7043b)))) (q (q (q (w 0x1b6c14886f693c3 0x273402586c08523 0xe5426949cd89be 0xc743b54b719102) (w 0x1a2a3b5c16d13b2 0xfbc3c983d713de 0x2dd62268b738726 0x57c13f82c91021)) (q (w 0x14446189d1039a 0x35c45d41cd8232 0x6a42ca81cd1187 0x2dde17f886a839b) (w 0x6a41be81cd0dea 0x4ba0e6c6f70522 0x4be1f784210c52 0x267a314c25904f5))) (q (q (w 0x147417884d30af6 0xfcc3ab8733064a 0x113437ac59507de 0xdf60d4837d0dbe) (w 0x1ccc28e886907d9 0x230c1be48698bc6 0xa440e686d90352 0x147451f8a4e839b)) (q (w 0x38414e80e10e72 0x97c09786428523 0xabc502819f07b2 0x1b1c107805700be) (w 0x95c512829b13da 0xf64502412f81c2 0x6dc09786f284bf 0x1d5a14ec4ad039a))))) (q (q (q (q (w 0x1f2c4ce837d9672 0x1d7c0dd812e9187 0x1ba20ddc0e104ae 0xa744f681bb13c6) (w 0x97a0ddc1cd095a 0x1cf44ce83ef05ea 0x38446141cd81c2 0x6ec36d425f889a)) (q (w 0xa7601e83f28377 0x1bd2374c0e50536 0xe2c30948c381ae 0x184e1f987570f26) (w 0x2b4a3c9c04b0545 0x104c1cb49ed8bfe 0x50c213837f06ba 0x11044b789e9027e))) (q (q (w 0x1f5c411442785ce 0x1bdc2138707089a 0x109e0dd80bd07ca 0x208e21385ef0e0d) (w 0x2dda4f4c1150699 0x19d418f4a3f8352 0x17ec5ba836716ef 0x299c196810f151a)) (q (w 0x3043fa88270776 0x3a5bac44d017e 0x4fc0a1807d0262 0x28fc5ba86ea96f3) (w 0x6ec41186f70e1a 0x1cca213c4270bda 0x184c3ab83ef042e 0x109e21386f28c27)))) (q (q (q (w 0x26ea411c19311e1 0xc3a478c16702c2 0x184a4ddc7070bde 0x113437481cd16ea) (w 0x289417882e71376 0x12b4060825701c2 0x732213c1bb084e 0x736070899d053a)) (q (w 0x2cba14ec4270de5 0x11044f044278b02 0x14443b6835c9377 0x173c2db84d712c2) (w 0xb9c3ec896f0a2e 0x2f438385e70882 0x16de0dd829d0b1a 0x10444bd8aa915e9))) (q (q (w 0x17a4232870d07ca 0x6ec14e80bd0b6e 0x253c17383908377 0x136c3ef87070882) (w 0xf940dd8b5b0bca 0x6ee14e858d0b02 0x14a14ec25711e1 0xf5c1f74053877e)) (q (w 0x30a2dbc4510723 0x2a6a2f2c5fb0c2a 0xed42a4854709f6 0x70227dc68b15c6) (w 0x6413c476d82c2 0xf6452247d98bca 0x39c1ec83ee8fbf 0x28c2f240e78bca)))))) (q (q (q (q (q (w 0xbd40c687ae91e3 0x25860dd86da929f 0x1f7c420820f0ca9 0xf6407189f111c2) (w 0x7b412b84d10956 0x2412420c75f0d8e 0x95c420890581ca 0xfa430385d69083)) (q (w 0x2b7414c88e10326 0x210417989eb0c36 0x95c3af84d102ca 0x17841f485d69083) (w 0xbcc2da861b0532 0x95c48284ab0c0e 0x52e32a814a93c3 0x5523ecc7d90d8d))) (q (q (w 0x94254447788ee 0xb242f7891c93d7 0x17441018b4a923b 0x1bac42080bd0882) (w 0xb2448e86f7161e 0x210638685ef0de6 0x1fa443d84ef1085 0x59c38485870916)) (q (w 0x1b3c45986b902be 0x1ae63868707118a 0x23843ef82f31595 0x5844f083d901c6) (w 0x1b1c41882790032 0x1ae437b8257129e 0x2c44375870d1082 0x4fa35cc6f30e0e)))) (q (q (q (w 0x110422e850d1666 0x253222ec2c9017a 0x100c38488418b0e 0x1d7c268884382be) (w 0x9e243dc5390b7a 0x21ec22e88311086 0x14e443e86f704ae 0x16f458886eb0d72)) (q (w 0x20c222ec6f30e0e 0x95c4ef46b984ae 0x21ee2ac83ec9087 0xc32462c3b31541) (w 0x5cc141430d849e 0xc342e687470aee 0x126a186c2e1049e 0x20a20b4c169063a))) (q (q (w 0x46224dc1950656 0x90c16d45cd817a 0x247617986529053 0x175439582950e65) (w 0x2b0c009494d90a6 0x1f7c2f249df8bca 0x28fe07a88ba93e3 0x291641985551699)) (q (w 0x2a6e41985550e55 0x2572550c1951559 0x1743d94ac383be 0x177410b852e80bb) (w 0x2bd62aa87331597 0x2b0e17f8ac30d49 0x12a4252848b09d5 0x72418b84ef02be))))) (q (q (q (q (w 0x8e4033889f0a92 0x2cbe3008632913f 0xc7a558c0e31561 0x2cce1a58345002e) (w 0x2d3606080bf0c15 0xc323ecc2570fb1 0xf9c25b430d8bda 0xc9425e43e78ab2)) (q (w 0xdcc1b784a096eb 0xbe45a94373879e 0xcac3f142f996aa 0x1ce42ec8af096a7) (w 0x1ce647688928bb3 0xfca476c1e710b9 0x1fba578c0df0666 0x1fba199c0df0666))) (q (q (w 0x38452785d50bb6 0x2a6e2268a9a949f 0x165c205875913a5 0x2d5620a83fc8eb3) (w 0x2a425bdc0c10c01 0xda42804a91831a 0x245c1c2887a96fb 0xfe4425833c90f7)) (q (w 0x132c26782a90a62 0x3045488906922f 0x21ba483c257017e 0x158c581431d863a) (w 0x132402681b29607 0x19408e404d8996 0x10de21b847c8367 0x201e08d88070695)))) (q (q (q (w 0x174628782e50ba1 0x1b3a52bc56114ad 0x22cc3124b7f80ca 0xc3c0fb8ace8c4b) (w 0x17bc4b782e70f16 0x205c10481c883ef 0x75240bc16700d2 0x1cda459c02300ee)) (q (w 0x22622d5c5ab05e2 0x134a44cc3250a3a 0x134a4b7c48b16a2 0x164c1fd8b518af2) (w 0x2e0e1ca835c9703 0x11f25c2c581123d 0x11042f7840908b6 0x116622c89728883))) (q (q (w 0x1d0a21bc457086d 0x14942f147438ad6 0x940e84973889e 0x1d320e8c17d094e) (w 0xb5c09b474d85fe 0xb345b242d78b72 0x39e4f880e696cb 0x12ea4f8c42f06a9)) (q (w 0xd3c08d8033006a 0x15c42be83fa8067 0x12ee1df889e869f 0x129a1dcc3b90a81) (w 0x6c445d454189ae 0x3e43c248bb8f0a 0x7d418940f99176 0x3d417f8b5f158e)))))))) (q (q (q (q (q (q (q (w 0x22ee2a5814283eb 0x16745c3c0f5024d 0x22520fac0f903ea 0x1fc03c81b11336) (w 0x152c09181430106 0x7d407c859116be 0x167607a83e5048e 0x6bc3528229140d)) (q (w 0x2aa42ce489583ba 0x16760fa80f5112a 0x1d642d280b70ee5 0x3d42ce87051406) (w 0x16760fa810d0b22 0x1674383840d170d 0x92c50740f981f2 0x7d444a85f316be))) (q (q (w 0x1f1a07cc0f90e1a 0x3d407c41f58be6 0x1676125831281f3 0x21c41518041001d) (w 0x239417f812904d6 0x2a6c38347598b22 0x1d642068a030ee7 0x1c3407c870b021a)) (q (w 0xc3a07cc0f503ea 0xc1442d47598a96 0x1bb2182c2df061e 0x17c42cf46ed8056) (w 0x17c627087dc8b3f 0x2bba3e3c5071081 0xb0c22a47dd86ce 0x21061c487628587)))) (q (q (q (w 0x66e0cd832f0979 0x1fba472c22f1259 0x249628f898b124a 0xca425b85531501) (w 0x24a411d44b78a52 0xde21780369253 0x5b60b686a113b1 0x11f2350c4f10f85)) (q (w 0x11445b5437186e2 0x2fc219860707ae 0xab223ec69f0182 0x266e2cb810905fe) (w 0xfea577c1091149 0x209a5b5c58f080e 0x89429b4b87888e 0xc52112c4cf0992))) (q (q (w 0x2bf25c4c30f0eea 0x2bf614f82cd02d6 0x80c25481f9109d 0x213e0f9889c83f3) (w 0x25f23d6c51f0f59 0x15541f8445788ae 0x25f6292874e913b 0xa125c5c0bf0bfd)) (q (w 0x17262c485770b92 0x11d25c6c3270d0d 0x17c25c7c3b30862 0x2e462c885f18be6) (w 0x26525c9c2410a95 0x1ee4568499588be 0x13241d083fa8f73 0xe408d43fb8b26))))) (q (q (q (q (w 0x2fc5bd4ad180ae 0x164c19b883a96f7 0x207e02b881e9077 0x2a425cac48b0d7d) (w 0x2fc0608a918596 0xa6c3af87a516ca 0xd8418f4b9784ae 0x160c24585409733)) (q (w 0x2e6e17089908a83 0x2e760f481e704fd 0x28dc11787a90629 0x264a3d4c5ad09e2) (w 0x21345034a378816 0xffa5cfc3f9112a 0x12cc2ec49119222 0x2e8612281888bb3))) (q (q (w 0x249625e818b1249 0x2e8e51d84330b81 0x1e8a53ac39f14e9 0x5f425184a706ee) (w 0x18e11c80628f47 0x16925d2c2370a91 0x16962c6894b0aca 0x1a1a2c8c59111cd)) (q (w 0x77458c48e78726 0x217c121854a9633 0x2ea62f98ba78f9e 0x25525d5c3570449) (w 0x2e4c44349558b06 0x8bc3e7488790b6 0x2eb621687ba9727 0x90e12182db16b1)))) (q (q (q (w 0xb6e08485970809 0x2d6602f80570c01 0x11125d7c10902a1 0x190c5834bb186b6) (w 0x2cca5d9c29b0532 0x17b41214bb58cee 0x15f415084048487 0x2b2e56585e0976f)) (q (w 0xeac2ee838b0689 0xd419a4bb9889e 0x11ba1a2c345069a 0x1d3a5ddc44f0756) (w 0x1e3415785c1164a 0x74a592c5ad0e62 0x287a5d0c1d51742 0x270a5dec48b09b2))) (q (q (w 0xaa2053c41f014e 0x2efe2cb826b0206 0x2b120f6c1ed0939 0x261224ec6870cde) (w 0x152c09f466f82b2 0x23642a587f6930b 0x19c0ad47f78482 0x2f060e38795158b)) (q (w 0x203a5e1c2290a6d 0xc8a407c48b09b2 0x2e2a014c02906f2 0x3dc0944b8b8182) (w 0xe0e1c1887a978b 0x100243dc44d13a9 0x1e721cdc39b126a 0x1d7a49ac3d707b2)))))) (q (q (q (q (q (w 0x27563d980c1002a 0x2b0646c82fb1581 0x672162c2c50299 0x6761f983ed0ab2) (w 0x6bc42a82290559 0xaec14242ad8b2a 0x2d44554bc784c6 0x2d62c580b3178e)) (q (w 0x22aa5e3c1030679 0xaf4160873b0162 0x122c2ca80b50afe 0xa2205ac58b04c6) (w 0x60425182010196 0x98c24581af03c6 0xaa215ec0b50b16 0x165415e82630162))) (q (q (w 0x128c10082889793 0xab2100c58b0302 0x2f2410081e3178e 0xaf435f84cb073a) (w 0x122c2ca800d016a 0x271c453400d84c6 0x1afa05ac58b0306 0x122c2ca81b11096)) (q (w 0x2d4006800f04c6 0x22b2006c2630916 0x1efa05ac5950676 0x258c59d420187be) (w 0x12fc2ca8263177e 0xc8425442ad801a 0xb043bc85ba857b 0xb040588a4c8583)))) (q (q (q (w 0xcf41ad89190afe 0x122c4cf884b0552 0x3425f858b04c6 0x2af2006c2ad0b2a) (w 0x19d418f8001003a 0xab6328864d0c86 0x1ffc160c8a912dd 0x165439d880505a6)) (q (w 0x12a6006858b04c6 0x12fe2dd835b0a6d 0x162c56787ff0ff9 0x6c426982290d7f) (w 0xa94006848b0b2a 0x1cee13185950362 0x165445582210d7d 0x1ffc16e82c08443))) (q (q (w 0x2c400787db05a6 0x1654254873b0442 0x36006858b04c6 0x2b6a110c0cb1499) (w 0x2542160c58b0302 0x16ea169c37f06f2 0x1dd216ec84d03c2 0xabc591437984d2)) (q (w 0xb842f782ea86ff 0x2b844eb87c685d7 0x157457944a98a0e 0x11cc21789fe8e77) (w 0xa6a3dfc9fd08e2 0x11fa3e3c299160e 0x1f7430387bb0636 0x11fe29588510ca6))))) (q (q (q (q (w 0xfa412e8a310b61 0x238439c845108fe 0xfa6441832b0e62 0x1f7c39583d708fd) (w 0x220c1f482f30bb6 0xd944e043e98656 0x1d3a23fc7dd0f76 0x54a2d8c731042e)) (q (w 0x16045ad47398266 0x20162f48b848ffb 0xb5a3a6c1090e99 0xf7c22b42d785f6) (w 0xbf617e86be85f7 0x2eba1fdc33707f5 0x3d4561445785fe 0x212e2ca89168d7f))) (q (q (w 0x2c2a25dc1b70975 0x2b7c2af4883959e 0x263c0bd8a2a914f 0x2b2a455c48b0b16) (w 0x2b5c362835508a2 0x1e3c0f787a48d8b 0x16b45d148ad859a 0x1712470c64d0d36)) (q (w 0x70248bc5af0832 0x3444e549199262 0x258e07d800e9263 0x25be15882af0531) (w 0x223a4c7c0d10501 0x161c2f68507117e 0x152c03f81408a0f 0xc3a03fc3010e8e)))) (q (q (q (w 0x21820a0c2df0bea 0x1bfa1b8c45b06e2 0x2e0c5b549c18b2e 0xe1c1c2874e9397) (w 0x9a457b81e2870b 0x85c25e43878af6 0x2e641a444bd841e 0x1dd414049d78696)) (q (w 0x1dd60a083151092 0x1b5a4ffc33d0449 0x12d43ab4a2b82b2 0x212e0d4884a9463) (w 0x8a419e804b08c5 0x246426839d0122 0x1ed41ab80091669 0x2612526c48b044a))) (q (q (w 0xd5c1ad8535088a 0x2af62f9885e930b 0xcac226894714a9 0x1e261318788928f) (w 0xb7c2c285f50ee9 0xbe60d482f88eeb 0xd32561c44d0b61 0x25a266c319099a)) (q (w 0x160c5004097864e 0x2b5e1ab8bb09403 0x171256dc55b11f1 0xdfe2d687bb06fe) (w 0x8121c3c569070d 0xd942e04adf8052 0x2c6a570c43108de 0x8bc47d4af38bda))))))) (q (q (q (q (q (q (w 0x17b4173885e960f 0x5c00e81c890bf 0x2c2e27c8ba4802f 0x2c6e1dd8525134a) (w 0x28ec4d28abf0f1d 0x2c8e06e8b36957f 0x150c2a381eb1251 0x24660c689189253)) (q (w 0x293a3f3c3670fcd 0x6041404b378656 0x2cee18087470ffe 0x16d412e82f30571) (w 0x1cee39d890496b7 0x39a5b5c4d704bd 0x1f9c3b146e98dd2 0x1ccc4ab89a49707))) (q (q (w 0x9243a3873892af 0x3b4007473991b2 0x2e8e16f86f2970b 0xb842f4849f11a5) (w 0x12d43e5449f927a 0x1d7c08881c491a7 0xbcc06c80dd0956 0x2ebe0ca87af1086)) (q (w 0x22b43988ae11349 0x82c10c4bb18b5a 0xbd4108852b0332 0x82e4ea88da8333) (w 0x2e5a108c2cb121d 0x83c3cf421982ce 0x1e7e12b873f0536 0x2e12487c943001d)))) (q (q (q (w 0x5e44dbc9b715f6 0x86c3ac4b858502 0x5441d1814c8437 0x54612d8a42829b) (w 0x40e0858103001d 0x3d45af824b0615 0x14b43a7424b85fe 0x7bc13f43a3889e)) (q (w 0x263a296c2cd0f1e 0x20043c6417f82fe 0x27f447a47598e62 0x290e2188a649003) (w 0x1cc4410c64b1041 0x2e5e2f9853694cb 0x7745e3c5370099 0x80613782009793))) (q (q (w 0x22aa137c4a90b95 0x30453e44a989ae 0x122c4e7894a8b97 0x154429b48ab89ae) (w 0xc8c1ab836f172e 0x2d744d3802f03ba 0x9ba017c5830c06 0xe1c425426f8b06)) (q (w 0xc8e24584d70aea 0xe1e0d88793106d 0x28222bac0f90db5 0x91a301c27b017e) (w 0x14644d34247939a 0xe661cc83ce8a33 0x28044d48b9f048d 0xf3e26b848b0352))))) (q (q (q (q (w 0x28023c9c93b173d 0x2e4437b43238646 0xe1e1c3833c906f 0xf8c05c80b31309) (w 0x77c25f857f0b22 0x2e5c1ab835b0a32 0x1194006858d1152 0x17a4245894b079e)) (q (w 0x2ce2c184d712aa 0x6141ab800913fd 0x25442a087a103fa 0x135c24585830b1a) (w 0x133c15081228013 0x9428c81dd109a 0x160c2c68321005a 0x135c245894b001a))) (q (q (w 0xb61e789550bd2 0x1acc1ab88950a6d 0x1044004802d166a 0xf3c43a8465001a) (w 0x25542f4848b1296 0xb6059858309ae 0x133c11283a1176d 0xf3c059802d0f26)) (q (w 0x16344a5883710ea 0xb637b84d70916 0x14d452084451175 0x2ce014835706b6) (w 0x2cc5e183870449 0x2e4426b848b0b1a 0x2e64aa85f50bd2 0x1e1419e8ad70285)))) (q (q (q (w 0x132c264854b0362 0x2401480b910aa 0x122c2c686df0816 0x21d45c8800d09ae) (w 0x264aa85f50bd2 0x24086841110e9 0x1b2205cc9550bea 0x2cc11241df862e)) (q (w 0x122c2c681df0992 0x1bbc03485e91722 0x25542fa800909ae 0x2d7c1fc82248013) (w 0x15043d081fd06ae 0x17a405c800912a2 0x16345c8887512aa 0x2626b848b0b06))) (q (q (w 0x2ce2f38407086d 0x2601680090ded 0x1bdc0048323079d 0x1b0459084ca8013) (w 0x137c2c6856514ae 0xfe4123402d8352 0xa94151857b0d82 0x137c4e981a90b1a)) (q (w 0x6a42c689d08173 0x77e26f802d13ba 0x2ca20fdc1fb0135 0x7ec0f181890576) (w 0xfc03b800f0162 0x77c01181cf03aa 0x2f0c1d288810352 0x2134360857b1332)))))) (q (q (q (q (q (w 0x2401680b90452 0x47c17c403f89be 0x15ec4cc803f00ef 0x274c114884d0d82) (w 0xfe01680b909be 0x73c45981fb1105 0xe540d4807703be 0x274c1fc833d073e)) (q (w 0x1cd402584df005a 0x6a401f8777140e 0x5b2016c6f709be 0xf2c241403f8182) (w 0x2c62ba86f680ef 0x2e62c285f50609 0x221c0b6c8030d9d 0x2c438481670bea))) (q (q (w 0xb437580090dee 0x2c405c86f28163 0x7dc37b40b18dee 0x62648d8a188173) (w 0x1002058c0b10e19 0x2de151857d016e 0x2da0efc02d0dd5 0x4242c6859105fe)) (q (w 0x2de1f28a030dee 0xa8c0c587ed0e11 0x2dc47482ff0de6 0x2de37b81df0012) (w 0x1ffa0efc02b0de5 0x7de13186730606 0x2de37b8109016d 0x2a34256842f0559)))) (q (q (q (w 0x1a41c983bb0862 0x4340dd87230f62 0x1c5438683bb04e2 0x2b4a0fdc009016e) (w 0x59c3fa832d1716 0x1a4256811900d2 0x1c3405b81fb0e0a 0xbfc17181c2816f)) (q (w 0x2dc06b806916be 0x2de0fd81670dee 0x194c218842f11cd 0xeec2d6874b08de) (w 0x1bdc05b85748387 0x12205bc02d0dd6 0x16340fb828705fe 0x2dc37982630b0a))) (q (q (w 0x1c1c37b802d0012 0x1f0437940098162 0x240fa86f6805b 0x1262fa8b408013) (w 0x1634058c4db0f81 0x2e0058200816f 0x14dc3da835716c1 0x25d20fac48b109a)) (q (w 0x264a0fbc5810bce 0x11241c841fb8b0a 0x69411f81ce83fb 0x122c3d184a88403) (w 0xfca114c59b09be 0x2cd2072c0e5065a 0x254c3d180911756 0x137c2c685830916))))) (q (q (q (q (w 0x91e14f8a968123 0x10c44e485270a4a 0x16b41dd846f085e 0x24438484f1089a) (w 0x1bcc58685f30e1a 0x137c4bc87070e0a 0x24621387110db6 0x287c00787851479)) (q (w 0x102c51b87970aca 0x261c007428789be 0x1da439781a5047e 0x161406782df1656) (w 0x1b6c26f82870122 0xa1e2ff87e48123 0xa862dc826d12c9 0x213410f84c71631))) (q (q (w 0x8bc51342ad844a 0x25e436d42bb8f9e 0x239418a42f98e0e 0x21b2181c8c70592) (w 0xb34165830f135e 0xc0c46385270592 0x1bcc37586a10632 0x163420685a30b0a)) (q (w 0x26f438243038bea 0x1b6c26b87090606 0x136c38687070122 0x1d4c38342f985f2) (w 0x163417c87110db6 0xc0e528849685f3 0x70a182c96307fd 0xb3454841c3889a)))) (q (q (q (w 0xffa191c2790643 0x1bca078c30501e2 0x1b1c37943059056 0x49c16480bd05be) (w 0x102c00480f70616 0x21c430b80f0870f 0x3c620582f101ee 0x1c3411783bb0e59)) (q (w 0x102c49180f1070e 0x3dc48440f185f2 0x21d40788708870f 0x222c48740f18816) (w 0x1e1c06782df13e6 0xe464028710819f 0x2aa410e40f181e2 0x17a44cb82e70e1a))) (q (q (w 0xbe450187110b02 0x87449e8710843b 0x3c4382421d8b1a 0xe565d4870c81e3) (w 0x3c404889e50f61 0xf2e17c83950776 0x231c16682cb0385 0x87404882f90dd6)) (q (w 0xf2c379839501e2 0xbe407888ab0e12 0x7d2048c6db043a 0x24146858d0a6a) (w 0x72c2a040f189ae 0x72e4bb86f28387 0x55a0fac8f708e5 0x8ac04d421d8262)))))))))) (q (q (q (q (q (q (w 0x1c4a04dc21f0a6e 0xac37542f98dda 0x784026439587ca 0xd644b282dd0b76) (w 0x122c0078b3504ce 0x241468585149a 0xe54383404d8b1a 0x17d443a81fb0122)) (q (w 0xb762c2858d0b46 0xbc43f0895d0d9d 0x113416f87311092 0xbe407086eb0e0e) (w 0x168c2fa82dd0e22 0x242c6849f10ea 0x1bcc0fd85850122 0xb761c782c283f7))) (q (q (w 0x1bcc2c680b103f5 0x135c24581c28163 0x7ee46a85e08387 0xa0217cc3b706a9) (w 0x271c0e184a31322 0xfd419d804d0306 0x2f43ba404d949a 0x2f44f1435993c6)) (q (w 0x25541ac86ea872b 0x1bcc2c285f50f8a 0xd6600480910e0e 0xf2e11b816311f5) (w 0x1c1c41c83590e09 0x13420843598de6 0x434004828d0b1a 0x119405885850122)))) (q (q (q (w 0x135c24580b706b2 0xac37989550bd2 0x1bcc1ac8091036e 0x57c24c402b8dd6) (w 0x3c50f84851136 0x13c416f87690e5e 0x13638687090e22 0x1d1c18588890c3d)) (q (w 0x1044114804c85bf 0x11940588091021a 0x109c26f80b706b2 0xac37985850f8a) (w 0x2c4048810d14d2 0x28ea015c35908ca 0x2c576404d8a4a 0x9c40dd87048017))) (q (q (w 0x2c60158091021a 0xfe41fb821d001d 0x2f0c112822b03a2 0x1fc40f189a1043e) (w 0x16042c6880f177a 0x2c413784d70916 0x2e005835c816f 0x2c2888bc9134d)) (q (w 0x24146858d016e 0x2c42c0802b04e2 0x2e13784d70916 0x24146858d178d) (w 0x2de0f084d70916 0x8941fb843b0855 0x16042c683df057e 0x2c2dc84d70916))))) (q (q (q (q (w 0xa820e8c0b104de 0x70c0be800f07c2 0x2dc5de81d106ba 0x9bc05885810016) (w 0x132421380f08017 0x24408684070faa 0x9bc26b848b0b1a 0x2c4005802b04e2)) (q (w 0x145c21687c88017 0x1c3408e80bd05ce 0x21fc36740b780d2 0x2c04880b702b2) (w 0x17a405884070e0e 0x2e4cb84270dd6 0x1baa058c1590239 0x3c600585811326))) (q (q (w 0x1ff404885e9016d 0x2de078848d0016 0x2e0439c83990cb9 0xcdc230808d1222) (w 0x2852078c43b0886 0x62c0788517017a 0x17a417386eb0fda 0x2dc0ac86cf1326)) (q (w 0x12342c0800904ae 0x9c40dd870508ca 0x1ff4048810d0056 0x10f424140b78016) (w 0x59c0b68459078a 0x7dc2f384df0dd6 0x1c1438687070166 0x43401582710376)))) (q (q (q (w 0x2dc00587fd0122 0x1c242f4897a8167 0xa6a005c00b0166 0xab2059c2570646) (w 0x2de2b2856707f6 0x26a078c00b0e21 0x2fc50a41bb86e6 0x1bac46387ed0642)) (q (w 0x244004802b04ae 0x74605e8b788387 0x70a0fbc9230e19 0x24401584f1007e) (w 0xfe078870903ee 0x264c49180b70b49 0x9c42c6803f09be 0x2be40a9403f8056))) (q (q (w 0xbc457c8156816f 0x62c14d87af01ae 0xe841d28535099e 0x9c408682ad0faa) (w 0x2da0a9c46504ae 0x228406b829905e2 0x95c1d083a50a6a 0x55e58e8200816f)) (q (w 0x2dc5cb821f03ba 0x16340a984c10986 0xac13880910012 0x55a05bc4df007e) (w 0x55e0ee81a5047e 0x2e8402887f30e19 0x24c0aa41c384e2 0x70c011824d060e)))))) (q (q (w 0xc941fc83f70676 0x8e138815707a6 0x8428a837b0405 0x5d404181d7040a) (w 0xbc408081fa8043 0x914010830b001e 0x13140d5854b05be 0x9c40ab85ad0046)) (w 0x862bc857b0ae6 0x75c00f854b0409 0x1f82ea 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(4,16711999542),(5,16980582631),(6,127008962437301),(9,26391030702085),(11,37936372719621),(15,71335183439242526079656069),(16,12907266107561187870181955213012011492228444959317182068301877),(20,1613965),(21,16711999540),(22,1121531563320606772),(23,5050911797983228025296161453965477),(25,3800484196624749502471),(27,68726725288027),(31,9187519005580102131809),(35,117661570228367),(36,1121523315909525673),(38,37783101327077308130345006),(39,7305658333200229924999),(41,62127104729095),(42,391835709247488007),(46,238713322386694149),(49,508929300431577105),(59,9445746396616225038481),(61,37782953708079925550268453),(63,120959098110097),(67,247720521641435143),(72,16711999512),(75,53332153065480),(76,792713258406576263),(77,8855513630054561226892),(82,22542538678277),(83,3505268729207736336405),(84,155037179535383),(88,436862909092601864),(89,309501634506904309066553769988),(90,8560329705974398378119),(91,5213195834822411179333199670354017),(92,16980385846),(98,67076719501344),(99,122060555886739),(103,118761685688473),(114,51682885427207),(115,3468379712220525805572),(116,3172948079714691497988),(120,16711999612),(124,16711606425),(129,118209782145156),(130,104465886920839),(146,8117540273316076634245),(151,30830818381368988665061396),(155,9224227824150620029075),(157,12148088980),(158,999920073891299476),(160,136904298709173),(163,33853944789827131569438764),(165,33854018585804027250196524),(166,113812205420694),(168,549493036447866899),(169,22473264088734951116254759634271361993483615641625),(171,8560329707071561130153),(180,55531914207237),(182,648580471500079129),(184,88255274414892394825711620),(191,846776247359053957),(196,3726674699586888122404),(204,56628540227631),(205,60480052191239),(206,88859848194340626935234600),(208,27204041017110589860069415),(217,17593863929873),(220,508966138433806377),(221,40546322241550275450044005006661787788),(222,6308716599),(229,1121499673254854708),(230,30831076779902308186267652),(232,990895281846403093),(237,220455974060076),(239,8412152194057900466201),(246,486444289657118765),(250,37480279495282555114586144),(252,73752924623212613851259028),(254,53332421566486),(255,999917878961578119),(261,14646962521644095184919),(264,68725651234869),(266,9445872508951536042172),(268,37782658352987170354176022),(269,140750240538774),(271,131957436039345),(272,12147925126),(273,7382458423),(274,74357793388417197140459718),(275,7382720599),(278,17181351952),(289,139104396026033),(291,2535603291982183741980529763196974),(293,1085494516407263385),(303,8560329635047307403289),(304,12148048020),(320,103366241058964),(323,30830781591473526803578884),(325,140754468380820),(328,8560329629548071542809),(334,1764713253186938012756388855562244),(335,563017031214342189),(337,104465886920854),(341,12148121733),(347,309515537338333352333466976260),(349,1152977033501155336),(350,73753182891143743805882501),(352,9335083949869669720237),(353,3542202753600629358668),(354,7600914334117092573328),(355,1022421581635739802),(359,274751466596843564),(361,1121523316177870989),(362,2097297),(363,139100771729555),(365,999917328870719671),(366,4095609582160590848076),(367,1126003272882421929),(373,16980385973),(375,463926291520200745),(380,1837518131426869265),(381,9076811514592278274183),(382,125906900672693),(385,267425577478554614063455223854),(386,12752126004),(390,1139544862318043305),(398,563012082606571525),(400,309503447969474753250602401796),(409,495452589698260999),(412,999917878962151559),(418,12027736550504988786756),(423,999917878962077875),(426,224306412503116),(433,51132458631176),(438,972895723387936791),(440,1153045214162247885),(441,604187283280763150677002821838),(444,860288146155643045),(446,70126220356796744439488534),(447,563000535184474158),(449,56630687965263),(450,8389271631),(451,972895730905170073),(454,4058707082415199346758),(456,136903627317372),(457,7584014415),(458,671084176925335577),(459,1153045214430691535),(461,74357424381469331744276617),(465,68725986943023),(471,1837530776884428881),(472,234199826416320516),(476,508967237811183693),(480,33853465129440271045066768),(481,1153054010859307224),(482,123709689569425),(485,508962286250303513),(486,1085480221950484616),(488,131956429430928),(489,1071984270166769830),(494,1751949738842415122),(499,495452590235639891),(500,4612185974616713781292),(510,999917878962077846),(513,130300450308196),(526,441403896880578610),(529,167681563672652),(530,508963389520142377),(532,26391030841351),(540,15101305038),(541,16980353230),(544,139103322169497),(555,122060220588186),(558,1139537711398125655),(561,8265105224756295286926),(571,9482639883112631419022),(574,1002760449472315026431040233493),(575,8389238854),(580,213861857525859),(584,108312969494662),(589,463918594066292761),(590,37782400256209871622873142),(594,1062977070777794724),(597,17531453764973553806098438),(603,6913007695),(605,74962403908204791326908433),(606,56629546967087),(614,68726255362056),(616,454893802491289620),(637,14610330262619115962409),(642,37480722248671019093557292),(643,9335137994714465665188),(646,16980517069),(653,9445868005352110063785),(656,62129319985231),(657,508963388110798895),(662,68723033874452),(671,6510305342),(677,1548462),(678,53331481591816),(679,999899734268543126),(695,968389931113570457),(718,140753663148205),(719,9187577559523090243800),(723,9003056068993060470893),(724,140754200363224),(725,138001528004711),(728,8389378095),(731,6107619350),(735,53330877554705),(739,563000534513369133),(740,1157564209300938900),(741,27203708975707365537128454),(742,81915294171144),(743,1153060608063275196),(744,1153060609002799277),(746,56631157776406),(747,122105677245192745599516722),(748,272377941987889445389669294102),(754,108097937136992260),(757,16175079607),(760,136905708413157),(765,213856219611140),(766,463901000940683289),(767,216055242866692),(768,218254266122244),(769,247606143699950350403966803974),(770,213858904293420),(771,222652312633348),(772,283760315320401964),(773,224851335888900),(774,1153054008510218385),(775,436899195325308951),(776,16443154556),(777,4132530091355816509444),(780,16175079605),(781,7382483003),(782,3186967),(783,12483698857),(784,3252503),(785,3173083187703512612868),(786,8855085735856245645329),(787,999917878961684551),(788,32989308690452),(790,3350811),(794,3318049),(795,3350817),(797,3219749),(798,30225285519868054475153412),(799,2662693),(800,16949604191293171962596845208933040134),(802,3252519),(804,3350823),(805,216057927548972),(806,213861052039244),(807,217707194990636),(808,216060075294796),(809,222105241501740),(810,224854020571180),(816,3350833),(817,220458121805900),(820,3350845),(823,53327991848977),(824,3350847),(825,1121499673590669445),(827,3252549),(828,3318085),(830,3187015),(832,3252551),(833,3318087),(835,222657145061452),(836,1787978535861379090),(837,217709342736460),(838,1801489334743490578),(839,218259904036963),(840,224307217989731),(841,33851952311759398404145168),(842,216060880781411),(843,222108194734179),(844,9445872508951535780027),(846,222657614962764),(847,3318109),(849,3318111),(850,1040435979809554582),(851,217709812637772),(852,3285359),(853,62127776047141),(854,18135842856281024290144260),(855,18135842856281025699545094),(860,454896551404675113),(863,1040434880297771153),(866,15053047623386191741004),(867,32989040254996),(869,1787976885586771972),(870,140754468896988),(874,131951059804241),(884,28412966742138079974432772),(890,8523220012051395698710),(917,56631157776466),(918,563012082606932016),(920,8389378110),(921,6308913214),(923,67077793439806),(924,122057670140046),(925,47832447131655),(926,423386197889835033),(927,34088551882774),(928,99516071190662),(929,1130522268155822230),(930,10268893316),(931,1564844),(932,60480052568134),(934,14429905074),(935,8389509214),(936,463926290647785513),(938,1108009217821393049),(939,60479448473622),(940,96765412622428),(941,8389509182),(942,135802303979668),(943,30240126828564),(944,30240126607365),(945,3320765255823988736044),(946,136905574064343),(947,1153058410180837559),(949,55528894136325),(950,238717171549937702),(951,10268876852),(952,824241202765029470),(953,123152886456407),(956,139100503318676),(957,62129655570512),(958,563012082741321808),(959,16174760113),(960,116010759012502),(961,6308741171),(962,10268876934),(964,968374537346662550),(965,17181941936),(966,8389361724),(967,8389492796),(968,936845491127328910),(970,26391030841369),(971,118758598451333),(972,53332153090118),(973,33854018585810625662386222),(974,279801652587444636142385905670),(975,255033179546553311831286497284),(977,623995533130310267332199784581),(978,32989040255012),(979,563012082606768164),(980,1152990231667728485),(981,16980336855),(982,62129319985239),(983,34088551882790),(985,238708374114467845),(987,454892702644117542),(988,1107986125325435030),(989,8389492828),(990,62128917299292),(991,37782510954677715259981856),(993,486444289657053225),(994,1153058410180960425),(995,88859811125191751070040070),(996,62128917282848),(997,436896997308817433),(998,43985163067417),(999,2097328),(1000,17181294764),(1001,17181294761),(1002,8523404687681248616600),(1003,53332622385169),(1004,2213857015963320467462),(1005,1098981675319574661),(1006,6241755206),(1007,51682885427219),(1008,436871705521209361),(1009,38487470710809),(1011,68727664648261),(1012,62129655119889),(1013,1098981675453816996),(1014,454892702174330905),(1015,495452589698629654),(1017,62128917102600),(1018,508960088904769561),(1019,120958158512268),(1020,104466222489745),(1021,67076719501374),(1024,37480279499793302372859936),(1027,609133602644441458769033109512),(1028,32439150084116),(1029,8707709976289488437393),(1030,990895282383364229),(1032,12617965744),(1033,22542136057876),(1034,12751183921),(1035,454892702577008665),(1036,391858252256043033),(1037,563017031214735452),(1038,68727060865116),(1039,30238717452295),(1040,283758665985802284),(1041,16624648665753843553943556),(1042,30240126844950),(1043,62128917299232),(1044,139104395698353),(1046,22542136057878),(1047,945856537129287827),(1048,454896551270432809),(1049,67077793439838),(1050,84122572750871),(1052,136904298913973),(1053,8523409190731657134287),(1054,9076811514592278274246),(1055,743162665241452636),(1056,28715308972093318854197292),(1057,463901001746030614),(1058,508963388580618281),(1059,91816603738213),(1063,9003042556542897758381),(1064,4095641104608263618604),(1065,56631157776422),(1067,495452588557656105),(1068,62129320009815),(1069,17181368496),(1070,62129655570480),(1071,2072817),(1072,1153045214162247888),(1073,9445818456959042117839),(1074,1153045214363582679),(1075,103366240944275),(1076,74357461319966529617059902),(1077,8523251546599468048471),(1079,563012082606833700),(1080,118757524684933),(1081,1121531562515169449),(1083,139100368961689),(1084,62126970511368),(1085,53332153065504),(1086,16980517047),(1090,139104932995301),(1091,17181368465),(1093,103366240837765),(1094,515036255277526834930227658884),(1095,9445872513900143747260),(1096,16108011631),(1097,56630687973398),(1098,1044962119425319062),(1099,68727060881502),(1100,5030646720749089049756153724919879),(1101,124807187701924),(1102,67625804152854),(1103,5030641768988784073043443722821649),(1105,1040432131183132807),(1106,999899734134145169),(1107,302088200883787143912926838834),(1110,68723168157741),(1111,122058073038998),(1112,463926292795285545),(1114,1139537714687156393),(1115,17181311148),(1116,9076838540037124833391),(1118,132506252124329),(1119,9261364533069014925476),(1120,125355601207437),(1121,8523220012055220961367),(1122,55531847393350),(1123,4612194980714644938793),(1124,563012082741321825),(1125,860283745827127432),(1126,68726255534157),(1127,8412706192895818137748),(1128,62128917086216),(1129,33551491960482140067782681),(1131,31131979875570177766735876),(1132,12483698833),(1133,1787959290313760772),(1134,14429888659),(1135,2089231806845254059076751080964100),(1136,309519165517929411003717992494),(1137,34088551653395),(1140,14429905077),(1141,4501460462632102674469),(1142,508966138433347621),(1143,999903580948406407),(1144,108099036849946628),(1145,1026918033095172228),(1146,558497487125069900),(1148,463924642386993193),(1149,26391030824985),(1150,14967038156),(1151,4169419068205819101221),(1152,8388993063),(1153,3691388975),(1154,391843407506776071),(1155,982941922646356913473246666773),(1157,68727060865084),(1158,138553766846524),(1160,1040453574210543748),(1161,8187682863),(1162,6308634671),(1163,68725852823612),(1164,247725470450524196),(1166,1819488887765319724),(1167,1153058410180829337),(1168,56631425687559),(1170,55312968442354950076031046),(1171,8191282194922742087814),(1172,34156213048129349400985616),(1173,4132331908230449299472),(1174,563012083211083824),(1175,139103321890964),(1176,972877036656992389),(1177,59380540940324),(1178,279800746077583395805943111686),(1179,2662705),(1180,54429986775062),(1182,139104933036248),(1183,11732678730510846312494),(1184,9187514495383337353363),(1185,118757524668551),(1186,76473782561661418051346605),(1187,100612226949207),(1188,824227458198544471),(1189,9187550532977523703905),(1190,56631157776439),(1191,30240126918697),(1193,1121527164602982497),(1195,34155622797368732877774892),(1196,123616465476733266517180420),(1197,28413077566733106960080900),(1198,104466222629009),(1199,62126970576913),(1200,1139537711398584407),(1203,68726054076466),(1204,1121520017173348568),(1205,114903663280136),(1206,1044961020249284777),(1207,33539064520726),(1208,76473782561666368001384636),(1209,62128917176382),(1212,136904768757913),(1213,1153058409308528856),(1214,68727060807759),(1215,139104932790487),(1216,9076838537839242788999),(1217,972870438513459335),(1220,12617908396),(1221,68727060881470),(1222,138554573168781),(1223,846776246755074181),(1225,1121530463137759401),(1226,1108005919353659542),(1229,118209782366374),(1230,423386197419933718),(1231,1040435979809603750),(1233,1837528577726980174),(1234,3320765255824324354092),(1237,563017031214538822),(1238,139104396083420),(1239,3505273228957730586668),(1240,2535603286540910613948541442342918),(1241,563017029805056045),(1242,571993285661066193087746924678),(1243,74961665921315269969608836),(1244,140754468831459),(1245,16980541665),(1246,127008694263961),(1247,436871705521192977),(1248,1112515566226948150),(1249,3320801288470640820242),(1250,12752224305),(1251,9003056068993060470933),(1252,68726859505751),(1253,616562149832808971448243331276),(1258,247727118711201797),(1259,1459221259547115524),(1260,454892702778163205),(1261,463893304023654407),(1263,2515169837068721618490681435766790),(1264,2292159899516661791140634542882820),(1265,391843406902665236),(1267,56630687506451),(1268,360325355799781397),(1269,73753182891143741054197893),(1270,252556090025577527100190015492),(1271,62129185644621),(1272,15053106167432971141196),(1274,423386197419933721),(1275,53332421533776),(1276,62127776063527),(1277,1801492083522560018),(1278,53332622811168),(1281,136903760986136),(1282,30829305680793252013326340),(1285,62129789739056),(1286,60479649800254),(1287,17181311150),(1288,495452587550883862),(1289,56628540252207),(1290,454892702778335252),(1291,9445746396616157954201),(1292,432396697558696012),(1293,67077793480783),(1294,5839142991),(1296,13503521126143398363185),(1297,9076870067985173766183),(1298,391847256133115929),(1299,454892702644117512),(1300,68725987008574),(1301,9297807599672186118169),(1302,16980025491),(1303,9076766458802244731033),(1304,3800452665382661316630),(1305,463904850171043881),(1306,62129319977008),(1308,463901001410486280),(1309,37783101318059662709833774),(1311,12282282137),(1312,13691822229),(1313,37783027504065619404734508),(1314,824220861128753239),(1315,7896134314484615553175),(1316,999908531435126919),(1317,51681207705638),(1318,41875671944174631588166372946427166888),(1319,463918595073040409),(1321,118207768854664),(1322,56631157776446),(1324,31131795439656287464644612),(1325,968378385771577497),(1326,4501446958981254275122),(1327,486445391383273513),(1328,4612194981816908029993),(1329,62129789829217),(1330,4612109388681822191660),(1331,62128917282903),(1333,463922444504588329),(1334,60480052510807),(1335,14966300782),(1336,8707908163812231250052),(1337,972861642219069575),(1338,15436669071),(1339,860235361274994713),(1340,2089231806845364757556692634509333),(1341,563003286044237904),(1343,68723436593188),(1344,67077122302031),(1345,310776963134562310),(1346,3689691126247949647876),(1347,6912958551),(1348,33853944789819433645621292),(1349,222657547345936),(1350,43985028849689),(1351,283753167957860360),(1353,68726725271643),(1354,68726724976693),(1356,1153060609002553489),(1357,62129319977047),(1358,27203708975711765798461486),(1359,62129789599789),(1360,508963389050380329),(1361,30829748429675369062522886),(1362,563017031214809165),(1363,62125561405457),(1365,67627347927078),(1366,62129319952422),(1367,558479892791279660),(1368,1787976884513071108),(1369,56631426015279),(1370,508950742452011053),(1371,74357129229057799958372487),(1372,105014568083509),(1373,8389255239),(1374,16712081596),(1375,20771479569277911618675017130491437102),(1376,97316846575758),(1377,68725987008559),(1378,1297059234885861385),(1379,17181409463),(1380,1026941673467609241),(1381,13503566162689428013134),(1382,441397847553171506),(1383,12819292332),(1384,21442624430087),(1386,62129655373895),(1388,490917101146767368),(1389,463909248217538601),(1390,6308732987),(1391,8707750515283405938852),(1392,563017030140936269),(1393,1783487578738401321),(1394,139104396026076),(1395,123314603001751481291939888),(1396,37480722248671019093499948),(1397,508967235126427693),(1399,999917327058567313),(1400,463922444504342535),(1401,1139543209628106938),(1402,13503521121195059208270),(1403,9003096601389706879145),(1405,92919001415815),(1406,563012082606710829),(1407,1139531663681945745),(1408,1031427681043259561),(1409,134702926627003),(1410,122060489080982),(1411,97309530816537),(1412,238718270792957957),(1413,563012081197359145),(1415,17181941929),(1416,16980385961),(1417,67077793103919),(1418,490925348289396781),(1419,67077793480751),(1421,2535581008456607866957544997445673),(1423,74357793388417197140197542),(1425,30238247649287),(1426,68725785722932),(1427,139104798285977),(1430,17181311141),(1431,158880638222340),(1432,279805279438555332391464910852),(1433,1459221260218761286),(1434,623995533130310267332200071300),(1435,56630687752217),(1436,1044962114592628775),(1437,125906900656276),(1438,91812912316438),(1439,12752126126),(1441,1153058410315161769),(1442,558479892791279653),(1443,558480992504234021),(1444,53331011706888),(1445,17181409452),(1446,1842001386330562566),(1447,53330877685777),(1448,9076870067984168173734),(1449,463918594938707993),(1450,74961665957369358775943318),(1451,140749770711193),(1452,218254735982601),(1453,32989308706842),(1455,127005875339414),(1457,508960088904769543),(1458,562979093835259945),(1459,124807321936022),(1460,29139474219027),(1461,75264155698150366759018521),(1462,727939572700690847966047551493),(1463,999912929481638033),(1464,609139043400997663483308130470),(1465,4169419075903608242180),(1466,109408789782566),(1467,1747451636101980164),(1468,990895282047819910),(1469,1787958190802116614),(1470,13429734148748914237484),(1471,9663881225),(1473,309521885379608566890307633196),(1474,614085967227500275378527871124),(1475,122603130593312),(1476,140750106345637),(1477,1769943792292634630),(1478,1824007332947394631),(1479,68725986926624),(1481,2097201),(1482,8560329707622524969126),(1484,1459221260285812740),(1485,1080994216388567221),(1486,29140346839060),(1489,1548340),(1490,508966136889843753),(1491,2097393),(1492,2040049),(1494,14832083052),(1495,463901001746030617),(1496,37782510954695309593600053),(1497,118478493705750165850341382),(1498,1787984033016807494),(1499,74357129229051205103542439),(1500,67076719501380),(1501,6510313551),(1502,1040457422433755271),(1503,118209782268051),(1504,1297063083713544225),(1506,118761685459080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690513,get4 s2690513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c00f8747167d 0x15e423084050202 0x5141d3401f8356 0x187c18483d1058e) (w 0x7c202824d060e 0x1f5428a83d308c2 0x252c2bc802106ae 0x1194086858d016e)) (q (w 0x9c426f8157007e 0x2c04880f10056 0x15940a9894a803f 0x242c6801f0f8a) (w 0x137c01f802b0122 0x17cc1278a0e803f 0x9c426f8157003e 0x241c50a401f8056))) (q (q (w 0xf2c165894f0c9e 0x1bac3868021918e 0x2412b8ba90e12 0x3c400f80910056) (w 0x9c401784a2803f 0x135c24585830056 0x152c3a3860c8047 0xbe2f985330a16)) (q (w 0x29344c683370375 0x24146858d005e 0x135c24585830016 0x150c386402f8046) (w 0xbc36783bd0be2 0x11942c6802309de 0x7c0db89530a3a 0x26c1fb89268047)))) (q (q (q (w 0x4040988373044a 0x3c59a835705a6 0x1bac5de89930f46 0x160c232800b0b1a) (w 0x7c4a984d70916 0x2d0c375402f8046 0x1634011802f0be6 0x17d44bd401f803e)) (q (w 0x5b2011c707080e 0x2441ae843900ee 0x12437585f510ca 0xe5a017c70d080e) (w 0x1c34278802f175a 0x1bac0b385f50b3e 0xbe01584070092 0x159c41d837106b9))) (q (q (w 0x101c4328709005e 0x1c4401187070bea 0x7e382801f0016 0x2eca011c0e11059) (w 0x46c08b80571716 0x8c017c0e104ae 0x24048801f095a 0x241c4f140238056)) (q (w 0x38414d818d0c9e 0xbcc512403f84ae 0x1de3268b768093 0x95c5b28049007d) (w 0xac00f80910012 0x7c5b580088093 0xbc43fc40838122 0x137c0ab8a290a96))))) (q (q (q (q (w 0x56404186f10da6 0x7c011802b04e2 0x1f4a011c0490122 0xac13881570bea) (w 0x124378871d09be 0x17d420840238046 0x4342c68b431326 0x160c048801f07ca)) (q (w 0x8e02480230dd6 0x16340ab8b3d163d 0x384015825704e2 0x24400f85390012) (w 0x1263758023091a 0xb7c1228a770615 0xac004890b0592 0x15ec2b98091003e))) (q (q (w 0x7e01186eb0092 0x8400f84df0dd5 0x2404882570046 0x2600587110056) (w 0x2e1668b150b85 0x7e12b8b65007d 0x2d9436389070c9d 0x24386402184ae)) (q (w 0x116c38a40099752 0xae2c7883c8047 0x1bca01fc0f7024d 0x30408c40498fb6) (w 0x20a4187408380be 0x286440e40918626 0xf9c2ec8a108127 0x38428f8833149e)))) (q (q (q (w 0x114c17a88e08137 0x1d3c3ad8223154a 0x151a05bc5ad044e 0x1bca078c527122a) (w 0x1574005410184ce 0x51633986f28017 0x151a0a9c563117d 0x180a0abc5271226)) (q (w 0xa7c16582591216 0xbac22e416d8b5a 0x5a438441758e0e 0x12b429c84d50c26) (w 0x5c11b895682d3 0x180403088d10636 0xf4c0b4870d09f6 0xc941c5851d0316))) (q (q (w 0x7f43ab899d0ab2 0x1f7c07283ef07e6 0x1d8a072c44d037a 0x8cc11b81c50c1e) (w 0x234418d8017003a 0xe4c22681bd00c2 0x14fc14a8bc0802f 0x2ac431984fb15c6)) (q (w 0x6f41c98827002e 0x17b40484017889a 0x5d407280170e1a 0x63450e814a8123) (w 0x6f45258733002e 0x12b422680e5141a 0x2443a381e505e2 0x260c3c2401782ea)))))) (q (q (q (q (q (w 0x25843cb89b70e8a 0xf942cc8465081e 0x24600b86eb02ea 0x2e143a289830e81) (w 0x27bc47a40e59262 0x1b6c07083ef03fa 0x1c341c98a6701ca 0xb8445a830d0e12)) (q (w 0x103c22680910c22 0x5c375817508ca 0x5e2de83e50b32 0x2172048c5ed0ba1) (w 0x52403f40e583de 0x1fe3a382490f22 0xac429d8a5d1665 0x1a5c2e285c10cee))) (q (q (w 0x24c3438a190d16 0x147c1c98451135e 0x15220bac5ad0a4e 0x16b412383b5138a) (w 0x28ec164873105e2 0x6ee1c98add07ae 0x23820e1c4d912d9 0x18220f2c5271636)) (q (w 0x1bac0f283b5174a 0x1bcc00686f70386 0x28ec18187090376 0x22441c9855907ae) (w 0xb2439885270a72 0xeec585400d95ba 0xd320ddc76311c2 0x5d20e1c7e7076a)))) (q (q (q (w 0xe4c29381bb03b2 0xfc20bac451089a 0x12f449a88a70156 0x24b41a083430c02) (w 0x2c4c0ab84fb154a 0xe4c2d685271226 0x542055c06100b2 0xb3c32a87c30d22)) (q (w 0x2a941da851f174a 0x13ec0dd86010fce 0x16b40558a3b0f1e 0x2ae03080590726) (w 0x76c558866d05ed 0xfbc1a08b0b0c9e 0x11441f687310b62 0x2ae03080ab07ae))) (q (q (w 0x1bca0ddc2e90de5 0xa0c379417382e6 0x7ee15586f283ef 0x1bca100c2850de5) (w 0xa0437942038512 0x35613880d4840b 0x1bca069c0d30de5 0x32437940cb8196)) (q (w 0x34606886f28193 0x1bca10ec5850de5 0x162c37942258b12 0x5e60bc86f2844f) (w 0x1bca114c2630de5 0xb64379422b84ca 0x5ee0bd86f284c7 0x1bca0c0c1810de5))))) (q (q (q (q (w 0x9c40c241838306 0x99617686f2830b 0x1bca133c7eb0de5 0x226c379426f9116) (w 0xa0e46e86f28503 0x1bca142c28b0de5 0x23a437942898ef2 0x8b611686f28517)) (q (w 0x1bca150c8cf0de5 0x98437942ab9592 0xab643386f284c3 0x1bca15fcb010de5) (w 0x22f437942c7925e 0xb663ae86f285a7 0x1bca09dc13b0de5 0x2c9c37942df90ee))) (q (q (w 0xba651686f285c3 0x2582176c6190de5 0x2e6c379427184e2 0xc2641c86f2860f) (w 0x1bca186c5c90de5 0xbac37942fd85fa 0x88611086f285d7 0x1bca160c2c10de5)) (q (w 0x1e2437941418282 0xc8e4c786f28637 0x1bca1a1cb850de5 0x5fc37943579676) (w 0x33e06786f282ff 0xd6638780090e15 0x1cc21b9c2390391 0xb762d685df05ba)))) (q (q (q (w 0xdee1c28abb0695 0x213a1cbc8db0231 0xb8c18582a70ad2 0xe66245859516be) (w 0x15940c588990949 0x57c27785470696 0xefc25d81c7062e 0x19c43c83730fd2)) (q (w 0x6dc29c85990472 0x71c511834a862f 0xc16117830486e7 0x2e9a1d2c16104fd) (w 0xbcc25543a78bee 0x15441b784a48797 0x304584436f8a12 0xabc4898a9c879f))) (q (q (w 0x1e3c50d85451526 0x16b4552874f0eb6 0x814216883e87a3 0xb243d343e38542) (w 0x97a1f1c4f107c6 0x1c1459b870b09ba 0x5a412f43e78dd6 0xfbc0ca85590e16)) (q (w 0x1c1422680e1133a 0xdf41f9425f87ce 0x15640b4437d933a 0xf0a0b4c3ef06fa) (w 0x1c2c0b484470bee 0x384086849b0826 0x97c38385990e0a 0xf0e2ed837c82d3))))))) (q (q (q (q (q (q (w 0xc0a1f3c0e10522 0x25bc22885db1272 0xc0c00683ee8607 0x1364384890d09e2) (w 0x16f4293852507ce 0x272405b400d81c2 0x6f41eb81e4816f 0x70c0ba873d07de)) (q (w 0x149407085ad00d2 0x2dc00686eb016e 0x1c142d6809b0e16 0x1f9c196896a801b) (w 0x2694551848116b2 0x2fc2fb829b0c9e 0x114412b812f115a 0xbd4179844708a6))) (q (q (w 0x1374148837d05a6 0x1bac2098b370e16 0x1c3412f81690e0e 0x1c1408680e1001a) (w 0xa5a006c5ad0b32 0x26e0ca832b15b6 0x5a638580170e09 0x26943ad417586b2)) (q (w 0x7040f5878e83cb 0x80a0f5c161059a 0x141c1ba85771482 0xb9c2f68215111e) (w 0x27f43454215844e 0x97e060810f0c02 0xbd438880b90e0d 0xa5e0b08ad88523)))) (q (q (q (w 0x140c16886690d6d 0xb4e1b585008537 0x262a181c0d71085 0x139c28d4375934a) (w 0x9943b7820086fb 0x84c10b87ae87cf 0xfd6119854707db 0x250a1fbc1010401)) (q (w 0xb4a1fcc00f081e 0x76453f8a9502ce 0xfee119852285a7 0x7321ffca2b0dcd) (w 0x3844fa87cb1462 0x12720e6c0c1089a 0x2b74557440195c2 0x10462268756881b))) (q (q (w 0x1942209c0bf0c01 0x38417b4427885e 0x1b141eb867107de 0xfb42ef43ef8f36) (w 0x1f40698142886f 0x1ac07d812281a7 0x10e633f834480d7 0x101c01582fb067d)) (q (w 0x27e4555402b8b1e 0x2aaa17dc51f02ae 0x2aba104c9130412 0x1244251433f855e) (w 0xd6c015443d8942 0x60c101402b8012 0x1ebc01c873e8407 0x10e6328843886b7))))) (q (q (q (q (w 0x1caa0f6c1f103d9 0x215c47c85590bb6 0xcac58886eb0136 0x1b6c220870502ea) (w 0x1bac03482ba8137 0x26e04d85ef1622 0x26c38485871375 0x5e4102409b85d6)) (q (w 0xaee17a843682eb 0x166444f8561062d 0xf045da42eb836e 0x114c1c643c18d16) (w 0x1a721c6c3850a52 0xafc375443788fe 0x36406e85fa857f 0xbd4456891c81b3))) (q (q (w 0xb160a682c481bb 0x1baa220c03b0c45 0x2e8c13741d783ae 0x1c1c204812b0887) (w 0xa12068c70501a2 0xb9c10044458bda 0xa0c0074449844a 0x1baa068c70501a2)) (q (w 0x1dbc4a1417b82f6 0x1c1406887070812 0x3c5d182ac81a3 0xab60678443023e) (w 0x10142b3857d0401 0x1d64164844705b2 0xd5c18542d98f1a 0xb642168ba30556)))) (q (q (q (w 0x48408f82ad0086 0x33e382822f019e 0x7240af876f04c1 0x33e3758051019e) (w 0x294a08fc1bb02fd 0x33e38280cf0ede 0x11841378ab700f1 0x15f421d80f714a6)) (q (w 0x1dbc1f382e10556 0x1c4417382250e0a 0x1444042417f819e 0x11bc21685d30286) (w 0x48c0218405088e 0x60436a800f01f6 0x1114186857d0306 0xf9c16f82e1050a))) (q (q (w 0xb9c112876f05d2 0x1c44068870502fe 0x4042244043819e 0x60c19140858192) (w 0xc2c46581e281a3 0x2364137811f004e 0xb7c035822b001e 0x1c14021876f07ce)) (q (w 0x1c4404282e7044a 0x1dbc09d4043819e 0x224450540438086 0x1bc007406b8e1a) (w 0x163c43940cf90e2 0x3241fb40fb8816 0x10c1f283f88193 0x10c1f283428277)))))) (q (q (q (q (q (w 0xbc4514870682ff 0x1c4411388f30616 0x10c09d80850192 0x4aa042c17f040a) (w 0xf94042826f081e 0x15dc10040858086 0x21cc37540c98ac6 0x187c08081368277)) (q (w 0x2bec3a38989001e 0x814064817302ea 0x52423d888c8193 0x3b405d8123024e) (w 0x11e415040bb801e 0xc5405d8943026f 0x2142b388f30616 0x80411388c10396))) (q (q (w 0x4aa05dc0c9040a 0x47c1378b4b026e 0x80404282270176 0x1c2205dc0c90396) (w 0x1c440af870d07c6 0x32610280c9058e 0x3cc04784771285 0x6041ab800f03c6)) (q (w 0x8ac5c4810101a2 0x23e06482050176 0x1c1c05dca9b06b1 0x2142cc870d0193) (w 0x212021c043011e 0x10c1768043157a 0x21644889c88087 0x10e3b78ba30085)))) (q (q (q (w 0x3a037c06f0dd5 0x244a0887114e6 0xf2450b408f8816 0x250406740d1887e) (w 0x102c00480f7178a 0x21c40ff8078819f 0xe6c5e24079978a 0x163c205800901ee)) (q (w 0xe4454d870481e7 0x26c383859906b2 0x40638880f90dee 0xabc0f883690535) (w 0x1ae45198a5f05de 0x22143848b0f0dd6 0x3e437b81010e1a 0x10c38885e906b2))) (q (q (w 0x16f41be41018b32 0x47e38685f30202 0x1c1448f856701e5 0x22c437540f38be6) (w 0x16641ac848d023e 0x1c3407980f90dee 0x4de2268a6a823f 0x1bac57b824f116d)) (q (w 0x15b44bc8707026e 0x1c242f884e10b06 0x1c342f980f3023e 0x3e437b859906b2) (w 0x1c144bc877281e7 0x16641ac80fb09ca 0x29bc03c40fb81e6 0x1c1450180f7011e))))) (q (q (q (q (w 0x17d4383851f1536 0x3ec0798101021a 0x1c1203cc59906b2 0x1bac03c891f108a) (w 0x16641ac858301f6 0x1e607980f90dee 0x1c2408087a901e5 0x23e2cc835900f2)) (q (w 0x2404280cf0e09 0x13c452f86eb0a72 0x1e4384804301e6 0x17d4383859906b2) (w 0x1baa03cc101011e 0xfac3ce408583a6 0x19d441283ad1732 0xa742fd832107ea))) (q (q (w 0x95c482816502ce 0x23e16583d707b2 0x6c0e18b8d0691 0x24642f2865300c2) (w 0x1f64165808f0ebe 0x24142aa83d907ae 0x1a1a047c25716ca 0xc9c1da855f0b5e)) (q (w 0xd241a6886f0d22 0x184052801b032a 0x206c5498188819f 0x16b42af869109e2) (w 0x1f7c1f888930712 0x195406786011562 0x246453f864f0ca6 0x95c5b289050ebe)))) (q (q (q (w 0x193c3478966819f 0x1f0a079c16704ae 0xabc30d40f989fa 0x4061c7814a81f7) (w 0x1dea08fc2911625 0x64478413789ee 0x2438b414986b6 0x4c4065813e82eb)) (q (w 0x54e0a985d28197 0xce20bfc26d05ad 0x15c45db418388c2 0x3fe07f882e8313) (w 0x1320ddc20d0411 0xcc41c6404d8a4e 0x74e0b2829c8397 0x1baa019c4870065))) (q (q (w 0x91437541ff89ce 0x5ce0b986ea8403 0x1baa104c23f0dd5 0x93c3754225849a) (w 0x8fe27286ea845f 0x1baa122c4e30dd5 0x1374375424d89b2 0x94612886ea849f)) (q (w 0x1baa03ac0750dd5 0x1c4375407380e6 0x1b603686ea80e3 0x1baa0bcc1790dd5) (w 0x69437541a38346 0x6ae0d586ea834b 0x1baa0d4c1a90dd5 0x5f4375417782ee)))))))) (q (q (q (q (q (q (q (w 0x69e0d386ea82fb 0x1baa0e7c1cf0dd5 0x6dc0da41d583aa 0x61e0db8186836b) (w 0x13b20c2c1b70309 0x6dc2754261836e 0x6de0db84e884db 0xbaa137c5390975)) (q (w 0xa5c3c742858a72 0x8bc0ea4291859a 0xa760d484ce8537 0xa72150c69d1595) (w 0xe415b429d8b2a 0x1fb440b8a2714fe 0xa8a155c06902ce 0x43c10c42ad8352))) (q (q (w 0x9543a6421989a2 0xc2c0d1854a856f 0xb1e08482ff0546 0xfba16bc52d1041) (w 0x1f2c57081bd0716 0x11345148ac31392 0x208c0e342d98b5a 0x3438842df8026)) (q (w 0x5e00b870a801b 0x2812170c09b0e0d 0xba601e832b0106 0x1d8a175c597145d) (w 0x10c4227846702ae 0x1e437142ed8b5a 0x116c38242ef8012 0xcf402586a4861b)))) (q (q (q (w 0x275a025c29d159e 0xeb459943158cf6 0x2d64305868b0cf6 0x612190c05f00ae) (w 0x12cc4124027804e 0x6162ac80e11032 0x5b212ec25d0bad 0xb2c00080c10d5e)) (q (w 0x9c6138870a8647 0xaa4178857b10d1 0x6a437a80d70546 0x10bc5d843278b2a) (w 0x9ec00c816e8663 0x192c165825914fe 0x5f40e743398c76 0x69c08582a282fb))) (q (q (w 0x296401c89ec8217 0x28543b5811904b6 0xe63f6806902ce 0x4620d3c0bf16d1) (w 0x2dba19ec0350076 0x29d40aa434388c2 0xde40ea437d87fa 0x1eda0eac2a30552)) (q (w 0xde6119892d0426 0x6e00e801b0ebd 0x74a067c08f019d 0xe263af86c70596) (w 0xc7a1c6c2cb0c51 0x9345ca438f8cee 0x1b404c43918352 0x2160ea80848737))))) (q (q (q (q (w 0x21020eac9e716b1 0x177c3a4874f1566 0xeb62d6848710a2 0x5ae27f816b0931) (w 0x1e2a1dac44d15e1 0x26c05c43c9845e 0xf5c1e7895a8173 0xd721f1c72b0aba)) (q (w 0x346431886501a2 0xf9e0378073001d 0x7a455a43ef84d6 0xfd620d841c87e3) (w 0x111c06b86271691 0xfde3eb866f00ca 0x8121fcc08d06b9 0x16c43c440b8442))) (q (q (w 0x10762858a7080b7 0x10fe00d876111a1 0x169a105c20b022d 0x8941854443890a) (w 0xe34166863c888b 0x2cc2224c6c70ebe 0xf9a22cc43f0776 0x812076c12b01da)) (q (w 0x129c4e38377060e 0x9340bd82270946 0x41c027412b8916 0x13e19d81ab00da) (w 0x2bf42a1820d0475 0xd1418f84f10e5a 0x1a1c33b86810cbe 0x14a106c3bb0d16)))) (q (q (q (w 0x1e1441a4307865a 0xcb60c581ab104a 0x2d8a0cbc1970851 0x1e1457f4377865e) (w 0xa044e344298876 0x151c1308b3888bb 0xefc18b87950f9a 0x202a130c5990472)) (q (w 0x99613281810a26 0x1c1c20a86270fe9 0x18e40b844778db6 0x11e605280d90222) (w 0xde42788ad5048d 0x24142f2838888f7 0x23bc007448184ae 0x1140da44838e8a))) (q (q (w 0x6d612b8b64808b 0x7c62e281f10b81 0x193a248c0430dc1 0xd6c22c4397872e) (w 0xd2224bc8e30f5e 0x7d423a449d96b2 0x127e46d882483eb 0x12860ec81471529)) (q (w 0x10aa251c7ab0e51 0x4d458287270b56 0x111c21680f70f56 0xf7c1dd882708ea) (w 0x2e4c03544a38946 0x11942cc85bd0bf2 0x4f2251c4a3094b 0x3dc09a89810f0a)))))) (q (q (q (q (q (w 0x209c23a8447085a 0x1c342c983df0776 0xbfc52d413d8946 0x4f436d44a38352) (w 0xdac25288f4827b 0x11d420c889114c6 0x129e1dd8381104e 0x15ec20283a109a5)) (q (w 0x3f40d482eb0f02 0x1eba175c3370b26 0x149c2ed8649033e 0xd1401a8a630d0a) (w 0xd9c3ee854d06d6 0x13c412340358776 0x23d42d688a702ae 0x95c20283d5006a))) (q (q (w 0x111c20c86f701ee 0xcdc175882708ea 0xf9425384ad0b26 0x1c3436d83bb0702) (w 0x5b201ac13d06ba 0x15ac176880700ae 0x1c4421585ad053e 0xeec1ef87ab026a)) (q (w 0x209c20c8447085a 0xfdc11d413d8f92 0x298c54f89a30cc2 0x1ac38588910376) (w 0x209c22787c90776 0x15c22c882480d7 0x45c08d86f7017e 0xcdc1fe80d70212)))) (q (q (q (w 0x4f41ae806b095a 0x43420a8827088e 0x1c3401a84650b32 0x2f436386f6806b) (w 0xb2c25281230946 0x16b414f82ed07ce 0x1b6c21a80f7018e 0x112c216864d0d36)) (q (w 0x209c23a8447089e 0x1c3401a835f0776 0xfdc008820c822f 0x113c25681f51222) (w 0x1f24223841900d6 0xd7c1f283bb104e 0x16640868415006a 0x46386811708ca))) (q (q (w 0x48a01ac5ed0791 0x2d14363406b81fa 0xfe404e41178ebe 0x2a41658b5a827b) (w 0x269431687630e7e 0x16b445683550576 0xb1c38886f7171e 0x113c225822f006a)) (q (w 0x111409c81228153 0x1c4439882f101ee 0x1d4128809f006a 0x11cc1d483bd0d9e) (w 0x2a600886db0152 0x2341e382510139 0x15341ae805116fe 0x1c4447a87ab06be))))) (q (q (q (q (w 0x2754209820a813b 0x8bc16386f7103e 0x4f209ccb8f0d4e 0x3fc37b413d879a) (w 0x3c05e88db07c2 0x1c408e811b0f66 0x94409e805100da 0xef41d986cf0d4e)) (q (w 0x2743d584750752 0x113c22581390e22 0x2a62038c0110152 0xcc4388409d8bda) (w 0xb1c03f86f7013a 0xeac367842d04a2 0x11cc3eb84710752 0x4600880a900e2))) (q (q (w 0xf3409e83c706b9 0x334035407184a2 0xa9c13583e7001e 0xf9a03fc5970216) (w 0x2a6529813f0262 0x178a07fc9c50a8d 0x3fa085c2f507da 0x1fa07fc2f10bb6)) (q (w 0x2a203fc0fd05fe 0x1c4408b82e7017a 0x93c196829a8153 0xd2c385870d00a2) (w 0x22b43a788510a4a 0x10c42178bb11576 0x11a40de810b0152 0xd12054c42d08da)))) (q (q (q (w 0x9f434186910926 0x28c32386490abe 0x147c22c819f015a 0x27e412b85b50446) (w 0x4e447881168273 0xd6c39f87af13f2 0xb9c386843f01fe 0x75a01ac711006a)) (q (w 0x144122898902ee 0x1c341a68709045e 0x1d8c51d87e709fa 0x84445682bb0592) (w 0xd42d6878d0f76 0xd65dd846b0896 0x1c431884170ca1 0x1b3c0ad870d00ea))) (q (q (w 0x11bc1de83bb0766 0x1bdc0548bbb006a 0x441f286db00fe 0x45c17381d0806b) (w 0x13c198807f8e22 0x1c3449488910a4a 0x42c0de842d0d9e 0x1eac0368070809f)) (q (w 0xb1c37b871100fe 0x15c3e3407f844a 0x190c00d834b11b6 0x192c3278bb90716) (w 0x22b43a78a431762 0x13c03f85ad085e 0x11b423481bd0216 0xb1c37b8257085a))))))) (q (q (q (q (q (q (w 0x13e0ac86cf044a 0xbcc03fc51f092d 0x176c03f40a98446 0x151c481892880ff) (w 0x112203fc0a900fe 0x13f41a6805f022a 0x22b415d87630fce 0x1c442d687bb0422)) (q (w 0x112c03f870d10be 0x89416386f708d6 0x13c5dd81590d9e 0x217c3ac871080ff) (w 0x1fc23783bb0e1a 0x5643678225009e 0xb12008c011006a 0x118457740358266))) (q (q (w 0x144428987ab06ba 0x1fe07d8aae809f 0xc2c2bb85691289 0x7e401381528153) (w 0x174c0a185730052 0x152c12540278b0e 0xd74099814c8053 0xb9c3d5850d15e6)) (q (w 0x149c1198a0a8217 0x9ec5a3827c8267 0x62c11b876c8273 0x95412c899b1042) (w 0x4409986f70272 0x6fc4048aae827b 0x152402c80610d5a 0xd9c1b588d1174a)))) (q (q (q (w 0x4f429f897311ea 0x4409983bb0b7a 0xbb44be876280b3 0x14b4218842f071a) (w 0x4409980590e22 0x9c02786ce80b3 0x13e3868597062e 0xcfa09ec2b70ded)) (q (w 0x1c2409e883107e2 0x4cc1dd86f7009e 0xb9c2de80110e1a 0x14403586da809f) (w 0x1ae1dd88d1151a 0x13c29f897311e9 0x1ac1b3842d0b7a 0x1bdc3868059017a))) (q (q (w 0xbfc10d404f8022 0x166402785f90212 0x3ea027c6f708ca 0x8d41928aaf1172) (w 0xd2c13c818b0462 0x1c2c2ad81c50392 0x24cc24c8067077a 0x173c04e81670d9e)) (q (w 0xb9c56784ef0806 0x16f404889ad0bda 0xe3416b40598a72 0x31c406848280d7) (w 0x1a422386cf0db6 0x152c0e385dd00ce 0x81c1078913042e 0x1ae2d682f100d6))))) (q (q (q (q (w 0x1c2c10380290db5 0x11a442887631026 0x1ac398875b0ff6 0x10b437b852d071a) (w 0xa621784310b5a 0x51c33c831f1771 0x29fc41886b502ca 0x96454a82cb05a6)) (q (w 0x10bc21885ad03b2 0x9540c5899a80d7 0x170a048cb6503d6 0x1edc0e0814704ee) (w 0x20841d1820f1226 0x16b437b80110122 0x1edc009831e813b 0x21445108213068a))) (q (q (w 0x1b0c32986770d02 0x119c34e86a70122 0x274398875b0ff6 0x10c4217802900d6) (w 0x14e402c87110b5a 0x165c00883e5009e 0x1682014c42d0dee 0x16042c78009036e)) (q (w 0x10b4366404f8bd2 0x217202cc5810bd2 0x28ec51989a5046e 0x28cc17a82f30862) (w 0x27644b87108123 0xa8c457804502a9 0x11622382ff0212 0x24022809d0e15)))) (q (q (q (w 0x113c0488710808b 0x11437b8aa10896 0x11ca022c0090e16 0xeec163822507fe) (w 0x1c34004870b112e 0x22bc100854e8123 0x2442238109058e 0x1c2c04e870c8123)) (q (w 0xb343b1409d8012 0x207c5a686c7071a 0x10c41aa8a1308d2 0x274388844f0896) (w 0x1b6c02280910dee 0x116004870d0e16 0x1c1a048c2cd0749 0x1165d48059008a))) (q (q (w 0x172a02cc583036d 0xc4204ec329065e 0x7418f40c78602 0x2bfc03e80d4827b) (w 0xc2c0f0817f0fee 0x1c3a06ac2e712ba 0x164c4c04045808a 0x50e52482da827f)) (q (w 0xc7c09e80c104f9 0x42410086a4829b 0x5f20a9c2c705fe 0x132c19b800f043e) (w 0x6a414e80b5177e 0x2d612685970916 0xbcc32788db1085 0x284c51981b5079e)))))) (q (q (q (q (q (w 0x941cc417784ae 0x90412487b8804b 0x9603e8025013e 0x243b380590b51) (w 0x101c22d896880b3 0x116022842d0e1e 0xfc037c06f0f09 0x17dc068403f978a)) (q (w 0x1e4387407d8812 0x8243dc4045808a 0x165c16381090402 0xb2c166864e813f) (w 0x5f649581c681a3 0x50e0aa81431369 0x1f3c10482010fa1 0x28d20cfc5f902ff))) (q (q (w 0x1bc09341b78472 0x8045a5406f8252 0x49e17385e90f9e 0xdd437b41298e1e) (w 0x2a0427c844b013e 0x16b409b877b112e 0x1c2c38687110776 0x70604f86fe837f)) (q (w 0x1c3c0dfc009037d 0x1c3c20387070252 0x1b3c2f482d48253 0x74638687c902b2) (w 0x112c1fd82111475 0x16b444b877b1502 0x1c341dd81d10e22 0x74600486db0e16)))) (q (q (q (w 0x6460c881bb038d 0x4a420381d10e0d 0x6fa094c70f008a 0x1c3c094858f127a) (w 0x6fe387804503a2 0x746387812912fd 0x1c4440e813b0e39 0x21841b889ca83c3)) (q (w 0x17d401583e50046 0x1d9409d8567103a 0x1c442c781e10b1e 0x6fc0e88129008a) (w 0x1bda011c70d0e1e 0x17d402c870b02ee 0x1c1c0e887110012 0x1c3c01181bf0252))) (q (q (w 0x116c181837c8057 0x16436c8a3305e2 0x2437186df0bea 0x8c0df81290056) (w 0x8e38780790e1e 0x112c34e83af026d 0x1c3c5d480228057 0x1162f586f68047)) (q (w 0x166195851f1249 0x132c0ee85350095 0x9342ca81a9163e 0xe3417b404b8916) (w 0x1cc44ad80c10d8e 0x4a6331866d0b62 0x114439885b11041 0x16b441087368277))))) (q (q (q (q (w 0x6a412684ca82ef 0xe7c02341bf8916 0x8040f1404788c6 0x776232819e83a3) (w 0x7865638b570a95 0x165417f80a9054d 0x2aba054cb5f05ca 0x3d405441f987e2)) (q (w 0x94c01a877e8153 0xbfc07a82a30616 0xaa41f78084806b 0x2162ca824f0352) (w 0x1072077c0ef07cd 0x1e436d420786de 0x3b6076806e80f3 0x1c42106c80108e1))) (q (q (w 0x27435740b98172 0xfec2d6844b053e 0xbba109c32f0776 0x8c382421b908a) (w 0x5fa064c70d0192 0x5fe064870f0bea 0x1bdc44386250d9d 0x17d4004870b0936)) (q (w 0x8c382807902fe 0x8e38680c90e1e 0x8e0118ba90e1d 0x113420888d31339) (w 0x3260e6812e80f3 0x127a0bfc03d13ad 0x1a1a0e6c64f1546 0x194c218842f1436)))) (q (q (q (w 0x16b4165881d09e2 0x440648704843f 0x8c636d87070046 0x1cfc09688db0c55) (w 0x6f417982b90896 0x2fc3d280190b6a 0x2c2096c25704f6 0x153435340b180ca)) (q (w 0x44382423591b6 0x9260118b370483 0x2fc46f81ef11d9 0x95c3d2827b0032) (w 0x95c0cc811683df 0x257a125c51f0446 0x57455284f1029a 0x82c12585ad07a2))) (q (q (w 0x194c31a864f0cee 0x95c0cc851f0446 0x95c0cc864f16f6 0x66e28f82230336) (w 0x66c125c1e915d5 0x147c0cc822303de 0x8c412b82490e42 0x2a6c00886dc83df)) (q (w 0x8c40f786e50dbe 0xcf407541ef8046 0x2d6422681190696 0xeec13d825b0f06) (w 0x8ec57342318c42 0x2d642a688d102b2 0x25cc3438231017e 0x181441086570a7e))))))))) (q (q (q (q (q (q (q (q (w 0x8c632786530caa 0x1254337823b0a91 0x19641dd83450c46 0x1c9a124c5ff0cfe) (w 0x9c42268703064e 0x64124860284a3 0x94e13d80bf04f2 0x12242af89f707b9)) (q (w 0x108a14ec16f0c72 0x15242af823b13ee 0x19bc18c84950926 0x15c468834b0076) (w 0x6405f829d04a6 0x16d412c827904f6 0x177201dc3bb0462 0x4a2129c525089e))) (q (q (w 0x299c1288a7b0862 0x16d4129803b089a 0xd5201dc3bb0462 0x6430586030772) (w 0x4a613d80bf04f2 0x15c468849515d1 0x155c2d682790252 0x55c531844b089e)) (q (w 0xeec01d852701e2 0x6fe2ca81be8077 0x1c5c37c804b0e29 0x126214ec0230022) (w 0xa7c128829d09ea 0x1aac13c85570ab6 0x234201dc3bb0076 0x1a1202fc05f003a)))) (q (q (q (w 0x152419a823b0cc2 0x6cc0fa84f3118a 0x6ce29285270776 0x46446880ad11d5) (w 0x8ec47f83448553 0x1a1c345865f0d02 0xaa408980af13de 0xeec12481b302b2)) (q (w 0x9f402f85250a4e 0x15c19e834a815f 0x14fc057829c8367 0x16d415782b10566) (w 0xec1f88251155e 0x2be29383bb0366 0x14fc5148b830689 0xb2c06888210d02))) (q (q (w 0x149c29280af0b5a 0x2be1dd803b07e2 0xda431c867d0689 0x10e20d9c50502de) (w 0x17c0d983b9092a 0x112c227855704fa 0x94455780f102ae 0x3ec53183bb07e2)) (q (w 0x1d6c0ab882080bf 0x3ec02f81578b5a 0xeec01d83f1015e 0x152432d823a80bf) (w 0x15341b5806516b2 0x2be1dd87c903ea 0x157c11d848f0a91 0xc6434380a70cbe))))) (q (q (q (q (w 0x4540ac829d11a2 0xabc56e853f015e 0xfc41288aaf0b6a 0x17c13980bf0776) (w 0x29e29285270076 0x2d6429f81c30ec5 0x16b416580d11042 0xfc42938525014e)) (q (w 0x17c05f83bb0076 0x19f41b4834480bf 0x1994333844f0d3a 0x94455782d101e2) (w 0x3ec0ab83bb07e2 0xec1f8805f14c6 0x16f40cf403b8776 0x1c6202fc0230b32))) (q (q (w 0x1c0402f825102a6 0xee0f7803b0e4a 0xd2a025c0b50095 0x4a202fc32f00ae) (w 0x9644198a810896 0x2a7c17d82310b6a 0x17e1dd805f0a3e 0x17c07d8177155d)) (q (w 0xeec28f82fb153e 0x251c04f871880bf 0x7bc01d805f0e02 0x2dd40c4403b8e0e) (w 0x1dc415184470316 0x147c17f874d0212 0x21ac08486dc80bf 0x6a436f82ff055a)))) (q (q (q (w 0x1b8c0f7803b0db2 0x17c36c409f8076 0x1b7c04f8a9b0dba 0xee0f7803b0dca) (w 0x1a44168235104d 0x27c0ac86ce813f 0x238c14340a7887e 0x2be22780ff06b6)) (q (w 0x2f457f830101a9 0x1ef40de842d022e 0x1fd405382e7015e 0x5c21f81330776) (w 0xb541ff40a78046 0x27c2cc80a70bf2 0x29e011803b087e 0x342010c12d0041))) (q (q (w 0x70c10c8021071e 0x10fc04f80a70b5a 0xec099806911a2 0x4245aa40218dee) (w 0x111c01487bc813f 0x1fd41928599013e 0x9c43828023051a 0x27e010803b0e22)) (q (w 0x11ec053c32300ed 0x1ef4398842f1042 0xeec585813311a2 0x2aec2d680690386) (w 0x29c3b140af8fea 0x2aec057844b08f6 0x27c2d68b0b0386 0xeec3fa8021051a)))))) (q (q (q (q (q (w 0xec099806911a2 0x16cc47a40218e1a 0x1fd419488330f7a 0x234428f8a6306d2) (w 0x3ec418409f80d2 0x112c3b1850504b2 0x298c54f8369013e 0xeec1fd88d10a3e)) (q (w 0x27e3fa832900d2 0x4dc41082af0425 0x1fd45d7898b112e 0x27c1dd8b0b07f6) (w 0x1c1c386803b0042 0x181c0bf81c48043 0x171432982770cf2 0x2a3c589403b8422))) (q (q (w 0x8436d409f8466 0x29fc278813c8043 0x1a043298247068a 0x1a74225844d0cee) (w 0xeec5c788270d4e 0x3ac04140a78b5a 0x2cbc0ae40af8006 0xa7c4d589a4816b)) (q (w 0x206444e852107ae 0xcac0708a25030a 0x3ae2c989c081ab 0x73207fc0b90041) (w 0x207c4ea82bb02da 0x57208ac5ad053e 0x73431a801b00b6 0x22b41c68b230ca6)))) (q (q (q (w 0x2a2a02dc5ad0576 0x281406e803d00a6 0x2fc08788250532 0x16b415d805b0182) (w 0x54c37b405384ae 0x3fc08a805b8382 0x454029805a822b 0x1c1407f802108ca)) (q (w 0x1a441fa843280b7 0x207c06c8b4d0d36 0xb8c5bc40d984ae 0x188c1868031114a) (w 0x10b406c86f701ae 0xa7c0e186cf0076 0x16b42c98317013e 0x2fc155870b0e12))) (q (q (w 0x174409811b017a 0x176034802308ca 0xf2a06cc38d072d 0x209414c80b30326) (w 0xf3c06c80bf021e 0xf1401240b384ae 0x4c409a8089001e 0xbfc22b86cf02aa)) (q (w 0x1bdc18682610212 0x3ac011870b0e12 0x231c165864a804b 0x9840ae80250c62) (w 0x3ac01084650e16 0x16b404f829f0166 0xfd2012c02300d2 0xf421981c504ea))))) (q (q (q (q (w 0x1a3c300869f13ae 0x1a432786530cee 0x70c14f803b017e 0x17201ec0bf00d2) (w 0x16c07f8021004a 0x39413f40258e0a 0x12f202dc24b173a 0x66c41082fb0682)) (q (w 0xa7c4c5838d023a 0xc841a5405d8b5a 0x225c161809d070a 0xf4427885ad154a) (w 0x46a06cc0bf0a3e 0x12f419783410c46 0x245c165882105f6 0x30405f819b01b2))) (q (q (w 0xa7c44b898b00ba 0x2bc0b7405d8b5a 0x18c4317863b0c3a 0x156c197815d04fa) (w 0xbec55984bd077e 0xa7c4c5819b1042 0x147c1e884f10b5a 0x2d2057c38d00ba)) (q (w 0xbec25e83bf065e 0x36448b82cb1042 0x66c05780c1017e 0x225c2d6829f00ba) (w 0x8423280ff1316 0x147c02d405d804a 0x2be1c6882080b7 0x2fc06c84190075)))) (q (q (q (w 0xa7c04f80af0182 0x262c44b8baf0b5a 0x17407f8a6100d2 0x96012802108ca) (w 0x194164895d0dad 0x954134811904f6 0xbfc156899f01ae 0x1c2c09787030352)) (q (w 0x180202ec02504e2 0x1902032c64516da 0x1c0c06d859504c2 0x204c4f180550232) (w 0x9c4385805d00d2 0x8c012802108ca 0x177c07d882080bb 0x156c2a9827b023e))) (q (q (w 0x2cdc28f87ad00b6 0x94010846500ba 0x9a410481d080b7 0x17617f82a50616) (w 0x2432057c5950352 0x6a4025805d0592 0x16f438586f70b2a 0x2a9c3ca404b825e)) (q (w 0x18cc3278ae302ba 0x15408c80db00ca 0x1a4409809113c6 0x12e1c684650096) (w 0x262c29684bd1041 0x12c06a832b071a 0x12e012802100b6 0x15601282710e21))))))) (q (q (q (q (q (q (w 0x1fbc5a681110629 0xcac28f88590666 0x12c060802500aa 0xbe029802e80ab) (w 0x1dc34586cb0691 0x4ec06f816c80a7 0x16e2d6829f0b6e 0x2c5a02ec1c300a5)) (q (w 0x5b4345864f09ee 0x16b414f805716b2 0x70c049805c80cb 0x16b4017805b00ca) (w 0x1a5c1fa402f8726 0x17401e847d04b2 0xe4c05f80c10076 0x1a40e1809f053e))) (q (q (w 0x2a4c123403d8b5a 0xf427882ab16e6 0xbc034809f0386 0xe4c2d680bf0182) (w 0x12c02a802108ca 0xc8402e4021804a 0xe4c42c8a8708fe 0x154010832b0b5a)) (q (w 0x9402580c1017e 0x253c05940218e1a 0x1cc4080875a804b 0xedc1a3402f9042) (w 0xb4a01ec7e702ba 0x7c5a682110d6e 0x26c200fc9e30e76 0x71c13b8275031e)))) (q (q (q (w 0x16c4489845311f6 0x12e2d680bf00d2 0xb4c1b5847d0d69 0x1a401d802f152a) (w 0x16b405f80c1003e 0x26bc309403b8096 0x59c15584cd14fe 0x1a402582910076)) (q (w 0x41201dc0bf0182 0x12f43ad404b8362 0x11fc29688510ec6 0xe3419581cb150e) (w 0x8442e383ac80ab 0x256450c80530aba 0x1a2c1aa80c103aa 0x72c543847f00aa))) (q (q (w 0x1b6a029c9e70656 0xfac1a440218042 0x6c00a855f0f8e 0x95c224868f0002) (w 0x1b1c06886450ebe 0x2dcc2ed82988003 0x344000876b1562 0x95c05b86c70576)) (q (w 0x23c07940158b5a 0x253c0da875f071a 0x38c2db88a680b7 0x13dc0b289e107b2) (w 0x16b412b878f0f4a 0x19613b80ce80bb 0x16c03288c700b9 0x26bc532405b8726))))) (q (q (q (q (w 0xa7c05581c3013e 0x904383405d8b5a 0x23e05c80658046 0x24e08d84410691) (w 0x2ae388885f0041 0x792059c0830c25 0x314565852f0896 0x2bd205ac5ad171e)) (q (w 0x31634489fb06a6 0x1aec35e8b8b0415 0xaec45680b5103e 0x270c03d40cf8b5a) (w 0xb3427f878e80f7 0xa4401280ce81a3 0x8429c86f700d2 0x9638380650156))) (q (q (w 0x16b44898901038d 0x1ae0358210819f 0x1a40678291005e 0xa3406ac5390e0e) (w 0x19401280210156 0x941d38020804b 0x18d402b803c804b 0x2b441748453134a)) (q (w 0x209405980dd0c0e 0xaec06080bf0b6e 0x4bc45680e1144a 0x2cfa01ec5ad0192) (w 0x35c02383d3034a 0x1cc4059851d05e2 0x93c22689c9045e 0x14e401e86ff0df6)))) (q (q (q (w 0x941f280ab0042 0x14b41c6802e807b 0x841d3803c805f 0x1c1c435870a807b) (w 0x8bc17f8b3f0346 0x17ac01e8021004a 0x35201ec021007a 0xba023c539003e)) (q (w 0x7c03480cf0076 0x2ac01e804708ca 0x7e0108539004a 0x29e2012c0110045) (w 0xf6c1d6402f84ae 0x112424388cd0abe 0x16b401780830f3e 0xbe12b8199115a))) (q (q (w 0x1eec3a784af07e9 0xedc3438a891526 0x27641a4834d0652 0x236c089815d0036) (w 0x193c01786350416 0x95c0cc838d0ca6 0xcbc21b402f915a 0x194c41086070e62)) (q (w 0x2e3c3f389e88077 0x112c04e403d8766 0x14ac3ad874f097a 0x1282023c5ad007a) (w 0x2a54108842f00f6 0x127202bc25914fe 0x10bc04e868b00ee 0x30454080d11366)))))) (q (q (q (q (q (w 0xec2d6803d017e 0x304540804700ae 0xee2d6803d017e 0x6f41b5842105b9) (w 0x2a5410882f316b6 0x30405f88df0596 0x95c0cc88ad005e 0x19402284650a72)) (q (w 0xbe047801f0042 0x2d64197803313ad 0xf632786790c0e 0x181c022c32f13ad) (w 0xf432940478cf2 0x15741078138807b 0x11343cc885314aa 0x1c1a02bc32b00aa))) (q (q (w 0x15402b80658172 0x1754294825e80ab 0x279c22683b514da 0x14c0324057950e) (w 0xbc02a805700a7 0x2e74557402f803e 0x23ec13f82590376 0x2b3202ac165079e)) (q (w 0x58403f8aaf095e 0x96c0d380ad04f6 0x2ebc08c80550c46 0x15619780690322) (w 0x20840e384b50eb5 0x1541c680911256 0x2c40348191175e 0x156c56e827a80af)))) (q (q (q (w 0x1de0cb89211256 0x1de03b840d0d5d 0x1ee0b08b9d11f5 0x11ac03b838d14c9) (w 0x204c05880570f9a 0x6445d7807b0232 0x156c490405780d2 0x71a03bc6af04f6)) (q (w 0x18dc258815d012a 0x2e6420f867b0abe 0xad456e83cf0586 0x1fc557852904b2) (w 0x1dc02b80391026 0x46403d8baf0322 0x1f8c3e6836100d2 0x2a24549405580aa))) (q (q (w 0x1a8c294845506a2 0x194c41085e10bbe 0x1dc02a82cb0b5a 0x2ebc0c8803900ae) (w 0x14e403d80690232 0xe6017801f0042 0xcc0a689370479 0x188c04983bd032e)) (q (w 0xf42a6825903ea 0x2ebc0348191105a 0x235c0be4033896e 0x1564fd855e807b) (w 0x71c25a84b30bba 0x2e2c0038659047a 0xf42da8259065e 0x1a406080bf0322))))) (q (q (q (q (w 0x198411e8196800f 0x275c33a867b0bf6 0x1f342358add1062 0x56401e8259000e) (w 0x2fc060803b0066 0x1e5d780690322 0x235c32987ed008d 0xce05f80c100d2)) (q (w 0x1e29c800700c9 0x1ad42fd86790089 0x84441882d30d62 0xcc12c80070596) (w 0x64405f80c10a72 0x12d449f400780d2 0x19ec335855713ae 0x7a45a68b8b04f2))) (q (q (w 0x23ec4ed81c51266 0x1c0ec8161052e 0x1a40c88baf0182 0xbc00f80210072) (w 0xf8c2268052800f 0x1f341c18b5306c2 0x7c01780070656 0x2aec18c82a0800f)) (q (w 0xef42d68b49069a 0x29fc0a48298803f 0x5aa010c25705e6 0xfa40f2402f890e) (w 0x2a1c195847f0396 0x16b400587988067 0x56c033801e8017 0x194c31886bb016a)))) (q (q (q (w 0x59c53f894f0c96 0x1e00386da803f 0x192c04b86311589 0x272403587bf0296) (w 0x194a01ccac3089a 0x1d8a01dcac300d6 0xf0425080670322 0x29fc1d6403d88fe)) (q (w 0x1a1c01d803d02ce 0xcac54381cb08fe 0x2c03383c08077 0x11fc01d802f0522) (w 0xbe1958a870396 0xee38483910ded 0x14fc02682ed0f75 0x27c201ec75b0e62))) (q (q (w 0xde410f40458862 0x11e2d6829f118e 0x2a84421836d10ad 0x14e5238084809b) (w 0x1c140038409007d 0x291c44a403f8e0e 0x6fc1c88b1f0a6a 0xa6a02bc5950352)) (q (w 0x93c0d4808501de 0x19e003870d0dee 0x2cb41898ab9039d 0x1c34127822f0bee) (w 0x28fa033c70700ce 0x30a03bc0070352 0x1400a8277063a 0x192c30286430c2a)))))))) (q (q (q (q (q (q (w 0x1e3c1e882cb0a4e 0x13c403b86f7115a 0x434033870900ca 0x15a00ac03f000e) (w 0x1a02bc48b049a 0x15c0df839d00a6 0x123400386f70076 0x81c03981d68077)) (q (w 0x8bc2fb8b2d116e 0xc1c00d8a8480a7 0x1d40e186cf10f2 0x1462d6800700a2) (w 0x48c06b83c30e7d 0x405b80bd00a2 0x190c00280530e1a 0x16b445682bb0672))) (q (q (w 0x1234126803b00ca 0x1c38383e5002a 0x1ba2000c70b007e 0x9e400c8007021a) (w 0x17e2002c25704f6 0xb24185830f045e 0x1664398800505e2 0x16011844d08ca)) (q (w 0x1bc07680cd0e89 0x8c2cc840f000e 0x44256800108ca 0x4601184ad0002) (w 0x6743218a870ca1 0x1d3c195852908fe 0x4422680050dfe 0xb84226894c800b)))) (q (q (q (w 0x56388870b0dee 0xca002c5bd0009 0x1400086f7115a 0x1c2a000c011002a) (w 0x1600080111292 0x216a00ac0110e15 0x16438685f7045e 0x1438380150002)) (q (w 0x1c2c4a38064800b 0x1c140088001000a 0xfa002c0250003 0x6002800107ca) (w 0x42a002c51f009a 0x1c07b8a3305e2 0x4638580010e22 0xd743dd835f1511))) (q (q (w 0x1954230845f008a 0x2a0417882f306fa 0x253c0da8a330ea2 0x1c07b85ad0002) (w 0x665a7815a802b 0x1c1a00ac0150e15 0x28cc178837d08b6 0x9600380f70002)) (q (w 0x54012807d0e3d 0x2e3a00ac539000e 0x1eec5448b7d0032 0x195431a86b1008a) (w 0x1ac3a886530c0a 0x1c086870b096e 0x66000894f036a 0x1c00a84090e0e))))) (q (q (q (q (w 0x1c32008c0110a72 0x16008870b000a 0x121404480a10879 0x3a42c3815509de) (w 0x111c53184b90d9e 0x6dc1bb843f0e12 0x4343868aad0a3e 0x210c00380f707ca)) (q (w 0x28cc17881950ea2 0x22421440158002 0x5543688b6f0116 0x2ab42c3844704de) (w 0xbc400a87210e3a 0x16640ca8a330ea2 0x3dc20480230002 0x20ca00ac711000e))) (q (q (w 0x16b406e80190056 0x28cc17981b50caa 0x543838001129e 0x1c00284090e16) (w 0x1664000801104da 0xe1a002c6f70046 0x14440134011866e 0x45c35c80bd0e12)) (q (w 0x244422381bd03f2 0x253c173843b024a 0x143438683bb0002 0x3dc4ca801106ba) (w 0x1c440028593000e 0x62c4dc84d28023 0xcdc29887af0a1e 0x42c1ae82f10e8e)))) (q (q (q (w 0x1c342f6850d0f56 0x1c07b80050b26 0x1e143fb8098802b 0x1b3c01380810242) (w 0x8c00083170a22 0x1eac1ae82e7000e 0xd6c47840198876 0x13440fc82f312de)) (q (w 0x253c003810d0d72 0x62c5b840258002 0x1d1c39c87af0f22 0xd0c04682f10602) (w 0xc5c00c86cf08c2 0x164c01287090916 0x4400380f7000a 0x5421f83bb0a72))) (q (q (w 0x4601180010e22 0xc5a787e7063d 0x157c05a80c502b6 0x19dc34786350d76) (w 0x193c329864b03b6 0x1c086806b003e 0x95c00284ad07ca 0x442d681b5129e)) (q (w 0x11410840038002 0x56c31886370c96 0x94c3848285014e 0x16b400180470776) (w 0x4344a78011036a 0x12b40118001000e 0x26f43834003800a 0x1bdc0028003000e)))))) (q (q (q (q (w 0x1ef422381428007 0x2a4172842d0d7e 0x17c3858b5f035e 0x1c4443e8a3f0e1a) (w 0xbfc00380fd0ade 0xd2002c0650006 0x7843c685f90592 0x16f414685990052)) (q (w 0xbfc2b787550046 0x140018597000e 0x1c740af82bc8023 0x9e447e800f09de) (w 0x22bc0d6878f1062 0x1dfc01a8b3f0592 0x1d5400881e10bf2 0x9542b4826b04d2))) (q (q (w 0xbfc3a6856f16ce 0x3f400285bd147e 0x166400380030b2e 0x1d7a001c0230002) (w 0x1f7c0e987a513be 0x434482844d037a 0x44a78257000e 0x434010838c800b)) (q (w 0x2aec5d84011800e 0x29414a81fd07e6 0x1f7c32783890c02 0x253c514844d0022) (w 0x412b8905036a 0xd3417c892a802b 0x6c030801306f6 0x157c1c4848107ae)))) (q (q (w 0x193c32a868f02a2 0x16b44a782570022 0x43400081b50066 0x10bc0d04011800e) (w 0xe400581eb1366 0x4003810d005e 0x11345708ac30b5a 0xe00187048017)) (w 0x1638386f7000a 0x1c1c00280150005 0x5605c80058dee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,434216),(1,704565),(2,15033876533),(3,1245237),(4,2040039),(5,37783433372967637258518581),(6,1135024761962160153),(8,4612190476567073710133),(9,26391030702085),(10,12214829109),(11,1139477233024032823),(22,1121531563320606772),(23,4612190478216341135401),(27,68726725288027),(30,4612194978515755941932),(33,1253428),(36,1098981675117879348),(37,127006345191559),(39,9335174029560946286633),(42,120897083408421898657611794),(44,824227458869682263),(45,2535581005736487865814137509847064),(46,37783101218962877110984745),(49,508929300431577105),(50,1015904),(54,79723788034088),(56,1085487366695616552),(60,3800466176180469571606),(67,247720521641435143),(77,16980385847),(79,549501280100622344),(84,1139537714083192985),(87,127006210973736),(88,53327991832593),(91,563012083210969143),(92,1843324),(93,65978281762903),(99,140750106263727),(101,120958896726068),(105,990895281846394932),(115,3468379712220525805572),(120,62128715857967),(124,4612140924325513830441),(129,118209782145156),(147,16980582440),(149,1080990919530283048),(159,1040453574143393927),(160,136904298709044),(162,1121499673590276148),(163,33853944789827131569438764),(180,1139528361589915703),(184,88255274414892394825711620),(185,95118829191208),(186,136903559790678),(188,90718635196456),(189,125905154768936),(192,125905692565556),(193,118761685901447),(195,1026915284114505769),(200,56628003282952),(213,127004801294376),(218,562980193548214313),(219,508963389251592209),(220,508966138433806377),(222,6308716599),(225,563017031214538760),(231,1044931881714614312),(235,1044931881580167208),(238,1135043461646131240),(239,8412152194057900466201),(246,55529901105197),(248,68727664771117),(251,1098981675118133300),(253,11610923060),(255,136905372803112),(256,11879686184),(257,73752924452052735045443636),(258,103365100077108),(260,11879702568),(262,4575229431126910681120),(266,1139543212245155892),(269,9186987503297696702488),(270,16712114228),(272,10000318516),(273,7382458423),(274,11879456808),(275,16443547700),(276,12282388532),(277,12550823988),(278,17180295184),(279,16174686248),(287,136904835899432),(289,139104396026033),(290,132506789388328),(297,67077793390671),(302,1000289707992618971951241060407),(305,139100906020916),(306,9335083922380335226932),(307,1098981675453677620),(310,1117024664621465641),(311,9150684064770681020433),(320,124807187562548),(321,14429610036),(324,139100503048244),(325,14429904948),(351,1031427681042202664),(352,9335083949869669654580),(359,274751466596843564),(364,37783064393050166793789465),(366,4612118413475410706494),(367,16624648697280140457164808),(368,16979329079),(375,16710942744),(382,125906900672564),(386,12751110193),(388,136904298913844),(397,968374536339898420),(403,1040432125545472040),(417,968387732090044561),(423,999917878962077875),(427,125906900385844),(428,983142),(433,51132458631176),(441,609138438938087785239549386760),(445,8389255176),(447,563000535184474158),(454,68723436593172),(458,671084176925335577),(461,792713258406567976),(467,1974497),(472,234199826416320516),(488,68727060938860),(512,309521885637935053062493675574),(517,103365099962420),(530,508963389520142377),(531,14499703845221684592716),(545,9003056068988899270755),(558,73753035317170260656955444),(571,614085967522769761803625701417),(572,247604632505741808273891450901),(584,125351036878872),(614,68726255362056),(616,454893802491289620),(718,140753663148205),(731,6107619350),(735,53330877554705),(742,81915294171144),(746,56631157776406),(766,463901000940683289),(770,213858904293420),(772,283760315320401964),(794,3318049),(799,2662693),(805,216057927548972),(809,222105241501740),(817,220458121805900),(823,53327991848977),(838,1801489334743490578),(841,33851952311759398404145168),(842,216060880781411),(844,9445872508951535780027),(846,222657614962764),(852,3285359),(920,8389378110),(929,1130522268155822230),(931,1564844),(935,8389509214),(936,463926290647785513),(941,8389509182),(958,563012082741321808),(967,8389492796),(973,33854018585810625662386222),(981,16980336855),(989,8389492828),(990,62128917299292),(1008,436871705521209361),(1011,68727664648261),(1017,62128917102600),(1032,12617965744),(1033,22542136057876),(1034,12751183921),(1038,68727060865116),(1059,91816603738213),(1070,62129655570480),(1085,53332153065504),(1086,16980517047),(1096,16108011631),(1099,68727060881502),(1105,1040432131183132807),(1121,8523220012055220961367),(1124,563012082741321825),(1132,12483698833),(1136,309519165517929411003717992494),(1137,34088551653395),(1154,391843407506776071),(1157,68727060865084),(1158,138553766846524),(1163,68725852823612),(1177,59380540940324),(1188,824227458198544471),(1191,30240126918697),(1207,33539064520726),(1208,76473782561666368001384636),(1220,12617908396),(1221,68727060881470),(1231,1040435979809603750),(1234,3320765255824324354092),(1239,3505273228957730586668),(1247,436871705521192977),(1269,73753182891143741054197893),(1292,432396697558696012),(1293,67077793480783),(1306,62129319977008),(1308,463901001410486280),(1314,824220861128753239),(1331,62128917282903),(1343,68723436593188),(1345,310776963134562310),(1350,43985028849689),(1353,68726725271643),(1354,68726724976693),(1360,508963389050380329),(1362,563017031214809165),(1365,67627347927078),(1375,20771479569277911618675017130491437102),(1376,97316846575758),(1381,13503566162689428013134),(1391,8707750515283405938852),(1394,139104396026076),(1409,134702926627003),(1411,97309530816537),(1419,67077793480751),(1426,68725785722932),(1448,9076870067984168173734),(1455,127005875339414),(1459,124807321936022),(1475,122603130593312),(1489,1548340),(1492,2040049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5437b80110005 0x2b2c030837a8023 0x4003810d01ce 0xc6407c40198b5a) (w 0x192c35d8019135e 0x59c3a884d114fe 0x6d400189050022 0x95c000894f002a)) (q (w 0xb8438840118dee 0x147c02d401588ca 0x11940018015016e 0x43437b8011000a) (w 0x2a002c001000e 0xc002828d0b5a 0x1443e870c8017 0x10b405440118e22))) (q (q (w 0x44522870b14ce 0x14032844d000e 0x2d7a008c0030e22 0x3d417f85f70b3a) (w 0xbc005870b0e0e 0x4400380050002 0x2432005c0030e1a 0x3c0918b6713d6)) (q (w 0x9ac0af80bd09de 0xe3454a82cb0ad2 0x165402e82a714fe 0x1c2c07a82ff0096) (w 0x442de800b00b2 0x1c002828d0006 0xe02180018002 0x1600082630d31)))) (q (q (q (w 0x16fc3378a830161 0x1e416c40078002 0x1a5402a400b81c2 0x1cc429786bb0d52) (w 0x6342d6837b0eb6 0x11e414a8293032a 0x1a4409811b0146 0x79c34940118002)) (q (w 0x6542fe8a390322 0x18fc18f401980d2 0x2a3400e87e702e2 0x17f451c8019012a) (w 0x42d68069032a 0xf4422184b88033 0x6542fe851f02be 0xb7a00dc001044e))) (q (q (w 0x1cc416e8a930a7a 0x28c23c82950eb6 0x16b40e188130236 0xd8a00ec00100d2) (w 0x2a3200fca190fce 0x7c40a383650fce 0x2c9422585ad0f76 0x86000806906f6)) (q (w 0x177c17883051469 0x402186da8047 0x45d1840a804b 0x8bc0e781d70082) (w 0x9e000817b048a 0x9c29c848d0021 0x641bd879a8023 0x1cc43a782f500d2))))) (q (q (q (q (w 0x10c4217801108d2 0x9c29c848d0e22 0x82008c42d15ca 0x660138539091a) (w 0x140c080c703c5 0xb9c10a82430bda 0x4400c40058002 0x14e400287110016)) (q (w 0xc2a002c6f7004a 0x8ac3a381e30412 0x4113817b03ee 0x80456f82c08023) (w 0xb9c14080110a26 0x46000817b03ba 0x26fc3f080130761 0x8b4009c0010472))) (q (q (w 0x2afa00cc001010e 0x11b439881bd01e2 0x10c4217801908d2 0x97200cc5ad04a6) (w 0x238c3ad803d0d1a 0x112c34e8663134a 0x1eec0f88b2509ee 0x16b41f282530032)) (q (w 0x1234388800d0bf2 0x4386801108ca 0x41c5c384768033 0x832010c70d08ca) (w 0x384226887b0b6e 0x34c00780210e0a 0x43404380130d9e 0xb9c06585bd0e1a)))) (q (q (q (w 0x25c41ae40138002 0x1d1c20a83430e86 0x41c19d8ac104ca 0x3c04482270f56) (w 0x417380cb01a6 0x1b3c550870b02d2 0x1194009815908d2 0x643868011021a)) (q (w 0x4e0128005085a 0x41c2e68203001d 0xc9423b834f01ae 0x1a43de87f3088e) (w 0x11941138283082a 0xb9c000870d021a 0x640098a670e0a 0x94002870d0022))) (q (q (w 0x812008c70f0dee 0x14386401388ba 0x41138012800b 0x2e8c000817b047e) (w 0x6dc11640138002 0x4c2cc83590bd2 0x16b401140138002 0x1c4400085391122)) (q (w 0x166400483590026 0x660008ba28027 0x1600280130021 0x7ea008c00103ed) (w 0x410240138002 0x8e000821c8043 0x8a2013c001044d 0x40a240298002)))))) (q (q (q (q (q (w 0xbe00082828057 0x99a019c0010511 0x40ef40358002 0xee00080488073) (w 0x182201ec001059d 0x4184403f8002 0x10e00082fc8083 0x502022c0011649)) (q (w 0x418d40478002 0x12e000837e8093 0xd5a016c0010059 0x4110404d8002) (w 0x14e000828a80a3 0x5ca02ac00102f1 0x415f40578002 0x16e000812a80b3))) (q (q (w 0x1c1a000c0010921 0x14032405d800a 0x1c341d3805c80bf 0x5600a805c80c3) (w 0x12c34d89170865 0xf4427c8605007e 0x2a943a78223000a 0x262c17a851f0b5a)) (q (w 0x16c385805f00c2 0x177a02dc0610a72 0x8cc329405f9556 0x6c3854065846e) (w 0x14e42cc826d0db6 0x16c00a80610006 0x14ec29e83728037 0x1cc416e851d1526)))) (q (q (q (w 0x19e2d681c30eb6 0x1942af828f038d 0x106c31886350d2a 0x16b404f804b02ba) (w 0x19c17988e105e6 0x7404f81c306f6 0xc36d826f00d2 0xf940028027091a)) (q (w 0x16c00a85990b5a 0x6c2c9848b095a 0x104387400580c2 0x1c6a002c00500ba) (w 0x34387401582ea 0x174012809b001b 0xbc4023401b800a 0x540ca851f00be))) (q (q (w 0x6c10d80158b32 0x18402e800500b6 0x11c1ca804c803b 0x16c00d8015003a) (w 0x1bdc002805d00c2 0x1400c8058800b 0xc2c0af8b06802b 0x940138019006a)) (q (w 0x1600280150086 0x1b40a7813500e1 0x262200ac1070112 0x154010401b8032) (w 0x8941cd401d801e 0x1c1ae86cf0102 0x72003c0310306 0x1054003801d80a2))))) (q (q (q (q (w 0xb9c001802f0f56 0x1b3a003c0250e22 0x2f422380150162 0xbc4010800f0bc2) (w 0x6c18580570026 0x7741178019005e 0x9400385bd0b5a 0xe436d40078e0e)) (q (w 0x14003800f8006 0xb2003c7050e0e 0x4e2c7870d03fe 0xd64002877d0e11) (w 0x4c2cc83bb0e22 0x1c0938707000e 0x7cc0c340138e0a 0x4c002800e802b))) (q (q (w 0x1c5d48720801f 0x1094177400f801e 0x600280390002 0x4c00080530df9) (w 0x6e002800f000e 0x1c0a010c005009d 0x211c02440279192 0x6428f802b0206)) (q (w 0x84000801b004e 0x1c009800f0a72 0x6c02986fe8037 0x4c00380090002) (w 0x57c4994001801e 0xb2421286fb006a 0x8438884f11216 0x14e4000871d0e3e)))) (q (q (q (w 0x1c0118009001e 0x638280050026 0x1c4407085d5002d 0x1c43e86f6800f) (w 0x1c4436d870d0e1e 0x260008003089a 0x1c2a007c0050e11 0x4e4a4844d064e)) (q (w 0x11435d84cd084d 0xdec38482170a5e 0x4c03487310e9e 0x1422686f71292) (w 0x400480250016 0x1002004c70d1752 0x113450d890b006e 0x228a005c4f10b5a))) (q (q (w 0x14401481b11186 0x1bdc0198a450e16 0x1b6c388844d000e 0x2400080bb0006) (w 0x1e1f2800c8007 0x16f4003800b001d 0x40048003004a 0x166444b8358800f)) (q (w 0x11340048003000e 0x7b401e40018002 0x1c1a001c8e10fce 0x1c341d380018002) (w 0x2605c8000800f 0x13c4485881510b9 0x1c4c582f1001e 0xbc00e400b8012))))))) (q (q (q (w 0xcec5a8400d8032 0x116c006813f0356 0xf4428e85930002 0x3c00384f10e16) (w 0x722005c0090016 0x1cc401f8163046e 0x1194034801f1526 0x13c450d890b0002)) (q (w 0x3c012881d0b5a 0x1bdc00380090016 0xa005c70500a6 0x2c5c50d800108ca) (w 0x1c00484f10b5a 0x1e3c07085b712de 0x2c004800709e2 0x600780250dee))) (q (q (w 0xf4428f80af0e15 0x3c278878f0592 0xe0008009000e 0xec00880151021) (w 0x1b3a002c0050052 0x2c0c46c818b00c6 0xbfc0028811133e 0x401480250e16)) (w 0x242c16484f10372 0x1c0048003001e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u79 := (R (R (R Z3970 u15 15) u42 42) u106 106)
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690513 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1111 85),Z2220,Z3321⟩,⟨(R u78 Z288 78),(R Z1335 u92 92),(R Z2486 u80 80),Z3645⟩,⟨(R u79 Z551 79),(R u96 (R u79 Z1587 79) 96),(R Z2776 u53 53),Z4061⟩,⟨Z927,Z1958,(R u121 Z2973 121),Z927⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1166 85),(R u37 Z2291 37),Z3425⟩,⟨Z406,Z1381,Z2588,Z3752⟩,⟨Z606,Z1757,Z2812,Z4137⟩,⟨(R Z962 u17 17),(R u101 Z1998 101),(R Z3100 u92 92),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1216 96),(R u78 Z2371 78),Z3498⟩,⟨Z473,(R u85 Z1488 85),Z2632,Z3823⟩,⟨(R (R u78 Z721 78) u80 80),(R u36 Z1825 36),Z2875,(R (R u78 Z721 78) u80 80)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2035,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1256 u17 17),(R u79 Z2426 79),Z3551⟩,⟨Z522,(R u96 Z1539 96),Z2684,Z3932⟩,⟨Z894,(R u37 Z1906 37),(R u121 Z2930 121),Z894⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),Z2256,Z3326⟩,⟨(R u79 Z331 79),Z1339,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663⟩,⟨(R u79 Z557 79),(R u96 Z1647 96),Z2791,(R (R Z4116 u42 42) u106 106)⟩,⟨(R Z934 u81 81),(R u37 Z1969 37),(R u121 Z2979 121),(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),(R u101 Z2320 101),Z3443⟩,⟨(R u1 Z417 1),(R Z1391 u92 92),Z2592,Z3767⟩,⟨(R (R Z616 u80 80) u92 92),(R u36 Z1771 36),(R u63 Z2823 63),Z4163⟩,⟨Z971,Z2011,(R Z3104 u92 92),Z971⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1222 96),Z2383,Z3506⟩,⟨Z488,Z1500,Z2641,Z3866⟩,⟨(R u79 Z764 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u79 Z764 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2051,Z3188,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1274 121),Z2439,Z3604⟩,⟨(R Z534 u15 15),(R u78 Z1543 78),(R Z2696 u100 100),Z4017⟩,⟨Z899,(R u37 Z1911 37),(R u121 Z2934 121),Z899⟩,⟨(R u21 Z1078 21),Z2183,(R u96 Z3303 96),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1141 21),(R (R Z2271 u100 100) u106 106),Z3376⟩,⟨(R u79 Z346 79),Z1353,Z2548,Z3670⟩,⟨Z567,(R u96 (R Z1656 u80 80) 96),Z2796,(R (R Z4122 u42 42) u106 106)⟩,⟨Z943,(R u37 Z1974 37),(R u121 Z3029 121),Z943⟩⟩,⟨⟨Z88,Z1188,Z2343,Z3470⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),Z2607,Z3810⟩,⟨(R u79 (R u78 Z645 78) 79),Z1782,Z2838,(R u79 (R u78 Z645 78) 79)⟩,⟨Z982,Z2020,(R u57 Z3112 57),Z982⟩⟩,⟨⟨Z141,Z1227,(R u63 Z2394 63),Z3522⟩,⟨Z499,(R (R Z1524 u14 14) u32 32),Z2645,Z3909⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1875 37),Z2911,(R (R u79 Z773 79) u80 80)⟩,⟨Z1038,(R Z2062 u100 100),Z3208,Z1038⟩⟩,⟨⟨Z179,Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3612⟩,⟨Z542,Z1553,Z2764,Z4026⟩,⟨(R Z908 u17 17),(R u101 Z1933 101),(R u121 Z2938 121),(R Z908 u17 17)⟩,⟨(R u21 Z1085 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3307,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1154 u151 151),(R u37 Z2278 37),Z3415⟩,⟨(R Z400 u80 80),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3703⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1724 36),(R Z2803 u117 117),Z4129⟩,⟨Z954,(R u101 Z1987 101),Z3052,Z954⟩⟩,⟨⟨(R u1 Z102 1),Z1201,(R u78 Z2359 78),Z3488⟩,⟨(R u65 Z450 65),(R Z1470 u157 157),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3818⟩,⟨(R u78 Z714 78),Z1809,Z2859,(R u78 Z714 78)⟩,⟨Z990,Z2025,(R u121 Z3138 121),Z990⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1242 57),Z2413,Z3546⟩,⟨Z515,Z1533,Z2677,Z3924⟩,⟨Z795,(R u101 Z1891 101),(R u57 Z2926 57),Z795⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R u63 Z3227 63),(R u21 Z1046 21)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2473,Z3639⟩,⟨Z546,(R u96 Z1580 96),Z2768,Z4055⟩,⟨Z923,(R u101 Z1938 101),(R u121 Z2942 121),Z923⟩,⟨(R u85 Z1107 85),Z2205,(R Z3311 u127 127),(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1112 85),Z2221,Z3322⟩,⟨(R u78 Z290 78),(R Z1336 u92 92),(R Z2487 u80 80),Z3649⟩,⟨Z554,(R u79 Z1596 79),(R Z2777 u53 53),Z4063⟩,⟨Z929,(R u37 Z1959 37),(R u121 Z2974 121),Z929⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1167 85),(R Z2299 u173 173),Z3427⟩,⟨(R u1 Z408 1),(R Z1388 u92 92),Z2589,Z3755⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R Z1760 u97 97) u100 100) u106 106),Z2813,Z4146⟩,⟨Z967,(R u101 Z1999 101),(R Z3101 u92 92),Z967⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1217 96),(R u78 Z2375 78),Z3500⟩,⟨(R (R Z481 u14 14) u42 42),(R u85 Z1490 85),Z2633,Z3824⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1831 36),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u78 Z723 78) u80 80)⟩,⟨(R (R Z1012 u52 52) u148 148),Z2045,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1012 u52 52) u148 148)⟩⟩,⟨⟨Z158,(R u121 Z1265 121),(R Z2429 u127 127),Z3557⟩,⟨Z528,(R u96 (R u78 Z1540 78) 96),Z2686,Z3933⟩,⟨Z896,(R u37 Z1907 37),(R u121 Z2931 121),Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2112 u97 97) u106 106),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),Z2259,Z3327⟩,⟨(R u79 Z334 79),(R Z1340 u92 92),(R u121 Z2516 121),Z3665⟩,⟨Z558,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2792,(R (R Z4117 u42 42) u106 106)⟩,⟨Z936,(R u37 Z1970 37),(R u121 Z2981 121),Z936⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),Z2325,Z3445⟩,⟨(R u1 Z420 1),(R Z1392 u92 92),Z2593,Z3769⟩,⟨(R (R Z617 u80 80) u92 92),(R u36 Z1773 36),(R u63 Z2824 63),(R (R Z617 u80 80) u92 92)⟩,⟨Z972,(R u36 Z2016 36),Z3105,Z972⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1223 96),(R u63 Z2385 63),Z3517⟩,⟨(R u78 Z491 78),Z1507,Z2642,Z3868⟩,⟨(R u79 Z766 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2907,(R u79 Z766 79)⟩,⟨Z1016,Z2052,Z3205,Z1016⟩⟩,⟨⟨Z172,(R u121 Z1277 121),Z2444,Z3608⟩,⟨(R Z538 u15 15),Z1544,(R Z2698 u100 100),(R (R Z4023 u42 42) u106 106)⟩,⟨Z901,(R u37 Z1913 37),(R u121 Z2935 121),Z901⟩,⟨(R u21 Z1080 21),Z2185,Z3304,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1142 21),(R (R Z2273 u100 100) u106 106),Z3384⟩,⟨(R Z349 u69 69),Z1355,Z2551,Z3689⟩,⟨Z570,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2797,Z4124⟩,⟨Z944,(R Z1983 u167 167),(R u121 Z3039 121),Z944⟩⟩,⟨⟨(R u1 Z91 1),Z1189,(R (R Z2351 u14 14) u42 42),Z3471⟩,⟨(R u65 Z441 65),(R u21 Z1455 21),Z2610,Z3811⟩,⟨(R u79 (R u78 Z647 78) 79),Z1785,Z2839,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z983 u81 81),(R u36 Z2022 36),(R u63 (R u57 Z3117 57) 63),(R Z983 u81 81)⟩⟩,⟨⟨(R u36 Z148 36),(R u96 Z1228 96),(R u63 Z2399 63),Z3524⟩,⟨(R u78 Z502 78),(R u96 Z1527 96),Z2646,Z3910⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1879 37),(R u57 Z2923 57),(R (R u79 Z774 79) u80 80)⟩,⟨(R Z1039 u92 92),(R Z2063 u100 100),Z3209,(R Z1039 u92 92)⟩⟩,⟨⟨Z181,Z1294,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u79 Z543 79),(R u63 Z1566 63),Z2765,(R (R Z4039 u42 42) u106 106)⟩,⟨Z920,(R u101 Z1934 101),(R u121 Z2939 121),Z920⟩,⟨(R u85 Z1103 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u96 Z3308 96),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1156 85),(R u37 Z2281 37),Z3417⟩,⟨(R Z403 u80 80),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1725 36),(R Z2804 u117 117),Z4130⟩,⟨Z956,(R u101 Z1995 101),Z3090,Z956⟩⟩,⟨⟨(R u1 Z103 1),(R Z1203 u32 32),(R u78 Z2365 78),Z3489⟩,⟨Z455,(R u85 Z1475 85),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3820⟩,⟨(R (R u78 Z718 78) u80 80),Z1811,Z2862,(R (R u78 Z718 78) u80 80)⟩,⟨Z992,(R u36 Z2028 36),(R (R Z3155 u117 117) u127 127),Z992⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1245 57),(R u79 Z2415 79),Z3547⟩,⟨Z516,(R u78 Z1536 78),Z2678,(R (R Z3929 u42 42) u106 106)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1895 101),(R u57 Z2927 57),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2083 57),(R u63 Z3231 63),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2478,Z3641⟩,⟨Z547,(R u96 (R u79 Z1582 79) 96),Z2769,Z4056⟩,⟨Z924,(R u101 Z1939 101),(R u121 Z2943 121),Z924⟩,⟨(R u85 Z1108 85),Z2217,Z3317,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1128,Z2222,Z3323⟩,⟨(R Z296 u69 69),(R Z1337 u92 92),Z2488,Z3651⟩,⟨(R u79 Z555 79),(R u96 Z1634 96),(R Z2778 u53 53),(R (R Z4114 u42 42) u106 106)⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),(R u121 Z2976 121),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),(R u101 Z2313 101),Z3428⟩,⟨(R u1 Z411 1),(R Z1389 u92 92),Z2590,Z3756⟩,⟨(R Z613 u80 80),Z1765,(R u63 Z2814 63),Z4150⟩,⟨Z969,(R u101 Z2000 101),(R Z3102 u92 92),Z969⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1219 96),(R Z2376 u106 106),Z3501⟩,⟨(R (R Z484 u14 14) u42 42),(R u85 Z1493 85),Z2636,Z3825⟩,⟨(R u79 Z761 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 Z761 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2046,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1268 121),Z2435,Z3598⟩,⟨Z532,(R u96 Z1541 96),Z2688,Z3936⟩,⟨Z897,(R u37 Z1908 37),(R u121 Z2932 121),Z897⟩,⟨Z1076,Z2170,Z3301,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),Z2268,Z3328⟩,⟨(R u79 Z335 79),Z1341,Z2541,Z3666⟩,⟨Z565,(R u96 (R Z1654 u92 92) 96),Z2793,(R (R Z4120 u42 42) u106 106)⟩,⟨Z941,(R u37 Z1971 37),(R u121 Z3027 121),Z941⟩⟩,⟨⟨(R u65 Z70 65),Z1180,Z2329,Z3449⟩,⟨(R u1 Z421 1),Z1393,Z2594,Z3773⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1774 36),(R u63 Z2826 63),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z979,(R u36 Z2017 36),(R u63 (R u57 Z3106 57) 63),Z979⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1225 96),(R u63 Z2388 63),Z3519⟩,⟨(R u78 Z496 78),Z1518,Z2643,Z3902⟩,⟨(R (R u79 Z771 79) u80 80),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2909,(R (R u79 Z771 79) u80 80)⟩,⟨(R Z1036 u92 92),Z2053,Z3206,(R Z1036 u92 92)⟩⟩,⟨⟨Z173,(R u121 Z1280 121),Z2450,Z3610⟩,⟨(R u79 Z539 79),(R u78 Z1545 78),(R Z2699 u100 100),Z4024⟩,⟨Z903,(R u37 Z1914 37),(R u121 Z2936 121),Z903⟩,⟨(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u96 Z3305 96),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1143 21),(R (R Z2275 u100 100) u106 106),Z3412⟩,⟨Z373,Z1358,Z2560,Z3697⟩,⟨Z576,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2800 u117 117),Z4125⟩,⟨Z945,(R u101 Z1985 101),(R u121 Z3040 121),Z945⟩⟩,⟨⟨(R u1 Z92 1),Z1194,(R (R Z2354 u14 14) u42 42),Z3473⟩,⟨(R u65 Z447 65),(R u21 Z1456 21),Z2613,Z3816⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1791 u33 33),Z2851,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z985 u81 81),(R u36 Z2023 36),(R u63 (R u57 Z3118 57) 63),(R Z985 u81 81)⟩⟩,⟨⟨Z149,Z1235,(R Z2404 u15 15),Z3525⟩,⟨(R Z509 u106 106),(R u96 (R u78 Z1529 78) 96),Z2674,Z3914⟩,⟨(R (R u79 Z775 79) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2924 57),(R (R u79 Z775 79) u80 80)⟩,⟨(R Z1040 u92 92),Z2064,Z3210,(R Z1040 u92 92)⟩⟩,⟨⟨Z184,Z1296,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u79 Z544 79),(R u63 Z1571 63),Z2766,Z4041⟩,⟨Z921,(R u101 Z1936 101),(R u121 Z2940 121),Z921⟩,⟨(R u85 Z1104 85),Z2198,(R u96 Z3309 96),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1157 85),(R u37 Z2284 37),Z3422⟩,⟨(R Z404 u80 80),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3743⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1728 36),Z2806,Z4133⟩,⟨(R Z957 u17 17),(R u101 Z1996 101),Z3095,(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1206 u32 32),Z2369,Z3491⟩,⟨Z459,(R u85 Z1482 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3821⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z1813 u97 97) u100 100),Z2863,(R (R u78 Z719 78) u80 80)⟩,⟨Z995,(R u36 Z2029 36),Z3158,Z995⟩⟩,⟨⟨Z155,(R u57 Z1248 57),(R u79 Z2417 79),Z3548⟩,⟨Z520,(R u96 Z1537 96),Z2680,Z3930⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2928 57),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1060 85),(R (R Z2086 u33 33) u42 42),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2484 u80 80),Z3642⟩,⟨Z548,(R u96 Z1584 96),Z2770,Z4057⟩,⟨Z925,(R u101 Z1940 101),(R u121 Z2944 121),Z925⟩,⟨(R u85 Z1109 85),Z2218,Z3318,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1129,Z2255,Z3325⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1338 u92 92),(R u57 Z2490 57),Z3661⟩,⟨(R u79 Z556 79),(R u96 Z1641 96),Z2790,(R (R Z4115 u42 42) u106 106)⟩,⟨(R Z932 u81 81),(R u37 Z1961 37),(R u121 Z2977 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1169 85),(R u101 Z2317 101),Z3430⟩,⟨(R u1 Z415 1),(R Z1390 u92 92),Z2591,Z3765⟩,⟨(R (R Z614 u80 80) u92 92),(R u36 Z1770 36),(R u63 Z2815 63),Z4152⟩,⟨Z970,Z2009,(R Z3103 u92 92),Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1221,Z2382,Z3505⟩,⟨(R u78 Z486 78),Z1496,Z2639,Z3854⟩,⟨(R u79 Z763 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u79 Z763 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2047,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1271 121),Z2437,Z3603⟩,⟨(R Z533 u15 15),(R u96 (R u78 Z1542 78) 96),Z2691,Z3938⟩,⟨Z898,(R u37 Z1910 37),(R u121 Z2933 121),Z898⟩,⟨(R u21 Z1077 21),Z2181,Z3302,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1140 21),(R (R Z2270 u100 100) u106 106),Z3372⟩,⟨(R u79 Z343 79),Z1352,Z2547,Z3668⟩,⟨Z566,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2794,(R (R Z4121 u42 42) u106 106)⟩,⟨Z942,(R u37 Z1972 37),(R u121 Z3028 121),Z942⟩⟩,⟨⟨(R u65 Z71 65),Z1182,Z2332,Z3469⟩,⟨(R Z429 u137 137),(R u21 Z1449 21),Z2606,Z3774⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1775 36),(R Z2829 u53 53),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z980,Z2019,(R u57 Z3111 57),Z980⟩⟩,⟨⟨Z139,(R u96 Z1226 96),(R u63 Z2390 63),Z3521⟩,⟨(R u78 Z497 78),(R (R Z1521 u14 14) u32 32),Z2644,(R (R Z3907 u42 42) u106 106)⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1873 37),Z2910,(R (R u79 Z772 79) u80 80)⟩,⟨(R Z1037 u92 92),(R Z2058 u100 100),Z3207,(R Z1037 u92 92)⟩⟩,⟨⟨Z175,(R Z1282 u81 81),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3611⟩,⟨Z541,(R u78 Z1546 78),Z2753,Z4025⟩,⟨(R Z906 u17 17),(R u101 Z1932 101),(R u121 Z2937 121),(R Z906 u17 17)⟩,⟨(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u96 Z3306 96),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),Z2276,Z3413⟩,⟨(R Z375 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3701⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1712,(R Z2802 u117 117),Z4126⟩,⟨Z946,(R u101 Z1986 101),(R u121 Z3041 121),Z946⟩⟩,⟨⟨(R u1 Z99 1),Z1195,Z2358,Z3475⟩,⟨(R u65 Z449 65),(R u21 Z1458 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩,⟨(R u79 Z656 79),Z1808,(R (R Z2856 u117 117) u127 127),(R u79 Z656 79)⟩,⟨Z989,(R u36 Z2024 36),(R u121 Z3137 121),Z989⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1239 57),Z2409,Z3545⟩,⟨Z512,(R u96 Z1530 96),Z2675,Z3916⟩,⟨(R u79 Z776 79),(R u101 Z1889 101),(R u57 Z2925 57),(R u79 Z776 79)⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),(R u63 Z3225 63),(R Z1041 u92 92)⟩⟩,⟨⟨(R Z189 u100 100),Z1305,Z2467,Z3635⟩,⟨(R u79 Z545 79),(R (R Z1574 u15 15) u32 32),Z2767,(R (R Z4054 u42 42) u106 106)⟩,⟨Z922,(R u101 Z1937 101),(R u121 Z2941 121),Z922⟩,⟨(R u85 Z1106 85),Z2201,(R u96 Z3310 96),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1159 85),(R u37 Z2287 37),Z3424⟩,⟨(R Z405 u80 80),Z1378,Z2580,Z3747⟩,⟨Z600,(R (R Z1737 u33 33) u42 42),(R u63 Z2811 63),Z4134⟩,⟨(R Z959 u17 17),(R u101 Z1997 101),Z3099,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1213 96),(R u78 Z2370 78),Z3495⟩,⟨Z462,(R u85 Z1487 85),Z2630,Z3822⟩,⟨(R (R u78 Z720 78) u80 80),(R (R Z1814 u97 97) u100 100),Z2869,(R (R u78 Z720 78) u80 80)⟩,⟨Z1001,(R u36 Z2030 36),Z3166,Z1001⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1251 57),(R u79 Z2421 79),Z3550⟩,⟨Z521,(R u96 (R u78 Z1538 78) 96),Z2682,Z3931⟩,⟨Z883,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z883⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 Z1062 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2485 u80 80),Z3644⟩,⟨(R u79 Z550 79),(R u96 (R u79 Z1585 79) 96),Z2771,Z4058⟩,⟨Z926,(R u101 Z1941 101),(R u121 Z2945 121),Z926⟩,⟨(R u85 Z1110 85),Z2219,Z3319,(R u85 Z1110 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
