import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2695529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044971) (lf 57349) (lf 57349)) (lf 16040583343) (lf 53332555817045) (lf 3260709)) (node (lf 92368171745412) (lf 1597507) (lf 6913040483) (lf 3359067)) (node (lf 153933104447496) (lf 5436448837) (lf 139104396091565) (lf 9664552976)) (node (lf 10847144907794593103878) (lf 5839151123) (lf 140754200232120) (lf 14362771542))) (node (node (lf 4630585349) (lf 132503030833297) (lf 1826911) (lf 3309867)) (node (lf 10035389090457605750796) (lf 55531042021381) (lf 1062975421309026468) (lf 3359079)) (node (lf 172045) (lf 8707854109071898083468) (lf 132507192058063) (lf 10604077086)) (node (lf 1333091880732491784) (lf 119311307415701) (lf 8255299647) (lf 15302418532))) (node (node (lf 1543577607) (lf 101167217918100) (lf 123710025195679) (lf 3547567)) (node (lf 12013723795) (lf 56630687883271) (lf 1071983720075411622) (lf 3441009)) (node (lf 15033704592) (lf 16040714439) (lf 132507192107185) (lf 14362632278)) (node (lf 1433773) (lf 119311441649815) (lf 3195139) (lf 126458065109076))) (node (node (lf 13356032135) (lf 16711622825) (lf 141302345490649) (lf 3293515)) (node (lf 1237015) (lf 180325276221448) (lf 893035) (lf 3219847)) (node (lf 125905692598437) (lf 62128917192721) (lf 2056371) (lf 12080971816)) (node (lf 3288719399) (lf 1794139) (lf 3375377) (lf 15033262176)))) (node (node (node (node (lf 1106053) (lf 2064491) (lf 1106053) (lf 1106053)) (lf 3288719401) (lf 6510321749) (lf 3227943)) (node (lf 112161729912964) (lf 811075) (lf 1876069) (lf 3408225)) (node (lf 18790662152) (lf 7315497029) (lf 139104127393965) (lf 16912613392)) (node (lf 15503532199) (lf 14698602707) (lf 1007707) (lf 1474667))) (node (node (lf 9463472261) (lf 1080961229026328720) (lf 53332690001999) (lf 3211569)) (node (lf 7674638247921714299016) (lf 125907840311429) (lf 1612349146651181126) (lf 3506535)) (node (lf 52231030431767) (lf 7449747535) (lf 1080995317913600174) (lf 16912728094)) (node (lf 101716705222823) (lf 990909030104334484) (lf 210014908956734) (lf 1925187))) (node (node (lf 2617434119) (lf 12416606375) (lf 122610245099679) (lf 3342661)) (node (lf 1220629) (lf 127007486173319) (lf 136905372803303) (lf 3539313)) (node (lf 417827) (lf 8781650092566125265038) (lf 9445818464107210014928) (lf 15302156388)) (node (lf 1532079) (lf 999917878962176150) (lf 3293443) (lf 136353669906516))) (node (node (lf 2751537159) (lf 12550824091) (lf 123709890961569) (lf 3178833)) (node (lf 5838725143) (lf 12175328519692063703106) (lf 1941739) (lf 3408255)) (node (lf 99517413499013) (lf 132505178595473) (lf 137454121795762) (lf 117659019165736)) (node (lf 3154436111) (lf 6241869851) (lf 3326231) (lf 16913268832)))) (node (node (node (node (lf 1204359) (lf 16913465464) (lf 1204359) (lf 1204359)) (lf 7583703081) (lf 139103322218715) (lf 3408169)) (node (lf 87420906365063) (lf 1859779) (lf 1603336999258325028) (lf 3514795)) (node (lf 120407194820755) (lf 14832771277) (lf 7584211047) (lf 12080889886)) (node (lf 8486285992611741450374) (lf 51132995510293) (lf 1135045110511911098) (lf 2064564))) (node (node (lf 10000375941) (lf 12550840499) (lf 6510338079) (lf 3309875)) (node (lf 1204243) (lf 1026937276495052932) (lf 13208364209366475784230) (lf 3309933)) (node (lf 105014166282395) (lf 7449862223) (lf 62129856946225) (lf 1474723)) (node (lf 128105521225897) (lf 1540282755446358086) (lf 141304224686305) (lf 16107724912))) (node (node (lf 10134560903) (lf 12819259559) (lf 53332690051153) (lf 3408201)) (node (lf 696341) (lf 5436399685) (lf 132506789388457) (lf 3375481)) (node (lf 1466531) (lf 62128917192783) (lf 9445818464106941382832) (lf 1335403)) (node (lf 1053944579064430754) (lf 123709622509781) (lf 3449251) (lf 126458199326806))) (node (node (lf 73733) (lf 4228243487) (lf 141302345441441) (lf 3490133)) (node (lf 118208171532435) (lf 1925325) (lf 1941613) (lf 3539327)) (node (lf 6641602578041397330052) (lf 132506252353681) (lf 3080313) (lf 11275165736)) (node (lf 91277957943850287122137102) (lf 14832853203) (lf 3473689) (lf 131956697071716)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 139103322218701) (lf 3522857)) (node (lf 96217938911367) (lf 6778691653) (lf 128108474179749) (lf 3391845)) (node (lf 119859250946194) (lf 13758931085) (lf 7584210991) (lf 117658348077086)) (node (lf 10920688686960707141640) (lf 1531274456545656852) (lf 140754468946140) (lf 14362894422))) (node (node (lf 13221666949) (lf 12550824083) (lf 6376054815) (lf 3440961)) (node (lf 10134659219) (lf 6912925767) (lf 1071984270166999238) (lf 3285391)) (node (lf 8191210140627843072142) (lf 14966989007) (lf 1657386792661942320) (lf 1597603)) (node (lf 8560118005452542083208) (lf 119311441748167) (lf 141304157569248) (lf 2064579))) (node (node (lf 11208351879) (lf 104465954029718) (lf 193520556818512) (lf 3539273)) (node (lf 117110136283269) (lf 180325276237892) (lf 1117020816129425576) (lf 3473785)) (node (lf 1315073083908046852) (lf 62128917192781) (lf 811091) (lf 16643981347)) (node (lf 11611185293) (lf 123159866687700) (lf 3383707) (lf 136353804124246))) (node (node (lf 2751602697) (lf 12819226783) (lf 9445746397716005191840) (lf 3424599)) (node (lf 14429708439) (lf 1794243) (lf 139104396091621) (lf 9664225296)) (node (lf 56628003282983) (lf 5839167571) (lf 141303956185305) (lf 16912810024)) (node (lf 16040468655) (lf 14698569883) (lf 3440927) (lf 15772467302))))) (node (node (node (node (node (lf 548871) (lf 16108052592) (lf 548871) (lf 548871)) (lf 16040452239) (lf 6510321755) (lf 3309861)) (node (lf 1155085) (lf 565315) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 153933104447496) (lf 6241787981) (lf 139104127590605) (lf 15771762704)) (node (lf 11745435815) (lf 14430150867) (lf 136904768684216) (lf 15033860192))) (node (node (lf 2483200005) (lf 132503030800529) (lf 53332690034775) (lf 3326251)) (node (lf 10035389090457605734408) (lf 97926681115943859833552900) (lf 1062977070777794724) (lf 3408231)) (node (lf 761877) (lf 1695823) (lf 132507192058031) (lf 15771877406)) (node (lf 97318121824421) (lf 990910679573217476) (lf 7449862207) (lf 15435874371))) (node (node (lf 2617319431) (lf 828761849185206420) (lf 123710025162959) (lf 3178821)) (node (lf 14161207443) (lf 98531217821735768159698950) (lf 132506789404901) (lf 3457393)) (node (lf 1335331) (lf 13893165199) (lf 132507057856689) (lf 15033172003)) (node (lf 1532077) (lf 122609976631495) (lf 3227907) (lf 14227955796))) (node (node (lf 7305658333200028598407) (lf 136901614280873) (lf 141302345490593) (lf 3342667)) (node (lf 2080563219) (lf 647245) (lf 909419) (lf 3416479)) (node (lf 99517145063557) (lf 101553901350691461298487312) (lf 1859795) (lf 11274838056)) (node (lf 4228259887) (lf 6376104027) (lf 3522833) (lf 15772418144)))) (node (node (node (node (lf 1204357) (lf 2064619) (lf 1204357) (lf 1204357)) (lf 62125695688745) (lf 6510321741) (lf 3260711)) (node (lf 9961593097067841052678) (lf 1614019) (lf 59930162274341) (lf 3440993)) (node (lf 18790645768) (lf 7315628109) (lf 8855504637150434525356) (lf 10603487262)) (node (lf 127004935774343) (lf 14430134419) (lf 16980599003) (lf 1925300))) (node (node (lf 10000343173) (lf 1466419) (lf 6510338135) (lf 3244337)) (node (lf 7674638256168252850316) (lf 125908377182341) (lf 1612349146651181094) (lf 3539303)) (node (lf 10551960982613777399830) (lf 6375989319) (lf 1076488969238724782) (lf 11274616867)) (node (lf 101716168335497) (lf 990910679573102740) (lf 210014103650366) (lf 1597547))) (node (node (lf 4764917767) (lf 12819308711) (lf 122609976598687) (lf 3227975)) (node (lf 172051) (lf 127008023044231) (lf 132506789404841) (lf 3359091)) (node (lf 811043) (lf 1712209) (lf 9445818464107210014896) (lf 15435874339)) (node (lf 1925295) (lf 972895731106496662) (lf 3326211) (lf 16913170516))) (node (node (lf 73735) (lf 16845856923) (lf 123709890896033) (lf 3375445)) (node (lf 5838659591) (lf 1695949) (lf 1958123) (lf 3441023)) (node (lf 125906229502117) (lf 132506252353741) (lf 2039929) (lf 123156577386536)) (node (lf 7449468967) (lf 6376087635) (lf 3375385) (lf 126459138850916)))) (node (node (node (lf 1335431) (lf 7583703057) (lf 139103053766869) (lf 3424553)) (node (lf 96217938927759) (lf 1613893) (lf 1603340847750348836) (lf 3539297)) (node (lf 120409073901723) (lf 15906513101) (lf 62129856897103) (lf 10603749406)) (node (lf 1384489) (lf 1531274456545771588) (lf 141304224768221) (lf 14227767363))) (node (node (lf 11074117765) (lf 12148170899) (lf 6376087639) (lf 3350935)) (node (lf 1543675923) (lf 1630279) (lf 128108608413863) (lf 3342701)) (node (lf 122606352326799) (lf 7449731087) (lf 62129856716849) (lf 548899)) (node (lf 6789194545579406164104) (lf 1540282755446358038) (lf 141303956250849) (lf 16643981379))) (node (node (lf 11208302727) (lf 104465954128038) (lf 1585320401457348688) (lf 3424585)) (node (lf 5704425477) (lf 4765294601) (lf 136904835899561) (lf 3408249)) (node (lf 1859747) (lf 6510223437) (lf 9445818463007429755056) (lf 1925283)) (node (lf 11879686309) (lf 136903762043093) (lf 3482023) (lf 14362173526))) (node (node (lf 2751537157) (lf 516143) (lf 141302345375905) (lf 3539285)) (node (lf 14429642899) (lf 1695939) (lf 62129722662989) (lf 10939924496)) (node (lf 8412490009117514285188) (lf 1080987069898670284) (lf 3080313) (lf 15771959336)) (node (lf 11879702695) (lf 16846135515) (lf 3490073) (lf 136354743648356)))) (node (node (node (lf 873787397950718084) (lf 132503030849681) (lf 139103053717709) (lf 3162411)) (node (lf 113811198828687) (lf 5704818693) (lf 1062977070778040516) (lf 3457381)) (node (lf 221205) (lf 15906611405) (lf 7449927759) (lf 123155906297886)) (node (lf 1333091880732508196) (lf 121510599237843) (lf 139105000063196) (lf 15033172035))) (node (node (lf 13221798021) (lf 101716973740181) (lf 6375989279) (lf 3473729)) (node (lf 10403094675) (lf 5839052807) (lf 1071984270166999206) (lf 3342703)) (node (lf 8191210140077751713934) (lf 16040730831) (lf 1657386792527724592) (lf 14227767331)) (node (lf 8560118009301034123400) (lf 119311441748119) (lf 141303889133792) (lf 117661971955796))) (node (node (lf 13355835527) (lf 104465551376534) (lf 193520556802128) (lf 3162443)) (node (lf 98966046916740) (lf 1477224662940811272) (lf 1117024664621465768) (lf 3506553)) (node (lf 1315106069256880132) (lf 7584096337) (lf 1666398938913718322) (lf 16644333688)) (node (lf 15906218149) (lf 136354006221012) (lf 3211535) (lf 16913186902))) (node (node (lf 335881) (lf 105015844126878) (lf 9445746397716005126304) (lf 3473751)) (node (lf 14429642887) (lf 1925339) (lf 132507057823949) (lf 13087408144)) (node (lf 56627600613383) (lf 6107603027) (lf 141303956054201) (lf 1474627)) (node (lf 12819226791) (lf 16846119067) (lf 3522847) (lf 131956831289446))))) (node (node (node (node (node (lf 548883) (lf 16643981419) (lf 548883) (lf 548883)) (lf 8781505959783715618958) (lf 6241869909) (lf 3326245)) (node (lf 5167521805) (lf 581699) (lf 15504023779) (lf 3318163)) (node (lf 18790662164) (lf 7315529805) (lf 139104127590573) (lf 131951059927056)) (node (lf 127005338443943) (lf 14698586323) (lf 1153058409375531192) (lf 15302295652))) (node (node (lf 4630683653) (lf 797232803100295312) (lf 6510338139) (lf 3440943)) (node (lf 6493974569610265067656) (lf 125908377247941) (lf 1892455) (lf 3424615)) (node (lf 1279072873453092876) (lf 5436465223) (lf 132507191861423) (lf 131951999451166)) (node (lf 101716168335525) (lf 990910679573217428) (lf 210014909087838) (lf 15436636262))) (node (node (lf 4764803079) (lf 99517749035156) (lf 123710025162911) (lf 3227973)) (node (lf 14161240211) (lf 127008023109831) (lf 136904835916005) (lf 3482023)) (node (lf 303139) (lf 16040845519) (lf 141303419314353) (lf 15033720928)) (node (lf 1925293) (lf 118211661586583) (lf 3252619) (lf 15772319828))) (node (node (lf 1122313) (lf 136351858458792) (lf 123709890961617) (lf 3490125)) (node (lf 5838659603) (lf 630851) (lf 876643) (lf 3359103)) (node (lf 125906229469349) (lf 132506252353743) (lf 1859763) (lf 13087604776)) (node (lf 7449485359) (lf 6241869907) (lf 3211543) (lf 131956428636256)))) (node (node (node (node (lf 1335429) (lf 136355548954736) (lf 1335429) (lf 1335429)) (lf 7583703087) (lf 6241820749) (lf 3309863)) (node (lf 9961593105863934074886) (lf 1630403) (lf 1603340847750594628) (lf 3473761)) (node (lf 2080595987) (lf 100344827939109294114897932) (lf 9298240007368015970476) (lf 10940039198)) (node (lf 15503581351) (lf 8043744303020015894674) (lf 16980598971) (lf 16107602032))) (node (node (lf 11074084997) (lf 168228701880338) (lf 53332690001951) (lf 3227955)) (node (lf 7674638256168252850312) (lf 954875284410613892) (lf 1612345298024710182) (lf 3178861)) (node (lf 10551960982613777367054) (lf 7449731143) (lf 1974385) (lf 11275624488)) (node (lf 128104984289445) (lf 1761367) (lf 141304224751857) (lf 1925315))) (node (node (lf 4765048839) (lf 12819308695) (lf 1008928926708908190) (lf 3342663)) (node (lf 5704425491) (lf 963883583311200390) (lf 136904835915945) (lf 3391859)) (node (lf 1351843) (lf 6510223439) (lf 8892402629997261095088) (lf 15436374118)) (node (lf 1532067) (lf 999917878962077846) (lf 3350935) (lf 123159664394326))) (node (node (lf 2751537159) (lf 1126004372998078618) (lf 141302345474209) (lf 3391829)) (node (lf 10256777031044682629126) (lf 1679555) (lf 1925347) (lf 3473791)) (node (lf 125905692565637) (lf 123709085556881) (lf 3080313) (lf 125355600674856)) (node (lf 4228243471) (lf 104576584825608357357961242) (lf 3408153) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 11216124826914795094032) (lf 123709890928845) (lf 3457321)) (node (lf 113810124972175) (lf 5704884293) (lf 130307766132933) (lf 3342691)) (node (lf 119857371898002) (lf 14832738501) (lf 62129856897071) (lf 13087522846)) (node (lf 26940786663461) (lf 1531274456545771540) (lf 1153060609606910172) (lf 14228676692))) (node (node (lf 13221601413) (lf 1532083) (lf 6376087583) (lf 3375425)) (node (lf 1812127763) (lf 5839118407) (lf 127008828350631) (lf 3211631)) (node (lf 105014032031887) (lf 100949364644900102929432590) (lf 1657386792662171728) (lf 1597475)) (node (lf 8560118009301034123428) (lf 1540278906820018198) (lf 141304157634800) (lf 16644595832))) (node (node (lf 13355786375) (lf 104465954128022) (lf 193520556818524) (lf 3457353)) (node (lf 5704425477) (lf 5436399625) (lf 136905372803241) (lf 3424633)) (node (lf 1351717) (lf 7583965261) (lf 1007715) (lf 16107044899)) (node (lf 11879686285) (lf 136904298930391) (lf 3514795) (lf 15772336214))) (node (node (lf 2751602697) (lf 516127) (lf 9445746397716005191888) (lf 3359063)) (node (lf 10671546503) (lf 1794255) (lf 1639371844329750604) (lf 92368640737296)) (node (lf 8412526040113556504708) (lf 1080987069898670224) (lf 3080313) (lf 131952670539816)) (node (lf 12819243183) (lf 14967070931) (lf 3522841) (lf 16913301604)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 1008927827197329612) (lf 3195179)) (node (lf 927837191354310790) (lf 6778560517) (lf 1062977070778040484) (lf 3506533)) (node (lf 6241345557) (lf 14832738445) (lf 7449927727) (lf 125354929586206)) (node (lf 1333088032240467976) (lf 121510599237829) (lf 140754468831452) (lf 15033983072))) (node (node (lf 1105927) (lf 101716973625493) (lf 105784551419033653416149022) (lf 3506497)) (node (lf 12013707411) (lf 6912794631) (lf 1044962122311188646) (lf 3375473)) (node (lf 123705863954577) (lf 14027448463) (lf 141303419363565) (lf 14228414548)) (node (lf 876591) (lf 122610110881991) (lf 3162371) (lf 123159530176596))) (node (node (lf 11208417415) (lf 12416622761) (lf 123710025212121) (lf 3195211)) (node (lf 116558232961156) (lf 180324605132808) (lf 1117024664621449384) (lf 3539321)) (node (lf 99517413531813) (lf 6510223377) (lf 2056419) (lf 2064419)) (node (lf 15906218125) (lf 136354476007638) (lf 3293455) (lf 125359358771296))) (node (node (lf 92918464454791) (lf 516145) (lf 9445746397715736690848) (lf 3490135)) (node (lf 963857191810515078) (lf 1053962173398220994) (lf 132507057823917) (lf 117657408552976)) (node (lf 10846892702916925472774) (lf 5704933395) (lf 140754200363224) (lf 1597620)) (node (lf 11745419407) (lf 9224371956933029675162) (lf 3178789) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644923512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 53332555767885) (lf 3211559)) (node (lf 112709673787525) (lf 680003) (lf 8634112179769926238370) (lf 3375457)) (node (lf 153933104447496) (lf 6241755205) (lf 130307497500845) (lf 136349106503696)) (node (lf 11342766215) (lf 14295916691) (lf 2056315) (lf 15436513382))) (node (node (lf 4630814725) (lf 1080961229026328744) (lf 53332690034719) (lf 3178801)) (node (lf 7674566190327676371080) (lf 117111747289221) (lf 61029808136231) (lf 3457383)) (node (lf 1302559) (lf 6376005711) (lf 131407143362735) (lf 136350046027806)) (node (lf 128104447402149) (lf 972894631594852500) (lf 210014909087806) (lf 876611))) (node (node (lf 2617368583) (lf 101167217803412) (lf 123710025097375) (lf 3293509)) (node (lf 7748434236364146507923) (lf 118211393151111) (lf 128108608659625) (lf 3506545)) (node (lf 319523) (lf 16040714383) (lf 132506789224625) (lf 15301640227)) (node (lf 1433763) (lf 999917878962176198) (lf 3260675) (lf 131955623329876))) (node (node (lf 1140924423) (lf 16845889723) (lf 141302345474265) (lf 3359055)) (node (lf 2080563207) (lf 745549) (lf 1007723) (lf 3383707)) (node (lf 125905424130181) (lf 123709085573265) (lf 1728691) (lf 116559507521576)) (node (lf 4228243495) (lf 8255152219) (lf 3277079) (lf 136354475212896)))) (node (node (node (node (lf 1597573) (lf 16913399920) (lf 1597573) (lf 1597573)) (lf 3288670225) (lf 123709890978005) (lf 3375401)) (node (lf 9961593105864873598982) (lf 1728707) (lf 1603340847750594596) (lf 3490145)) (node (lf 6107127827) (lf 14027432133) (lf 1957999) (lf 92369580261406)) (node (lf 15503515783) (lf 1744981) (lf 16846119099) (lf 16644472952))) (node (node (lf 13221568645) (lf 1482931) (lf 6510338127) (lf 3277107)) (node (lf 7674638256168252833928) (lf 1026932878448541828) (lf 1612349146650951718) (lf 3195245)) (node (lf 88521357615247) (lf 5302181903) (lf 62129856946257) (lf 1474595)) (node (lf 101716705222793) (lf 52232641372183) (lf 141304224751841) (lf 16107044931))) (node (node (lf 9597689991) (lf 12416508055) (lf 1843297) (lf 3375433)) (node (lf 172037) (lf 1035941177349128326) (lf 136905372803301) (lf 3252619)) (node (lf 1368227) (lf 7583965263) (lf 9445818464107209818288) (lf 1925155)) (node (lf 1925307) (lf 999917328870719638) (lf 3416479) (lf 125358687682646))) (node (node (lf 2751537157) (lf 1564735) (lf 141302345441489) (lf 3473749)) (node (lf 10671546515) (lf 1794253) (lf 2056427) (lf 3506559)) (node (lf 125906229436549) (lf 132505178579089) (lf 3080313) (lf 126455112319016)) (node (lf 7449600047) (lf 14967087323) (lf 3424537) (lf 15772450916)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 139103322218709) (lf 3506473)) (node (lf 113811198713999) (lf 6778626117) (lf 130307766132901) (lf 3375461)) (node (lf 119859250970779) (lf 15906480325) (lf 7584211023) (lf 116558836432926)) (node (lf 26940786647049) (lf 1531270608053633044) (lf 140754468946156) (lf 14362001475))) (node (node (lf 11074183301) (lf 1466515) (lf 6376054863) (lf 3408193)) (node (lf 5570224147) (lf 6912860231) (lf 131407143297191) (lf 3244399)) (node (lf 7010483411371519295630) (lf 14027448519) (lf 1657386792662171696) (lf 1335363)) (node (lf 8560081976655523119240) (lf 1540282755446259734) (lf 141304157634784) (lf 2064451))) (node (node (lf 10134610055) (lf 101167016493206) (lf 1585320401457348688) (lf 3490121)) (node (lf 117110136283283) (lf 5436383241) (lf 1080992019110461608) (lf 3449251)) (node (lf 55528088969221) (lf 5436448785) (lf 1007699) (lf 16107462768)) (node (lf 15906250925) (lf 136904298930389) (lf 3547567) (lf 131955757547606))) (node (node (lf 139273) (lf 12819325087) (lf 8302034753247350751392) (lf 3408215)) (node (lf 118208171532423) (lf 1925327) (lf 1639370194860933196) (lf 12080775184)) (node (lf 1368103) (lf 1728595) (lf 3080313) (lf 136350717116456)) (node (lf 11879702671) (lf 16846151899) (lf 3522845) (lf 15435915366)))) (node (node (node (lf 1409359877) (lf 132503030833321) (lf 1135030266232520908) (lf 3244331)) (node (lf 1187857) (lf 55531042086981) (lf 1044961022799544484) (lf 3539301)) (node (lf 761883) (lf 15906480269) (lf 110620845065368920025317422) (lf 126454441230366)) (node (lf 1333091880732508168) (lf 121510599237781) (lf 8255299679) (lf 15301640259))) (node (node (lf 1006706695) (lf 101167217918116) (lf 123710025195735) (lf 3522881)) (node (lf 14161191059) (lf 56630687948871) (lf 1071984270166769830) (lf 3408241)) (node (lf 15033704606) (lf 14966972615) (lf 132507192107217) (lf 14362001443)) (node (lf 163834346455074) (lf 122610110881943) (lf 3187075) (lf 125358553464916))) (node (node (lf 13355901063) (lf 16711622837) (lf 141302345490653) (lf 3244363)) (node (lf 116560313360516) (lf 180325276237832) (lf 1925227) (lf 3187075)) (node (lf 95119098552453) (lf 7583965201) (lf 2056403) (lf 2064547)) (node (lf 1433647) (lf 136354476007636) (lf 3326223) (lf 126458870415456))) (node (node (lf 92918464454789) (lf 21475344432) (lf 1859683) (lf 3539287)) (node (lf 1543675913) (lf 1679437) (lf 139104396091597) (lf 126453501706256)) (node (lf 10847144904496058220550) (lf 6107619411) (lf 140754200363192) (lf 14228553812)) (node (lf 16040452263) (lf 1810525) (lf 3227941) (lf 16913317990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xec2409c2b90761 0x1a2a214c2bf0852 0x205e2f788158dae 0x8bc12a481988aa) (w 0x20761bc83b29037 0x1a6240fc5570b51 0x208e35f88218dc6 0xeda412c53b0926)) (q (w 0x4242f585d90cea 0x19d2216c42d104f 0x20ae32788298dce 0x169a416c5650975) (w 0xe4157482f8a22 0x16541d183a509f2 0x17aa418c3850b16 0x20d61d988339052))) (q (q (w 0x20de2ca855f0749 0x40241cc6e70dc9 0x8d408c483b81a2 0x1ae4305483d846e) (w 0x176437285aa8c17 0x1e4427c8784907f 0x120425448418f1a 0x1b9437386d09087)) (q (w 0x1b542b948458ae2 0x212634588478ba2 0x212e33a86e70cd5 0x1a1a426c6e10cb9) (w 0x1164427c6e50dce 0x1764365855a90a3 0x176437285a88d97 0x1a9c362867a90a7)))) (q (q (q (w 0x215e2ac849090ab 0x1a2442cc6e30cd9 0x20fe41f868690b7 0x18f4347c6910d1d) (w 0x1a3c22b485d88b2 0x11141e4485f8dde 0x218e2ab85a490c3 0x1a2422d48658762)) (q (w 0x16a2433c66d0b9e 0x1b4c2b9486990a2 0xde41cb866d0b9e 0x5943f781d090d7) (w 0x9b2436c14d02ba 0x211c31c486f8b1a 0x9fa439c27f10e3 0x21d637285d90c6a))) (q (q (w 0x10ac22b48778b4e 0x21e6137827e88af 0x21ee35086e70d79 0x116243ec4f90b39) (w 0x1a14330487f9092 0x22060df82e90c42 0x902441c18704ad 0x6a442c0d70466)) (q (w 0xccc432488781ae 0x17343114889865e 0xe0c1d24623837e 0x22362c681d09117) (w 0x16aa42ec85d04fd 0x17342f4488f8a22 0x1d6c3da801a8bd3 0x224627f859c8f6b))))) (q (q (q (q (w 0x224e34d86c50cdd 0x12fa44ac491072e 0x60c12c48978312 0x21d643a85aa9133) (w 0xea2433c8670731 0x19c244dc2450ace 0x13c42ce46718d22 0x1b5636b86d4913b)) (q (w 0x1a8244fc8590da5 0x16242d446a18dce 0x228e2b382569143 0x6fa452c58b07f9) (w 0x174c36c46218c42 0x14aa453c6c30ade 0x143c2d548a98682 0x140410f85529157))) (q (q (w 0x1b9440f83b2915b 0x6a372c5d90cea 0x95a38ac70d0e2a 0x221a457c14f02a2) (w 0x164c2b4488781b2 0x22ce37186109163 0x22d630986d70c71 0xec245bc58f0ad1)) (q (w 0x176433a88b98856 0xba442686b49177 0x22fe13988bd8a3e 0x1bac460c6d70cf1) (w 0x9d413f48c38762 0x231e36b8652918b 0x116416f88c98d16 0x174432982de9197)))) (q (q (q (w 0x233e36785c2919b 0x184a468c0070c3e 0xffc1d448d38dae 0x1c467865e91ab) (w 0x99c2c848cf85d2 0x235e11b856904aa 0x19aa46cc22f0485 0x1b8c32848db9176)) (q (w 0x16342b448dd8cda 0x213c2d448df8472 0x9d4218886891c3 0x172e2e685ca90d3) (w 0x12322e6c233018d 0x1a641c988e38ab2 0x90234cc5cf0cda 0x8d42b448e5845e))) (q (q (w 0x19f2474c58f11cf 0x10ac22a467d8d22 0x23b611a81d091d7 0x19d42ec868708a9) (w 0x162c2b445d98762 0x23c61ad845891df 0x1522479c35b08b5 0x15f247ac55103ae)) (q (w 0x1ec46548f787a6 0x10b247dc35b11f3 0x1a4432b442d81d2 0x67c16f861711fb) (w 0x17d247fc21106b6 0x240608585f58bae 0xb7a466c07b1199 0x384084490380f6)))))) (q (q (q (q (q (w 0x241e14c8398920b 0x241a484c2990725 0x170c003490b81a2 0x237416d45c38b8a) (w 0x236c1ca45c58732 0x22cc33648db86f2 0xa641cc819d1167 0x243e0bb819c921b)) (q (w 0xb7240cc8190215 0x1ec47f48dd91ba 0x244e3b687f11223 0x154248ac29905b9) (w 0x10c438c49178696 0xe2445b49198856 0x13ec0e882fd116f 0xb7248dc4e909fa))) (q (q (w 0xa643c2491d80f6 0x248631186ba923f 0x412491c4f10a99 0x324120492581c2) (w 0x24a6103827e924f 0x53c0c688ed04a9 0x24ac128891a9257 0x13a427e814f031a)) (q (w 0xbbc17888d684a3 0x127401d801b055a 0xb62128c2510936 0x116c34585d10ca6) (w 0x246e117823e91af 0x184e22d88150c25 0x8d440ac2670ad1 0x6340a781d11256)))) (q (q (q (w 0x175e2eb8618925b 0x116a30cc18503a1 0x174632985d10d16 0xd6c16f492f85be) (w 0x1712499c07b1263 0x23440df45c586b6 0x24d6068810a91a3 0x97c46c493780f6)) (q (w 0xd7430981989273 0x1ec47f8705041e 0x1ec47f878c8333 0x554149849e8c27) (w 0x24f61ad82d89277 0x123230fc61f037d 0x197c174493f8aaa 0x1b0e36286c28cbf))) (q (q (w 0x116c29d89418d1a 0xd6c14c88d69287 0xb624a3c76d128b 0x163447349498532) (w 0x154447a81f303a2 0x19408548f5829e 0x253620488669297 0xec15683150b39)) (q (w 0x2a40cc494f8936 0x16742a583ff0622 0x254641086508333 0x1fc414c891d0926) (w 0xcc0cc84f109fe 0x24440aa8173005a 0x666281894e8067 0x1dd410983611049))))) (q (q (q (q (w 0xa6405480330dea 0x244c0fe81f3005a 0xc7c18981d102e6 0x53c278850909fe) (w 0x1634277815502ee 0x1ec068890c8067 0x152448989450eea 0x167415983ff0622)) (q (w 0x13bc17e81990066 0xa3412485690b16 0x5541c781770566 0x15f41dc857f034a) (w 0xb1425a84b70966 0x19642eb819c8067 0x184c3b04199923a 0xacc0bb81a504be))) (q (q (w 0xd8647e82d8834b 0x69601985ad0349 0x202412c0370481 0x10244a3490d805a) (w 0x17120b6c16d128b 0xc84149840901a2 0x15a42c9858b05fa 0x1dc0b6801b046e)) (q (w 0xa3405283750dea 0x74c3b9844f0566 0x2512052c1db03b2 0x31c1c780df02d6) (w 0x95413d813101bf 0xacc146801b046e 0x5a43b041318386 0x37a0b4c1771222)))) (q (q (q (w 0x29412a809d026a 0x5a400d8131046e 0x24443b9818d125a 0x16b40bb814f0566) (w 0x160c1e083b9121a 0x12d41628033034a 0x27614680610966 0x1ec48982990331)) (q (w 0x184c0b5892c814b 0x2743ba8803014a 0x55425a81770566 0xee41e080330b5a) (w 0x62425981a50b06 0x27636286548067 0x37e08580a58be2 0xa4c2e7866d0731))) (q (q (w 0x251c22d849f0d12 0xd6c488840901a2 0x4d612f891a8263 0x4c20b4c63904fd) (w 0x12d425982b302ee 0x1bd2098c1890066 0x24c20b6c07b00ee 0x116a06fc07b01be)) (q (w 0x97c40d4199902e 0xdd6282849c834b 0x16722c9c40908a9 0x142628488f50622) (w 0x163417e81d10f1a 0x9242b484ef0b16 0x53c146857b04be 0x16b448d878c8b8b))))))) (q (q (q (q (q (q (w 0x12cc1e485c50afe 0x63416284b5096e 0x16b412f878c8b8b 0xee42e7c57d0b06) (w 0xef41e085c48c27 0x4c425986130b9e 0x21642f640338066 0x16fc2de80068263)) (q (w 0x16fe03d819c8b7b 0x1e422e2c4090731 0x53c12845cf84be 0x55449c879084a3) (w 0x185c085819d0192 0x195c2e985d50be2 0x1fd414c891d0caa 0x160c1e083b904a2))) (q (q (w 0x6243bc807b0b9e 0x1840bb82b3051a 0xb141c784b50966 0x24443bc4251901e) (w 0xacc01982510312 0x10241ca403382ee 0x173e068810484a3 0x34420482b311b5)) (q (w 0x175601987db0ba7 0x17c4309c6c50c29 0x19561bc88b88c2b 0x17ba46dc0e1076d) (w 0x243631c85ef8dae 0x1da2489c0c90209 0x5dc15981891222 0x16b401985d30fae)))) (q (q (q (w 0xb5c22d45d38baa 0x15f22eac10b0732 0xcc25985d307b2 0x942019c44f071e) (w 0xa3416645d381a2 0x15a41cd8598925b 0x7bc490851e8737 0x23c2490c5a50b52)) (q (w 0x1c408548f18d0e 0xacc48887609263 0x15fc12f894582ee 0x157c1cd49478966) (w 0xcdc124878d11ea 0xa341ec82cd05ee 0x12d403083ad089e 0x12cc2bf825f0afa))) (q (q (w 0xb360c48947096e 0x163417e850903a1 0x24442b487c70b16 0x1d9c1ec82c50772) (w 0x113c159828d0f8a 0x12d425b84b302ee 0x1e02124c14f0492 0x62412f824907a6)) (q (w 0x15f4019818d059a 0x1d9a124c4b30afe 0x5dc15981891222 0xcc12485ad0f8e) (w 0xe6e2188716859b 0xf2225ac0650211 0x6244a245098706 0x23d612485ad0f1a))))) (q (q (q (q (w 0x160a488c6df0bf9 0x15ec472494584be 0x18444384b3128a 0xb3447a828d029e) (w 0xaac24f42498492 0x15ee4868108859b 0x239247ac07b0211 0xa34443894784be)) (q (w 0xcc3e58061029e 0x1ec41340338492 0x253e0528108910f 0x1c3a47dc42b11f5) (w 0x1ec085495380f6 0x255e215876892ab 0x25661c382370ad1 0xce01982490f21))) (q (q (w 0x324124c9010d25 0x9a42b4495b88aa 0xd6c3e3426984d6 0xba4426868284d7) (w 0x257607083b4909b 0x15fa061c0c30719 0xc5c24e495f84be 0x9d42d44961893e)) (q (w 0xf4c2c149638872 0x67c30a810a92cb 0x1ec0cf496780f6 0x1eb4061856892d3) (w 0x30e27782fb09da 0x25ae15c8439076d 0x25b61da85590951 0x40a4b7c3d50b01)))) (q (q (q (w 0x24c05649719066 0x25d628885a492e7 0x1baa4bbc1310205 0xf5c2c049798dae) (w 0x13242d9857e92f7 0x7040e1827a92fb 0x260624284bc92ff 0x2407e4983898a)) (q (w 0x25dc1cb49858016 0x261e22183c692ef 0x209611788250269 0x6fc0ad89110c35) (w 0xe2421f83c69223 0x3cc1c583ca9313 0xa6442b83969317 0x263607987b490af))) (q (q (w 0xe524c7c0e10205 0x1282425c81d1096 0x21541da49918526 0x5cc11f4993895e) (w 0x1a8a0e1c1c30462 0x18412b49958dc6 0xdc3da499780be 0x8bc120891b0172)) (q (w 0x266e1a085289333 0x267628d851d1101 0x11d24cfc5590959 0x20ac16e49a187fe) (w 0x269624284ba9347 0x6424d3c6d70d81 0x159c451825503f6 0x26ae35e85389353)))))) (q (q (q (q (q (w 0x14da4d6c5110951 0x155425449af8a22 0x26ce449848c9363 0x1a924dac4f10b2d) (w 0x1b14353497992f2 0x19b64ca866c8d4f 0x26561bc891f072d 0x26de1b2844308f9)) (q (w 0x1ca24dcc2b30981 0x95a4ddc7db0872 0x95a4dec3cb0966 0x1a6a4dfc17701c2) (w 0x13142c1469b8d8a 0x194e4d386528d8b 0x9024d3c0930409 0xffc06485990ac2))) (q (q (w 0x124a4e0c393072e 0x9040aa8561136a 0x20a436849b5848e 0xae42b683b71387) (w 0x15b44e183b2938b 0xf4428449c786f2 0x272e14984909393 0xde42b6889f0729)) (q (w 0x273627c8596913f 0x12f24e7c2b90fad 0x1b6c2b649d180aa 0x195e32b869113a7) (w 0xb824e1c9c30ad9 0x172c00349d586be 0x121426184bc8b97 0x27660c7825693af)))) (q (q (q (w 0x4aa4edc16f0485 0x17e41cb8393023a 0x19e437386d70cd6 0xde414c83b30cea) (w 0x17e60ff8252823b 0x8bc40d81fb04ad 0x19e62c681d10ceb 0x144429c865305bd)) (q (w 0x120425549dd86be 0x2786368856c93bf 0x278e0bb826f04b1 0x1c16108820f0e09) (w 0x12b231fc6410c7d 0x279e15c89e58902 0x264a4f4c5870b35 0x15a24c9c5110572))) (q (q (w 0x2406e49eb817e 0x94a4f7c01113db 0x25e42d549f180ba 0xae428884af13e7) (w 0x1a9636b86a493eb 0x12e236bc4170749 0xde442549f7890a 0x17ee32085fa9097)) (q (w 0x12824fcc27510e5 0x27f62ca89fb8aba 0x16424ffc2990fe9 0x13ac295459189de) (w 0xb3e14682ce8a57 0xe32243c291090d 0xa2c156438d851e 0xabe14582ae855b))))) (q (q (q (q (w 0x642158c28b0561 0x13ac2944191829e 0x142e274850a8a53 0x5ca286c4e90a19) (w 0x5340b84173829a 0x5d60a6817482e3 0x266a454c4eb1151 0x138427b499b89d6)) (q (w 0x13d627084f489ef 0x5f20bfc14702fd 0x51c0c0417d828e 0x5260a4822c8303) (w 0xb0a116c2830545 0x5140ac42a3850a 0xb0e271851e82b3 0x56a241c4e50905))) (q (q (w 0x97c412415b828a 0x2096074896a8a3f 0x20c20e1c1cd0385 0x10dc444483185f2) (w 0x25ae271899c9113 0x1a2e4c5c9000d 0x171c00345c18b82 0x171e30d81be800f)) (q (w 0x7c20dfc61d037d 0x18b40a441f18c4a 0x187631781488c37 0xba20a4c6310291) (w 0x197417446258cb6 0x18be33082e88c5b 0xc32174c66305d1 0x199c19a430d8cca)))) (q (q (q (w 0xfb634083ec866b 0x156a241c6950905 0x1b9c19a455b8d9a 0xfb637383ec866b) (w 0x17ca2adc6e30ab5 0x1a4418645f38d22 0x17de32085f6861b 0x171a2f1c6410bc5)) (q (w 0x1b7c31245c78dbe 0x18c637086ae8c4b 0x6fa2e0c6e10b81 0x1b8431641bf8dc2) (w 0x17fe36785fe8c5b 0x1912304c6cf0c11 0x1b3c32546418d9e 0x186e367861a8c8b))) (q (q (w 0x1a300c6b90c01 0x1a142ee40078d72 0x191e34286468bbb 0x18ba2e4c6850b91) (w 0x18cc2ef462f8d0a 0x181631986048bbf 0x6a319c7ad0035 0xa3c00d42f385e6)) (q (w 0xa2e145801a851f 0x6a325c7350035 0xa0400d465b8f56 0xa36146801a8503) (w 0x6a148c2910035 0xbe400d42ed85da 0x19763b2801a85f3 0x6a330c7a10035)))))))) (q (q (q (q (q (q (q (w 0x1ee400d46638f2a 0x199e3d8801a8ccb 0x6a340c7990035 0x1e7400d46858f4a) (w 0x1a563be801a8d23 0xbf200dc6fb0035 0x1ce417e40198032 0x3e00782fc8d5f)) (q (w 0x1aba00ac01505f9 0x1d4c31942fd8ea6 0x121e0a984868c67 0x196a325c1430c95) (w 0x1cdc140465b8ea2 0xa460a982908503 0x1972241c14b0905 0x1d24330465d8e5a))) (q (q (w 0x198e39e86628cc3 0x199a332c75f0cc9 0x1d0434046678eae 0x1a163a686848d03) (w 0x1a52348c7450d21 0x1bcc00d46958e62 0x1abe49582588037 0x128235cc2ef1061)) (q (w 0x643da46cd89e2 0x1b3e403800f002a 0x166236fc1890979 0x1b8620b83a50abe) (w 0x8ce0b282330485 0x124427083091101 0xae43c346e3891e 0xe0415d85c28dcf)))) (q (q (q (w 0x1e1a379c3b3076e 0x21ca37dc78d0a22 0x58c12147358426 0x12ea3a9c22f0e73) (w 0xffc22a47658312 0x1e5614983a88efb 0x8fa3ccc0e10795 0x70c118879d806e)) (q (w 0xdf41bd88ce8387 0x1e961ad82e08f43 0x1eae20480d110cd 0x42c098c1310731) (w 0x1ec620480d10f5b 0x250a2e8c5d105c1 0x12423dcc4f306b2 0x3242ac824702aa))) (q (q (w 0x216441083990726 0x24ae03487a09063 0x16742cc81d71119 0x22361e9858083af) (w 0x250e0bc817b11a1 0x90401b81db02e5 0x16742cc8561047e 0x8c40e18240933b)) (q (w 0x228621288a09403 0xf2a501c4f30a69 0x33c0854a058abe 0x109e2138454940f) (w 0x282629c85a308b1 0x282e27084e30a6d 0x28360a381450335 0xe5a507c5f50d91))))) (q (q (q (q (w 0x1b245044a1181a2 0x1c2f34a098d26 0x284e02485e781da 0x4240cf80d3019a) (w 0x175c50685f50216 0xe54037892a942b 0x24ae20480d10216 0x285e31786b109ed)) (q (w 0x115250cc0cd0209 0x100421288a1109e 0x286e30986d8909f 0x10041c945778aee) (w 0x287e2128454943b 0xffc44e4a218802 0x109a511c45b0a76 0x38c08244278802))) (q (q (w 0xe52513c0cd144b 0x1a1c42c8839103e 0x912514c4550d12 0x28b60648a2b82aa) (w 0xe5c2488a2f845e 0xa1c14182890f3e 0x28ce2c685989463 0x287a3dcc4070f71)) (q (w 0xc640444a1f8806 0x32c0678a12946b 0x17d40858109033e 0x28de03d8a138bae) (w 0x254c5094a39824e 0x116451c81930862 0xd6c36e86db0d1e 0x15d436e85d7141a)))) (q (q (q (w 0x161c21085a892a7 0x3641404a398792 0xa144994a3b81ae 0x15d436d88fd12a6) (w 0x28f603d81a092a7 0x11243674a3f82aa 0x18fc4624a418896 0x290e21884590d26)) (q (w 0x284c34986c91445 0xd6c52185bb00f6 0x14b43d98759089e 0x32c2e4495392a6) (w 0x26b624089ac9447 0x1024495835108b5 0x122c29d47b98f72 0xd6c170848b8342))) (q (q (w 0x101c440492b80f6 0x22842d584530a2e 0x1ec14c82e0948b 0x29262788534948f) (w 0x292e204835908b5 0x422526c087015d 0x1d1a527c06901ce 0x29460a2814b091e)) (q (w 0x23d24a9c21112a5 0x55448d4a5381c2 0xa4c06488d494ab 0xd6c170810b08b6) (w 0x23f4347838300f6 0x15d436e85f50db6 0x295e218845891ab 0x175c5068a0b0f71)))))) (q (q (q (q (q (w 0x1a3c42c87f50bea 0x1b7436987b70db6 0x1f2c2ba86d90d86 0xe923dcc9530422) (w 0x23543dc4a598192 0x26323dcc9530fb6 0x1ee440848d581f6 0x7942d347b992a6)) (q (w 0xa0c1c9495383c6 0x7942d5498d850e 0x3240854a5b83c6 0x297e117824494bb) (w 0x1a408480490339 0x13d2530c5d70bea 0xc14531c6250d5a 0x13845314a6589c2))) (q (q (w 0x299e0aa819c94c7 0x124a313c5c70c4d 0x18943344a69804a 0x269e13c89a68cd3) (w 0x2472535c0250215 0xba2536c2850506 0x123c07684e50bd2 0x1b4c41086dd14c2)) (q (w 0x29be0aa8a5e8bd3 0x299406480b30bd2 0xd4c536810b0212 0x1b742fa87b900f6) (w 0xc9c2ba86db11fa 0x123a2f4c4250862 0x186c30f4a7189ca 0x116c2f484548c37)))) (q (q (q (w 0x17a62ba86db0d1e 0x672539c3531101 0x12b253ac147028a 0x7844ef4a778096) (w 0x34c0854a7983ca 0x1a6c36c4a7b80de 0x12042b9848f14fb 0xe6414f87a094ff)) (q (w 0x12a214fc98d072a 0x29aa198c32b0662 0x12453b498d80de 0x29de2fa86dc94d7) (w 0x18aa540c5730212 0x1204246462b8b86 0x29a60ab8a689507 0x124a542c34d0cbd))) (q (q (w 0x170a543c3070616 0x298a544c65f0196 0x12c16f4a8b8616 0x42408580b30bce) (w 0x10c4228819702ae 0x123c2728880951b 0x15d43698821150e 0x10bc5458a51151a)) (q (w 0x17d42f487b907c6 0x23f436988210dba 0x2a1e10485750db6 0x2a2e27a86230d65) (w 0x138c2d24a8d89c2 0x32452f4a8f89ce 0x17d40aa81970216 0x24820cbc5750dba))))) (q (q (q (q (w 0x2a342478a7f0aaa 0x20e454786d31042 0x123a548c5750da2 0xca42d28555151a) (w 0x20e436988211522 0x2a4618185750da2 0x2a44549c07b14e9 0x1ee45438459032e)) (q (w 0x1a3c36e85d70bd2 0x65e10485750db6 0xa241728a8d0919 0x8240cb87330506) (w 0x1ee42ba86d31042 0x17a6185848c832f 0x29aa543ca770ae9 0xe0c1d44a8d8902))) (q (q (w 0x179c52788d09523 0x116419485a491a3 0x13845384a95885e 0x2a5e01d828a94e3) (w 0x198254cc35d05c1 0x33c4684a9b81ae 0x1fb403d810b0166 0x189254ec79f0e8e)) (q (w 0x56c16f85fd069a 0x4034804b14c2 0x100c20588f5153a 0x1b7436d85f511fa) (w 0x1e7c3f682090aea 0x2a7e0648244953b 0x1a45308a2d0215 0x65c54e4a2d8bea)))) (q (q (q (w 0xb744c6822c953b 0xf3c159807b06a6 0x172a550c7bf0706 0x2634059815b14c2) (w 0xb7430281090216 0x2a84159864900f6 0x1e7c3a38a53079e 0x1b743df83830bea)) (q (w 0x26362ba86db11fa 0x2de06680b70729 0x10c42f380691269 0x29ec3cf8747016e) (w 0x26342fa85cf0bea 0x1a3c22a845b0842 0x1b7436986db10b2 0x10c422a45cf8aea))) (q (q (w 0x15d436d868f131b 0x65c54e85ce94c3 0x173e1498a90832f 0x1b742eb8a0d146d) (w 0x1bc0d04a378aea 0x32c5124a9d82ae 0x28dc52786210b92 0x175c54e8a0d0bea)) (q (w 0x2552512c5750dba 0x29c40aa8a5f0192 0x2a86139827e946f 0x2a8e2ba86dd0c7e) (w 0xa241728a8b0919 0x28dc5518a250506 0x283436988210bea 0x1ee42ba86dd0bae))))))) (q (q (q (q (q (q (w 0x3643324a25832e 0x2a1e5438104946f 0x15dc0cf4a8b8192 0x2a960708a809547) (w 0x2a9e08586150341 0x96a554c8fd0db5 0x28bc0d04aab831e 0x9bc2d44a2f8216)) (q (w 0x2a5e0a68a96955b 0x284a557c0f904b5 0x283453684550252 0x23f4347827f0212) (w 0x1b6c31f85f50bae 0x4a603d85750dba 0x28be2fa85d7145d 0x2ac618083050d31))) (q (q (w 0x1232559c6b70585 0x1b6255ac4e109ca 0x2ae62b98ab78d4e 0xda429082c50691) (w 0x96a1a4c44b012a 0x66a55dc0e102ee 0x96c03781771222 0x1c7411780f9145e)) (q (w 0x9fc137827504e6 0x15d436e863f0bae 0x28943a387ed032e 0x293c51388ce832f) (w 0xb0a467ca7b084e 0x205c08446bb8d76 0x233c02585e69223 0xa641a6835305ba)))) (q (q (q (w 0x1a3c47e8a7b148e 0x42408580b30db6 0x15d436e85f500f6 0x172c50f82e8919f) (w 0x10945324a258166 0x12442aa84811242 0xd4c512815714d2 0xb74170804b064a)) (q (w 0x233c3dd83ab0526 0x1ec084810b0192 0x1cfc3dc844f07ba 0x1b742fa87d30f2e) (w 0x1b4441c86d31042 0x15d436d868f11fa 0x18823dcc1970f9e 0x63425d48cf8412))) (q (q (w 0x8245394a658a46 0x1f4c3cb873f14d3 0x1154212845b064e 0x15d436d868f07fe) (w 0x65c3dc83ff0252 0x3c00a86808253 0xb820cbc7d50032 0x67a3dcc4591192)) (q (w 0x1a4a464c27f116a 0x2af603d845b1426 0x20143ac840b1101 0x10243e44abf8f66) (w 0x2afe1048abe9583 0xacc3e48383079d 0x28bc32c82df148e 0x1ec3f98451157e))))) (q (q (q (q (w 0x2afe212842f0842 0xf3c1598a73125d 0x1ecc40287590706 0xe4a539c20900f6) (w 0xf341bb82b311ba 0x1f241ef82990792 0x9fc139862091bb 0x67c0248a249587)) (q (w 0x17bc46981090216 0xb7414e8ac30c72 0xd4c32c86930c5e 0xf3c55e8a2f0566) (w 0x2afc46e838314e6 0x1094218872701f2 0x1d642278421085e 0x1ec3f987b3100a))) (q (q (w 0x220246ec1290fb2 0x2896181834d0806 0xa4c2fa8a5d1521 0x289422c87b90d26) (w 0xffc3d988050eb2 0x2896560807b0412 0x2a740cf80491511 0x17bc46981090216)) (q (w 0x1ec3178ac30c72 0x1ecc40287590806 0x1164181834d0fe6 0x1ec5128a2f0d26) (w 0xa7402588d0944b 0x42c05985d1125e 0x115434985f50212 0x28b42f345d180f6)))) (q (q (q (w 0x8bc3d9875904ea 0x17d4084810b0166 0x46c1f648d180f6 0x20e406788d1103e) (w 0x162403d85f50216 0x23461bd83928237 0xd341a9811b1101 0x1a1c51782090ba2)) (q (w 0x237451284550d26 0x1f643d988050eb2 0x46e094807b0fe6 0x166a094c5f51269) (w 0x3e439345d18b1a 0x24be0688a2891bb 0xba249ac29d05b9 0xa643d84a25852e))) (q (q (w 0x28b630981a09453 0xa32517c50f0b49 0xf1c07d80f30a3e 0x29ce1c183d30792) (w 0xfdc55eca010b21 0x16b426484870ad2 0x2afe446838312ca 0xe941d38315055d)) (q (w 0x2b0e00580d71583 0x165a562c2f5083d 0x299c48d4ac78b1a 0x2b2608585f10c26) (w 0x71c0e6827b04a5 0x29cc1cd4acb829e 0x28a412f822f1596 0x3cc28f86628737)))))) (q (q (q (q (q (w 0x70c13d4acd81f6 0x70e0d2867511ca 0x8bc5658a73159a 0x2202539c19304be) (w 0x29b422a82090802 0x1a2c55a8a75033e 0x17bc4108613013a 0x5dc08485ed0be2)) (q (w 0x8bc40d825301c2 0x1ee41a9834d04be 0x147c0b94ab58532 0x25fc565c25f1236) (w 0x2ad60c98ab5159f 0x1fd21cdc39b14e6 0x161c4294a738b5a 0xeec08485690bd6))) (q (q (w 0x10c413a81c301c2 0x257c2c084c9090e 0xe6c3f7871d14e6 0x70e12f822f0326) (w 0x6741cdc1550269 0x32408585f10c26 0x97c12b817711ca 0x14042cb43bb845e)) (q (w 0x3e41dd485383a2 0x23940648ac88777 0x70c07c825702ee 0x170a0e1c22f04be) (w 0x293e5278a2714f6 0xe9c564c29305b9 0xa342f880d9013a 0x38407b82b30212)))) (q (q (q (w 0xf4c56183c9078e 0x1ec0e14ad18706 0x13b42b441c38236 0x8bc1c18abf09de) (w 0x2b3c0d24abf84be 0xeec55f8acd15a7 0x108455a43bb8326 0xefc5694ab58776)) (q (w 0x64c55a8a730b02 0xca453443bf84be 0x16ac13f84591442 0x17bc41c86390d16) (w 0x2394064810b0bd6 0x28a43f687470f3e 0xefc07c81a504de 0xeee1dd825f0842))) (q (q (w 0xc541dfc00f055d 0x70a534c3a5074e 0x70e03d811b0776 0xeee21784250c5d) (w 0x29ce21784250cbd 0x24ba55ac3ff0f59 0xdec50e492f8812 0x2afe41c85a6943b)) (q (w 0xe8c1d383ff12b5 0xe924adc38307a6 0x1e6256ac38307a6 0x2b4439247998566) (w 0x17c404e89330eae 0xf2415980e10212 0x2b461c183d3078e 0x67c30ac6150211))))) (q (q (q (q (w 0x206c56bc17701c2 0x95a56cc22f04a6 0x2b3456dc8c902ee 0x8bc12f8ad904de) (w 0x2b22566c7c70422 0x10c42f8895b013a 0xf2415980e10212 0xe0c1e98ad1078e)) (q (w 0x241412b4ad1959a 0x18e40bb85ef15b3 0x28c256ec27f1192 0x194450a88591042) (w 0x1fc2328ca470cb2 0x282456d4a299452 0x2854117825f01f2 0xd6c328879f0e3a))) (q (q (w 0x194608d8a290422 0x28a4108835b10b9 0x19442188a1584ea 0x46c0e1807b15a2) (w 0x256c14987b89453 0x36449c4a3186b6 0x26f407d8667152e 0x97c4b284d712b6)) (q (w 0xf4c5618a31045e 0x1ec0c98acd0706 0x256c50a865092b7 0x46c514842100f6) (w 0x1b0c49541c38386 0x18e431d88d3118e 0x4ac08f84548ca3 0x24ae19b8372823f)))) (q (q (q (w 0x8fa487c90f04ad 0xf3a4adc151029a 0x28a60708a158566 0x28c6085881708b1) (w 0x2b361e785630979 0x200c00c80150ccd 0x2b6e06b828c95a3 0x121a0b4c5ef02d1)) (q (w 0x10c443a448789da 0x22bc4d44adf84ea 0x216c1ca43c5878a 0x902571c45515c3) (w 0xddc2e9479d8f3a 0x2b961f985908ba7 0x123c4ef81950a6d 0x123e1c5828e832b))) (q (q (w 0x2412573c5f50d55 0xe7c4ce4ae98bea 0x16b42c083d9128e 0x64c227825f0fb6) (w 0x282208dc1c30236 0x194413f82751426 0x46c3eb835b0422 0x1f3c3cb873f00f6)) (q (w 0x14440ca411b8386 0xcec29441958902 0x193632682a28387 0x1162328c0771531) (w 0x1db2509c2d90656 0xd345094a9984ba 0x2bae54f81049427 0xaba53cca7904fd))))))))) (q (q (q (q (q (q (q (q (w 0x5540db4aed862e 0x2bc6198845895df 0x12a2313c6270429 0x2bc4579c329064a) (w 0x2bd615982d895e3 0x2bde142828305b1 0x2be605680290155 0x2bee15080d30731)) (q (w 0x164257ec84908a9 0x1a3c36d4aff84ce 0x2c0e1ae84589603 0x2ac05680290111) (w 0x2c1607082588053 0x222583c5af0b01 0x2b40ea8031063a 0x16c42ca431d814e))) (q (q (w 0x47621c811c9613 0x16521d5c4170755 0xae44ee4b0b89f2 0x2c3627884a293bb) (w 0xeca4e8c05313a1 0x2c463438b0f9052 0x1152589c5570765 0xd6c43f4b119622)) (q (w 0x2c562d6858090ff 0xf2c1e4833f059d 0x10c44474b178716 0x250422d4b1984ea) (w 0x12640b94b1b8a72 0x267c4094b1d8076 0x13f40b5849c933f 0x12e401984ba963f)))) (q (q (q (w 0x2c86242849c8067 0x126a591c4cf0afd 0x17e2592c4c5090a 0x3d432e45f98402) (w 0xe0c1e54b2781de 0x36406b865c9653 0x8bc4f881a49657 0x2cb62d68b2293e3)) (q (w 0x21a43438557161d 0xae41db4b0f88b2 0x2cc602e8190965f 0x94c05c805d0cb9) (w 0x238422a405d84aa 0x1314242803291c3 0x2cd628b85a49667 0x1bcc07280eb0b95))) (q (q (w 0xcd259bc65f05d2 0x20a428b82b51112 0x215425443359072 0x12b259cc3b71113) (w 0x3840bb83b710aa 0xe8a59dc25504a6 0x1dc4ee4b3d8526 0x222e1e8888a93bb)) (q (w 0x25b24eac07713a9 0xb7a4b6c8290d42 0x105c2ce4b3f8c9e 0x26ce4d983969683) (w 0xe5a594c0fb1651 0xdfc5884b4391c6 0x2d1e42285a6968b 0xfae1f183eb0729))))) (q (q (q (q (w 0x15c436988591421 0x1ec603d87b09423 0x2d261d180390749 0x34420481310209) (w 0xa0c14282dc8263 0x171606885c49697 0x4e25a6c42b0b25 0x22ec3684b4f8406)) (q (w 0xa1449e48bb8ae2 0x15d436d88fd0506 0x13e4246879e927b 0x2d46144828309e2) (w 0x29f62b78a7d0919 0x11ea5a9c34b15ed 0x22ea5aac5b106e2 0xb7245dc287050a))) (q (q (w 0xa02554c5711552 0xed25abc019001e 0x195c5a54b599386 0x1d8c5a5c07b0caf) (w 0x2846508879296b7 0x11f255ccab90951 0xcfc1e54b5d86ce 0xf4c1e44b5f8792)) (q (w 0x21861ea886096c3 0xe9a5b1c3d70dad 0x9fa5b2c3a5062a 0x13242be4b67841e) (w 0x2dae262857c96d3 0xf225b6c63f04fd 0xf4c5b7c3c700be 0xd142944b718706)))) (q (q (q (w 0xf542d9857c96e7 0x2dde27c849c96eb 0x14d25bcc2ad093d 0x11d2411c48d1046) (w 0x4406d4b7b8842 0x13fc1574b7d8012 0x1dc0844b7f89f2 0xa1c14288b89703)) (q (w 0x1ebc11185509707 0xd741ad850f0df2 0xa1416c84a90696 0xf3a5c2c2890506) (w 0x81c4fc42c7858e 0x2d5e00a8b56970f 0x2d5a563c4f9158d 0x7742864b578f52))) (q (q (w 0x2e26242849e8a1b 0xe8c5c5c55f0b29 0x14e25c6c30f0626 0x1d8a5c7c21306be) (w 0x13342c14a6d94da 0x2e4e46386389723 0x16aa5cac2110a71 0x13445ad4b9790a2)) (q (w 0x1e9c39986269733 0x2e6e21084588c4f 0x1362292c5250a95 0xb3c1e34b9d8326) (w 0xa24141848c973f 0x2e8e1c483c89743 0x96a5d2c1890371 0xd2c23d487990f2)))))) (q (q (q (q (q (w 0x2ea62d8887c974f 0xe8a5d5c5ad0afd 0x62412b4bad882e 0x2ec6177844c975f) (w 0x25725d9c4c91755 0xffc2cd495d9052 0x2ede3048180976b 0x143d387330c35)) (q (w 0x12b42cf855b03d6 0xa2414382850952 0x1b4441486a10762 0xa1c14285710da6) (w 0x9745ad40058f2e 0x3843bd822f04ae 0x167c0c48b5a8b3f 0xa145ac80050f46))) (q (q (w 0x2562002c797050e 0x2a5c0e88b570b1e 0x127424d8161054a 0x2d5a2c7c7a90e6e) (w 0x13f427d81d111d2 0xb1416585230b1e 0x1cdc24289d70976 0x62426583830f52)) (q (w 0x12441118aee8b1f 0x19403b88210df2 0x1e7c2b886570da6 0xa0c26581890b1e) (w 0x163e5a587630512 0xb9617284f51741 0x2e142a68b510b6d 0x18c4172879f1732)))) (q (q (q (w 0x7ac1a5817d0c0e 0x12b457b82230a1e 0x1a8447e86f90952 0x1b4436d80771042) (w 0x1e8c2ba86570da6 0x2d2c3d787630b1e 0xa141e8879b127a 0x142b582890006)) (q (w 0x9740b288d88007 0xa1c0018a10800b 0x6433140038506 0xb963e28015001e) (w 0xf341e482cb091d 0x163e0fc8528891f 0x167e18583e305d1 0x5c22dbc3d70af9))) (q (q (w 0x16b443e41718076 0x12b40f5817c8c63 0x121436f46578952 0xe1c06b85cc8df3) (w 0x200c0078ad08e67 0xdc01581b291b3 0x57c10e81b68367 0x141c250407f80fe)) (q (w 0x1be626386f891d3 0x84413f88b51419 0xecc422881e927b 0x270e21c82751386) (w 0xae44f38855076d 0x27d41378b3a90ab 0x13543a587550572 0x52e0a58147099a))))) (q (q (q (q (w 0x42c506c0c911c9 0x2b4630b85f31423 0x52c395807b033a 0x97c1178145028e) (w 0x52e12f8a10828b 0x52c2f8861314e9 0x624129414b80f6 0x16a44ba826f0e96)) (q (w 0xd6c22c86871072 0x52c5d5872b0eaa 0x10ac12f822f028a 0x3845d7874a94eb) (w 0x1a1c41483b31026 0x155c3aa835b08b2 0x52c53a8bab0e56 0x10ac12f822f028a))) (q (q (w 0x147c32541458eba 0x1c2c0d289f101de 0x155c40f896304de 0x97c41488390766) (w 0x90405c864a8297 0x8bc0d289f10a3e 0x13c45284a7584be 0x161c11f859b02ca)) (q (w 0x9bc12f822f0b52 0x11541ff869714ea 0x52e215814b0d0e 0x1bbc2fd868f023d) (w 0x1d4a08fc4310de2 0x21543a541b38366 0x133421c87470e97 0x3ec0dd873f09a6)))) (q (q (q (w 0x1d4e070814700a2 0x1d2e0a384cd0e95 0x16bc3a1811f0295 0x10e412f874b0afe) (w 0x8cc39f8747023f 0x1d4c32580f30172 0x52e070825f0366 0x97c596893d0ea9)) (q (w 0x5160a2811a8367 0x25bc39d811d0e7d 0x4762d78b0707ae 0x1d1c08e81450e85) (w 0x1c2c0a5872b0366 0x9e40fd81f501c2 0x476137825f0cea 0x9bc13d811f1401))) (q (q (w 0x3d438580e10e8e 0x2e432580fb0e7e 0x147c12f822f0482 0x99c4f5411f823a) (w 0x6240e8864b090e 0x1d3c0a1815d030e 0x8444b3414b845e 0x5143a1897d0eaa)) (q (w 0x3240c8825f028e 0x47c12b814b0e56 0x47411f851f0482 0x2c1a0a3c25f045e) (w 0x5143a181b387ae 0x8bc120851f01ba 0x51c008872b04be 0x8fc08f82570296))))))) (q (q (q (q (q (q (w 0x8bc08e82410a3e 0x24f4395411d84be 0x47459681650eaa 0x97c117826f047e) (w 0x10b208ec75d14ea 0x42a08fc07b0572 0xa6424841458be6 0x52e06c8738828f)) (q (w 0x2a4a119c0fb1105 0x344543442d8aee 0x1c2e50f8a628aef 0x10b608e842d0eb1) (w 0x1ce62b78ab70955 0x5940e884871029 0x50e3a7814302ba 0x42a39dc25d1235))) (q (q (w 0x8fa39fc57114ee 0x206c33a80bf0286 0x97411782570312 0x50c3ce864a8287) (w 0x9741178257030e 0x58c01581b88287 0x1d0e0708a868c97 0x32408e87590286)) (q (w 0x50e07489c2823b 0x23923a3c9cb0751 0x47608e874b84ba 0x26923a7c839103d) (w 0x218c1d94753831a 0x474216872a8eab 0x10b60b58374823b 0xab2395c9f30955)))) (q (q (q (w 0x286c0ce4759862e 0xd74465475d8ae2 0x220e1a0892c90c7 0x269636f893d8976) (w 0x142a4e1c2610b05 0x16da0eec31f03ba 0x85c4b949cb8b5e 0x27ce2c4855a93d7)) (q (w 0x2a5419285571171 0x2946130857e9437 0x9fa53ac4d51385 0x6145b94a779412) (w 0xec15641858972 0x13fc1b585529527 0xe0c1e886d6956f 0x2bde4bc897495df))) (q (q (w 0x120a08ec11d0e5d 0xc7c28642898512 0x120e12f89f0863f 0x2e32286c38316c1) (w 0x13842cf472f8622 0x1ae620986b88b3f 0x285a4f8c011162d 0xbac5624a1789c2)) (q (w 0xcd621b8334958b 0x2b0a587c42b161d 0xc0c5584ac3870e 0xcd61a783349563) (w 0x2c5e200840705d1 0x288e08e80cf1445 0x2cee0bd80690339 0x16725a8c4870ad1))))) (q (q (q (q (w 0x97c2c04b57862e 0x245e287891696b3 0xed25adc3151525 0x2d8615c838101ca) (w 0x20725b9c4d514a1 0x6d2419c1051066 0x189c3154b8589a6 0xaba313c11d042a)) (q (w 0x12a2315c03b0932 0x2e662408b8d8572 0xeca5d0c5010b39 0x2c0422d4bb981ca) (w 0xae41da4bbb8ada 0xa5c279848c977b 0x36456d4bbf8ab2 0x7840f5853895b7))) (q (q (w 0x2cd62ab8b349783 0x25d25e1c3d11759 0x10cc2d2485190a2 0x10dc4404bc58b12) (w 0x1b6a5e3c11d0866 0xea21b0c57106c2 0x3a40844bc98ac6 0x116418184549797)) (q (w 0x2f3e2d6857c979b 0x248234cc6990da5 0x4744b54921823a 0x291608e8a4492d7) (w 0x1b8a4a1c11d1285 0x4742de46e3823a 0x1e08e80068b7b 0x1e822e0c11d0b81)))) (q (q (q (w 0x4742e547a1823a 0x170e08e85c28b97 0x18822e4c11d0b91 0x4743114621823a) (w 0x187e08e861e8c47 0x6fa2e3c11d0b8d 0x47437941bf823a 0xa7e08e829e8de7)) (q (w 0x22022f3c11d0bcd 0x47430d4881823a 0x233e08e88ce8c37 0x2a22527c11d149d) (w 0x47459b4a89823a 0x1f2c2d687c6823b 0x2f462d68b72966f 0x29ac2e4860d02f9))) (q (q (w 0x170c35b4bd38166 0x22e419682bb0586 0x13344e146b79026 0x2f5e416825697ab) (w 0x12140c484c70975 0x2f6e1ae870897b3 0x1caa295c52b0a99 0x5f25eec4810a22)) (q (w 0x2c1a5efc61f0c12 0xd6c29c4be187aa 0x3c00a869097c7 0xba25f2c7e30032) (w 0xc545ab4be78b96 0x16742c5841c96af 0xb40da4be98b2e 0x15842ca402d8376)))))) (q (q (q (q (q (w 0x18660a7861897d7 0x2fb624782cf0799 0x2fbe21b82b50761 0x12f25f8c0e91065) (w 0x23b20c5c18b0596 0x98412c82550306 0x2fce14a8be691db 0x26e25fac25d0295)) (q (w 0x6242604bf782ee 0x13a4277859697f3 0x126c549849c97f7 0x2ff627684e905e2) (w 0x25a25ffc1770981 0x13b4275890317ee 0x300602a892c97ef 0x1d9627684eb0ec9))) (q (q (w 0x13ac0c789970981 0x2fc3194c0389da 0x13bc3ce82410ad2 0x175c4b44c0589da) (w 0x62436e8773180f 0x202a604c56d02ee 0x1dc0854c0b97f6 0x303e4b787e2981b)) (q (w 0x94a4c8c1551321 0x25945fe4c1182ee 0x2dc41c18b9e97fb 0x25bc446841c973f) (w 0x1e2c1178c109827 0x175c51e4c11833e 0x94c5988254982b 0x305e15c82d89663)))) (q (q (q (w 0x13b427783830ad1 0x2a8a60dc22f1833 0x302425d4aa380f6 0x236a604c4ed09d6) (w 0x130446dc25b0566 0x307e0bb8968983b 0xe41564c218ee6 0x13a427785949847)) (q (w 0x12740b8849a984b 0x309e20e859a82e3 0x1f8c2d983710a91 0x13b427484eb0066) (w 0x13bc1bb85689853 0x81c6044c2b89da 0x8941138c29100e 0x1e2a604c1cb038a))) (q (q (w 0x27e43914c298236 0x30be1038445185b 0x30bc23e813d1859 0x1dcc1038c290fc6) (w 0x130c2a38545044a 0x89c60484c9100e 0x151e1d681cb038a 0xf443e282991239)) (q (w 0x30b461487e2985b 0x151c2ba86db11fa 0x130c3f787730566 0x89c60484c9100e) (w 0x151e1d681cb038a 0x1304551c1771545 0x81c27684eb0a8e 0x302426488070ee6))))) (q (q (q (q (w 0x151e0e581c5044e 0xa5c21980e517cd 0xf41d883b5064e 0x8bc6158903123a) (w 0x13043c582b3125a 0x1ec54e819f02ee 0x13b426f82f709d6 0x175c3b982070f52)) (q (w 0x23f436888290dba 0x151c3ea85730db6 0x132440384c30fde 0x72c0e282271812) (w 0x1014206865e8a8f 0x21b424e4c098b86 0x13a40e781cb0fde 0xe0c5e1486d89da))) (q (q (w 0xb643e282931787 0xe0c5a44c2d9292 0x23143914c2f882e 0x1b7431f820701f2) (w 0x1d9426688070ada 0x8bc3c54c318a8e 0x6c46188baf1867 0x300a618c5470eca)) (q (w 0x6c4618892d1866 0x13ac0c487650982 0x151e2a384ed05ee 0x300e27684eb17f1) (w 0x30c641785551719 0x1c0c11188030a22 0x20e435085470ff2 0x1b7431f8928986b)))) (q (q (q (w 0x144415c896c9253 0x23aa61bc5470ff2 0x58c3194c3987fe 0x30ac0708bbc8c67) (w 0x1fe412e822f04ae 0x1b4441487d50a8e 0x6e2615c78b0ada 0x97411782330c66)) (q (w 0x974117825701e6 0x2b62319cc2b0f16 0x18cc03281af045e 0x1e2c2b686dd0bea) (w 0x8bc0618256835f 0x201c13080c38f16 0x201c1eb83d5035e 0x1e944014633835e))) (q (q (w 0x1c0c0dc822300ca 0x231c248865102aa 0x120431b86391042 0x96231bc5470ff2) (w 0x1c8c1378ad981f2 0xa6431b88c504fe 0x81c1ec8bfd0fde 0x6bc40382610f8a)) (q (w 0x94a31bc6330fc6 0x207c4094c2b9866 0x18d461dc8291072 0x984615826f04fe) (w 0x18dc1e987d50856 0x1fe410386330fc6 0x270c0d788070a8e 0x1e2a0d7c1af100e)))))))) (q (q (q (q (q (q (q (w 0x170c539463384be 0x30ae03d88c88c6f 0x202a61ecbab1015 0x18cc61e4c3f8b5a) (w 0x72c0e281af044e 0x15242d8880a987b 0x1f8c27584e906e2 0x72c0e28225044e)) (q (w 0x8bc1324225835e 0x179a621c2591883 0x42c0bd80b30046 0x1ec0cf81a10212) (w 0x17d43d483ad188b 0x1b7431f88c50bae 0x151c3fc87730aea 0x81c61e8807035e))) (q (q (w 0x684011811c988f 0x146c03d8bcd0216 0x204c2ab837f0b4a 0x1a3c62387d50856) (w 0x17d42eb88291072 0x15d436e86d10db6 0x137c61e8807044a 0x151c3fc82070f52)) (q (w 0x267a0d7c1af0ee6 0x17fc30f42258572 0x30a4cfc1590bff 0x3a44134c3d92f6) (w 0x18cc1d68c3c988f 0x72c0e282270a8a 0x30cc12b4c3d835e 0x312407088869893)))) (q (q (q (w 0x151c3fc82b90856 0x18cc3b98c3d0fc6 0x133c6148772910f 0x6bc0e581c5044e) (w 0x2d643c54c3d910e 0x1f5461e87e307aa 0x7141138545110e 0x1b22443c1af0396)) (q (w 0x1f8c61ecbe316da 0x6c4103880b17c2 0x221c26a88030a22 0x31262a387f9035e) (w 0x9bc13a8ad90e45 0x221c0d88c4915b3 0xde44844c49835e 0xffc625c4170f8a))) (q (q (w 0x1f8c40585af184a 0x1a8442c86bd17c6 0x12041038b8d0d46 0x200c28884d30fde) (w 0x1fe40d7888709aa 0x228c1e748878a8e 0x31243ea4c4d81f2 0x310412d4887910e)) (q (w 0x9d456c872301f2 0x1c8e443892904de 0x95c12980f904f5 0x72c39181b11866) (w 0x201c2b781af039e 0x151460541cf910e 0x9bc582427b835e 0x27c0d88c35186e))))) (q (q (q (q (w 0x9ec4018229044e 0x72c0e2856f0da2 0x1f544438807035e 0x18459441af839e) (w 0x1a8411241b18322 0x18416741c59052 0x89648283cc839f 0x206a114c9a10725)) (q (w 0x1e2c12380c90e86 0x18fc103827f04de 0x6bc0d181a90dba 0x81c610427b8aea) (w 0x9ec2ba86dd0bae 0x68c09a427b835e 0x1e2c0d7827b100e 0x5dc1038c2a8347))) (q (q (w 0x1e2c241826f0ee6 0x68c0c8827b100e 0x68e2a381af0396 0x6c20d7c6330afd) (w 0x1a3c5a641b187a6 0x15543508b8c8397 0xd6c22c88510d0e 0x1fe413dc42b0a22)) (q (w 0x200c27684eb0066 0x6bc2d787e30b5a 0x151e14c87aa8a8b 0x1f145fe835b0fde) (w 0x200c2a287d512ca 0x6bc2d787e30b5a 0x172430641af8c66 0x202a391c6570a8b)))) (q (q (q (w 0xae44d641af835e 0x115e1ad8456910f 0x1a3c22b8c4b0fc5 0x2e6435186a910b2) (w 0x1f52482c51107fe 0x13bc2ca89051826 0x1fe427482fb05e2 0x200c26987ef099a)) (q (w 0xbc640581af09aa 0xb6217dc87b1719 0x2b6243dc48d12a2 0x20e44ef85ab02ee) (w 0x241622c86870d42 0xa643d5c35b0f55 0x24142108b9f0f8a 0x144426987ef05ee))) (q (q (w 0x15e413d87d506b6 0x200c17885af0fc6 0x1dcc26687f909aa 0x1a2a178c80b035e) (w 0x10ac22c82f1119a 0x13a4275854f0696 0x1fe43ea82b90346 0xbde0d788030992)) (q (w 0x175c0cf81770185 0x1f1414c82d90cb2 0x1c0c03c820f12f6 0xae417b87e306e2) (w 0x13243fc82f10faa 0xd2c0d784cf0fde 0x13a440184eb0a9e 0xeb461440c38346)))))) (q (q (q (q (q (w 0x200c26780c305e2 0x30fc0618c0f035e 0x175c60840c39006 0x10ac42e826f1412) (w 0xbde03d835b0422 0x184c2eb863b14ed 0x1e2c17b811a90bb 0x194c5f142f78912)) (q (w 0x1fe4149851105c2 0xbdc3f784c50942 0x1ec42e81a102aa 0x8440d784ed09d2) (w 0x30e061835b05e2 0x202a178c4f31101 0x30e06187e3160e 0x202c0d7857917f5))) (q (q (w 0x230c4ba40c38186 0xbde3528b8c835f 0x25d40d786eb0ab2 0x30a0d7c2b90a22) (w 0x92447940c38c66 0x18ce02d82ce8af3 0x1f52329c299072d 0x564248485d9836)) (q (w 0x10bc28d85a49187 0xdfc21983b0919b 0x19a41b149058572 0x394066810686c7) (w 0x24a621b865e8cd3 0xffc1bb87950f89 0x23ac409865505ba 0x1b724a8c42b0572)))) (q (q (q (w 0x1ec094c5750252 0xb84183845a9343 0x233c6224a7786a6 0x1ea426f84310776) (w 0x2c145da8454960b 0x175c27484ef12a2 0x42c06486d11052 0x1a3c53b86dd0bea)) (q (w 0x1ec2ba86db11fa 0x1f8c06188070ee6 0x2546401880b0b62 0x2a82582c42b1851) (w 0x2a863178881119e 0xd34583c9210b12 0x1fe42618b0508b2 0x18fc3d484df12a2))) (q (q (w 0x29dc36e86d11072 0x15d436d88fd0d1e 0x30c403877300f6 0x200c40585b10fc6) (w 0x12c012863692a3 0xd2c48182e108b2 0x2cc53b89510a9a 0x23f434781090216)) (q (w 0x15d436e86db0bea 0x13ac2d887e300f6 0x68c3d484e909be 0x202c06188071006) (w 0x48405146378ee6 0x17d42f1810b12a3 0x30c40385750dba 0xdc4381807b041e))))) (q (q (q (q (w 0x18dc2a7834b0ee6 0x200c0d184e909d6 0x116c1ff8c24960b 0x1f8c2ba86db0d1e) (w 0x18dc2a7834b160a 0x200c0d184e909d6 0x18de40580c3100e 0x170c14e80230921)) (q (w 0x4240858a8d0166 0xe5a582c4810f52 0x137c3d08299019a 0x285432b4b9f8f52) (w 0x2a1a50ac60901c2 0x1f141c18a150196 0x1c403585c3173e 0x1ea426f8a73160a))) (q (q (w 0x108424080c3100e 0x116a50ac42b0faa 0x17a61a982970bd2 0x204c1158c190fa9) (w 0x28841f286cb0f8a 0x8ae22a882907ce 0x2c1403582d50cad 0x8ac317865f0c1a)) (q (w 0x2bc42f48a1508b2 0x17d43d484df0902 0x1b4c41088590dba 0x1b6c34786d10d42) (w 0x8ae06188070aea 0x1fbc268886d0f15 0x1ac2e0862890db 0x1d9210ac21500e2)))) (q (q (q (w 0x21b411587f90996 0x202c2d887e30326 0x2f0c3ea46299006 0xa4c14c82b90f8a) (w 0x1c0c03b82e105be 0x1f8a381c34b06e2 0x1b6c47e87030456 0x13443fc87ef0ae6)) (q (w 0x18a42a5854f0996 0x200c40586370326 0x201c0d184e909d6 0x2cd41d841a38186) (w 0x2dc2f3422b864a 0x15dc085889f0082 0x105c3e28a7b01a2 0x13a4277859b07fe))) (q (q (w 0x216436e85f50f52 0x30c40385750da6 0x18fc3f1827f04ea 0x30c40385750dba) (w 0x202c0d187730422 0x18a606883ea8a97 0x172231bc5170a71 0xb82381c10b00de)) (q (w 0x2fdc3fc476580f6 0x1b742eb85390a22 0x1b6436186db11fa 0x30c40381a30aea) (w 0x152c10881a306b6 0x172a2a5c1a30ee6 0x300a3b9c0e501d6 0x200e1d887f90566))))))) (q (q (q (q (q (q (w 0x68c2c4837f12ea 0x21b641c88290a96 0x1fe42798bd90fdd 0x14e428885171102) (w 0x1ea426f84eb0a76 0x220250ac54b0346 0x28541158b0586aa 0x20a441c86c310da)) (q (w 0x137c2ba86d10db2 0x30c40381a30f52 0x1444401422b84e6 0x20a441c85ab103e) (w 0x152c0d185710da2 0x8ae11580c3100e 0x13dc60182b31859 0x285428882e70ff2))) (q (q (w 0x152c0d1853b0a72 0x137c31186b31016 0x2b6412e878a85cf 0x277c18284f69007) (w 0x6243fc8511135e 0x1acc173880302ee 0x152c0d184df0c46 0x23f436886a104e6)) (q (w 0x15c436c86c30db6 0x201a173c0c3100e 0x187a401c0c310e6 0xb9c401486d8a32) (w 0x8ae3f1822b0faa 0xacc3f7829710f5 0x1fe44408c0317b2 0x144428b85310a66)))) (q (q (q (w 0x16a42d585550b12 0x152c3d484df09d6 0x1b4441c81a3041a 0x9f406188070aea) (w 0x17c496422b8456 0x201c43f822a85cf 0x172a0d1c1a30186 0x42c07280eb0042)) (q (w 0x10dc21982e9020a 0xc1c0d187a909be 0x344435889f01a2 0x201c2ba86dd0bea) (w 0xc2c29a422b8186 0x13ae14b82d889bf 0x8ac3e284170b35 0x1f8c40584e909de))) (q (q (w 0x13a610686208457 0x97411782331809 0xf3a2a5c54b0f16 0x152c3ea47a9859e) (w 0x174c2b4422b8456 0x1e2c27684ef045e 0x201c2ba86d310b2 0x101c22d40c38186)) (q (w 0x68e21581a289db 0x8aa061c0c30455 0x30c3e2885d0346 0x170c49440c38f16) (w 0x68e07280eb0042 0x8ae193832b05b1 0x20ba277c2730c41 0x5dc257454b9362))))) (q (q (q (q (w 0x1f162aa84aa8f17 0x22023eac51112ea 0x7bc25543298652 0x3ac08347e383ce) (w 0x3a454347ef80d2 0x200e1f188d08ff3 0x1876273861d0d95 0x21ca365c3e70d95)) (q (w 0xde4128480789de 0x202e2b986d310b2 0x216442ec3790ca5 0x1872435c5730da6) (w 0x344435461d89ca 0x21ee42c865290d7 0x6740d081e10301 0xed4026819c9253))) (q (q (w 0x24a250ac0eb00d2 0x1ec303860302b6 0x3ac07285c10b92 0x29ec41483b1050a) (w 0x1b742eb85f50572 0x1b4441483790762 0x21ae43589c70ae6 0x1874481832705d1)) (q (w 0x3941418773000e 0x23f43688a7b075e 0x1fbc43583eb0db6 0xe5c18386dd0bea) (w 0x1b4c42c8379072a 0x14d440040078ae6 0x1e0038a868fdf 0x1a435c211033d)))) (q (q (q (w 0x56c0ce400781a2 0xec4169810a95b3 0x1b4441486dd0bea 0x1b4c42c8379072e) (w 0xb4c0834b358ae6 0x840854b9f876a 0x2e7c0d1810a97ef 0x1dc43b18b3507d6)) (q (w 0x1b4441486dd0bea 0xde41ca8397060e 0x1c2b986d310b2 0x233c403400781a2) (w 0x1b742fa89548347 0x17240a448078ae6 0x1b4441c8a8e8293 0x2e7e3b98a86966b))) (q (q (w 0x2fee14d82b517cd 0x15ca5fec2111415 0x2edc30f4b35966a 0x1f544f1888e976f) (w 0x19e606186789807 0x952602c18f0979 0x3022605c587155a 0x8c0d040d581aa)) (q (w 0x16241744c09803e 0x303e2d585a9065a 0x18a608c5050941 0x82c30f4c138122) (w 0x9c6138861e8417 0x2fea047c1ed011d 0xb720f6c2950576 0x1e325fdc2bb00da)))))) (q (q (q (q (q (w 0x180a60cc7830b62 0x157424d4c1b8c8e 0x1214261849a9843 0x1e1c420878d184b) (w 0x30c0e84c298f0a 0x1abe06186ae83a3 0x75a007c0c3001d 0x30c00a41d78186)) (q (w 0x660618018802b 0x29a2429c0c310a5 0x30c1df4a698186 0x23b606188ec877f) (w 0x116a061c0c30c31 0x3c34a46198602 0x30b607a82589857 0x203a619c2110a75))) (q (q (w 0x643324c358422 0x6400a8684986f 0x546154c3f801e 0x13f424e4c2b8032) (w 0x31162688c4182c2 0x13440b084fd0945 0x312e36185369893 0x313e00780190cb9)) (q (w 0x1652184c3090a69 0x29ac32b4c518626 0x1e12e800698a7 0x2e2262ac30105d1) (w 0x5461b4b89898e 0x3bc3304c37801e 0x86410f81d098af 0x31660b2873a8433)))) (q (q (q (w 0x316e13c827703a1 0x313a62ec4810cad 0x8bc5d74c4f802a 0x1dcc19282e898bf) (w 0x34c22c8a21179a 0x1a52630c2850856 0x61c6164c638172 0x319613681d0985b)) (q (w 0x1a425f9c29b17e5 0x172a633c0ef01ea 0x2e7a634c0cd01a6 0xa0c18382e917ee) (w 0xde4068889f072e 0x1b4c42c86dd0bea 0x227e21b84330ada 0x2e7e39d815d18b5))) (q (q (w 0x3525fbc2791131 0x12c1cb83930166 0xa144e386d310b2 0x20a41bc8bef0762) (w 0x27ca06ac56d0da2 0x7b43b981490512 0x354072829b0532 0x12c14286d30572)) (q (w 0x1b4441483790762 0x35644f89c70ada 0xa2637c899b17b1 0x227e2878bd90df5) (w 0x271e2d8836508f5 0x2d3a4f9c5190a6d 0x1b7c25d899b04f2 0x268e4d183b0969f))))) (q (q (q (q (w 0x31ae0a88baf0e99 0x30824d1c2b91345 0x308658584d109f2 0xb62636c96b0b55) (w 0x317c3fb43038606 0x5f432d84ab01de 0x18740a4860b003a 0x1e9c27284e3037a)) (q (w 0x52635087890ee2 0x1fda0dec0e51431 0xacc16087ed0df2 0x3ac0ac83b514e2) (w 0x18740a486010002 0x30b40de88290ee2 0x169c21c826f0e42 0x20842ad88390b4a))) (q (q (w 0x1b7436986d10bea 0x138c27383790ada 0x1c4d0877109ca 0x1ed2000c0d50f12) (w 0x12f2003c0f501de 0x52626680d5927a 0x14e20acc99b0975 0x31841d841bd9282)) (q (w 0xde433e868f103a 0x2d342048ae08583 0x1e74003455b86f2 0x3192300c001045e) (w 0x2ec62d86791132 0x1e7439d80dd02ba 0x1d6c117838f0c02 0x2f9a05dc0011022)))) (q (q (q (w 0x840868333007e 0x4ac09683970b56 0x17ec42c86ef0206 0x19fc33b867d0bea) (w 0x212c40e840d080a 0x1c9c21c827501d2 0x3441bc88e50176 0x37201fc0010f66)) (q (w 0xe3c47280b90a3e 0x16cc5b940bb807e 0x3945f98396821b 0x10dc25786a310b2) (w 0x27d428880eb0866 0x43440782b91326 0x1edc3ff855b0fd2 0x19e42b4433386f2))) (q (q (w 0x3740ae8487017e 0xccc28f813518b2 0x9bc0bb814f11ca 0x2ec62f81a504ae) (w 0xfc11780d1071e 0x2ee05c89ec807f 0x74410f8c010375 0x1b7c100899b0682)) (q (w 0x159412c84cd105a 0x26b2199c257046a 0x1b9c3c289950cda 0x1e3426684d30f0e) (w 0x1e442d7810d14a2 0x1e3c068855b0f06 0x15fa01fc001007e 0x5841ba410d899a)))))))))) (w 0x98412e878e86eb 0x1fc001007e 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,14563614787),(2,125906229469332),(3,1116980128896811128),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(20,62871669684270893737582734),(22,8560118009301034123397),(25,9187550532977523703905),(31,92915846799445),(46,57430765635247113562521640),(63,8560068465856640852101),(71,9961593115210722435078),(78,3481929),(82,2695449),(91,1531274456545288211),(93,116558367203463),(97,1040433780048076967),(106,8560329705974331129990),(111,508960088904769556),(134,1153058409308160169),(141,1026920227353051177),(142,6936846556150277352341345514569732),(143,463924093771915295),(148,8120868872),(152,53332018757654),(154,16711590052),(161,8120885279),(162,28789866504),(163,1603336999258464292),(164,75264155684703894810968198),(165,7859141737249454235781),(172,72544109506583723806933158),(173,160535408844804),(180,18858098736),(182,11275468809),(184,71335183677961894102401192),(185,1026915284316102788),(186,1026919682631049348),(190,1324083581899038726),(191,1324114368224616454),(192,1324114368627269638),(194,594281345077933878622146601127),(197,8560329705974398263431),(200,1035923583082487942),(202,911232080909486138256526188585),(203,981902380337037398),(204,154487894016080),(209,222109469851689),(210,136901949825174),(215,549501283859152983),(216,75264118741675602070536359),(217,1139547610023633080),(222,1589832798251384880),(223,26374651950),(225,131957436063918),(226,1860043277261791270),(229,235851754430549),(231,126457663250599),(232,102266259734690),(235,9445872497403173912738),(238,131957302001805),(246,262470492369558261266127536146),(248,126941269622481847775969294),(261,1783487581959626793),(266,277318517883936929756622225417),(268,1085469776657326242),(274,10331176599156310982664),(276,6896653158551950739426306333229124),(277,180326282944580),(278,11953940565911115702276),(281,968375086901174407),(292,23689592840),(296,1531277205324840980),(308,124258908332187),(309,1080980465311711313),(312,217710416355359),(317,62129319977047),(320,80273342496835),(324,1080990919531282601),(325,887298196832829572),(326,896305396087570564),(327,950348591616016516),(328,124804368744580),(335,6896281739058667973788143892611076),(337,12027736550504854511622),(342,116561924366468),(343,125358017388676),(344,125358554259588),(352,129661205300313452152791061),(353,13503521126143398363182),(355,8191322758109539254407),(358,8560320698775009263749),(359,126457663250566),(370,981901280825409620),(371,117661570228375),(372,15053020595190753755202),(374,923326993851793540),(376,279807396018245097444260462638),(377,932334193106534532),(379,1896075923175522391),(380,986377388634980484),(381,1661888742552256599),(382,119860593524899),(385,1477231810236170308),(388,13577312605486631723077),(390,129661279064764051601522700),(398,66800826099900788803485832),(399,138554573168781),(404,33551602609418087808122926),(408,1612345298024915023),(409,616563962926237340533601353878),(410,227056735150159),(420,8892371093253319286929),(432,66525822763076),(433,2271892347914856037619194541916176),(442,9335097462319832473769),(454,981902380739747986),(461,16711589925),(469,9335065929974743072916),(477,14942340134597927993410),(479,1026940575633998021),(482,69521167678161807784345734),(501,1531276106215890964),(502,124826092304153396034289690),(531,1585320401255964703),(532,12618036870511105556559),(534,9335097462319832539309),(555,1585329197751697495),(577,136901949825159),(579,15436906723),(581,7464659628802952667877398832029704),(583,69823657410009289765077124),(602,18791604246),(623,13577312605487504162893),(628,222108932980785),(629,1477236208484065350),(630,1585320400853270605),(631,27112849471),(634,200118633341004),(635,200118431940684),(644,999917878962200726),(645,1080994217999302828),(646,1121518367436087446),(655,16711590021),(658,77380144848956864486310063),(660,131957436039342),(661,596758434119235748101247860910),(674,1328598175166021636),(675,55531847458896),(677,115465624150921100168577086),(685,53332153114644),(699,8120868886),(700,508960090380992520),(701,21542125576),(711,131957436039345),(712,138555311210682),(713,193520556818517),(719,15053034108739421585474),(731,1153058409375604949),(734,1751936540138848260),(735,162730472685604),(736,1769950938648330244),(737,1787965337157812228),(738,186923486978116),(739,26106216494),(740,1823994134176776196),(741,1842008532686258180),(742,7748447747163028619411),(743,990910129816895557),(744,139104060407995),(745,186931137486933),(746,106398017173118718021640212),(747,3547433),(748,3579091739247999860806),(750,3318031),(751,3350799),(753,3547409),(755,25994340227052891329839108),(756,13135667103081949831245),(759,3449113),(761,3514649),(762,3547417),(763,3547421),(764,131403989008559),(765,3547423),(767,19663765550),(770,3350821),(772,3252519),(777,3481897),(778,19931512840),(780,1585320401323008069),(781,58277539201042),(783,26575978542),(784,27112849454),(785,27448393774),(786,14352044320389790793794),(787,277313379838496069447845986308),(788,186923352809557),(789,128106796458149),(790,14499618272979467206722),(791,14942340130748496445506),(792,1139547611097506012),(793,126457663250575),(795,1657386790648668208),(799,3547457),(800,3252549),(802,3252551),(803,3318085),(805,70124486754712069675851909),(806,15053002578593220976646),(808,180326417072145),(809,1531279404348096532),(810,1540284404713824326),(811,108209708004949294739423238),(813,80273342496875),(814,756685010740740136),(815,14610298737421724516418),(816,1026900988382969956),(817,954843394345042004),(818,138548264091780),(819,1080944183911415920),(820,1261055730123956232),(824,3514709),(826,101167217893526),(828,76473819184912146277613718),(830,3514711),(832,963850593599782998),(834,1035908187637710950),(839,3514721),(840,1008886589873487968),(842,98965845491844),(844,13909331475868269846596),(845,3481957),(848,3383655),(850,3449191),(851,3481959),(855,1040435979876663446),(859,465524889391372461626040760841045643771908),(860,9445872508950864920789),(861,15053047628335000698926),(865,3481969),(866,1121523316177961144),(869,15237452008780970213426),(870,1031448572636463213),(871,1117012568181407864),(874,3449209),(875,9335065929974743187604),(879,1044962122311188649),(880,9445872500154570547348),(881,881443836964103230413756284964),(882,1860038328989499414),(883,126455917502535),(889,119998505593084561080893444),(892,127008962560169),(893,131956831846511),(897,122414069709922598025052166),(898,131951059410985),(901,106389604687705569246150722),(906,711649014467035166),(913,7261357683376656222098046144528388),(917,4058747620860099018790),(919,9445872495206566863053),(921,959366236768223379),(922,66528037290001),(924,544996034964373542),(925,12148088996),(927,8120336392),(929,10134429716),(931,881479806750528373025441333284),(933,12148088980),(935,227055460048958),(937,1071984270167023791),(938,14094852763866106617878),(940,130306356584580),(942,544958097450631176),(946,180325276221481),(953,1842020080779714564),(958,193528878342238),(965,1612380483202375750),(970,990909030103941189),(972,972895731105456151),(974,101167217918085),(976,262468981064678267941168398340),(978,1477242806694608904),(980,69521425950599287017750662),(981,62128917225540),(982,414377899525832712),(984,53332018757673),(986,1116972980930379896),(988,436900846270709768),(994,1612356293946564646),(1002,14094924823110016024614),(1009,1612345298024652847),(1015,13577884562641187070032),(1020,66526292205588),(1025,1531276106215891012),(1027,8120508436),(1029,544988887064944660),(1033,1540287703718486098),(1034,1017928977325973682),(1035,2892057),(1036,436900847075622920),(1037,104465954152598),(1038,1540282755446382614),(1039,210013029818430),(1040,3416421),(1041,34156213174253781957345348),(1042,188023401275423),(1043,423386198426435592),(1044,3383639),(1045,2810185),(1046,1071984270166614182),(1047,1720442135448969278),(1048,126037305911851280644087876),(1049,423386199433068564),(1050,1265563178176757782),(1051,77380587570808037050065044),(1052,3383679),(1053,153937332322312),(1054,14631198875),(1055,194071185047614),(1056,130304208404580),(1057,1612349146651205702),(1058,3137657),(1059,3448953),(1060,2891897),(1062,12950091770787864870978),(1063,53332421550142),(1064,4501514517374382620752),(1065,77380587633869974691758242),(1066,3800484194429417340950),(1067,13135613059885548470292),(1068,3416405),(1069,2892117),(1070,1531279404482338836),(1071,1724931989905834064),(1072,9187491976835109216406),(1073,436900845599203336),(1074,14094852763866106617926),(1075,3579082728199984545812),(1076,67076719509535),(1077,1333127614860410888),(1078,217710886510698),(1079,1139515171880190106),(1080,2629753),(1081,8120680496),(1082,60479448268848),(1083,67077591777328),(1084,1441249748434731056),(1085,1878056575655624724),(1086,1153060609002873052),(1087,66528037576798),(1088,3911115110478942584878),(1089,131406002446470),(1090,117110337872019),(1091,1612350795918647383),(1092,1544795152240623686),(1093,1013430876867567764),(1094,1153058408234655928),(1095,1720437186975481918),(1096,1153060609002799309),(1097,2924885),(1098,30528992889958886600376340),(1099,1071984270166769833),(1100,855785096015585430),(1101,8117526766917120196756),(1102,140754468700269),(1103,1080989816731279471),(1104,210013231210558),(1105,116010826121366),(1106,9335052421375286984858),(1107,3022969),(1108,131407076188334),(1109,210022760693822),(1110,77380587593332631719485609),(1111,12349366422),(1112,9482765988852080984242),(1113,2793769),(1114,2629929),(1115,1017933926738911410),(1116,1540284404713799750),(1117,66526963753027),(1118,2271904730338006202848682145497134),(1119,2271904730338006202848682145497151),(1120,3449175),(1121,107605171299158485924904964),(1122,21475229727),(1123,3449161),(1124,279249567927812104),(1125,436900846270726152),(1126,1720442134777831503),(1127,222108462751785),(1128,1531274456948449348),(1129,3449129),(1130,1117010915222388856),(1131,436899746759098436),(1132,1080983771162443888),(1133,103370500236973927715029079),(1134,1117010915222290462),(1135,1139534964633067667),(1136,549492487162134590),(1137,1603340847750471748),(1138,12349513876),(1139,137454121795771),(1140,8449626711987856973988),(1141,193520556802135),(1142,9187334327205899813014),(1143,1139534965237235890),(1144,226506979418206),(1145,193521630584924),(1146,18790817814),(1147,1153058409375523029),(1148,436900846270726185),(1149,508960090045857833),(1150,3514697),(1151,4169401048307872350216),(1152,29058301960),(1153,180325276237865),(1154,188023401308247),(1155,1531279404817883156),(1156,1531279404817883218),(1157,186923755470933),(1158,2629913),(1159,89467299855024883839041544),(1160,23689609224),(1161,18791702550),(1162,1477236208819552264),(1163,9445818460804647608401),(1164,117658348167263),(1165,12349513892),(1166,180324605132841),(1167,125356405858373),(1168,115456917283212510542676046),(1169,8892402627796626964589),(1170,18791718932),(1171,101167217917973),(1172,89471357796387604540751878),(1173,1080987069898653895),(1174,117661570228358),(1175,53332622876734),(1176,18790645765),(1177,1477242806694625321),(1178,1477236207812411397),(1179,18791178281),(1180,136901345706132),(1181,1044961022798503973),(1183,1603349094557589572),(1185,32040334546326975309561860),(1186,136904768684213),(1187,16711590036),(1188,1477236208819634246),(1189,18791604244),(1190,436895898468384788),(1191,22078996488),(1192,10035389090457874210824),(1193,210014908588079),(1194,18790817812),(1195,963862685744357416),(1196,137454121820307),(1197,12349513891),(1198,1860069665071054918),(1199,140754200363189),(1200,1044961022799618212),(1201,210014908899359),(1202,1121523864994226360),(1203,26391030841364),(1204,162730942472230),(1205,499956189527375938),(1206,15237506057473788264470),(1207,1153058408905760952),(1208,188567720722440),(1209,62870636662092569238446216),(1210,1720442135448969310),(1211,3136315825084940058632),(1212,3137895),(1213,1153058408905744568),(1214,1121528813870391480),(1215,12819210398),(1216,1044962122512515238),(1217,1121523316177813670),(1218,117658348609669),(1219,8302007728900404797638),(1220,1013430327178879174),(1221,118761685827731),(1222,193520556802079),(1223,153941761490952),(1224,1062975421307985957),(1226,12544812889799421239316),(1227,109413756452999),(1228,9150413822407310622840),(1229,131957435981998),(1230,77380587534779237883355304),(1231,477406851953369092),(1232,8120868905),(1233,3800452665383399751688),(1234,70126220951341720818466950),(1235,8781442908838572581009),(1236,69521019982594984262156422),(1237,1855545176266244144),(1238,1612350795918647366),(1239,1657386792527913008),(1240,1612356293946564678),(1241,32644723813297375276466196),(1242,881490688558527355139562184772),(1243,77380144799408473029337248),(1244,1071983720075149383),(1245,138552827691103),(1246,576949881743031782161312530582),(1247,101167015452695),(1248,841876607301395186338562195524),(1249,136904768684201),(1250,544992186069606422),(1251,76473450434700800018735264),(1252,1013431976379195542),(1253,1139547610493493461),(1254,1153060609606951141),(1255,1080981565830127687),(1256,1044962122310688903),(1257,3506297),(1258,180327490813969),(1259,1085494519158849702),(1260,1040432680938946695),(1261,8449437547608159715461),(1262,508963388580560913),(1263,1612349146651205670),(1264,3375225),(1265,101165136601127),(1266,1612345298226036774),(1267,1612345298226176038),(1268,139104060407931),(1269,62870599741582824055120008),(1271,14228299911),(1272,1035946675980648595),(1273,1657386792527462447),(1275,1071984270167023814),(1276,8120565791),(1277,1130533264211607716),(1278,77380587570812985120686244),(1279,138553766617157),(1280,1026923531727184040),(1281,13577312605488041033805),(1282,1130522268155822230),(1283,18790547461),(1284,15938495839774628634672),(1285,202317723689008),(1286,12349513749),(1287,3023129),(1288,153943977402376),(1289,1585447395251576900),(1290,103374078441400680801665031),(1291,4021840617514677665858),(1293,115465403821309382422569039),(1294,1531277205727518788),(1295,23623114843),(1296,193520556793941),(1297,222655533981702),(1298,123314344765348847867699266),(1299,153937332396051),(1300,999917328869679127),(1301,99517748903973),(1302,1914056232663285768),(1303,210022760923230),(1304,436900846270316552),(1305,140754468700347),(1306,108313439215748),(1307,9298118379386046660742),(1308,115461677011617819485454398),(1309,959366236432547907),(1310,162730942472228),(1311,162738794266665),(1312,9150589481488032718968),(1313,53331683049503),(1314,520009944979183266291330922581280275546158),(1315,1477236208819634217),(1316,1657454962584436816),(1317,1585329197751640141),(1318,62871706577752443080212613),(1319,14647975849154721423391),(1320,140754200363177),(1321,18791718953),(1322,12349513765),(1323,193520556703775),(1324,990910679573217301),(1325,210013029539887),(1326,18791702536),(1327,12148048020),(1328,66526963793951),(1329,4132561614353581310018),(1330,1085495069049110703),(1331,1333156202162733064),(1332,68916815471344631917691028),(1333,1612345298024325127),(1334,22013083715),(1335,12147916837),(1337,14610298741271156064322),(1338,136905372663977),(1339,1585447395251560456),(1340,13209309965288424849455),(1341,153937332477957),(1342,544994935318528068),(1343,544994935452770340),(1344,8120352776),(1345,1603340847884836932),(1346,119687567288490562035482690),(1347,8120352788),(1348,262470492037476332790708486148),(1349,10000211990),(1350,1612345298225651719),(1351,25636462686),(1352,990910129817288852),(1353,116561924366501),(1354,1720568579890094159),(1355,108312969494662),(1356,1026922432013565992),(1357,68916630846242718391238756),(1358,1333121018260430853),(1359,99517749035029),(1360,96717976684280812919078953),(1361,91817341485097),(1362,10134429704),(1363,216195324518236168),(1364,66525151657992),(1365,1040435979473830023),(1366,210019539697758),(1367,968378385436033183),(1368,1878056575655616589),(1369,14610325770565971460142),(1370,995342251456626696),(1371,77380587593332632860598448),(1372,544996034964373574),(1373,104465550336023),(1374,76171587928187214358814888),(1375,227057339318334),(1376,8412688192243149996164),(1377,1026939476591943827),(1378,138553499295951),(1379,1153060609002873019),(1380,180333127974920),(1381,1121521663688933544),(1382,70126220933327874010955926),(1383,9187505474437905711262),(1384,163289826238472),(1385,9187505468939475075222),(1386,1121517267924459668),(1387,752184154120331272),(1388,89471284000404110582022148),(1389,7859209291242790887558),(1390,6789203493946868965384),(1391,60479649480735),(1393,3579091739247865643028),(1394,138555311235258),(1395,2941209),(1396,29059375112),(1397,1261107413412773910),(1398,130307430326404),(1399,1139534415213011092),(1400,13209454080476299665487),(1401,1612345298024800335),(1402,180333262274628),(1403,1616859344019447902),(1404,7674638256168252850309),(1405,1531279404817883141),(1406,66526963810396),(1407,138555311210687),(1408,3088737),(1409,193520556818449),(1410,34156065519225402529693742),(1411,63477127447133510563396591787107172393),(1412,9335178533710866424028),(1413,9445872513900143747292),(1414,1044961020786016365),(1415,436896997979709462),(1416,3579091739247999860758),(1417,1540298698834763798),(1418,1139547611097399480),(1419,123314344747336099095494722),(1420,1720437186975506463),(1421,4169459609949858037808),(1422,1049447026616762533),(1423,8892375604550803300525),(1424,1062977070912282788),(1425,1153058409979617464),(1426,1121526065091354820),(1427,756692158707171368),(1428,972895731307823239),(1429,7859128219301800099880),(1430,1139547611097505976),(1431,1540287703718486038),(1432,8486358059002610696360),(1433,1121527164602982497),(1434,8121049182),(1435,1157562007659872340),(1436,33249260510085932839911446),(1437,1333122117302255623),(1438,990910679573217349),(1439,226504764604424),(1440,1153060608667295957),(1441,107606942218116409841975316),(1442,3579091739248268337174),(1443,67078330368062),(1444,990910679573217413),(1445,8120721449),(1447,39881545964572134024422049456745341078),(1448,1126026365982359730),(1449,22013419587),(1450,76473450434700800018350225),(1451,140754468577477),(1452,140754200232117),(1453,121510263562405),(1454,77379554490087314904318097),(1455,972895731106570390),(1456,188023401275411),(1457,9335174021313602404500),(1458,972894631594926228),(1459,175926021529617),(1460,1153058409979633880),(1461,1153058409308528856),(1462,29058646064),(1463,999917878962176135),(1464,1121518367436087431),(1465,140754200436905),(1466,1121528813937500375),(1467,9335137996365948010660),(1468,70126147164364328817426564),(1469,9445746396616225063007),(1470,12080816263),(1471,1139543212782297220),(1472,18790662161),(1473,188022998622275),(1474,75264081708555524902273188),(1475,11879260191),(1476,1040457421158686884),(1477,1153060608667254995),(1478,1612349146651181143),(1479,202317723713553),(1480,1121523315305283753),(1481,2695489),(1482,1657386792661942313),(1483,495449291633590334),(1484,1612349146651205719),(1485,193529012559952),(1486,1117020816129425449),(1487,860287045972803743),(1488,1153060609002799277),(1489,999919528296767638),(1490,8560329682881567031432),(1491,9445746397716004733009),(1492,1139543212245655772),(1493,1139547611097530552),(1494,9335065929974743187652),(1495,1040432680939102358),(1496,1008928925903593630),(1497,1139547611097522360),(1498,139105000063069),(1499,477437638681616390),(1500,1540282755446358035),(1501,66526963794000),(1502,1540287703248683030),(1503,1603343596529541197),(1504,1657386790648406055),(1505,1139534415213011140),(1506,210014103625815),(1507,3911137633424881762350),(1508,1022438075987951764),(1509,153937466613768),(1510,193520556818509),(1511,1139547611097530584),(1512,139104932995241),(1513,59485042142220358107737827984432865284),(1514,136904701575337),(1515,8781695141205238923414),(1516,130857387729065),(1517,138548129570897),(1518,4169428086951623770150),(1519,477406851953385478),(1520,1139547610023649464),(1521,1657386792662081584),(1522,1008926177124515936),(1523,262470492037476332790507159556),(1524,9445872506202421362892),(1525,1153060608667254963),(1526,549710667369995814319500083332),(1527,188022327492687),(1528,423386199433142292),(1529,262470492295739758674184388614),(1530,959366238378991749),(1531,828758550046302358),(1532,1071983720075411625),(1533,1477228511097069575),(1534,202317723689001),(1535,1071983720075411495),(1537,115465624470698664615796830),(1538,1044962122311188615),(1539,238047488974886),(1540,1333091880732368901),(1541,14094442976987583791198),(1542,18790645777),(1543,1010274528383776625181474701374),(1544,9335083949869669654692),(1545,59847953106111429574983815),(1546,238047488974884),(1547,1477237308465479748),(1548,1157564204535644256),(1549,2662693),(1550,6937173413731375992848760355668055),(1551,162738928484393),(1552,77380587593330983257538729),(1553,116561924366485),(1554,1085497268072390852),(1555,76473782525634822069190860),(1556,882804490528145508),(1557,119860593524916),(1558,855785095612850311),(1559,9335065929974877429893),(1560,115465624150921100168716350),(1561,1657386792527724585),(1562,138554571628585),(1563,138553096519884),(1564,193528878342231),(1565,1860043277261791294),(1566,508967237542461488),(1567,1035947774888738918),(1568,8892375604550803234985),(1569,9150440842906704330902),(1570,1085493419445690537),(1571,423386198426509320),(1572,1085493417432424617),(1573,1914091971422289968),(1574,8191322751510926114975),(1575,981897982156013608),(1576,9445872513898734297293),(1577,108209708004949294739423255),(1578,123314344715804304164298818),(1579,8412431452974429012068),(1580,15369412777),(1581,105014904504479),(1582,108209708004950944006864902),(1583,1040432681140428950),(1585,810730956054904964),(1587,1008893737839919200),(1588,1842018981268070406),(1589,828755251108692070),(1590,115456216225864118448963646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695529,get4 s2695529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9040aa80c91129 0x148c25d4601847e 0xcd415a8b3e8c17 0x19b62d88b0a8c3b) (w 0x127233bc5111361 0xab2425c4f909a2 0x16cc2c24315862a 0x10844d1458589aa)) (q (w 0x127c3ac849c912b 0x26d444989c0927b 0x242442d84569283 0x127401c875890b7) (w 0x5740e84759893e 0x8c612082470462 0x2ccc592850f1491 0x5a60b481089327))) (q (q (w 0x2fca4d1c20d04fd 0x131c3ac49b5886e 0x27d603b82de93db 0x286620884191855) (w 0x27ca524c0011021 0x62419949f3841a 0x2b863b982e894e3 0x2f9a586c2931619)) (q (w 0x6240a44b258576 0xbde17b86ea967f 0x2afa476cc5b11d9 0x265c1464b4d84de) (w 0x3bc07a86649803 0x3196269858298c3 0xae440985551111 0x14442158889835e)))) (q (q (q (w 0x31c613c825a98df 0x19ca639c1890512 0x134c52849019202 0x436130810c98eb) (w 0x1b3a63bc4d30afd 0x74263cc59b0a06 0x2b8210bc21d042e 0xb6416e835500e2)) (q (w 0x2fcc1cb866f013a 0x21d2570c0e506f2 0x24b42604c7b8a32 0x31fe13a888e98fb) (w 0x7425f8c43917e1 0x96c2b282350c16 0x9845384c8198b6 0x2226288888894e3))) (q (q (w 0x4122c0c2610b01 0x212c3ab4c8381d2 0x3846014c85829a 0x20a435088390766) (w 0x216e1bc885a9807 0x1e324a0c2991281 0x31be3c3878318de 0x14a449681ff1305)) (q (w 0x321e3618be29307 0x3740c880b904ad 0x2072644c9ef0382 0x25c45de4c8b92e2) (w 0x2fce1418bf292e3 0x2a222dfc5d70b7d 0x292c510806906a2 0x17d4069810908b2))))) (q (q (q (q (w 0x207441486870cfe 0xa644d943518856 0x20e43ea481d8fda 0x1d455347d58d42) (w 0x5660ac84bc9367 0x4e409b84411079 0x1106285859a826f 0x1b6a2a9c4ff0aa5)) (q (w 0x14040e8483d8582 0x15742c68a650b3a 0x86c4b94a4b8b32 0x7fc0f9855092e7) (w 0x32360e88c5b04b6 0x15742c68a6503a1 0xec407589b4991f 0x7b60f68379076a))) (q (q (w 0x1ec06889011329 0x12745ab8a92936b 0x16b44e6855d0936 0x26d4549c4cf09f2) (w 0x26d63c78761071e 0x11d2590c4c31641 0x7dc1134c91888e 0x1aba0fbc0af014e)) (q (w 0x22cc1cb46af98b6 0x285a150c2a1153a 0x1a408448b3860a 0x9fc2e484ee80d3) (w 0x34c1a8863d01d6 0x10ac10882c1019a 0x143c59987848583 0x324e03d8a3086a3)))) (q (q (q (w 0x6346384c9586b6 0x149c07a898298e3 0x63413c875304b6 0x63c4964983898a) (w 0x325e29484bb0972 0x2b8264cc5050b39 0xbec3fb4ae181d6 0xbee27184e51416)) (q (w 0x15842c6898303a1 0x32524c1c5991932 0x145c4d54c998856 0x26524d5c34f066a) (w 0x13bc52249958912 0x1b0c3448be30a32 0x19bc42c862f1072 0x265420384010cd6))) (q (q (w 0x26ac3bd878910b6 0x10061ad842b0422 0x143c5f181cb0d8d 0x84420087851666) (w 0xde43c6844f18de 0x1e343bd87890582 0xd542778c0e8397 0x19a42e483af0ee6)) (q (w 0xa844bb8a47123a 0x2fec108837900f6 0x17d441c809d0532 0xa86339866b0cde) (w 0xb063bd8789132a 0xffc553893b0f59 0x1e3410887311306 0x1c4424284c50ec2)))))) (q (q (q (q (q (w 0xb043c2807b17e2 0x1e0c2d7878d075a 0x72e06887610396 0xde403d8ae112e1) (w 0x1e1c3c6877b0f12 0x222421980d10dce 0x8444d581cb0f0e 0x26d41bc878d0ec2)) (q (w 0xe32160c78f0397 0x239c13680c507f2 0x1b40cf40c5846a 0x2641018c7c87f3) (w 0xd451a40998136 0x10061178bf48137 0x317a203c3d1185d 0x16c455b466984ba))) (q (q (w 0x216e0a98c848d8f 0x8c23d0c2870f41 0x1384178423192b6 0x2660fe809885e3) (w 0x187249dc5611815 0x2a3c490461d869e 0x25de03d8aa69243 0x37462d80b904a9)) (q (w 0x246c28f824102d6 0x2b2a4c1c22f04be 0x97c28f82411912 0x260c38d4995845e) (w 0x13c462549b58e8a 0x156e2ad876a946b 0x97c5d98b2d1329 0x24043294a45871e)))) (q (q (q (w 0x17b443d87f0956f 0x10ac649810b06b6 0x194a43dc07b06f2 0x1f943cd87dd0542) (w 0xa861bc887b0fc2 0x95c3fd81770389 0x42c070835b0bd6 0x26d42158c8b1926)) (q (w 0x8bc2c182a1098a 0xeb41c783d904be 0x1fc2150cbf100f6 0x29544bb487b956e) (w 0xde4262887b0422 0x16bc4af825f00f6 0x1c9243dca450542 0x1c7a4bbc7571306))) (q (q (w 0x19624dac74d1306 0x95c16e8177180e 0x38407280eb17e6 0xae444489710866) (w 0x84430e82fb136a 0x257c43d84d712ee 0xde41c7825f045e 0xa842d78bf100f6)) (q (w 0x22cc29c42a1948a 0x169c298827e85f7 0x1742aa849304de 0x18fc41c869b02aa) (w 0x246c28f89410c02 0x194c339866b0cde 0x15fc262876d0532 0x2ecc3ba855b0b5e))))) (q (q (q (q (w 0xa84117825f06f2 0x124e62d825280bb 0x1c3c4c1838f1329 0x1cb41c7805d17e2) (w 0xd9c627405d8542 0x17602e81ca8543 0x20720e5c1651095 0x156e01f84e109ca)) (q (w 0x29444e185af07b1 0x156a300c3ad071e 0x174300837909a6 0x156e21c8c7e80bb) (w 0x96a300c189169d 0xfc160481d8ac2 0xfa160c05d100a 0x74243dc05d100a))) (q (q (w 0x10b46478c5b018a 0x2506117848518e2 0x1dda4b8c7fd0986 0x17d443d897792aa) (w 0x1741bc86530ce6 0x204c070897090f7 0xde41c783ad0766 0x7b416e49718eb6)) (q (w 0x7b603d82b916c2 0x5bc26180071281 0x10cc0f687fd1642 0x1c9c414809d12e2) (w 0x25dc5f885eb0be2 0x20141c783ad0eee 0x13e4160875b0f66 0x316402e887b0fe6)))) (q (q (q (w 0x174160887b0fe6 0x2506277827e83db 0x18f443cc17710f1 0x20cc2f9896701c2) (w 0x20ce3bb89770422 0x20cc0b289ed0009 0xe3c44487fd090a 0x2f1a419c22f06f2)) (q (w 0x9cc2d18b9506aa 0x17cc361863d04fe 0x1ddc4bb82110be2 0x20cc01f87b3100a) (w 0x7b440682c1100a 0x17602e887b0fe6 0x1720f6c5891101 0x1d40b4405d81a2))) (q (q (w 0xb063e2882e82d3 0x172419c5ad16d1 0x9bc2d5405d8002 0x12fc2b2850f04b6) (w 0xecc15980e1097a 0x10ac41488391172 0x25c651981d090f7 0x5400c800f0521)) (q (w 0x26d62ae85989307 0x27b664180e91069 0x207c2d28a95117d 0x1bc45e68a8f117f) (w 0x8244404a338d26 0x1a4c0bb819f143e 0x17c42fa887b0c26 0x42c1a683530bd6))))))) (q (q (q (q (q (q (w 0x1e243bd807b1926 0x28ca522c42b0ec2 0x1d82519c2870aae 0x28cc2fa810b00f6) (w 0x10ac2528a4506fe 0x16dc3c14a458a5a 0x16de02e877f0f1e 0x16dc2d685b10fcd)) (q (w 0x13243c745b7948a 0x20d408245b78b6e 0x13bc63d8620906b 0xe040728834948b) (w 0x1e3464c8760906b 0x3d40778694952b 0x16642af881d1692 0x9fc13782750e22))) (q (q (w 0x42c0bb85f30c7a 0x105c03d821112ce 0x1d843c183d70b5e 0x2a543c7877f0f1a) (w 0x313a2dbc5b700ba 0x116254ac4130836 0x1a4c3be41bd837a 0x116440b8104956f)) (q (w 0x2b86215893a9597 0xb5408e837f1171 0x30e245cc071069a 0x2cce2b886db0d1e) (w 0x7425a7ca1b08b1 0x201c3b04b69831a 0x1aba2dbc5b717e3 0x25409c46af915e)))) (q (q (q (w 0xa942504447888e 0x36c1d24bf58a06 0x162c1c289591692 0x258c21c8b12980f) (w 0x98463583329627 0x1b7a605c189094a 0x2cfe2668b3f00be 0x303e209841b0d9d)) (q (w 0x3841ad842b1595 0x2f44130878d0666 0xeb43c787310f06 0x28ca199c5b70312) (w 0xecc22c837f06b6 0x17d441486930856 0x16bc0864a338bd6 0x1b7c638899a821b))) (q (q (w 0x16644da85610976 0x6244d24acb8312 0x16642c38962934b 0x20e402e87c9082e) (w 0xd5429a4c2f8bd6 0x436086878e9873 0x17aa625c1c30975 0x10e464189ed0e9e)) (q (w 0x434199474f84ea 0xffc57e410d8b6e 0x1e0c5998a4a8667 0x1fe438849ed8e62) (w 0x1e34215887e95fb 0x27b64f687831667 0x21ec2ab837f117d 0x2f342b886d11072))))) (q (q (q (q (w 0x1dec3c1842b1092 0x624252852d0f12 0x12140b382cc9093 0x15ac42485ba917f) (w 0x21262db810d13da 0x143c25f882d11b5 0x155c40f85a504de 0x20e4414842b10f6)) (q (w 0x2bc2ae8c4a90f7 0x6dc0ed81d90b36 0x1b7a0ecc21d0312 0x2e9210ec291051a) (w 0x8741268c5b02be 0x1bda0afc0f501de 0x32044568c0d06e2 0x24942d887310312))) (q (q (w 0x236e20b8aca915b 0x1cd437b813d03b1 0x96c638826f18b6 0x7663c687310312) (w 0x11c409d8c070231 0x9e4101813708c6 0x8dc41686df1336 0x105c0c48565046a)) (q (w 0x236c085806503b2 0x1b742fa88ad124a 0x1743bf84170ae2 0x21242db810d15fa) (w 0x4de16480148233 0x4ee106851903e1 0x96c13784e904fd 0x17d408280e10c7e)))) (q (q (q (w 0x1884277813a83b3 0x176c303808b02fe 0x3ac03885c10b92 0xcd4082810b01ca) (w 0x1e243bd878d181a 0x1b442658193094a 0x15b436e85f50daa 0x46408685b70ff2)) (q (w 0xa5c1aa830c821b 0x13cc61c411989e6 0x197a0f8cbc505d2 0xecc379837f177e) (w 0x20a42158335061b 0x13a618782ae88c7 0x10cc317835509d5 0x159412944eb875e))) (q (q (w 0xacc287826f0982 0xecc1db8755103e 0xec22dbc8291072 0x16ac40f850f1372) (w 0x269402f86008ff3 0x180626384850df2 0x15842c38a2f1839 0x20a441c8aad0aba)) (q (w 0x143c43248498b0e 0x219637c8bd90566 0x682456c13d16a9 0x6414548db841e) (w 0xaac15282fd002a 0x6414783a8924b 0xbf400a800f077e 0x132c0c4887a877f)))))) (q (q (q (q (q (w 0xacc5e486de90f7 0x27b617082df0526 0x269416e82931791 0xba42e5803d0576) (w 0x26961d689ed06aa 0xb8416f82971649 0xa1414383b093db 0x1bcc1968ab28763)) (q (w 0x209a379c3b70eaa 0x2c4a517c06b0576 0x1ada556c8291072 0xdfc5e288a104e6) (w 0x1ade215834d023a 0x48c09081190f09 0x170c09e865f0c02 0x1e2403b806b0dee))) (q (q (w 0x1e3406780cb0ef6 0x1e1451282dc8c03 0x42426383af0ee6 0x10842198601134a) (w 0x1dec3c480c9075a 0x23f43c680cf0196 0x180442485988c03 0x1b4436d85f5066a)) (q (w 0x1c440c4856d0dba 0x1743bf84170286 0x3844f148498f1a 0x42413f8969134b) (w 0x1ec31f85f50bae 0x1d842b882110dba 0x4343c6884904ca 0x132c52548498f1e)))) (q (q (q (w 0xb72512c4170e62 0x1dcc1d782e90602 0x10dc03d89ed0212 0x2ace3bd87890866) (w 0x1abc49d85011611 0x23f455988f501c2 0x1b6c3c285f51072 0x15c45d486dd0da2)) (q (w 0x212451282650ec2 0x1c4408680cb019e 0x1dfc20b878f0286 0x21ec4f0484980ba) (w 0x2b842808594944b 0x23ac07083ff0d5e 0x17d441c868f11ea 0x15c436e86d10db6))) (q (q (w 0x2ccc51282650ec2 0x1e0c3c781430e22 0x146431045959092 0x3ac3b98a2303e2) (w 0x18044328785061a 0x20a441c83350d86 0x1b6c36c85f51042 0x15b436e86d30da2)) (q (w 0x50c388877b0f12 0x1743bf84170f1a 0x3ac0344601819e 0x9fc2778a2300d3) (w 0x84436e863f0bea 0x1e2430087610ae2 0x4342dd878d0ef6 0x28ba300c5950f1e))))) (q (q (q (q (w 0x48c47546af81d6 0x4342b886db0d1e 0x18042968c190f1e 0x7bc40f45958b2a) (w 0xece37987550766 0x18062d783d70dc1 0x1a3c53b86b708b1 0x1bce2158a8f11fa)) (q (w 0xece41488390765 0x1e2423183510ea9 0x20e4414842b0ef6 0x118e1088a4486a3) (w 0x3ac6058a230ec2 0x1a1c410835101c2 0xeb41ad84590d12 0x33c215877b0f12))) (q (q (w 0x1743bf86010f06 0x17ac08443518192 0x2db434943b38766 0x48c22a84ef119e) (w 0x1ec1d980eb1446 0x1dec3c48b730ec2 0x1e3425285ad0856 0x18043c180cf06a2)) (q (w 0x3242ca805d0efe 0x1e5416e410d821a 0x15b458088f286a3 0x104c20d8c2a8b2b) (w 0xd5443685388eab 0x2a12105c65f0416 0x1e565e68459143e 0x1b41db804911fd)))) (q (q (q (w 0x84c37a406d8576 0x20742cc42bb8422 0x13041a38062903f 0x188c35d40638592) (w 0x21261578bac8d77 0x21961bb85590e8d 0xea2436c0770e0d 0x3c00a828f01b6)) (q (w 0x140c49282fd0032 0x5dc0708854919f 0xb7a47fc25304aa 0x162c492494f929e) (w 0x240a512cb0b1842 0x1e1c3738b99122e 0x245e3c2876109b2 0x153a517c55f0745))) (q (q (w 0x1ec5e54a45868a 0x55c14e8490950b 0xedc4df89e68923 0x26fe15c88290d42) (w 0xdd410c852503a1 0x134427c855d0b1a 0x1496414882486eb 0x1ae441b84ff077d)) (q (w 0x105c5a48848877f 0x20de1ba8a24904b 0x2092424c0b901b5 0x157c5d64a258abe) (w 0x2d042cc8aed1567 0x225423a4acb81b2 0xeac1bb83650526 0xf5c20b8b63077e)))))))) (q (q (q (q (q (q (q (w 0xefe1b28c908757 0x289244ac4171595 0x2b2e20b85990e5e 0x2aca570c4cf1395) (w 0x105c5a08599092a 0x233c5c58bac9567 0xa3a467c417124a 0x2acc4e54afd85fa)) (q (w 0x2e844b84ab387ae 0x2c2e21c8c469603 0x412592c2230375 0x4343c34b33819e) (w 0x70410d802896ab 0x2dce064880696db 0x2e2e1a9840b08b5 0x68a5d2c20904fd))) (q (q (w 0x236a5dfca1f0c5e 0x288c0d148db80f2 0x1ec403810901d6 0x1e6c2b886dd0bea) (w 0x1c0a0d1c76b0fc2 0x1a4381ca23106a 0x15c436e85f50c42 0x2e961398ba49793)) (q (w 0x24725e5c21b03a1 0x20840ca4c078572 0x1b0c36886a10da6 0x287c31741958db2) (w 0x300a60ecbcd08c6 0x2222601c9750aae 0x201a0d7c1af0aae 0x13c424d488994b2)))) (q (q (q (w 0x30860c7825294b3 0x1cc2517ca2f0b31 0x6bc3b7495b92b6 0x22e4503811c9873) (w 0x22e652d827e823b 0x2f3422c8a1b0239 0x1d8c1d68957143e 0x20a436e85f50ee2)) (q (w 0x1b6c34786d11072 0xa743d24a1b8ae2 0x1bc503407380e6 0x144c15f8842940f) (w 0x20e44148b4e8a27 0x1b6c34786d1169f 0x20e45478bbf188f 0x1b6c3478bcd0da2))) (q (q (w 0x2ff44004bbf8ae2 0x20a41d88bbe97fb 0x2db25dfc5710da2 0x10ac5df4b6d8126) (w 0x311c2b84a1b9436 0x7bc1614bbf8856 0x16f432142c38b4a 0xddc59e82dc988f)) (q (w 0xeda59ec8130572 0x204c15c855918a6 0x108c20184549897 0x31ae2888bc498bf) (w 0xdfc30488cd0cbd 0x20a44098c4b0aae 0x312e41c8a8f0d42 0x31be2718b990fed))))) (q (q (q (q (w 0x1fbe27084e30fdd 0xb7c16c80210459 0x286c0c98c4a98f7 0x15cc36888290762) (w 0x15cc36d868f179a 0x1a3c5e68c4a98fb 0x64c2b686d10db6 0x20e46014c4b9436)) (q (w 0x1e1a641c9e11807 0x31f6215810d18fa 0x12340aa82931135 0x12042cd84f114fe) (w 0x29fe62d8c2c9137 0x22ee45d842b1895 0x17d45df8c5f0239 0x116436888290dba))) (q (q (w 0x15d436d868f179a 0x15d43688839151e 0x2574368411d8856 0xa1c3d185750cd2) (w 0x31f445d811d050a 0x30b462b411d9436 0x2c0462d8899050f 0x8c245dc25d1742)) (q (w 0x9740c181871536 0x281c5f341838802 0x204c5de843301d6 0x2dcc1d3837717de) (w 0x240c16e83010526 0x23f41ee807b16c2 0x1b4436d85f51052 0xeb42ba82b90dba)))) (q (q (q (w 0x1dac3f0879b0ad6 0x157c3a34813823a 0x120452f889b02aa 0x226e2e486208e8f) (w 0x204e08e88130fbd 0x1c440e881f30925 0x16344b18731122e 0x166428085610b0e)) (q (w 0x9942d884171682 0x1b4441c86a10ad6 0x204c2ba86db11fa 0x124e40984171752) (w 0x269c1a589f50de9 0x3243a345518aa2 0x154410d86f5181a 0x279c387850f02ee))) (q (q (w 0x2c0429282b91732 0x105c396876f0eda 0x208436e85f50b62 0x23f436886a10da6) (w 0x204c24985750db6 0x250a249c56b09b2 0xa764f38c6f053a 0x42411680eb188d)) (q (w 0x240c180829d140e 0xae403d8b61180e 0x20a436e85f51696 0x1b6c47e86d10d42) (w 0x2472292c05d0aea 0xebc3b989ed18aa 0x42405984370866 0x281c0ef88071792)))))) (q (q (q (q (q (w 0x1d343f58b0100f6 0x124c29287a30fee 0x1b742fa85b1082e 0x204c2ba86db11fa) (w 0xebe40984171752 0x1922249c421035d 0x42411685258ee6 0x240c1808551940e)) (q (w 0x26ba3a3c07b180e 0x26b43b6481389e2 0xa7460349178eea 0x23f441487f116c2) (w 0x1a8448b8b4b0db6 0xa7615c85750da2 0x26bc5ca8bc51165 0x8442888887066a))) (q (q (w 0x1b0c48b8b4b053a 0x1b4436c86a11072 0xa761d782b90aea 0x124417827317bd) (w 0x2e344b684af0aaa 0xae43b887750a22 0x2eb2459c8390d42 0x1743a349178ac6)) (q (w 0x1b742fa82b90912 0x22cc5a586db11fa 0xebc14e85750da2 0x13ae2758620853b) (w 0x18fc5d281091792 0x1b6c47e86dd0bea 0x1ec10889ab0aea 0x1fec3fb87a30fd6)))) (q (q (q (w 0x1d1e1d7829d0ede 0x22ce6198b0d0ec9 0x2fec4aeca230c41 0xd542a88807174a) (w 0x1ec0d081551166 0x23f436187470912 0x1b6431f85f50bae 0x8442ba86dd0db6)) (q (w 0x1dbc3d187f70ff6 0x15ac02e84db053a 0x3d412d429d875e 0x2e642d189c4875f) (w 0x120415c8c530e8f 0x226406b82309167 0x10046168c670d22 0x22663a28b9f04ba))) (q (q (w 0x4740a1871b0f06 0x269e2d18b9892c7 0x2d4c0018b7b0761 0x30345e981088763) (w 0x2a342a249c580ee 0x15165b087471166 0x15143a3c0711269 0xec435081930572)) (q (w 0x1b6c47e84170b62 0x15162ba86d11052 0x30344e2802505b9 0x108445686f700ee) (w 0x2e6461d89e70a3a 0x120435087110dce 0x1cec0aa86e29167 0x10cc2ba86d31042))))) (q (q (q (q (w 0x2e6461d851d0a36 0x1a8436e85f51166 0x23f420b85b10762 0x120436888290db6) (w 0x50c2ba81930a8a 0x22ea1d8c29d12c6 0x1c743c287490802 0x105c2d881430762)) (q (w 0x2ee21d8c29d12c6 0x2d8439145458702 0x29fc33346e38572 0x1d2c39d80d702ba) (w 0x1e34392825d0802 0x50c44387238eae 0x22ce2ba86d10d42 0x60c5cf828704b1))) (q (q (w 0x1c743c28a990802 0xec40a188b30e92 0x19b20c1c29d0326 0x14b442d8417106e) (w 0x1245ef42878b62 0x1a8415c896d095e 0x2e3427282730a22 0x30c21d8c5110d42)) (q (w 0x19b628886a11072 0x226438d43b18762 0xbec4f9471d8286 0x288c4984837841a) (w 0x2266303860d0b82 0x1b440a183b10e45 0x258c14381930aea 0x27aa0c1c29d0306)))) (q (q (q (w 0x1bfc0328371027a 0x16c45808b810212 0x4621d8c4170e9a 0x10cc32f81230242) (w 0x32c035830d0b86 0x4660828109003e 0x1e8c1d887fb066a 0x48641487eb0fee)) (q (w 0x35c0ae8a7f0d09 0x9745fb82310e76 0xc363a680e10802 0x50c38f87870242) (w 0x1b4436d85f51042 0xa742b686dd0da6 0x48608e81830fbe 0xc3408280c90009))) (q (q (w 0x17d40a1871f0f0e 0xa7409085750dba 0x48608680058306 0x47438e811d0345) (w 0x105c525411d8242 0x16c42cc41838b62 0xea458e8a5e8347 0x2e840c181a30abe)) (q (w 0x47420b85b1000a 0x53452f41838242 0x31c20c1c1210306 0xa320d1c70f164e) (w 0x162c27f84c1026e 0x6342cc859d136a 0x1cb209bcb010a46 0x35c06c8137100e))))))) (q (q (q (q (q (q (w 0x142d881830192 0x4de08e8121082e 0x157c2858b570751 0x84451e418383b6) (w 0x288c49885c883b7 0x188413989a2853b 0x46407580e5053a 0x1dc43b68775066a)) (q (w 0x285451141199052 0x1fc443288070c42 0x6740d081e10422 0x208436e85d700f6) (w 0x2ff436888290da6 0x5542ba86d90d86 0x48420b811914be 0x17d431f86db0da2))) (q (q (w 0x15d436988210dba 0x76208cc137023a 0x39414e822f031e 0x2cac3ba803d020a) (w 0x76606485f50ee2 0x1408c80c9100e 0x4dc09085750dba 0x15d436d88fd14da)) (q (w 0x4de0c783ae8233 0x7360e681c91601 0xc3608c874b0241 0x17d408280e10cd1) (w 0xc3406485750dba 0x46608c8121000a 0x3ac44c8a6f1251 0x129440381090196)))) (q (q (q (w 0x15d436e85d70bea 0xaac250430d80f6 0x8bc0d1433582de 0x2aac14741a38286) (w 0x9dc4738b2712b2 0x8bc0e8870f0b1a 0x46424281a30286 0x2d2c18641a3800a)) (q (w 0x297c0b5816f0346 0x68e00281190242 0x15d436e876303b1 0x68c0648ba9100e) (w 0x46408e8121082e 0x2a7c4034005800a 0x140a8814d0e5a 0x316409040058242))) (q (q (w 0x1dd2002c119000a 0x1dac3b78957035e 0x1a843714119875a 0x1c4343811d9052) (w 0xae4465845900d6 0xdfc20185d88243 0x68e067877305d2 0x1a4c5cc8a1f12d5)) (q (w 0x42c2f585f50d42 0x209c1a683530346 0x1dec3c4842b1196 0x1e0c373876100f6) (w 0x2cf20ecc7870f0a 0x20a404e836b16f6 0xefc2f585f11856 0x2c2c06487110216))))) (q (q (q (q (w 0x135c35c807b0756 0x1b9c2d783d71396 0x105c3c787870ec2 0x1ada0ecc00503b2) (w 0x208441488390922 0x68c08585ed0bd6 0xd341a9882701ca 0x120403d842b1196)) (q (w 0x1ecc40287f30eee 0x14b415c80050fce 0x1a1c3be899c861b 0x10ac12f822f137e) (w 0x279a1d5c76b0eda 0x3840bb810915ce 0x2c0462d867504a6 0x9021d7c22f1742))) (q (q (w 0x23921d8c3af073e 0x22bc56983af073e 0x209c070825f16b2 0x1ec0ec82b90856) (w 0x2c2c1d8871a875f 0x1d1412f8b59045e 0xeac15c807b075e 0x2c021d7c1d9061a)) (q (w 0x38433a88e5073e 0x97c5ac842b104e 0x1ec1d787dd0e92 0xae40ec830d0756) (w 0x1ddc47d880c861b 0x257c15c80050fce 0xc360ec830d09ae 0x17c4414809d1679)))) (q (q (q (w 0x42c2fa8ab70bd6 0x232c1a683530346 0x10ac1ee807b104e 0x1f9c3d988050eee) (w 0xc3415c83ad0b5a 0x16ec18643ab800a 0x68c085430d8756 0x17ac3d78801075f)) (q (w 0x26fc1a6835306b6 0xec615c88cb104e 0x232c1d8835b0fe1 0x1ec12f822f0856) (w 0x13ac08443b18572 0x18fc2fa88fd174a 0x6bc30e86ab0d52 0x1f843ee87e5110e))) (q (q (w 0x46403d83b10f36 0x4660ec83ab061a 0x287c186c34d1101 0xd4c31e8693174a) (w 0x42c51885f30bea 0x1e8c12f842b141a 0x1ff403d87df0fee 0x4640ec876f000a)) (q (w 0xeae5068a308233 0x17d461d870309dd 0x209c07586590c9e 0x32321d8c07b0572) (w 0x3841d889030696 0x73440287b3104e 0x1c9c117875b1742 0x1415c807b1616)))))) (q (q (q (q (q (w 0x1a844d3827e839b 0xec632c864f0c7e 0xec460382971101 0x10cc4568707041e) (w 0x1c9c0e68421086e 0x2c040ef807b1616 0x20143d98119082e 0x1fcc0ec84d90eb6)) (q (w 0x143fe82b90eee 0x240c09e8ba6839b 0x10841d887270e0e 0x8440d78b0b13ba) (w 0xae40e6880d00f6 0x143f987770ffa 0x1b820e6c119082e 0x7341eb83b1912a))) (q (q (w 0x169a0e6c11903b2 0x13c431784ef13d2 0x14dc5e28355069e 0x1a9c35e86ed172a) (w 0x84428888870d42 0x1fcc3bb87fd101a 0x16bc2d887b3100a 0x1408c8417039a)) (q (w 0x2c020e6c10d0233 0x1d6c2908523181e 0x1d3c06783b283b3 0x28cc08443b381d2) (w 0x2e943818620877f 0x1154349863f0bea 0x3ac6388b0107fe 0xecc39383bf01c2)))) (q (q (q (w 0x1294215822f00f6 0x1ddc3ad88050f66 0x4640e680050a5a 0x43c20183ec839b) (w 0x170c2d082f10702 0x9fc03680731866 0x20a446386c30c3e 0x1a2c34685190c7e)) (q (w 0x11640de86930d0e 0x8444d5842b06b6 0x20343f988050f66 0x7340028777000a) (w 0x1b62dd80050fce 0x1ce31f8839160d 0x1a4c3438297056a 0x10ac22c87b91196))) (q (q (w 0x1a4c0398686821f 0x287c104830c80e7 0x1a3c0d08b8b08b2 0x73631c863d11a6) (w 0xd4c0398a1f1541 0x1ce215810f069a 0x20a441c81570de5 0x10ac31a863d039a)) (q (w 0x394039c07300f6 0x464252807b077e 0x1ddc3f988050f66 0x1f9c036852d000a) (w 0x1ec1df406d800a 0x13244af810c821f 0x73603685ad0232 0xd6c108848b0f49))))) (q (q (q (q (w 0x826361809d0c26 0x95438d851f18cd 0x8bc56e826f04ea 0x844086807b04be) (w 0x73408c876b0fca 0x43c59542b580da 0x95424180e111ca 0x434252825f045e)) (q (w 0x1fc2087c11904de 0x3943d7880100e6 0x1ec56e83bf0422 0x1514106889a80e7) (w 0x1a1c31f882904fe 0x116403580710d26 0x1dd44ab835b0756 0xeb403987710ec6))) (q (q (w 0x434087822f04be 0x73415a8119094a 0x2254086406d80da 0x4642d783d70c02) (w 0x18c64b407380da 0x1c9c0c7800718e2 0x1ed44da89d10e9e 0x32406b80d90476)) (q (w 0x140868417075a 0x16640c18a5e821f 0x1b408784171682 0x1cc08c810d09ba) (w 0x105c08c810d133a 0x30bc542410f80da 0x316c2a182048307 0x26d46478099031a)))) (q (q (q (w 0x60c3938b410b32 0x2e840ec8777075a 0x1cc3ad81191602 0x43c0368417000a) (w 0x206c61089988133 0x43e1178add04de 0x55400380d914bd 0x184c58981a10e4e)) (q (w 0x17ac2f888291072 0x60e3bb80e10212 0x184c31e887912d1 0x73610885f10be6) (w 0x7c413f85a308c5 0x175c41c863b0d92 0x5540d0860f0c26 0x3ac3b98a5f1446))) (q (q (w 0x25dc50381090192 0x20143d98183039a 0x84403d822f0c3a 0x1fcc08680050eee) (w 0x26400285b1101a 0x1b608c806d00e6 0x1fba04cc25d0369 0x276a08cc80106b6)) (q (w 0x224c541418381b2 0x3c00c865a83b3 0xf441e34205802a 0x138c39c423b8706) (w 0x9d42f342b589ca 0x4142d3806b016e 0x17d442c88390216 0x15c436e86d30da2))))))))) (q (q (q (q (q (q (q (q (w 0xffc3d384e309ce 0x2de20b87c301a2 0x16c4186cb590f11 0xa6c03887ac8703) (w 0xe0440280b7816e 0x105c23487c301a2 0x344606438187fe 0x1c8409e87010767)) (q (w 0x17d441c85a704ea 0x1f0c2b886dd0da2 0x11d41ea83d1100a 0x1f4c27184e70702) (w 0x2da1c0c3650b62 0xffc40287c301a2 0x26dc4e383d507a2 0x2de3e985b10702))) (q (q (w 0x1fdc162898f079d 0xddc16882d70952 0x1b0c1cc83950a6a 0x1b642fa88590d42) (w 0x15cc36e86d30da2 0x34427284e309c2 0x20141ea830c8703 0xffc20b87c30702)) (q (w 0x20144538534861b 0x11e423d83d50696 0xe0627184e1061a 0x1c0439080f9088d) (w 0x169c5c7826f04ea 0x1b4436c88390d86 0xe042d788050ada 0x1b221c0c4e309ce)))) (q (q (q (w 0xcdc29b83cd15d2 0x1dc423a807b0422 0xf542d78581061a 0x1c82186c4e309c2) (w 0x2e3c13a8701027a 0x1b6441c86c30b4e 0x138c273856d0da2 0x20041c0830d100a)) (q (w 0x27da05bc7d3016e 0x2dc404430d8a42 0x127c03d8a66816f 0x1fdc0c484b30ee2) (w 0x159c12d81770962 0x138c1e683c90566 0x19a43d4438189ca 0x8bc11980f30716))) (q (q (w 0x1e7432d43bf84ba 0x8bc12e8233077e 0x104420c8204877f 0x2ff42d88b0087db) (w 0x169c137825b031a 0x1b4436c88390d86 0x138c27387510ae2 0x2afc3684463845e)) (q (w 0x3e4390857104ea 0x96a23dc4e309ce 0x15c40bb86d1169a 0x139c23187f7056a) (w 0x1dc423d822f09c6 0x1f4c3c483ed077e 0x81215ac0b71012 0x2e8c2af820598a2))))) (q (q (q (q (w 0xe2410243bf8792 0x1ec4a742058abe 0x38410283c70566 0x11d43b8834b077e) (w 0x2f841ea85af04c2 0x20241f682b5100a 0x1e2205bc7d3016e 0x2cd44028be104be)) (q (w 0x1f4c05b84211012 0x3cc07d865a816f 0x1c8407c8254840b 0x2a3c2d3843104de) (w 0x15a215ac4e309ce 0x1214261842d191e 0x1b0c25481190fee 0x15c436886d90d42))) (q (q (w 0x8bc27284e30ea2 0x1b1426981b08233 0xf4c4b2867504ae 0x2a3a0d8c22f04be) (w 0xacc41c83cf0842 0x20142b881190da2 0xe0208cc3830362 0x158c159807b1592)) (q (w 0x9741e483cd0ee2 0x169c15a842104de 0x1a8441c88fd151e 0x1b7436886db0bae) (w 0x139c40283df0ae2 0x1f8408c822f09c6 0x1c841088ade8233 0x31640b5877118b6)))) (q (q (q (w 0x2cb40d28801026a 0x138c3a8811904be 0x17d457541198fc2 0x10c413a85ab0de2) (w 0x3e4102872102de 0x8bc271811901c2 0xa6409841198fc2 0x384102814b0f86)) (q (w 0xad2098c25d045e 0x1fdc0bb89df12f2 0x9740988baf04ae 0x4643f6811b0ee2) (w 0x1f4c3f0822f09c6 0x2de05b87891012 0x203a08cc35b10a1 0xb3a098c7e90b66))) (q (q (w 0x52e1e483cb0896 0x14841e089971259 0x6c625d84bd04ae 0x81606880770e7d) (w 0xad6208858b0b31 0x23f40848a2905bd 0xe0636e86db0bea 0xefe48f8b430f09)) (q (w 0x1cfa1f6c0e10aed 0x1d63b486fd00ea 0x118e0a881530ad1 0x1cfa23dc06104b5) (w 0x1743c0448b82da 0x17433144918efe 0x4c3a084b1800a 0x1d226cc017001a)))))) (q (q (q (q (q (w 0x2084541407581a2 0x148e14c8a8289d7 0x238a2a1c3410a9d 0x20842ce839709e2) (w 0x20841df45d990b2 0x53c5b4460190b2 0xb9231ec4850982 0xb3a172c19700ba)) (q (w 0x2d72327c337002a 0x3cc14546b78886 0x1c12d46e381f6 0x282c40046e7845e) (w 0x42c020829e8de7 0x6da14fcafb020a 0xbe0b3849f005e 0x1bf624284c50971))) (q (q (w 0x1bfe49284150745 0x1e82380c55f1471 0xe641ca80410042 0x12b2010c1050216) (w 0x2a340848043008a 0x8dc07980c68087 0xa3c1e340458716 0x1acc27b44ad851a)) (q (w 0xd6450144f78c46 0x1c0e05c80fc8d67 0x209c07081a50efd 0x1d9c15c807b0856) (w 0xf6413d87c714ea 0xeba38ec3ad089e 0x1c741378c3b0bd6 0x232c413834d06a6)))) (q (q (q (w 0x1e4c53a876700f6 0x113c1ec842b0f86 0x9ec3e382b9075a 0xeac264826a875f) (w 0x10ac3bf825f0b06 0x1f045ea876700f6 0xebc1d6844f07b2 0x69456b825284d7)) (q (w 0x1f1c1088add04de 0x1dfc117825f12fa 0x9ae13587bd00f6 0x64c13589950efd) (w 0x23b40ae891a84d7 0x198a1d5c2610e7a 0x147c1d580f501de 0xeac4c280dc8757))) (q (q (w 0x1d2c3b343af875a 0x5dc42a471d84d6 0x8bc33482570f82 0x1c8c05c83ae8e47) (w 0x1c5c07484390e3a 0x1d9c13087bf0756 0x10dc0f8426b84d6 0x9ae135877e8757)) (q (w 0x14aa1d7c3d50b09 0x1ef2295c2eb061e 0x1d8238ec05d000a 0x1c8e3bf891f0eca) (w 0x1ce60a781530979 0x1cee3c080050921 0x2c823a4c2110cb9 0xe0c231474f89f2))))) (q (q (q (q (w 0x53c00980d488c7 0xc1c18140d582a6 0xc1e426843c8607 0x12723d1c36d08ed) (w 0xb623d3c153029a 0x12823dccaf3056e 0x13e425047ed8a06 0x170a3f7c153029a)) (q (w 0x112c17e47f7857a 0xcdc167484d8892 0x54c0a6896090a3 0x21e602685e690cb) (w 0x24cc44acb9304fd 0xeec27748998422 0x14d418587510e6e 0x165443f835b0b46))) (q (q (w 0x1ed42ba86d90d86 0x226e0098017001a 0x102c3a887371101 0x18fc13f820d085e) (w 0x21fc2ca86dd07c6 0x1d2461e440b8aea 0x3e445782610e6f 0x1c34009800d002e)) (q (w 0x1a0434285110862 0x34205875b0856 0x19723a4c013002e 0x130426682b31132) (w 0x4c00680170976 0x1cda3a8c153029e 0x4c0068017099a 0x1cdc4cd87388e6f)))) (q (q (q (w 0x14b43a487510a1e 0x1cde205875b038e 0x1a123a4c8ab0ea1 0x1a1c41c8749111e) (w 0x3400b873708b2 0x102c3ad835b0026 0x9d4557870c8817 0x1cde137814f02a2)) (q (w 0x48c47947498816 0x8242f8868d0216 0x131432e866100f6 0x1d343a480d50292) (w 0x53c009800d002e 0x9ec205889b02a6 0x52439b86808293 0x102c0098017001a))) (q (q (w 0x54e13d86848293 0x1ed2104c43110fd 0x225448e440b8002 0x16bc55983b08e93) (w 0x36c37043b187ae 0x16bc00680170762 0x5243a283d70ebe 0x3400b86948763)) (q (w 0x1a041ea8b590026 0x16bc1d8873d00ba 0x4c00680170ebe 0x1cb20a4c1490e8a) (w 0x5243da880704ba 0x3240098017001a 0x5340a8895b048a 0xffc44e848c8293))))))) (q (q (q (q (q (q (w 0x52434a43b18ab2 0x5260098017001a 0x1a12370c3d5078d 0x3e41e7473d8982) (w 0xf3c210887e8e9b 0x1d460a4828f051a 0x13343308a470cb9 0x1a1428780330dfa)) (q (w 0x20e44638c7f0b56 0xd6c22c86870d16 0x113425683d30cc6 0xbe4148844f0862) (w 0x9d40a482f3051a 0x144439e40338e2a 0x197410888750a1e 0x2f842d78581049e))) (q (q (w 0xf2c38a82750522 0xa3c370842107aa 0x87237ec149051a 0x1bf4332473d899a) (w 0xbcc17c803317ca 0x1f52019c14905da 0x1cf4342888f13c6 0x1bf641c814904c2)) (q (w 0x25a408480cd10f1 0x29ec03d8c951266 0x231c37e865d0422 0x1a1c34585f50bae) (w 0x198c1ad84590d26 0x218421083d317ca 0x49c07c83cf0796 0xa3417c82810066)))) (q (q (q (w 0x52414782ed05e6 0x143c5fc4033875a 0xa4444785ab0d0a 0x19744228149051a) (w 0x198a37ec8730422 0x10c45f283d10aee 0x12b407080f90e2a 0xa3417c8421079e)) (q (w 0x52414782ed05e6 0x2f92256c0330f6a 0x3e41e784450ea2 0x12b437e82750e2a) (w 0xbb4179828d05f2 0xcc3da8149051e 0x12b606880208067 0x1bf606680d30b91))) (q (q (w 0x12f425c81ff0a51 0x1cf61e983a683ff 0x2d623a8cabd0ad1 0x7fa422c22f1162) (w 0xa34148852d099a 0x65c0a9814905e6 0xbe417682f30066 0x6cc33248618292)) (q (w 0xfc331886117ca 0xcc0cb865b04c6 0x52417c82ed05e6 0x16440e48b3090f3) (w 0x8bc2b4889595fe 0x226614884a504be 0x97c11786c50ea1 0xf5c5d688990d0a))))) (q (q (q (q (w 0xa2c14788790522 0x7fa362c14905f2 0x14b4332806d098a 0x65c43c828d0522) (w 0xbe417682f30066 0x1b145f281530292 0xbb41798033032e 0x22520a9c14905f2)) (q (w 0xcc0a982e510f2 0x97c17982ed05f2 0x524147822f0ad2 0x131450046c58522) (w 0x15a436281ff0b22 0xa44296825f045e 0xb9443c828f051a 0xbb417c803302a6))) (q (q (w 0x19920a9c14905e6 0xbcc019819700ba 0x1b160a482f905da 0x21845f283d71759) (w 0xbcc14582f90cca 0x198c0a4828f05da 0x54c34a46c58d8a 0x1d46036866482a7)) (q (w 0x1ed4258c4b10cc9 0xbcc019819702a6 0x54e0a482f905da 0x130425c818909b9) (w 0x21e62218b6e90c3 0xed244ac43f16dd 0xfec00c48998aae 0x226e24282c50ad2)))) (q (q (q (w 0x31e2453c16f14bd 0x303c1d4855f070a 0x17408687c9047a 0x1ccc1c382689157) (w 0x149c49288aa915b 0x16342c581d10c7a 0x105c2dd48ab8eb6 0x130c24b859b0b2e)) (q (w 0x25643da818f097a 0x5ac0b784851156 0x1d6c62d86e69157 0x17c41088a2c8dcf) (w 0x130c542880d00f6 0x1f6403d8b0a915f 0x2042458c7770566 0x22c412e87d9021a))) (q (q (w 0x16f42fe815a9163 0x424024802301ca 0x1ec4b481a10216 0x1f8c53c48b38422) (w 0x18ac1d347e38902 0x1354592462b96ca 0x1c4035811c9177 0x185630a81a0823b)) (q (w 0x126a186c2c50619 0x84461e44fb89f6 0x239e1c1873c91c7 0xe0c01d80370e79) (w 0x744133825a8077 0x299411b89590312 0xcfc492473d81e6 0xe0c24783cb07de)))))) (q (q (q (q (q (w 0x12e41a283c6867f 0x1c405885c2891f 0x158406348ed80d6 0x1ac0248108818f) (w 0x24a6162898691f7 0x4ce0548133015d 0xb4c1688b9b0701 0x8b21c0c6db0d1e)) (q (w 0x101c42449318602 0x2d0249ac3830dae 0x255e5e1840715da 0x11d24acc43f1745) (w 0x24924b0c3650b66 0x133c5e749638892 0x25de2228bec92d7 0x1a2c36a85710f1d))) (q (q (w 0x261e39f878e930b 0xfbc19c83111855 0x116440b88f4931f 0x17fe2ff815a932b) (w 0x26661b683671855 0xf3441782b31361 0x18d421086a11072 0xbc24d3c27f10ea)) (q (w 0x1b0c4ef853702f2 0x18ec21a843b0d42 0x9d413f88750c6a 0x9ec5aa49b18422) (w 0x1e4459689b78f1a 0x1cc5e889b6937f 0x1e441d68491137e 0xd4c0d1824880e7)))) (q (q (q (w 0x1ec47c882708aa 0x21f41ff87550646 0x9ec15c878d0b5a 0x1d8421587890ef6) (w 0x1e441d6849100da 0x1cc130879116aa 0x68e26a8bce80e7 0x1434124c0f90e21)) (q (w 0x1e045cb84210862 0x129437d835b00e6 0x1e041e981a30f1a 0x52a0d1c79100e6) (w 0x1c4413080f9185a 0xe0c0d1826f04ea 0x1294039878107a6 0x68e13e8b1a8297))) (q (q (w 0x1e3437d835b0812 0x1dfc252879117a2 0xa541c948f98296 0x20e441785571102) (w 0x834344868710b2 0x10bc4278b1b08b6 0x213e1ad8511172e 0x1e243bd89b78812)) (q (w 0x23e647c814b0efe 0x242a2a9c36f0aa5 0x13e4420891f03b2 0x7663c6879109e2) (w 0x113c111855317d1 0xd740cc8c0c8aa7 0x10240ec85530dee 0x1e342d684d501a2))))) (q (q (q (q (w 0x52c3bf879111f2 0xa4c4c9891e8297 0x1a3442c86c30b8a 0x1e1c20488f30d12) (w 0x2f520ccc35b0296 0x1e1c0cc877f07a6 0x1e3403987810296 0x6661498c288297)) (q (w 0x52e3c88bd10295 0x52c3b0807b1201 0x1714549891e83b3 0x3441c7879103b2) (w 0x7642bc878c83b3 0x1d8403d80d10812 0xacc4a741d98296 0xf4c28683c701c2))) (q (q (w 0x1e6446545538706 0xd6c2a98421132a 0xf4c1c1807b0f1a 0x1cc3c0814b0ec2) (w 0x29a400480da8aa7 0xf2c5af89f1059e 0xc722bcc38307a6 0x212401580f9027e)) (q (w 0xd0c37b88e70746 0xb74167835d0526 0xacc02f88511206 0x2741c1807b089e) (w 0x15e407088f50be2 0x20cc4b585ad0d72 0x7643bf83d30aa6 0x1cc3c0814b0ec2)))) (q (q (q (w 0x1df45a4431d8f22 0x1cc3c0838307a6 0x1df44248ac08efb 0x1a4c18e83c70842) (w 0x15e407088f50bea 0x16b4419896b0d72 0x1dfc1e983830aa6 0x1cc3c0879103b2)) (q (w 0x30aa039c14b0ec2 0x2ad20a5c36506d6 0x224461541d981a2 0x52c0ec84750886) (w 0xf5415a857d09ae 0x16bc1c7891f0922 0x64c24484a50f22 0xc76039878300f6))) (q (q (w 0x1dfc03689570f01 0x1e0c2d78193063a 0xc76244879100e6 0x16022a9c5af12ad) (w 0x1e0c3c885af07aa 0x15e618e876100e6 0x1e345658b7b035d 0xf5c20b89cb09aa)) (q (w 0x1d842bc87810922 0x1e442d78489063a 0x277218ec0730f06 0x11d44cc86f70426) (w 0x1e340d78421056a 0x12441eb841715c2 0x1e0c3c885af0f02 0x124618e878500e6)))))))) (q (q (q (q (q (q (w 0xe0c467893516bd 0xd2c1144579856a 0x10845ca855905a2 0x1f5436484ab095e) (w 0x183c2eb88590d42 0x8a610889690c22 0x2a9c0ec829b0bfd 0x160603d878901a2)) (q (w 0x5542f88a3513f9 0x269a35ccaa70216 0x185407080ed04ea 0x170430185e502b6) (w 0xeb435c80cd0dfa 0x12542ce40ed8422 0x2fac0e640ed81da 0x34c35c84950dc6))) (q (q (w 0x1604076801d14f6 0x844114817b02f2 0x133c37d878d0ef6 0x1dfc3b0807b094a) (w 0xf542be84d30af2 0x16bc18e87850922 0x1cc43c880730f06 0x17b444e860081db)) (q (w 0x247c0ec80d10216 0x13343b0807b0efe 0xf545b5857d0aa6 0x3b43c3810d0f02) (w 0x1e4403987830b5e 0x3b607c89c880e7 0x22220ecc3430c65 0x8a620b838307a2)))) (q (q (q (w 0x2ca218ec2bd05b9 0x133c2be43438596 0x15a41fd85908923 0x1bfc615449584d2) (w 0xf241fb85688aa7 0x15a205ec0b9017a 0xe9c1f9833f0182 0x12141c180bd074a)) (q (w 0x44406383fc817b 0xe841ce89250892 0x29741d440c18706 0xe945a48c62818f) (w 0x154c2078959112a 0x2f2088c3831252 0x2e245f840bd8016 0xaac1d380c9006e))) (q (q (w 0x1cc405e83430d2a 0x131c5f8433f8706 0xe8c064831b0936 0xcfc615892516ca) (w 0x1d8219fc4850706 0x1084263835b132a 0xb1407083c7091e 0x4443c1833f16be)) (q (w 0x4463c684850706 0x23f449983810f49 0x1d8403d856d0db6 0x4441e887830706) (w 0x61425e433f8f1a 0x6162638485077a 0x30aa1a1c2090f19 0x31ec11c82ff116e))))) (q (q (q (q (w 0x16f425d86430186 0x14d4038806b0a1e 0x1b6447e86c305be 0x12241c7877b0db6) (w 0xacc058878d06b6 0x126c2788b8902c2 0xe0c1e782c50182 0x6141a1871101e2)) (q (w 0x22fc34a83d10f06 0x131c24281110316 0x302061c575067e 0x1cf434a40c181e2) (w 0x130c620818b117e 0x44639884850186 0x1214244884102e1 0x44406184c30a5a))) (q (q (w 0x61652d888082e3 0x1a3c5098a770342 0x10c42eb883911fa 0x1c4436e86d10db6) (w 0xf4406085750f06 0x5541f080bd00f6 0x126c5908293124a 0x1e243bd817109fa)) (q (w 0x130c18684850e62 0x2f608887610186 0x14b425284891851 0xb2c0c789d68183) (w 0x2f406082ab0d2a 0xacc11240bd8186 0x1b6c2fa88fd05ba 0x1ec14985750dba)))) (q (q (q (w 0x2104103854c8183 0xce4388827510e6 0x30e296844b068a 0x12ac30488fb02f9) (w 0x15541f382730cbe 0x16942d58455179a 0x10c43a687108223 0x153428783410222)) (q (w 0x194437b822306d2 0x1a8441c88fd0d1e 0x1b7436886db0bea 0x1dec14387830aea) (w 0x2f43c383830f12 0x30c19181930526 0x170a061c48909a2 0x2eea088c07100d6))) (q (q (w 0x1dfa0b8c3ff0696 0x119420b83cd07da 0xcdc4c781710f06 0x2eec3c142258e76) (w 0xffc1a582251432 0xc445628372844b 0x3e41e44225844a 0xf3403b8aa48473)) (q (w 0x30ac4cc83370dee 0x89423282390712 0x1cd2143c311131e 0x2e04070813904de) (w 0x30ac4cc833d0dee 0xc444c7846b081e 0x1b742fa80010efe 0x1e3414387810ada)))))) (q (q (q (q (w 0xcf422b8782867b 0x1e042b686db0d1e 0xa1e3c683ff050e 0x2a0219ecaa50799) (w 0x1dc19e878101d2 0x263c19b83670dee 0x89423282870e22 0x1e043a18ba2850f)) (q (w 0x103c3bf80d10002 0x89423282871856 0x27d2112c311131e 0x15b415986db11fa) (w 0x1dfc0008781078e 0x52c37b840f07e2 0x263c1a5846506e2 0x5c43c14225844a))) (q (q (w 0xa541cc4171844a 0xf4c1c183c6844b 0x5c4039878e850f 0x1a8441c854a82e3) (w 0x1e24256433d8a22 0x1b4c42c86dd0bea 0x164c217829e867f 0x14f42cc429f8812)) (q (w 0x9d42d543438b36 0x112c61543698862 0xddc3a643738892 0xe7621885928703) (w 0x108421882490799 0xf9e1758bb0877b 0x16a21fbc3ed079d 0x1b4c3758821127e)))) (q (q (w 0xc321fec56d108e 0x9cc311430d8986 0xb0e16185a888af 0xd342d2832d05b1) (w 0x12c540432d885e 0x10bc1a6845288d7 0x1214263818a88a7 0x123e16583ca8317)) (w 0x30e3c688410185 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,14563614787),(2,139102516093015),(3,1116980128896811128),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(16,841883855432555732500256227348),(20,62871669684270893737582734),(22,8560118009301034123397),(23,70126147164344535259332741),(25,968354193227153521),(29,1121514519010779269),(31,92915846799445),(33,13209129821303330324487),(34,118207835963539),(46,16979255381),(49,69823804943402543954854023),(52,153937466695687),(54,1139536064345866327),(57,2039988),(58,7895963147458044411989),(63,8560068465856640852101),(71,9961593115210722435078),(76,8560104498502152011940),(77,13221855373),(78,3481929),(82,2695449),(91,876630),(93,116558367203463),(94,8523427204580276338809),(96,8191327264457274368041),(97,344403808836614558052821680306767142977636),(98,9224389968032534347963),(99,10331167590307453239304),(106,127558852722851),(111,508960088904769556),(118,1013431976379195551),(134,139103724535895),(135,614088081740848397816393179144),(136,218257487446025),(140,549501283859177566),(141,1026920227353051177),(142,124825391345890243123675145),(143,463924093771915295),(144,255045270354460631542750789672),(148,8120868872),(152,1157563659410341984),(153,67405289081771194986889352),(154,16711590052),(155,1040435979473903751),(157,15495773962761931112462),(161,8120885279),(162,28789866504),(163,1603336999258464292),(164,1335409),(165,1085491219885858996),(169,80273342496881),(172,8855482117502895767718),(173,160535408844804),(175,574474000741916625953220649096),(180,279249567927681041),(182,11275468809),(184,14832771252),(185,1026915284316102788),(186,1026919682631049348),(190,1324083581899038726),(191,1324114368224616454),(192,1324114368627269638),(193,8449568153646822473861),(194,945818230016643570405973966897),(197,1040457422433755271),(200,1035923583082487942),(202,13909353997715435724841),(203,981902380337037398),(204,810709512423768133),(209,4169459609949858037823),(210,136901949825174),(215,62129319952471),(216,596757225156504635872470515878),(217,1139547610023633080),(222,4169459609949992255536),(223,26374651950),(225,131957436063918),(226,1860043277261791270),(229,9335137994716478873769),(230,1265609361893236777),(231,126457663250599),(232,102266259734690),(235,9445872497403173912738),(236,15436669071),(237,162735304548388),(238,131957302001805),(246,4538376466579105267758),(248,67798376576657329583401236832008650818),(251,594274089346039146732810502280),(255,8855482117502896029894),(258,8120868881),(260,66528037576735),(261,980559736458867315306297573417),(266,277318517883936929756622225417),(267,837766848812695697),(268,1085469776657326242),(270,70126220694607953212260484),(274,1531274456545730580),(276,9335065929424986644521),(277,180326282944580),(278,11953940565911115702276),(280,828761848916811924),(281,968375086901174407),(284,999917878962176159),(285,1013431976379195590),(292,118209580818462),(296,1531277205324840980),(308,124258908332187),(309,1121521665768611924),(312,217710416355359),(317,62129319977047),(320,80273342496835),(323,1121518367436087494),(324,1080990919531282601),(325,887298196832829572),(326,896305396087570564),(327,950348591616016516),(328,124804368744580),(334,1824111785142272006),(335,871612556682229075378531115028),(336,68010121075103512023670824),(337,12027736550504854511622),(342,116561924366468),(343,125358017388676),(344,125358554259588),(346,140754468741339),(349,92368641335345),(352,115465624150921100168511526),(353,115465919339359775612452942),(355,8191322758109539254407),(358,8560320698775009263749),(359,126457663250566),(370,9335034403677772824780),(371,117661570228375),(372,15053020595190753755202),(374,923326993851793540),(376,34156176249234388490403886),(377,932334193106534532),(379,1724939137335443543),(380,986377388634980484),(381,7464206541842175091974532657332272),(382,119860593524899),(385,180326148710470),(387,2150173131189928875084353894891550),(388,13577312605486631723077),(390,1085494519158989007),(394,121510263562372),(398,1477237307189821447),(399,138554573168781),(404,33551602609418087808122926),(406,14094789720068594458692),(408,1612345298024915023),(409,121504155836510),(410,8707894651364685815941),(414,1860048775423770686),(415,13909655730093168377932),(417,1139548160853401820),(420,8892371093253319286929),(424,99140034735174203812134920),(432,66525822763076),(433,2271892347914856037619194541916176),(436,210014103674911),(441,1004420928095289503),(442,633901773933556344464017268898),(448,999917328065093715),(454,981902380739747986),(461,16711589925),(462,193520556744735),(469,67798376576657329583401236832545595458),(471,9187564039927041032361),(472,107603843818133973143019588),(473,18791178257),(477,14942340134597927993410),(478,7969961822626142494815),(479,107606942758591797379375124),(482,69521167678161807784345734),(499,123160269267102),(501,1531276106215890964),(502,10134429781),(507,8191322758108935037013),(508,1333091880732508167),(510,4464598510129113497662),(512,117110136447109),(515,1139534415213011077),(517,9150242659781671837781),(531,1585320401255964703),(532,12618036870511105556559),(534,9335097462319832539309),(544,76473782543651419736080556),(547,68009715161141307633746065),(553,193520556802127),(555,27448393791),(561,137453383622819),(565,66525218275335),(573,896320791397974151),(577,136901949825159),(579,15436906723),(581,92368641400852),(583,8523368657784918950023),(584,1153058409979617496),(585,122603130642519),(586,1135031365005623451),(600,657599221734514775),(602,18791604246),(620,139102583545977),(623,13577312605487504162893),(628,125358352932996),(629,1878060425154437188),(630,1585320400853270605),(631,27112849471),(634,200118633341004),(635,490950640211165230),(637,8892375604550803497156),(644,999917878962200726),(645,1080994217999302828),(646,1121518367436087446),(649,13208377720165559361615),(655,16711590021),(657,1603340847884836949),(658,1463717712080592900),(660,131957436039342),(661,596758434119235746451376439470),(673,77380144848943670346965168),(674,188022797295635),(675,55531847458896),(680,5679322303327560766694287200296968),(681,567044548113810799563835556020),(685,1720437186975424543),(699,8120868886),(701,21542125576),(706,9187564039927108141225),(711,131957436039345),(712,138555311210682),(713,193520556818517),(714,66528037576796),(719,15053034108739421585474),(731,124830114099726113311481878),(734,1751936540138848260),(735,238047019188260),(737,1787965337157812228),(738,186923486978116),(739,26106216494),(740,1823994134176776196),(741,1842008532686258180),(742,7748447747163028619411),(743,990910129816895557),(744,139104060407995),(745,186931137486933),(746,106398017173118718021640212),(747,3547433),(748,1032519373351505834279147438100),(750,3318031),(751,3350799),(753,3547409),(755,25994340227052891329839108),(756,13135667103081949831245),(759,3449113),(761,3514649),(762,3547417),(763,3547421),(764,131403989008559),(765,3547423),(767,477436539169972228),(770,3350821),(772,3252519),(773,8892375605650314879142),(777,3481897),(778,216195324518252552),(780,1585320401323008069),(781,58277539201042),(782,62128246087688),(783,26575978542),(784,27112849454),(785,27448393774),(786,14352044320389790793794),(787,277313379838496069447845986308),(788,186923352809557),(789,8597155632980245651604),(790,14499618272979467206722),(791,14942340130748496445506),(792,1139547611097506012),(795,1657386790648668208),(798,8781690636507039613100),(799,3547457),(800,3252549),(802,3252551),(803,3318085),(805,70124486754712069675851909),(806,15053002578593220976646),(807,1035947775090065607),(808,180326417072145),(809,1531279404348096532),(810,1540284404713824326),(811,108209708004949294739423238),(813,80273342496875),(814,756685010740740136),(815,14610298737421724516418),(816,1026900988382969956),(817,954843394345042004),(818,138548264091780),(819,1080944183911415920),(820,127005741097110),(822,1860048775423909950),(824,3514709),(826,101167217893526),(827,1612356294147891270),(828,76473819184912146277613718),(830,3514711),(832,963850593599782998),(834,1035908187637710950),(839,3514721),(840,1008886589873487968),(842,98965845491844),(844,13909331475868269846596),(845,3481957),(848,3383655),(850,3449191),(851,3481959),(855,6308945927),(857,13577312605488041173069),(859,77379554463065167384281233),(861,4132570630350539702318),(865,3481969),(866,9187239737317724815473),(867,9335137996365679403184),(869,15237452008780970213426),(870,1031448572636463213),(871,1117012568181407864),(874,3449209),(875,9335065929974743187604),(879,1044962122311188649),(880,9187491980683735875782),(881,968382232652865668),(882,1860038328989499414),(883,74960079312172097733689464),(889,202326246514736),(892,127008962560169),(893,131956831846511),(894,1824004582758588422),(896,14094442994582252863550),(897,963857191810539654),(898,131951059410985),(901,106389604687705569246150722),(906,711649014467035166),(910,1139533859148005463),(913,12102091049628819849296),(917,4058747620860099018790),(919,9445872495206566863053),(921,959366236768223379),(923,14429741119),(924,127558852591779),(925,139102583685241),(927,8120336392),(929,10134429716),(931,180326685523973),(932,315289361472421929),(933,12148088980),(934,999917328870719647),(935,1139543212379906212),(936,68916630787694273967980631),(937,1071984270167023791),(938,1139532216055480500),(940,8560320698774942154901),(942,544958097450631176),(946,180325276221481),(953,1842020080779714564),(965,1612380483202375750),(970,14611406631727425896514),(974,101167217918085),(976,32039670540121858879045636),(977,68010268698602297154076817),(979,129757943210147),(980,69521425950599287017750662),(981,62128917225540),(982,414377899525832712),(984,53332018757673),(986,1116972980930379896),(988,13209345994085242626116),(994,1612356293946564646),(1002,1860048775423967270),(1009,1612464595372122159),(1014,9335083949870273822884),(1015,1139543212245418147),(1019,14647178704324095262724),(1020,945889561695021247652740915262),(1025,1531276106215891012),(1027,8120508436),(1029,544988887064944660),(1033,1657454962584379440),(1034,1017928977325973682),(1035,2892057),(1036,436900847075622920),(1037,104465954152598),(1038,138001461330070),(1039,9445872497404046262422),(1040,3416421),(1041,34156213174253781957345348),(1042,76472970819351584565772492),(1043,423386198426435592),(1044,3383639),(1045,2810185),(1046,1071984270166614182),(1047,1720442135448969278),(1048,126037305911851280644087876),(1050,51682885140499),(1051,911158025127178101262037565487),(1052,3383679),(1053,153937332322312),(1054,113945169645323272881610773),(1055,194071185047614),(1057,1612349146651205702),(1058,76473745587109028974706869),(1061,9335137994716478775460),(1062,1004420928095150239),(1063,279806489213181908731594031166),(1064,126457864577158),(1065,77380587633869974691758242),(1066,3800484194429417340950),(1067,13135613059885548470292),(1068,3416405),(1069,1139536611148849264),(1070,1531279404482338836),(1071,1724931989905834064),(1072,74962256325246109626417350),(1073,436900845599203336),(1074,127558718431395),(1075,3579082728199984545812),(1076,67076719509535),(1077,1333127614860410888),(1078,136349106503689),(1079,1139515171880190106),(1080,2629753),(1081,8120680496),(1082,60479448268848),(1083,67077591777328),(1084,8302007728900404797575),(1085,15238096099399221125207),(1086,1153060609002873052),(1087,66528037576798),(1088,3911115110478942584878),(1089,131406002446470),(1090,117110337872019),(1091,1612350795918647383),(1093,1013430876867567764),(1094,1153058408234655928),(1095,1720437186975481918),(1096,1153060609002799309),(1097,2924885),(1098,8302021240249378291847),(1099,1071984270166769833),(1100,1540298698364862486),(1101,4685803659969039927738732335292563),(1102,140754468700269),(1103,1080989816731279471),(1104,210013231210558),(1105,116010826121366),(1106,9335052421375286984858),(1107,125906229297285),(1108,131407076188334),(1109,344406966077662716781129331235177441984599),(1110,8338887690853832376467),(1111,5030614531587836484357401916768287),(1112,74961924175748796725002271),(1113,89470841337125575590428713),(1114,2629929),(1116,1720550985824714799),(1117,75264524430409445439316104),(1118,2271904730338006202848682145497134),(1120,3449175),(1121,107605171299158485924904964),(1122,21475229727),(1123,3449161),(1124,279249567927812104),(1126,1720442134777831503),(1128,1531274456948449348),(1129,3449129),(1130,1117010915222388856),(1131,436899746759098436),(1132,1080983771162443888),(1133,162730472669201),(1134,1117010915222290462),(1135,1139534964633067667),(1136,549492487162134590),(1137,508967237542461481),(1138,12349513876),(1140,8449626711987856973988),(1141,193520556802135),(1142,218262923657225),(1143,1139534965237235890),(1144,226506979418206),(1145,193521630584924),(1146,18790817814),(1147,1153058409375523029),(1149,18790801415),(1150,3514697),(1151,57430765635211376213082199),(1153,180325276237865),(1154,188023401308247),(1155,1531279404817883156),(1156,1531279404817883218),(1157,186923755470933),(1158,2629913),(1159,89467299855024883839041544),(1160,23689609224),(1161,18791702550),(1162,1477236208819552264),(1163,9335074942122001604804),(1164,117658348167263),(1165,12349513892),(1166,180324605132841),(1167,125356405858373),(1168,14093861973048133664846),(1169,8892402627796626964589),(1170,1031444175731146949),(1171,101167217917973),(1173,1080987069898653895),(1174,117661570228358),(1175,53332622876734),(1176,11953940565911451246596),(1179,18791178281),(1180,136901345706132),(1181,1720513058714075230),(1182,8560320698774942154884),(1184,222122824515632),(1185,32040334546326975309561860),(1186,136904768684213),(1187,16711590036),(1188,1477236208819634246),(1189,18791604244),(1190,436895898468384788),(1191,43985162911752),(1192,10035389090457874210824),(1193,210014908588079),(1194,18790817812),(1196,1013430327178879126),(1197,1507491),(1198,477417847472168966),(1199,140754200363189),(1200,75264524615086170844102863),(1201,69219231389185426411004063),(1202,1121523864994226360),(1203,26391030841364),(1204,162730942472230),(1206,15237506057473788264470),(1207,1153058408905760952),(1208,9445872497402972569762),(1209,72845455265533977341075592),(1210,1720442135448969310),(1211,4564077015905960722182135312597124),(1212,3137895),(1213,1153058408905744568),(1214,1121528813870391480),(1215,12819210398),(1216,1044962122512515238),(1217,124809201172684),(1218,23691460788),(1219,136351521603592),(1220,1013430327178879174),(1221,118761685827731),(1222,193520556802079),(1224,1062975421307985957),(1227,109413756452999),(1229,131957435981998),(1230,77380587534779237883355304),(1231,477406851953369092),(1232,8120868905),(1233,175929444253743),(1234,101159297933335),(1236,69521019982594984262156422),(1237,62128246087728),(1238,1612350795918647366),(1239,1657386792527913008),(1240,34156213151735781672689695),(1241,216195324518236177),(1242,140754468757724),(1243,34156065577780994248294462),(1244,1071983720075149383),(1245,138552827691103),(1246,576949881743031782161312530582),(1248,841876607301395186338562195524),(1249,136904768684201),(1252,1013431976379195542),(1254,1153060609606951141),(1255,1080981565830127687),(1257,3506297),(1258,180327490813969),(1259,1085494519158849702),(1260,1040432680938946695),(1261,8449437547608159715461),(1262,508963388580560913),(1263,1612349146651205670),(1264,3375225),(1266,1612345298226036774),(1267,1612345298226176038),(1269,62870599741582824055120008),(1271,14228299911),(1272,1035946675980648595),(1273,202317723697199),(1276,8120565791),(1277,1130533264211607716),(1279,138553766617157),(1282,1130522268155822230),(1283,18790817797),(1284,15938495839774628634672),(1287,3023129),(1288,153943977402376),(1289,1585447395251576900),(1291,4021840617514677665858),(1292,1139534415615606964),(1294,1531277205727518788),(1295,23623114843),(1296,193520556793941),(1297,222655533981702),(1298,76473819383094722090934476),(1299,153937332396051),(1301,99517748903973),(1303,9445872497405791477956),(1307,9298118379386046660742),(1309,959366236432547907),(1310,162730942472228),(1311,162738794266665),(1312,9150589481488032718968),(1313,53331683049503),(1314,77380144848951916751347888),(1316,138555108810837),(1318,62871706577752443080212613),(1319,14647975849154721423391),(1320,140754200363177),(1321,18791718953),(1322,12349513765),(1323,193520556703775),(1324,1044961022799544429),(1325,210013029539887),(1327,12148048020),(1328,66526963793951),(1329,4132561614353581310018),(1330,1085495069049110703),(1333,1612345298024325127),(1336,9187518997880366186646),(1337,14610298741271156064322),(1339,1585447395251560456),(1341,153937332477957),(1342,544994935318528068),(1344,8120352776),(1345,1603340847884836932),(1346,153937466695711),(1347,8120352788),(1348,262470492037476332790708486148),(1349,10000211990),(1351,25636462686),(1352,990910129817288852),(1354,9335047913926496157736),(1355,108312969494662),(1356,1026922432013565992),(1358,1333121018260430853),(1361,91817341485097),(1363,216195324518236168),(1364,66525151657992),(1366,227054989860886),(1367,968378385436033183),(1368,1878056575655616589),(1369,9445872513349582594261),(1372,544996034964373574),(1373,104465550336023),(1376,8412688192243149996164),(1377,1026939476591943827),(1379,1153060609002873019),(1380,180333127974920),(1382,70126220933327874010955926),(1383,9187505474437905711262),(1384,163289826238472),(1386,1121517267924459668),(1388,89471284000404110582022148),(1389,7859209291242790887558),(1391,60479649480735),(1393,3579091739247865643028),(1394,138555311235258),(1398,130307430326404),(1399,1139534415213011092),(1400,13209454080476299665487),(1402,180333262274628),(1403,1616859344019447902),(1404,7674638256168252850309),(1406,65894242622850078675615876),(1407,138555311210687),(1408,9445872508950931685538),(1409,193520556818449),(1410,34156065519225402529693742),(1412,9335178533710866424028),(1415,436896997979709462),(1416,3579091739247999860758),(1417,1720563079982604310),(1418,1139547611097399480),(1419,123314344747336099095494722),(1420,1720437186975506463),(1421,4169459609949858037808),(1423,8892375604550803300525),(1425,1153058409979617464),(1428,972895731307823239),(1429,7859128219301800099880),(1430,1139547611097505976),(1431,1540287703718486038),(1433,18790662149),(1435,1157562007659872340),(1436,33249260510085932839911446),(1437,1333122117302255623),(1439,9187519004480455909527),(1440,1153060608667295957),(1442,3579091739248268337174),(1443,67078330368062),(1444,990910679573217413),(1445,8120721449),(1447,15238595925285546942543),(1448,1126026365982359730),(1451,140754468577477),(1452,140754200232117),(1453,121510263562405),(1455,972895731106570390),(1456,188023401275411),(1457,9335174021313602404500),(1459,175926021529617),(1462,72845455396146612939251857),(1463,999917878962176135),(1464,1121518367436087431),(1466,1121528813937500375),(1467,9335137996365948010660),(1468,70126147164364328817426564),(1470,12080816263),(1471,1139543212782297220),(1473,188022998622275),(1474,75264081708555524902273188),(1475,11879260191),(1477,23623114829),(1479,202317723713553),(1480,1121523315305283753),(1482,1657386792661942313),(1483,495449291633590334),(1484,1612349146651205719),(1486,1117020816129425449),(1488,1153060609002799277),(1490,21475221545),(1492,1139543212245655772),(1493,1139547611097530552),(1494,9335065929974743187652),(1495,1040432680939102358),(1497,1139547611097522360),(1498,139105000063069),(1499,477437638681616390),(1501,66526963794000),(1502,1540287703248683030),(1504,1657386790648406055),(1505,1139534415213011140),(1506,210014103625815),(1507,3911137633424881762350),(1509,8892168410377017901201),(1510,193520556818509),(1512,139104932995241),(1515,8781695141205238923414),(1516,130857387729065),(1517,138548129570897),(1518,4169428086951623770150),(1519,477406851953385478),(1520,1139547610023649464),(1521,1657386792662081584),(1522,1008926177124515936),(1526,549710667369995814319500083332),(1529,32039855016569794759639046),(1530,9335083949870810767524),(1535,1071983720075411495),(1536,7342632901535245418628),(1537,15237839329344845758551),(1538,1044962122311188615),(1539,1477237308465381417),(1540,1333091880732368901),(1541,1121523315170943126),(1542,18790645777),(1544,9335083949869669654692),(1545,59847953106111429574983815),(1546,238047488974884),(1547,1477237308465479748),(1548,1157564204535644256),(1549,2662693),(1550,871543943722458471275730321449),(1551,162738928484393),(1553,116561924366485),(1554,1085497268072390852),(1555,76473782525634822069190860),(1556,882804490528145508),(1557,119860593524916),(1562,138554571628585),(1563,138553096519884),(1564,8486258940772507901992),(1565,1860043277261791294),(1566,508967237542461488),(1567,1035947774888738918),(1569,9150440842906704330902),(1570,1085493419445690537),(1571,1463706163987136516),(1572,1085493417432424617),(1574,8191322751510926114975),(1575,981897982156013608),(1580,15369412777),(1581,105014904504479),(1582,108209708004950944006864902),(1583,193520556793943),(1584,138549136646276),(1586,1121522215793655977),(1587,1008893737839919200),(1588,1842018981268070406),(1589,1720437186975457367),(1590,115456216225864118448963646),(1592,1040429382202810518),(1593,72544072604061986840633494),(1594,140754200338601),(1595,1153058409173942441),(1599,1720437186975481887),(1600,596757225156261413453569450134),(1601,6788946816809346777175),(1603,1914091971422199856),(1607,76473819441645366543745186),(1609,436900846270488596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x612256c5c30f29 0x15d436888391142 0x10c413a818590e6 0x2f343bd8789069a) (w 0x8dc07982568a97 0x13ae27586be8af3 0xa322c0c4170b31 0xa1c5b8850d0172)) (q (w 0x1536268854c8a1b 0x108403983330f1d 0x110c20a8c2a8667 0xe941f783330f06) (w 0xd6c06143338706 0xffc3c887551776 0x1e3c06087610912 0x2a0a060c78300e6))) (q (q (w 0x1c441a4878714c6 0xd6c22a878d0862 0x1d545dd8a1f06a6 0x194422986f70f22) (w 0x1dec1ff80c10f0a 0x1a3c47e86d31042 0xccc3c185750db6 0xe9414980730f1e)) (q (w 0x3061c183a70706 0x3041c186d70f21 0x1a3c4c682488183 0x10841e4856d0db6) (w 0x15b436d868f08aa 0xe0c1ff84150f06 0x4ca061c0730f1e 0x21fc3c682231296)))) (q (q (q (w 0x2fb43b0842107ce 0x1bdc06d8011100e 0x1b6c2fa88fd0ca2 0xc3c18c856d0dba) (w 0x1e0c1d18b490526 0x1cc3c783830e62 0x30c17580c10192 0x188410684f48267)) (q (w 0x1e244fc827507fa 0x1c42e486b10f0a 0x1c44210814500d6 0x44058897717da) (w 0x1dec149803901b6 0xbfc17580c90e62 0x304039878f0746 0xbac09985530186))) (q (q (w 0x1e3c4e982ef0706 0x2a1c3c740c380e6 0x30c07080c900e6 0x38428440c38182) (w 0x1cc3c780c9150e 0x1c425641338182 0xdcc388814581c6 0x42c02081330842)) (q (w 0x1b6c2fa868f150e 0x1e243bd85750dba 0x30406480730f1e 0x110c61541338186) (w 0x3844e44249887e 0x3243c78a870667 0x1e0c12480c100e6 0x1d32060c0c30266))))) (q (q (q (q (w 0x23f41c182d90566 0x1b6c3478a570e22 0x1e0c1e9878f0aea 0x2ba061c0c107a2) (w 0x16ec49589eb03ae 0x6240db41338e62 0x2bc42881d78996 0x24aa099c1330446)) (q (w 0x4bc10b80a903ae 0xb1461588a50226 0xdc0998c5d0f0e 0x2a445be80db0062) (w 0x1e4411680b10e9a 0x182432085c30dee 0x1dc03882d307fe 0x1d840208a7300ca))) (q (q (w 0x2e2c0858bbb08b2 0x1e243bd8807150e 0x17d41c1838f0e62 0x1c4436886a10dba) (w 0x15d436d868f14ae 0xf443c183d30f1e 0xde06182930182 0x624265807f1901)) (q (w 0x25434a82cf00ff 0x22e2061c7310122 0x494228862109de 0x1d3406180a90106) (w 0x88c2e180b1016a 0x384020806500e2 0x42c32f862f0ec2 0x1dec50f8807150e)))) (q (q (q (w 0x17d431f83830f12 0x1b4441c86dd0bee 0x1e3c2ba86db0d1e 0xd341a9834b07a6) (w 0xd7437b835b0f1a 0x3041e88783006e 0x42c0208144806f 0xdc3888431150e)) (q (w 0x1b7436d85f50d1e 0x1e0c3c4877b0aea 0x3041e9878f07a2 0x20e5398794806f) (w 0x1ac0658b8b0b86 0x1e243bd8b330212 0x1b6c34786dd0bea 0xf443c180370aea))) (q (q (w 0x2d606083d30f1e 0xb143c887551521 0xa4c49889e50f0e 0x12c16f82dd0e9a) (w 0x1c4432085c311f6 0x1e243bd843114e6 0x17d40648383071e 0x2cc36886a10dba)) (q (w 0x1a3c05a80ff14ee 0xdc2ba86db11fa 0xf4c3c783d10f06 0x2b2454840c38182) (w 0x1e541ff85c30096 0x1e0c3c4877b08aa 0x33c06180c107a2 0x2d407f80b30192)))))) (q (q (q (q (q (w 0x15d436d88fd0d1e 0x3041e9878f006e 0x1e4420d8a90806f 0x42402582dd0526) (w 0x33c04185c300d6 0x17d447e868f0196 0x3242ba86dd0db6 0xf443c187890ef6)) (q (w 0xbfc06083d30f1e 0xf4c4c340b5806e 0x29cc08880c38182 0xf443c187890ef6) (w 0x36e01b82ff0182 0x44e06083d31309 0x38c34781110105 0x1c442ba8a870db6))) (q (q (w 0xf4c3c787890ef6 0x1e0c061803705fe 0x49605a80c107a2 0x36c08881130f29) (w 0x1e0c06187890ef6 0x36e05a80c107a2 0x1e243bd81130105 0xf443c1803705fe)) (q (w 0x2df454840838182 0x1e3c05e82a5059e 0x1e4420d82eb07a6 0x3043c38c5d0f0a) (w 0x22c09d40bd8566 0x207c2ed862104de 0x10bc1dd83ff0c5a 0x16ec43f88f30f22)))) (q (q (q (w 0x5fc34a807f0f1a 0x2f425282cb0312 0x1a843478a1f0e9a 0x1b4436d86d501c2) (w 0x20c3048575150e 0x49409380db0162 0x201c3b080c300d6 0xe0c39887890ef6)) (q (w 0xf4c3c783d10f06 0x27c01b82ff0182 0x173c3284037816a 0x2eec36d83ff11fa) (w 0xd7406180c90aea 0x1e0c01b86f700ee 0x3041e9878f07a2 0x44c2a58a56806f))) (q (q (w 0x1e0c3c780370842 0x1fe06083d307a2 0xd340c282731101 0x1fc388837305fe) (w 0xf443c180370842 0x1e2406083d30f1e 0x1e0c0898a1f0ef6 0x44c22c80c107a2)) (q (w 0xf443c180370842 0xaac54840378182 0x20e100852880ff 0x22e28884eb0a6d) (w 0xd601a83190559 0x27e63f89791359 0x24e205ac42b169d 0x62412e84cd0c96))))) (q (q (q (q (w 0x9ac3dd40bd82c6 0x130424284dc8183 0xacc0cf8177097e 0x64c3b282dd0a66) (w 0x143c5ff40c380f6 0x36e1088b95033e 0x2aba089c16d020d 0xf342b382b30f16)) (q (w 0xc82092c0f90792 0x1e4a043c2a7010e 0x1732097c7b7000a 0x4ce1178241049e) (w 0x4ee242816b1279 0x1d4c0a2c20104b5 0x220c25e417f831a 0x6161c58011090a))) (q (q (w 0x75e117824b0481 0xe1c2af84850189 0x61425d40c58716 0x121405f80c503ae) (w 0x316079892c817f 0x12f425d825b0682 0x2fc2b482670022 0x1d620c2c485045e)) (q (w 0x35c05c881b047a 0x9a413381850266 0x8bc24280bf0ad2 0x91406b813a817f) (w 0x8bc0c681d102d6 0x4ce05f80170016 0x8f424e84fd0105 0x5fc12d825703a2)))) (q (q (q (w 0x2fc00b822f0172 0x4cc25d84bd0682 0x5ac122413b890a 0x744062817e830b) (w 0x12ec1a0813b030a 0x5c05f8133097a 0x2fe11784850022 0x3160b787590489)) (q (w 0x323c1a183150935 0xb240bf852909f2 0x63c25e84bb00be 0x4ce242842d045e) (w 0x4cc331805d0d01 0x1d3c3ab4133817e 0x4ee3af814d0292 0x8bc24280c50265))) (q (q (w 0x15c441e880a8267 0x1f6c3f4842b1012 0x4ec09988110f96 0x75e062828c8267) (w 0x12ec25c814f031e 0x85e05f822f090a 0x12140b587590309 0x14fc23a422d845e)) (q (w 0xbbc156849b0a7a 0x15a41c683f507e2 0x96c1ed813304ce 0x265c02f899b04be) (w 0x8bc242818f097a 0x102a099c217017e 0x7fc24d853d12be 0xbcc33186810516))))))) (q (q (q (q (q (q (w 0x2fc2428133051a 0x31411681d1042e 0x12f2062c22f090a 0x634293817f05ce) (w 0x85c1178485018a 0x13ec00a40c58276 0x99c2b48385124a 0x12dc496805f04b6)) (q (w 0x299458f81d1045e 0x148406280d5090a 0x15bc2df86dc8267 0x5bc09dc65d0f6a) (w 0x7fe0c7817702aa 0x85e24f82cd0515 0x1be429e895f03fd 0x4cc25e818f042e))) (q (q (w 0x31406a8485017e 0x63c10b8a970936 0x2fc2428133097a 0x85a099c0c501aa) (w 0x12e40c7828d02de 0x35405f84850976 0x54c33341ff818a 0x85c134c16f045b)) (q (w 0x17c0bf899a84d7 0x1214135818f097a 0x31406a80bf045e 0x3160ff813303fe) (w 0x1ec4af875d0f69 0x275c25c853d02ee 0x2a5c32e828d0936 0x9ac0aa816502de)))) (q (q (q (w 0x4ce24280bf042e 0x19720bfc07b1551 0x257c3ad817f0132 0x14f42a082b30526) (w 0x1e9c39c849f0976 0x5340a781490eae 0x121405f8133001a 0x4ce1658c048133)) (q (w 0xa2c01c8a970489 0x14f44af813a83ff 0x5540b780330cce 0x5dc0ff849f0936) (w 0x12f437c84b90e72 0x31409980bf045e 0x8bc0eb413b890a 0x12140998099017e))) (q (q (w 0x2de205fc0c50276 0x2fc006814d10ca 0x121406281330132 0x2fe0a487568133) (w 0xb1446c858b101d 0xb2c146838b0ad2 0x8bc04c84c3017e 0x140c2c840c5890a)) (q (w 0x173209dc2ef04ce 0x5ac11e8c5b022e 0x6409d81d78942 0x99c07980bf0b16) (w 0x8f402241ff8716 0x164417780c4842f 0x99c0bf829303fe 0x3cc1c5825b0ad2))))) (q (q (q (q (w 0x8bc242828d0af2 0xb2c25982b3017e 0x20342638775058a 0x31604c84c3098a) (w 0x7fe04c84c3101d 0x1fb2135c38911dd 0x9ac153c00f0552 0x1214062816f03fe)) (q (w 0xa9a062c2c5045e 0x200c32f42a782de 0x5fc3b181110b52 0x216416e82d9069e) (w 0x23f436888390da6 0x1d22164c5750db6 0xa4c16487770422 0x22d451e42c98162))) (q (q (w 0x1ddc3938211118a 0x99c16481d6859b 0xbfc281826f0b0e 0xe2c00c825b0ad2) (w 0xa9c019857901e6 0x1314117848504d6 0xacc26180bf098e 0xb1416580990966)) (q (w 0x75e06283ad016e 0x5bc1228a8b1021 0x96c07080f3051a 0x130c05f84c5045e) (w 0x75c16580990966 0xac0fb848a8593 0x11d409f82450192 0xe2c1dc828f0786)))) (q (q (q (w 0x204462d85690b6a 0x141c18d83130276 0x8bc2428497063e 0x130c05f84c7098a) (w 0xb240eb82cb0132 0x5bc15484a085cf 0xe2c57f85688553 0x121417382a90066)) (q (w 0x75c17782cb045e 0x3002154c2c9018a 0x2fc11785790f3a 0xb2604c84b30986) (w 0x912173c16d0211 0x12140b784a10072 0x85c25042ef845e 0xcc156838b1136))) (q (q (w 0xb2c117848505de 0x85e15482c9018a 0x32440888070ef1 0x8bc10b8497048a) (w 0x75c04c84c7098a 0x56c60d893083af 0x23f451e8903004e 0x15d436e86db0bae)) (q (w 0x1f24108817f042f 0x122406281d70ece 0x26415984c7098a 0x1dcc1bf83b4818b) (w 0xd3c32186490c4a 0x240c013893106aa 0x175c41488fd147a 0x15d436e86d10db6)))))) (q (q (q (q (q (w 0xacc0ebc21102fe 0x1f243dd87930f86 0x131c26284890ece 0x1da2154c0c50132) (w 0x2042164c001100e 0x32416487d900ba 0xb2606882c885df 0x5bc177c2ef0489)) (q (w 0xc4e02f80bf051a 0x15d43b48c150db9 0x22bc39343158002 0x131c26287d90eee) (w 0x1da41088314863f 0xc56263831f0002 0xc4c07780b91456 0x130c26384c5045e))) (q (q (w 0xc4e15480c50132 0xc863b4817f0fb1 0xbba1a0c8b10e4d 0xaa406284c7098a) (w 0xc52177c22f0132 0xbbc0aa816b18b6 0x8bc154831304b6 0x26426180bf0966)) (q (w 0x440642a9818a 0x31415487c70fae 0x31604c84c50986 0x96c02f80ef0519) (w 0x8bc0b7816b18b6 0xe3c24485508553 0xc0436e85f50f5e 0x1b6c47e82dd1206)))) (q (q (q (w 0x1ec15980c50ae6 0x131440684c70eea 0x130c3eb80990986 0x143bc42ef8132) (w 0x131410887770603 0xbbc0628099098e 0xc045a581d68627 0x15d436c86c30de6)) (q (w 0x130c15984c70912 0xbbc062838f0132 0xaa418f41d78626 0x130c05f84b302aa) (w 0x73408543138132 0x32406c8007039b 0xc4c48d82450682 0x8bc0eb877700f6))) (q (q (w 0x26406284c7098a 0x84410b41d785de 0x75c3b487d90642 0xacc26384c50912) (w 0xbbc04c80c5071e 0x15e44ed8c0083af 0xc6c0074217845e 0xbbe03f833507e6)) (q (w 0x4ec25082a9022d 0x96c44d83fb054a 0xa340798733115a 0xe0c56d856905de) (w 0x3140eb82cb058a 0x2fc11784850966 0x1642062c0990986 0xe0c15283a90836))))) (q (q (q (q (w 0x112c08b413b87f6 0xf3c1fd813b0032 0x3140798733115a 0x121411783830ad2) (w 0x4ee0198666822f 0x20a0ebc16f0489 0xf3c260825b068a 0x75a154c0fb031e)) (q (w 0x35c08b41d781b2 0xe0c15481d70276 0x264261822f090a 0x6340a24117818a) (w 0x2fc11781d10c7a 0x4ee06280990986 0x35c11788ad030a 0x17d41734145890a))) (q (q (w 0x17d40fb82e683af 0x105423286dd0112 0xea41ee857508d2 0x12640b5862b063e) (w 0x130c117824502aa 0x3841c38117098a 0x131c0a2808101de 0x35c00580990022)) (q (w 0x51611781848017 0x2b941d484990489 0x264242822f0ad2 0xa40eb86dc83ef) (w 0xea41ee84690aea 0xd1c24c862b01c2 0x70c122825b05d6 0x72413382270a52)))) (q (q (q (w 0x131c26284c103ee 0x45c06280990986 0x70e242822f0ad2 0x70c0c782690489) (w 0x2c04c84c3028a 0x106c1d44145845e 0x7442938925032e 0x16340c280050c7a)) (q (w 0x130c05f81450b16 0x15a408b80c50132 0x1b3a0a2c485045e 0x18f40e88bf50a4e) (w 0x162c2c681851156 0x130c05f822f090a 0x131408b87d9018a 0x131440841c38132))) (q (q (w 0x15a40a281c30132 0x8bc1208485045e 0x70e20d859a828b 0x1c920ebc1430fb5) (w 0x175c0eb870f03b6 0xc7c0e185750dba 0x125c14780f5002a 0x149c122815502de)) (q (w 0x8bc31e813b03a2 0x26426180bf098e 0x157c0058117018a 0x1ca20a2c145070a) (w 0x1de20e1c719000a 0x1f5a0ebc80f1166 0x23a20edc76910d6 0x75c3ed41f782d6)))))))) (q (q (q (q (q (q (q (w 0x1b742eb85f50f6e 0x6040ed41d78aea 0x82c03d88370c12 0x143b487970fae) (w 0x169c273858903ae 0x1b642eb88390d86 0x6062ba86dd0da2 0x93412280c90399)) (q (w 0x314117810f1156 0x84403d81170fb2 0x131c3bb84c3101a 0x6044088099098a) (w 0x122413780830646 0xf426184c7094a 0x12140c784c10a1e 0x2642628117018a))) (q (q (w 0x9d421c8874821f 0x1ddc40687270422 0x9d40e141d78fb2 0x75c29483230302) (w 0x244c0a241818a1e 0x17d40c081c10392 0x12240eb85750dba 0xf426384c3094a)) (q (w 0x31424284c10a1e 0x4dc04c84c5022e 0x63c087825b01c2 0x364453410f845e) (w 0x264261810f045a 0x3ec4ec400b8016 0xe2c24a8044821f 0x1214000822f0fb6)))) (q (q (q (w 0x1b742fa8a52808b 0x307c12d41178ada 0x1304041825a828b 0x1940bb80630303) (w 0x5bc0d0819b045a 0x130c117848502aa 0x45c52f80c50132 0x15b436e85d7008a)) (q (w 0x1de2022c1ff0422 0x1f2c0228099098e 0xfac2d540458016 0x143c1378537142e) (w 0xd3c1aa84c104b6 0x1ec4b480db02ee 0x1b742eb8211045e 0x1b4441c86d310b2))) (q (q (w 0x2d2c2ba86d90d86 0x12243bc87cb0192 0x7fc00580c5090a 0x1d0c0228099098e) (w 0x243a022c0450192 0x18e1178155047a 0x8b40c786e70599 0x20340aa816f02d6)) (q (w 0x26426284c70986 0x66e2bd88c4822f 0x26426280451021 0x32403d81cc808b) (w 0x131c3bb822f0387 0x26426284c3101a 0x15a41c581168393 0x61409d858d048a))))) (q (q (q (q (w 0x1f6411784850392 0x11400587c900ba 0x1c9a08bc099098a 0x45c07080f90336) (w 0x17410887d900f6 0x130c3e48777101a 0x2c04c84c7098a 0x93c48d4117808a)) (q (w 0x141443781d08393 0xe412681150942 0x13042938245047e 0x8b40b782a70392) (w 0x121413580fb01f2 0x26426180bf045e 0x1eea01cc045018a 0x7263c987c71166))) (q (q (w 0x17d4244874301a2 0x7362ba86dd0bae 0x75e3b3805d0ed1 0x130c01c81cd839a) (w 0x1140058099098e 0x3cc0e64039822e 0x26426384c30072 0xe608b80450016)) (q (w 0x175c2fa82c90391 0x7260eb85750dba 0x4ec00c8b5703ed 0xf7c2c684610886) (w 0xe2c4c58569079e 0x45c01c81c904d6 0x131426380c50016 0x11424480990986)))) (q (q (q (w 0x6020e6c485045e 0x9ac153822d031e 0x2c08b80390392 0x26426184c7018a) (w 0x121411780450912 0x5ac6084181839a 0x165c233859a83b7 0x122c01880a883ef)) (q (w 0x89c06480dd0056 0x7dc24b8505048a 0x8bc29383470676 0xf341e7855f039a) (w 0xe40e481810886 0x1224261800b008a 0x45c04c84c7018a 0x1ec382819e83ff))) (q (q (w 0x2541b380a88417 0x82c60686f4847b 0xac1368115047a 0x4ec11380c90062) (w 0x1e7428282450496 0x63c11681f702de 0x7fc2608177031a 0x15d436e85f50bae)) (q (w 0x110c1e783cd0abe 0x45c01c81c904d6 0x130c26380c50016 0x8bc02284890132) (w 0xc60c081cd090a 0xf7c502841d0b31 0x60417580310b76 0x45c01c81c904d6)))))) (q (q (q (q (q (w 0x131426380c50016 0x11424480990986 0x126a005c485045e 0x43c04031924a) (w 0x1f6201cc77f0f1e 0x15d2022c7c900ba 0x96a04cc2990d32 0x105462740c59886)) (q (w 0x1a42e14115881e 0x2d6c3a74117940e 0x194a09dc4f9184a 0x180c2de86fd06fa) (w 0x60603580710bfa 0x31a4159830305d1 0xe5c430822b07c6 0x156423f85a50726))) (q (q (w 0x1e140c088c30aaa 0x1ac3b08bd9123e 0x1dec3c4807b00e2 0x1e1c24280da831b) (w 0x2e5439182b3094e 0x25a403d819305be 0x129c3c340db8422 0x30e296850f0186)) (q (w 0x1c44527827110e5 0x7263bd8789189a 0x7363c281550d99 0x14dc0f587890bfd) (w 0x1b0c3c38485039a 0x175c51e89690db2 0x24543c282110dba 0x23f416e829b0526)))) (q (q (q (w 0x73603d85750db6 0x129426d88130945 0xb743c28293039a 0x64c2b5852d122a) (w 0x1b0c36d88fd00f6 0x175c51e81550db2 0x73610885750dba 0x14dc29d82d10185)) (q (w 0x36e29780da8187 0x72422288c50e21 0x30c06d8be30f06 0x25a40bb81cd0566) (w 0x17d42eb88fd0d86 0x1b7436d86d90c7e 0xe410882650aea 0x30e2b58193071e))) (q (q (w 0x7b206dc17d095d 0x16ac2d485190a2e 0x92438882ff04ea 0x1dec3c48421088a) (w 0x844106899e8393 0x51c329802313f2 0x21643c485550aae 0x1dfc2b986d31042)) (q (w 0x11fc4dc4023806e 0x1d8424689490312 0xa6410885310a66 0x169c37d89f90a1e) (w 0x1b4c410852d0046 0x1b4441c86db11fa 0x1cec01b877f0ae6 0x285a011c2750f22))))) (q (q (q (q (w 0x14dc29c8355069e 0x16243bd88730b42 0x51e2b986d90d86 0xb8c1a784f70a69) (w 0xd5426f8392839b 0x227c0e68881052a 0x51c108820d0ec2 0x1dec3c485570b12)) (q (w 0x1b0c36988590a5a 0xdc3bf85730db2 0x52442d41478f0a 0x7363f780be8293) (w 0x111a076c44501d9 0x16bc55941f7827a 0x82e1c4889483ff 0x13da0a4c14906e9))) (q (q (w 0x138c35d422789c2 0x92618b852a847b 0x5a2125c20f1365 0x1ec08e4169841e) (w 0x9361418550823b 0x1efa127c00f0459 0x13b2133c7cf00ba 0x3cc3d4426986a6)) (q (w 0x16c45a0426d8022 0xa6e2678b7484e3 0x7d41108ac703a1 0xa9e2d883710a9e) (w 0xaa602e80050f81 0xb261b3844308ed 0xb363bc80050ecd 0x7be0f381ef095d)))) (q (q (q (w 0xb4616f893105b9 0x11f216fc03f0f95 0xc72171c4790622 0x1ee432f87a10222) (w 0xb7a173c37b06fa 0x1de440489c307ae 0x1dcc1d542df8fb6 0x1af43768747035e)) (q (w 0x1aa435086a711fa 0x1edc40488870a22 0x1ffc40782b90fea 0xb7c26684d309aa) (w 0xfa16fc7db0ef2 0x1f6c3e587791012 0x7c422b85a685df 0x1a9c33e86ed1132))) (q (q (w 0x134c3fa8b990d52 0x1af40d784371386 0x1edc40482b912da 0x2e443ff85110fb6) (w 0xbbc1eb8585101e 0x1e420f8c2df0ef2 0x1b8c1e542df8802 0x117c04f83a30566)) (q (w 0xb7c560850d0842 0x1d7c1c180ed0e52 0x1ffc4b783af101e 0x160c26987f51722) (w 0xb7e3bc81f107aa 0x242409583e91511 0x1e842fd88590ca6 0x9d437886e905fe))))))) (q (q (q (q (q (q (w 0x1ca463f8c37003a 0x3e421084430066 0x1b844c580e101f6 0xadc15e89890796) (w 0xf543db88090566 0xb740c088c2803b 0x208447e82ef8e8e 0x210c35186a910b2)) (q (w 0x58c49c43118902 0x40a189c0c90f22 0x2f7c0708bc105aa 0x1b0c4ef81771146) (w 0x19ac33785f50d42 0xcc18986530ce6 0x262c2b383770466 0xc4415e82b3003a))) (q (q (w 0x144416f87cb13fe 0x203c2c184d30fea 0x1ffc40487b7075e 0x1de40f883d51722) (w 0x25a200ec77904c2 0x95c4be8177186a 0x41c60380e10ffe 0x19bc2fa85d7013a)) (q (w 0x27fc068885d0ce6 0x1f6c00e807b0fea 0x97c1eb87cb07aa 0x2392081c073045e) (w 0x19d412b819113de 0x41e005822f01c2 0x2ef441485eb1075 0x40c00587ff020e)))) (q (q (q (w 0x1ec0c9807304be 0xf543ed8379003a 0x215a081c3d70f96 0x1844083c8591042) (w 0x1cc12f8a55147a 0x1ca20f8c01d0422 0x3440f842df8336 0x113c0398b590262)) (q (w 0x1e420f8c7f50206 0x1e42188c0c9128e 0xb7a189c10316b2 0x19944ec80e101ea) (w 0x251c2c180d909ae 0x1cc12f822f1586 0x1ec0c9852d0422 0x40c0f887cb003a))) (q (q (w 0x7c4098831283e3 0x143410b41f1889e 0x23242108177050e 0x3b4394827510ea) (w 0x74108807b0ebe 0x1444117825f0306 0x85e0f8800b0ffe 0x5dc336860f12d1)) (q (w 0x318440d825704de 0x85c3ed81af1376 0x8bc00581830ffe 0x740f8821104be) (w 0x311c16842178f22 0x66e074819a85bf 0x344039839b154d 0x265c1e2431380f6))))) (q (q (q (q (w 0x741088312862b 0x124200ec2170f96 0x7c400e880f0262 0x12d200ec44f0206) (w 0x6240d8410381c2 0x17d434980b48363 0xd3422c41f18bd6 0xe5a189c42b042f)) (q (w 0x2164414865505a6 0xde418986890d0e 0x1bc01f87788627 0x20241898b170ee6) (w 0x10ac57181050f6e 0x74524403f86f2 0xc4e10788c880df 0x17d4188803f0215))) (q (q (w 0x1fa452484550d26 0x1fa4215840900de 0x9ec3ff403f80de 0xc462ba881080df) (w 0x30ec0e289a5076d 0x71615c842b1052 0xe541bd837d17e5 0x8bc12b431b8732)) (q (w 0xc7e2408a7c863b 0x16bc3d683ff1339 0x1ec14c84890fb6 0xe3c1ec878107b6) (w 0xf6c3c0825f0326 0x17d449b4321871e 0x1f642d78b58866b 0x1f3419a86dd0ae6)))) (q (q (q (w 0x1f6c06883210236 0x1932190c7810912 0x1ec40c433598d2 0xd0601b877e8677) (w 0xd0403980c30f1d 0x1e44039878f0e76 0xd0e06883be8683 0xd1e28a81790955)) (q (w 0x29a1a4c2211795 0xadc46b43758632 0x4343c84379869a 0x1cc011878e86ff) (w 0x9d40a385a68047 0x1e3c2b986d11072 0x1e145ec850f00e6 0xdfc3c0878d0046))) (q (q (w 0x8dc01786948047 0x131c0c58c7303f2 0x6242428bd90512 0x4f4056402f81f2) (w 0xd6c032878303f3 0x24542c782030696 0xacc162899b1292 0x80e3c680370efe)) (q (w 0x1e0c1ef83bd10fd 0xa26039878f006e 0x11141c080d10ca5 0x1b4c42c82030512) (w 0x1b6c47e89d50dee 0x1e0401b877f0ae6 0x1cc3c7878d06fe 0x13042b1874c8407)))))) (q (q (q (q (q (w 0x63429783428703 0xe041598949122a 0x208442c8189088a 0x1e1436888390da6) (w 0x1dfc2b986db11fa 0x1cc3c7878d006e 0xa241ad8af4831b 0x247c101818d0f06)) (q (w 0x8c388802f0f0a 0x1e342b986db11fa 0xdfc3c080370efe 0x1232011c0730f1e) (w 0xbe410834b1246 0x87c2b986d306c2 0x11fc39880f91902 0x1e3c15981890976))) (q (q (w 0x132c44b891f00e6 0x63601b877f0912 0xd84103802f0da5 0x63438889f90ae6) (w 0x225c23f82b3123e 0x1e3c01b877f0976 0x1224265818900e6 0x123450c889c805f)) (q (w 0x247c3c18c190aaa 0x9d43c883690b4e 0x20e436988210912 0x1cc3c785710da2) (w 0x11141ef83ca831b 0x12f456685630407 0x1dfc03989150566 0x194c37e84ee843f)))) (q (q (q (w 0xa262aa85590b4e 0x604144891f1185 0x3e410f807100d6 0x20e447e818d0e22) (w 0x1b4436d88591042 0x143c29085710da6 0x1dec3c48489005e 0x6240c980370efe)) (q (w 0x1cc3c784cb0a5a 0x8dc40a825a805f 0x1a540e8838b01e6 0x586398816702c2) (w 0x5840b3c74f0f21 0x1e14242818b0c16 0x62401184cb005e 0xb72011c37f0f02))) (q (q (w 0x1ec36d88fd0332 0x12944c082b30ae6 0x14b403987610f1e 0x262a017c7850986) (w 0x4ec54b8ba907be 0x12940398c290e9e 0x121426181330a5a 0xbc25b87910f0a)) (q (w 0x30c3c6402f806e 0xdc3bf802f0267 0x1d843c7837f0f02 0x1d82017c0730046) (w 0x1e0401b877f0266 0x1cc011878f06fe 0x6740aa81668267 0x4cc26184bb02ee))))) (q (q (q (q (w 0x15cc03d86dd0bae 0x1e3c3c28485005e 0xbe03980230ec2 0x197c322846b0545) (w 0x2ac41928859143a 0x2482099c5730da6 0x2d9a09dc58907c6 0x4ec317836309de)) (q (w 0x2644688a628277 0xc9455881330276 0x247c391807b123a 0x18fc42c883911fa) (w 0x1b7436986d10db6 0xbc24483410ae6 0xdc3bf80230ec2 0x1dec3c4837f0f02))) (q (q (w 0x8e039878f094a 0x1c40c085591185 0x2f7a017c10b0ca6 0xcfa04cc9df0086) (w 0x286419180d1044a 0x4ce369885907fe 0x1e14278891f063d 0x30640998ba90b3a)) (q (w 0x1e3c2b8844f0a5a 0x8c3c3879100e6 0x1dec13a8c6c8267 0x9a421386d11072) (w 0x1e3c2b686db0d1e 0x1e0c011878700e6 0x4cc3c184310266 0x51c20689088267)))) (q (q (q (w 0x10d421d85571102 0x216441c888f105e 0x27e436986d1041a 0x1e1c3bd87890ae6) (w 0xe3c3c780390f1a 0x8c099827500e6 0x4ee0ad8b3a8267 0x56e03982050f1d)) (q (w 0x7dc09e8a4d1855 0x6ac34a815b0dee 0x52c13281870352 0xe2c1c4825b04aa) (w 0xe3c01c80f90ace 0x56e099871100e6 0x7dc0b0c3b30ded 0x4e409e816082cf))) (q (q (w 0xf3c0b382cf00b6 0x15c436e85f502b6 0x111407c878f0046 0x1c44039838f0072) (w 0x31243b0405b8266 0xb741078293123e 0x1b6c47e807710e6 0x56e039878f0ae2)) (q (w 0xbba0b0c4fd0a99 0x5843c2891f0902 0x1e420b0c77b0326 0x5fc48f84fd054e) (w 0xdc411081610ec2 0xacc454815b0dee 0x208442c8731079e 0x15c436d88fd0da6))))))))) (q (q (q (q (q (q (q (q (w 0xe3c01c878f0f0e 0x56e137878300e6 0x59e2b382650629 0x22a40b3821902c1) (w 0x8c3c387310566 0xe3c01c83890296 0x2c243c8418180e6 0x148c48484f107fe)) (q (w 0x1bda0c5cc450f0a 0x25a4103820f03f2 0x3134029805902ee 0x62c3b082651352) (w 0x158c1c4814b0302 0x316c0ad855f06ee 0x111402d827704f2 0x1b742eb87310f06))) (q (q (w 0x23f4369882110b2 0x8c3c385710db6 0xe3c01c80f90f1e 0x14e099871100e6) (w 0x9a41e4842118d9 0x20e41c7877b07be 0x1a3c510844f0da2 0x1cc3c785710db6)) (q (w 0x22a40b0816680b7 0x166c1de81710566 0x16c134870118da 0x81c3c8850107be) (w 0x9bc13c8c5b10e6 0x208442c877b0e62 0x23f436888390da6 0x1c441c7803901f2)))) (q (q (q (w 0x14c510844f0266 0x1e1c2b886db0d1e 0x16e039878f0046 0x115427f881d1769) (w 0x2d7c2108373039e 0x3e401183c90796 0x21643c883df0ba6 0x15c436d868f0da6)) (q (w 0x1cc1c780390f1e 0x14c22781330e22 0x10242ca405380b6 0x1cc3c780530f1a) (w 0x96c169878a80b7 0x3441378129072e 0x1b4c42c8147105e 0x159c1bb86fb0d42))) (q (q (w 0xe3c01c871101f2 0x14c3c686d11072 0x8c3c385710266 0xb3a094c0730f1e) (w 0x9bc09c81f70122 0x24609e82b3067a 0x4a424087e30131 0x30c35085f50f12)) (q (w 0x2e3c37b80910e9a 0x3e436c86c30df6 0x1b4441c87830392 0x1b7431f805b0f1a) (w 0x4cc38887870ae2 0x1e3c01180530072 0x1e42011c073071e 0x8c3bf80370e76))))) (q (q (q (q (w 0x12ba011c0730f1e 0x21cc01bc1e103ca 0x15d436886a103de 0x14e42c86288073) (w 0x22845e6832908b1 0x20e4347836914b6 0x9d443986d10db6 0x104420c819680b7)) (q (w 0x24619087ba80e7 0x1efa04cc0d7146d 0x1962061c0050002 0x123c11641298bc6) (w 0x51e33b89748267 0x52e3ed803f0f95 0x10ac588855711c1 0x1402e87c682b7))) (q (q (w 0x112c3a64161901e 0x3ec079822c82cf 0x1d603a87ba82e3 0x6062a7850f168d) (w 0x1f3a0c5c2a90fa1 0x2cfc60540c38186 0x2e0058022831b 0x16e20cbc5af0569)) (q (w 0x1fa20ccc7cd021a 0x1743e641a9803a 0x72641f84548357 0x159436f83c10319) (w 0x624130825304b2 0x309a0c6c4cd1386 0x31344bf85b90a16 0x270c0c483d30dc2)))) (q (q (q (w 0xd1417a82eb14a2 0x1b7c2b1855d0106 0x2c0c682011336 0x1f5a0f7c261099a) (w 0x16e40cc810d187a 0xe7c0e98440821b 0x16e40868231047e 0x72086c20707b2)) (q (w 0x15940f7810d0b5e 0xbac4cd86df0aba 0x9bc28782010106 0x294413089c3031a) (w 0x5d2086c4cd0016 0x3bc05c897f0462 0x6d40dd8051043a 0x62405f810d005a))) (q (q (w 0x266c36f8565175e 0x1334005818d0402 0x1d2c011402d84c2 0x5d607e80b9021b) (w 0xac0ccc2410045 0x5d4077815f1802 0x63402f83c1017e 0x20b426682611386)) (q (w 0x624016889717ae 0x45a015c4cd04c2 0xffc2ec402d8a8a 0x2fe08587ad0bda) (w 0x8a01fc05d007d 0x3d4567415f8236 0x8bc12f848313b2 0x6361b68c4e82eb)))))) (q (q (q (q (q (w 0x2e403d8ad100c5 0x246c28f824101ba 0x97c5f081d7045e 0x18e00e802b0046) (w 0xf5c0dacb590045 0x18e00e85af00c6 0x74e3ba811b0fc9 0x203c02e806d0f8d)) (q (w 0x5c409941d383a6 0x18c0e980228267 0x26f20e9c00b0056 0x7be0b88133046e) (w 0x8a0fbc25f0045 0x7bc01d81f99236 0x7be1e9838312ca 0xd6c0f785470ecd))) (q (q (w 0x74c015800b0eda 0xeb40af41ef83ee 0x57a0f7c1ef0016 0x1b43bc42018016) (w 0x75c3bc42058ed2 0x249c64941d7840a 0x75c117842b06b6 0x7bc01181d70236)) (q (w 0x74c015800b03ee 0x17403687bc8237 0x9020ebc7cd0fd2 0x1dac28f81710386) (w 0x74c01181d7045e 0xac031811b0016 0x2ecc098402b83ee 0x14b4011825f12be)))) (q (q (q (w 0x8a031c02b0992 0xac264811b92be 0x43c14881b08263 0x132411780bd1386) (w 0x9840c485790056 0x43e1008062817b 0x43c3bc80bd0045 0xac09885ad0fb6)) (q (w 0x1c2408188ba817b 0x29c42f586871606 0x10ac130818910f6 0x132405e83ad01aa) (w 0x18c01581310b5a 0x5d404c88e480c7 0xeb40a580630016 0xac09885ad017a))) (q (q (w 0x1ef2015c1f70046 0x1b438b40638356 0xcc17240bd80ba 0x105c00780150032) (w 0x104c2cd40338832 0xa643b340d58b16 0x43e1ad894c8207 0x222098c00f15f9)) (q (w 0x5d605680a703aa 0x1d9a0d5c015049d 0x2443e741b18812 0x6ae00c81aa8123) (w 0x203a017c0d1005d 0x44453941c38f56 0x4c600a813083a7 0x75621184031689))))) (q (q (q (q (w 0x75e2e182970cbd 0x6ae209841b0355 0x15f20f7c2630045 0x124c3ba42058b5e) (w 0x8765a4865c8433 0x87e08a89250745 0x82110c79d0045 0x3442e284090c32)) (q (w 0x49438740218ee2 0x8c60688766844b 0xde13f80370c41 0x287c317824189de) (w 0xc8c3b887631716 0x1b4435086dd0c7e 0x1dbc2ba86db0d1e 0x1d3415982c5049f))) (q (q (w 0x16a12fc3830896 0x1dc43b1805b8862 0x2b6c01142638aea 0x1fc461876c84cb) (w 0x2c4161865d0aaa 0x18b430285cb0d6a 0x1ac1ad845105d2 0xb7416c8a1300e2)) (q (w 0x1d8c1328a910526 0x2084252872d0ee2 0x1a3c36888390da6 0x23f4159830307fe) (w 0xac3bb85750db6 0x1fe0d884030596 0x1da40d8c0010599 0xac3bb807f0513)))) (q (q (q (w 0x2a5c47682dc80ff 0x2a545488a730526 0x1dc43b1877914be 0xd4c22a88fd0566) (w 0x843b382cb058a 0x1a3c03f845b069a 0x17d436988590db6 0xac3bb85750dba)) (q (w 0x1cb4165802304ca 0x116c1a680210ece 0x216436d868f00fe 0x15d436e85f50da6) (w 0x1da2151c02b0eee 0x17d401082a3059a 0xd3436988590dba 0x1b6c347807f08b6))) (q (q (w 0x8601587770aea 0xda03fc05b0ae9 0xa8e5c5862f0b46 0xa9e20480d10ba9) (w 0x31413783bb006d 0x2a441e08adb00c2 0xb5c22d83ff0746 0x1dbc2b5872d0ee2)) (q (w 0x1b44350863f0042 0x1d8c0118b8b0566 0x1a3c15387670706 0x17d436988590db6) (w 0x6c43b485750dba 0x93c54a40618526 0x18408580c91522 0x1da401082b30526))))))) (q (q (q (q (q (q (w 0xa9c3b387790362 0x1b4c42c86db0d1e 0x1862ba86dd0bea 0xa8c306803901b5) (w 0x284c03584250776 0x1d8c5c5806105ba 0x18fc010876f0ee2 0x1a3c36886a10dba)) (q (w 0xacc2ba86db11fa 0x31412f81ce8073 0xdc543826f01c2 0x100c3b3862f1512) (w 0xacc3b887630b26 0x18fc010876f0ad6 0x1c3c36886a10dba 0x2f340d8876904c6))) (q (q (w 0xe422c834d08aa 0x1c42ba86db0d1e 0x2a443b3402180d6 0x42c14980c90722) (w 0x11541ff802105ba 0xacc0d887690072 0x1a3c47e86dd0bea 0x3092010c5750db6)) (q (w 0x8a01bc4f9124a 0x112c6274039834a 0x31628f802280c3 0x36e28c89530a71) (w 0x69640480050f85 0x8a0aec15d0045 0x90c01141b1847e 0x8fe40d8022839f)))) (q (q (q (w 0x8a121c2450045 0x35c0114245848e 0x36606c802281af 0x8a0b1c1630045) (w 0x8bc011424784ba 0x5960b28022845f 0x8a0b5c16b0045 0x4d4011416f82de)) (q (w 0x93e4728022826b 0x8a12ec9390045 0x19d401142639382 0xaa64188022854f) (w 0x8a15acac30045 0x120c01142c39656 0xb3654c8022858b 0x8a177ca3b0045))) (q (q (w 0x19a401143038cf2 0xc8662c8022862b 0x8a0e5c1cb0045 0x221401143299422) (w 0xd064228022867f 0x8a0c2c1850045 0x76c01141838306 0xc7618e802283b7)) (q (w 0x8a1a1c9450045 0xac3e040238132 0x3bc34040998f92 0x224c485436181ea) (w 0x166427883ff0a46 0x17438b43698b2e 0x17438c436d800a 0x1743e843738e2e))))) (q (q (q (q (w 0x17bc01643778132 0xb631a86391052 0x287c1bfcbcd1101 0x2e942fa81f10d26) (w 0xe06065883483e3 0x201401681f1022d 0x1c9a016c3810f66 0x20a407080071626)) (q (w 0x2dfc5e141f19072 0x1f6a1c4c271080e 0x1f2c3f4872901da 0x2d7c4ac8924871b) (w 0xe461c183d11786 0xd5441c81ed105d 0x208c34b820d069e 0x120414c85230116))) (q (q (w 0x16c3e6408b8a22 0xbac1b3817483db 0x260c27c803082eb 0xe140984031883e) (w 0x17c23d4131870e 0x13f40b584a280bf 0x32436b8778870b 0x38408283d10706)) (q (w 0xe1e2ba86dd0bea 0x27221cac13d08ed 0x454445439b870e 0x189a1d3c39b0886) (w 0x23140828a5b01c6 0x1d1c16e807700d6 0xf2a071c70f0a5a 0x1db414980e30566)))) (q (q (q (w 0xe9c064821f0746 0x1114221843f022a 0xe0c1c3839b0842 0x1b742fa863f07a2) (w 0x1b6c47e86d11072 0x2ca416140e38aea 0x1dbc1658264822b 0x1cb408a82b3028e)) (q (w 0x1b4441c86a107a2 0x38e07187750aea 0x38c21083330209 0x3242ba86dd0bea) (w 0x1bd41a5839481c7 0xa2407183a6822b 0x186224806081c7 0x1c3c01084210e99))) (q (q (w 0x1e52104c20910fe 0x4243a681110842 0x16c2fa868f0e1e 0x15d401086dd0db6) (w 0xd42132c7630ee2 0x99407f85e70096 0x23f406480cf0196 0xe0c12f8a950db6)) (q (w 0x16c38783010ed2 0x38c3b587710aea 0x1dba132c7790ec6 0x1974609818f0482) (w 0xd3416a80870c5e 0x11641b784ff0162 0x1ac21080610bce 0x2a1c032807102da)))))) (q (q (q (q (q (w 0x42c5c5874d01f2 0x97c50f8a9504ca 0x17d4350868f0e1e 0x1b4436d805b0c7e) (w 0x1dd42ba80210dba 0xe0c3b187710412 0x1dac3bc83010ed2 0x2a5410e406b81c6)) (q (w 0xf2c22580f701e2 0x1ddc1e98383050e 0x81c054408780d6 0x1af45c78be30dea) (w 0x1dbc28889ad0d42 0x16b42ce40b18056 0xc5c3b680b10eea 0x15418c8925061e))) (q (q (w 0x1dac54a82cf0746 0x1114224844b00c2 0x76415983d30706 0x1ac3bb802b010e) (w 0x1ddc1e983830472 0x7dc58a405580d6 0x186035877707a6 0x1dd41ad885f18fd)) (q (w 0xb0c56a806107fe 0x1ddc015876f0862 0x21e02a870f00d6 0x1ddc1c182c316c5) (w 0x21c3b540b180d6 0xd6c5cb40878162 0x1dd428882750163 0x2dbc210802b0ede)))) (q (q (q (w 0x1ddc1c183d3010e 0x38e02a870f00d6 0x1dac0cb8879043d 0x1ddc1e9838301c6) (w 0x2ca2071c08700d6 0x38c3b6809f0566 0x1c3c015876f0eea 0x21c5b7842100aa)) (q (w 0xe0c035877707a6 0x303202ac77900c2 0xa4c06482db014a 0x4c415c83a3074a) (w 0xd2c1b586f502da 0x258423c8475027a 0x1543b4802b0ede 0x1ac3bb85b307ae))) (q (q (w 0xaec4ee86f480c3 0x18423c8775027a 0x1dbc00e85af082e 0xf5c02a87690056) (w 0x253a030c06b0eee 0x313c1b382b902da 0x65c23a834b0e5e 0xf5c015876f0b5e)) (q (w 0x1da4074806b0eee 0x1de4030870f00aa 0x21e2d7877880c3 0x18603084170ef1) (w 0x133c052c5ad0235 0x1b413d877501c7 0x1de43b4802b0ede 0x1dac02a806b0eee))))) (q (q (q (q (w 0xac61c406180c2 0x184210806b0eee 0x1522078c0550ed2 0x21f454a8339068a) (w 0x16b403084cf09f2 0x1ac3bb80f10eea 0x15602a876900da 0x1de2030c3d70921)) (q (w 0x1345ef405580aa 0x16ac0a381e700d7 0x1b4435088390faa 0x3c628887710ade) (w 0x1a843ea806b028d 0x14442d582730ee2 0x9bc07c80388263 0x144463f85ab0e1e))) (q (q (w 0xfc3b480f10eee 0x1daa0b6c0550ece 0x3c43bb83d50232 0xe43bb41198ed2) (w 0x3140b8420981e2 0x1da407887770a5a 0x87602a8767007e 0x87e395806b0951)) (q (w 0x6d42d780b10ed5 0x46407887770ef2 0x1bac352821f0aaa 0xfc3b8851102da) (w 0x4d2058c0550ece 0x7dc15381d102d6 0x9bc4d180b081e3 0x1bc431f821d0412)))) (q (q (q (w 0x18c43bc40b182da 0x1b542b887770233 0x1da20b6c0b10eea 0x1a2c2c94209807e) (w 0x5b602a876702da 0x5b410ecba90ed5 0x2c605887750ef2 0x2c6058800b0edd)) (q (w 0x188c58b81a3109d 0xd6c28887630ee2 0x5b63b780550ece 0xdf43fb41a3885e) (w 0xe4c17082d9003e 0x167c14a83550732 0x1dc430f8623044e 0x23f436988590ec6))) (q (q (w 0x1543b3856d0db6 0x7c5828534803f 0x1b0c28887630ee2 0x1b4a00fc56d0db2) (w 0x1ddc2b680b100a6 0x7c029c0550ece 0x1dbc3bb84890162 0x296429a401f8016)) (q (w 0xcc41a7829308fe 0x23f4361801f0456 0x1b4436d86d90d42 0x2c43bb84db0ada) (w 0x2c3b785110a5a 0x262410582ce803f 0x9bc092420b87aa 0x49628886a1067a)))))))) (q (q (q (q (w 0x2e3c37a813d0f45 0x82c62781250d7a 0xc8c195843b0e1e 0xf543b785110842) (w 0x11dc164818c824b 0x1c3c21e813d07c2 0x6363b583ad0842 0x16bc0cb82a108e9)) (q (w 0x10d4440877905fe 0x1bd40df8683031a 0x10843b18771171e 0x16620c6c76b07aa) (w 0x169c3bc85870b5e 0x65e35e88390a22 0x65c13782750449 0xf5428886bd0d42))) (q (q (w 0x7c092818d032f 0x2c421081a30ed6 0x7e005876f0a22 0x1444139820d1879) (w 0x36c5e087c4824b 0x636092876e81b7 0x20e4350851101b5 0x36e36c86c30da2)) (q (w 0xc9c1aa8053060d 0x1dc43bb856d01b6 0x6343b783ad0ec6 0x14e058800b003e) (w 0x8345c781150a71 0x1c3c02983d5032e 0x1dac3b785110842 0x2c4005801f031a)))) (q (q (q (w 0x65c50b89f280a7 0x2c421084890ec6 0x27ca08ac00b0ede 0x15b436c8a170d86) (w 0x1d8c1aa81150eee 0x10ec21a818d0ed6 0x2c4005801f00a6 0x83429c40538912)) (q (w 0x36c2b68777032e 0x7c0c6876b00a6 0x1dbc05884210a22 0x841e3401f8016) (w 0x113c3bb805507be 0x2c42cd84210abe 0x7c3ba84f90232 0x1de400f8775043a))) (q (q (w 0x254c0f087c4803f 0x1d9c00f82088043 0x283c5c7401f80aa 0x1adc07086f50226) (w 0x14443278c4f079a 0x11f43ba802b0ede 0x82a029c3d505c6 0x14a058c02b05ea)) (q (w 0x1d9c10480b1010e 0xa6c104405380aa 0x1543b380d100a6 0x117c22e849080a7) (w 0x8643b44087803e 0x1de2058c02b0ede 0x1dd405884430066 0xce00f83ef010e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,14563614787),(2,139102516093015),(3,1116980128896811128),(5,1892581),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,16913473761),(15,125908846706728),(16,14094924821460748214319),(17,138552760508550),(20,62871669684270893737582734),(21,2040039),(22,119995037722297793434542121),(23,881516076996489590781547921448),(24,4888635187877549298316761596805324),(25,9187509996732049326120),(26,14228693133),(27,76473450461726245939486926),(28,16711663766),(29,1121514519010779269),(31,712789),(33,13209129821303330324487),(34,1139547059529613432),(41,75264081893228398324744232),(42,14295564328),(45,13909390025412540121119),(46,16979255381),(47,109414159106183),(48,9445854494553026601173),(49,1139533865390080096),(52,153937466695687),(53,477420596251394087),(54,1139536064345866327),(55,1135033557518655575),(57,9335065932723589333078),(58,7896161319037332037718),(63,544993835538202655),(65,131957436039359),(69,279807093786799207034005241918),(71,9961593115210722435078),(72,1026938377012428841),(76,116556286443604),(77,13221855373),(78,3481929),(79,4169428086951623835679),(82,139104932995304),(90,1860180166660776015),(91,876630),(93,116558367203463),(94,9335079414381654237214),(95,77380586962747860386480136),(96,1121521665903853652),(97,1139536064412590180),(98,2039941),(99,10331167590307453239304),(106,139104060399829),(107,14295408787),(108,14295408773),(111,508960088904769556),(113,139104932995301),(118,123709488275615),(120,1121522213780209814),(129,954855486757838888),(131,1878056575655247892),(134,1384596),(135,508960089911623700),(136,218257487446025),(139,14647975850254233051154),(141,17181909224),(142,15237474529527617568777),(143,463924093771915295),(144,255045270354460631542750789672),(146,62129319977007),(148,2695441),(151,66526292639811),(152,124835684944349643104043048),(153,72544072545535535401287812),(154,2039972),(155,1040435979473903751),(157,89471284013947345258471428),(161,8120885279),(162,10921328273431856545833),(163,14094924823110016024646),(164,77380587638373577205080233),(165,16913187028),(169,80273342496881),(172,8855482117502895767718),(173,436899747228794902),(174,11611218085),(175,125350835830825),(176,131949516423255),(177,11342749829),(178,15369314469),(179,968389382498730143),(180,34087612104721),(181,15369347237),(182,69519433242810033396629544),(183,15369281669),(184,131955824976004),(185,1026915284316102788),(186,68009715026025071334457476),(190,1324083581899038726),(191,66525151658025),(192,633898146602546530434740592702),(193,1031441425005691013),(194,125906028175508),(197,1139537163924217958),(200,1035923583082487942),(202,13909353997715435724841),(204,12349489300),(205,47831977287688),(210,66527634841684),(212,16913473632),(213,1139542661952872654),(215,62129319952471),(216,12349489316),(217,1139547610023633080),(218,17181909208),(222,4169459609949992255536),(225,1135039054002954308),(226,1860087808086777943),(228,495449291633688638),(229,1139543212245663913),(230,139103590449315),(231,101167016476820),(232,102266259734690),(233,32040113316021723254112265),(234,53332421566486),(235,2150185509078721655943252760641540),(236,15436669071),(237,1139536614974324909),(238,131957302001805),(246,933474497362826603890211307551),(247,16711622825),(248,15238127580613664768087),(251,2039993),(252,1507492),(255,1139547610292166869),(256,127000103272489),(257,614085665033046962204574998678),(258,1139547610493493464),(266,277318517883936929756622225417),(267,193520556818511),(272,12349489285),(275,59930095222830),(276,9335065929424986644521),(278,131951194325124),(279,179),(280,116559507161109),(281,968375086901174407),(285,1013431976379195590),(286,504464188006580270),(287,12752191638),(289,11946721428),(290,12349374612),(291,1515689),(292,72846340956972236466946222),(293,22542404452369),(294,693276648355415132653111025672),(295,1507476),(296,1531277205324840980),(302,16711450772),(305,102768140539721085639868484),(307,1139536064413335652),(308,193520556744781),(309,1139534965237276850),(310,8486502191235264528531),(312,1139543212715417813),(317,62129319977047),(320,80273342496835),(325,887298196832829572),(326,896305396087570564),(327,950348591616016516),(328,124804368744580),(333,1121528813736173783),(334,1824111785142272006),(335,871612556682229075378531115028),(337,3992312561280977665028512001272597922693300290),(339,12349464726),(340,15385413275336714133572),(342,116561924366468),(343,125358017388676),(344,125358554259588),(346,125358822826131),(352,115465624150921100168511526),(354,16711663751),(355,8191322758109539254407),(358,125356741525544),(360,99143871148965503038455812),(367,6652877963395630028434681800736772),(370,9335034403677772824780),(371,487338849928801524487330248098301910466564),(372,15053020595190753755202),(374,923326993851793540),(375,117107988676675),(376,34156176249234388490403886),(377,932334193106534532),(379,1724939137335443543),(380,986377388634980484),(381,7464206541842175091974532657332272),(382,119860593524899),(385,9335183005970116919446),(388,13577312605486631723077),(390,1085494519158989007),(392,25234997496),(393,279245719435616264),(394,15503532182),(397,102762605791365006471888902),(398,12349390998),(399,544994935452770372),(400,1876137),(404,18791989256),(406,14094789720068594458692),(410,252565763055637102945328340998),(413,436900847075794964),(415,14295695507),(416,9335174021863895138514),(417,16712007896),(419,13208377720165357707305),(420,1085469776657268881),(432,963857741566214230),(433,2271892347914856037619194541916176),(436,9445872513890881675349),(438,1139497575264215070),(441,1139528367697281054),(442,62871706672328035255042184),(443,9335088446873300566118),(444,463924094107770948),(447,871541827770219239349997289518),(448,6308945939),(450,1085495068914647213),(452,1139543211977138389),(454,1134959888427548702),(456,9335083949321189236886),(462,193520556744735),(472,107603843818133973143019588),(477,14942340134597927993410),(502,10134429781),(507,8191322758108935037013),(508,1333091880732508167),(515,1139534415213011077),(532,12618036870511105556559),(553,193520556802127),(561,137453383622819),(579,15436906723),(600,657599221734514775),(620,139102583545977),(628,125358352932996),(631,27112849471),(634,200118633341004),(649,13208377720165559361615),(657,1603340847884836949),(658,1463717712080592900),(673,77380144848943670346965168),(674,188022797295635),(675,55531847458896),(685,1720437186975424543),(699,8120868886),(700,118209849376915),(704,1153060609606820053),(731,124830114099726113311481878),(737,1787965337157812228),(738,186923486978116),(739,26106216494),(740,1823994134176776196),(741,1842008532686258180),(744,139104060407995),(747,3547433),(750,3318031),(751,3350799),(755,25994340227052891329839108),(756,13135667103081949831245),(759,3449113),(761,3514649),(762,3547417),(764,131403989008559),(765,3547423),(770,3350821),(777,3481897),(778,216195324518252552),(781,58277539201042),(782,62128246087688),(783,26575978542),(784,27112849454),(790,14499618272979467206722),(791,14942340130748496445506),(792,1139547611097506012),(795,1657386790648668208),(799,3547457),(803,3318085),(809,1531279404348096532),(811,108209708004949294739423238),(813,80273342496875),(815,14610298737421724516418),(816,1026900988382969956),(817,954843394345042004),(818,138548264091780),(824,3514709),(830,3514711),(832,963850593599782998),(834,1035908187637710950),(839,3514721),(840,1008886589873487968),(845,3481957),(848,3383655),(851,3481959),(855,6308945927),(857,13577312605488041173069),(865,3481969),(866,9187239737317724815473),(867,9335137996365679403184),(869,15237452008780970213426),(871,1117012568181407864),(874,3449209),(881,968382232652865668),(882,1860038328989499414),(897,963857191810539654),(901,106389604687705569246150722),(906,711649014467035166),(910,1139533859148005463),(923,14429741119),(927,8120336392),(931,180326685523973),(934,999917328870719647),(936,68916630787694273967980631),(946,180325276221481),(970,14611406631727425896514),(982,414377899525832712),(984,53332018757673),(986,1116972980930379896),(988,13209345994085242626116),(994,1612356293946564646),(1002,1860048775423967270),(1009,1612464595372122159),(1020,945889561695021247652740915262),(1027,8120508436),(1035,2892057),(1040,3416421),(1042,76472970819351584565772492),(1043,423386198426435592),(1044,3383639),(1045,2810185),(1047,1720442135448969278),(1052,3383679),(1057,1612349146651205702),(1061,9335137994716478775460),(1062,1004420928095150239),(1064,126457864577158),(1065,77380587633869974691758242),(1066,3800484194429417340950),(1068,3416405),(1072,74962256325246109626417350),(1073,436900845599203336),(1074,127558718431395),(1075,3579082728199984545812),(1076,67076719509535),(1078,136349106503689),(1080,2629753),(1081,8120680496),(1082,60479448268848),(1083,67077591777328),(1087,66528037576798),(1088,3911115110478942584878),(1091,1612350795918647383),(1094,1153058408234655928),(1096,1153060609002799309),(1102,140754468700269),(1104,210013231210558),(1105,116010826121366),(1118,2271904730338006202848682145497134),(1120,3449175),(1121,107605171299158485924904964),(1122,21475229727),(1123,3449161),(1124,279249567927812104),(1126,1720442134777831503),(1129,3449129),(1130,1117010915222388856),(1133,162730472669201),(1134,1117010915222290462),(1135,1139534964633067667),(1137,508967237542461481),(1141,193520556802135),(1144,226506979418206),(1145,193521630584924),(1146,18790817814),(1147,1153058409375523029),(1149,18790801415),(1150,3514697),(1151,57430765635211376213082199),(1154,188023401308247),(1155,1531279404817883156),(1157,186923755470933),(1158,2629913),(1160,23689609224),(1163,9335074942122001604804),(1164,117658348167263),(1166,180324605132841),(1175,53332622876734),(1181,1720513058714075230),(1184,222122824515632),(1185,32040334546326975309561860),(1190,436895898468384788),(1192,10035389090457874210824),(1193,210014908588079),(1194,18790817812),(1197,1507491),(1198,477417847472168966),(1201,69219231389185426411004063),(1202,1121523864994226360),(1203,26391030841364),(1204,162730942472230),(1207,1153058408905760952),(1208,9445872497402972569762),(1209,72845455265533977341075592),(1213,1153058408905744568),(1222,193520556802079),(1224,1062975421307985957),(1227,109413756452999),(1232,8120868905),(1237,62128246087728),(1238,1612350795918647366),(1239,1657386792527913008),(1240,34156213151735781672689695),(1242,140754468757724),(1243,34156065577780994248294462),(1254,1153060609606951141),(1255,1080981565830127687),(1263,1612349146651205670),(1264,3375225),(1266,1612345298226036774),(1267,1612345298226176038),(1271,14228299911),(1272,1035946675980648595),(1276,8120565791),(1277,1130533264211607716),(1279,138553766617157),(1283,18790817797),(1284,15938495839774628634672),(1295,23623114843),(1296,193520556793941),(1297,222655533981702),(1298,76473819383094722090934476),(1299,153937332396051),(1303,9445872497405791477956),(1310,162730942472228),(1311,162738794266665),(1312,9150589481488032718968),(1313,53331683049503),(1314,77380144848951916751347888),(1319,14647975849154721423391),(1320,140754200363177),(1328,66526963793951),(1329,4132561614353581310018),(1333,1612345298024325127),(1341,153937332477957),(1344,8120352776),(1346,153937466695711),(1347,8120352788),(1349,10000211990),(1351,25636462686),(1352,990910129817288852),(1355,108312969494662),(1358,1333121018260430853),(1361,91817341485097),(1363,216195324518236168),(1366,227054989860886),(1367,968378385436033183),(1372,544996034964373574),(1373,104465550336023),(1379,1153060609002873019),(1388,89471284000404110582022148),(1391,60479649480735),(1398,130307430326404),(1399,1139534415213011092),(1400,13209454080476299665487),(1403,1616859344019447902),(1404,7674638256168252850309),(1408,9445872508950931685538),(1409,193520556818449),(1415,436896997979709462),(1420,1720437186975506463),(1421,4169459609949858037808),(1425,1153058409979617464),(1428,972895731307823239),(1430,1139547611097505976),(1431,1540287703718486038),(1435,1157562007659872340),(1436,33249260510085932839911446),(1437,1333122117302255623),(1445,8120721449),(1448,1126026365982359730),(1451,140754468577477),(1456,188023401275411),(1462,72845455396146612939251857),(1467,9335137996365948010660),(1473,188022998622275),(1474,75264081708555524902273188),(1475,11879260191),(1477,23623114829),(1483,495449291633590334),(1486,1117020816129425449),(1488,1153060609002799277),(1490,21475221545),(1492,1139543212245655772),(1493,1139547611097530552),(1494,9335065929974743187652),(1499,477437638681616390),(1501,66526963794000),(1505,1139534415213011140),(1506,210014103625815),(1507,3911137633424881762350),(1510,193520556818509),(1512,139104932995241),(1517,138548129570897),(1518,4169428086951623770150),(1520,1139547610023649464),(1522,1008926177124515936),(1536,7342632901535245418628),(1537,15237839329344845758551),(1539,1477237308465381417),(1540,1333091880732368901),(1542,18790645777),(1547,1477237308465479748),(1550,871543943722458471275730321449),(1551,162738928484393),(1553,116561924366485),(1565,1860043277261791294),(1567,1035947774888738918),(1575,981897982156013608),(1581,105014904504479),(1583,193520556793943),(1586,1121522215793655977),(1587,1008893737839919200),(1589,1720437186975457367),(1592,1040429382202810518),(1594,140754200338601),(1595,1153058409173942441),(1601,6788946816809346777175),(1603,1914091971422199856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695529 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c234846d0369 0xc6a019c01f0066 0x344082810b0082 0x1b7436985f510b2) (w 0x1543b387710ae2 0x10642088c4f0646 0xffc01987770ef2 0x4940b64033803e)) (q (w 0x15b43bb802b0ede 0x21ca020c68b0daa 0x1dc4277862112a6 0x155c2b886d11072) (w 0xdec1cc82950c5e 0x1dc4369885904a2 0x15c436d868f08a6 0x1dac00f83ff0eee))) (q (q (w 0x1d8c02a87670066 0x14e02a876701a2 0x10441c842f0261 0xffc3ba88f30d0e) (w 0x14c015876f003e 0x14c07180330ed6 0x324121401f8ef2 0x10602a82308067)) (q (w 0x14e02a803f0ecd 0x1dac1ea82050ef1 0x40c26b8041021e 0x1d9c00f876d0eea) (w 0xac029876900aa 0x2c61ea81b4810f 0x21c2d980530ed2 0x1a24385852280a7)))) (q (q (q (w 0x19bc42c83530d36 0xde4020890710ce 0x40c029876b0812 0x1dbc02a87670ec6) (w 0x14b400f876d0056 0x20840174041810e 0x1b7436985f510b2 0x1db43b181030aea)) (q (w 0x1ddc02a8767003e 0x1064448401f8082 0x14e59787d88083 0x3740a8814d0485) (w 0x25c0e8405585e6 0x98a014c2eb0052 0x216414c82a90762 0x103417340879042))) (q (q (w 0x42c485865300e2 0x17d435088fd0ce2 0x120434f86970d3a 0x289204bc0d10532) (w 0x105c517859916ae 0x40e57b89ac81b7 0x144435088390581 0x44e190801e821f)) (q (w 0x15203cc0790625 0xc0c03980b90176 0x125c1ec85970b3a 0x3143a0811b036a) (w 0x7e40b5822f0332 0x316c12a405583ee 0x18c56f837306c2 0x3140b580550b5e))))) (q (q (q (q (w 0x1d04288822f03f2 0xddc0fb8b2d0fae 0x1f5c108856b0056 0x6ca02ac1f7165a) (w 0x133c04880b983ee 0x2965e8801f014a 0x57a025c04b0bcd 0x46c05287cd099e)) (q (w 0x2f4400f40a58b5a 0xbd420e40a5814a 0x17d419440bb85d6 0xd6c03d88e31412) (w 0x1f4408ac5110422 0x2943eb801f0056 0x129c64385f08233 0x1ec06f89670216))) (q (q (w 0x7dc08c40df8422 0x6cc02a84d68233 0x294015811b03ee 0x4643e685af003e) (w 0x1f3c0b28b8480ab 0x14d43e282f102ee 0x20e436185a70042 0x1a1c34682070d42)) (q (w 0x2e5c4798b1b084a 0x6ac3e6832306b6 0x1f5c28887970366 0x7bc01587d1014a) (w 0x1f3a08cc3ff00aa 0x4643dd8c7506d2 0x9bc02a802b0fa2 0x227429a411b8b32)))) (q (q (q (w 0xd6c2d386ed0d86 0x14440d981190f9a 0xac3e880a50fae 0x46c0f7858704de) (w 0x21c374411980aa 0x1f3c08c87bb105e 0x9bc08d858718ee 0x2943eb802b0fa2)) (q (w 0x7e2043c05503de 0x29441178253034e 0x21e02a808703de 0x1c6401c80c506c1) (w 0x1c0a08cc26f04ea 0xb1401c822d01de 0x18b41f488f28237 0x7a4197817d0c0e))) (q (q (w 0x1acc070812b025a 0x17ec361868f04ae 0x1bb43778177009a 0x2c6404f8bdd0de2) (w 0x46c62d87191232 0x31408687cf02ba 0x1f4c190822f026a 0x14440c987410f2e)) (q (w 0x7bc01587d10fae 0x1f3402a80a50232 0x1d202ac0870b5e 0x29602a87d9027a) (w 0x744055803503b5 0x1d45b680950692 0x10645638741014a 0x1cc0a483650aba)))))) (q (q (q (q (q (w 0x9c42d889cd1752 0xd602a87d909f2 0x1c6413a8b870301 0x1cc2c38365006a) (w 0x16c427c8ba9139a 0x7a01ac0550fb2 0x15840cc407382ca 0x256632801e80eb)) (q (w 0x296225844917c9 0x26bc29c8305044d 0x277c139827d021b 0x46628886a1021e) (w 0x46e123822f0441 0x5c420385770e2d 0x9bc0a2812581c2 0x1b7431f85d704fe))) (q (q (w 0x14b4394822f0ae2 0x7dc393801f0422 0xc5400f412b848e 0x43c13f871f0422) (w 0xc7411f817704de 0x18fc368852d024a 0x2f8439385710dba 0xc52092c7290256)) (q (w 0x80400f811b02e2 0x9bc087412b875a 0x5c418e823f02ee 0x8fa087c52d0236) (w 0x9fc110826f02e2 0x1c7c087801f0422 0x1b74368863f0256 0x43e296822f0aea)))) (q (q (q (w 0x4ae01581150e3d 0xf4c13789b70e2d 0x1b140b889f1047e 0x4ac00f82330236) (w 0x43c393802b0e3e 0x14b43898721045e 0x1b0c08c86d0821f 0xca08cc5750db2)) (q (w 0x3840b8810502de 0x9bc08c817704b6 0x1b7431f85f504fe 0x57c100871f0aea) (w 0x7dc00f87270422 0x49438d810f048e 0xce296822f075a 0x6cc38f827b0e35))) (q (q (w 0xdb4393802b03ee 0x1ca4019871906e6 0x1c645f0871a8067 0x2cb400f80bd02be) (w 0x1c5a05ec1f717a2 0x41606480d115de 0x2cec0bf847f1321 0x23d42f382bd14d6)) (q (w 0x175c3508a070196 0x1c7c36e86d10bea 0x57c10084f90aea 0x1c6438981050e36) (w 0x2f4393801f06da 0x2f4393801f100e 0x41639480330e4a 0x57424388df03a1))))) (q (q (q (q (w 0xa9c18a81f90642 0x46c38a80f30716 0x1c6408282470466 0x1c9405e872706da) (w 0x8bc394870d0066 0x1062d880408067 0x2f621f844305f9 0xa441168b770cc9)) (q (w 0xacc11d4105952e 0xa4c15280bd02fe 0xa2c08284d1003e 0x2f6116829b0f6a) (w 0x30341cb837b06c5 0x1d9416e832501a2 0x1b6c2fa885911fa 0x15cc17f86dd0da6))) (q (q (w 0x1ec05e8663055a 0x1ed408284d1003e 0x196c0a9822d0536 0x2f622782930502) (w 0xf443af85b101b5 0xa2c11680bd0562 0x4165e8875a817b 0xa94332800500da)) (q (w 0x8b414580bd0d02 0x16cc030410f855e 0x12c43ad810f045a 0x18614580bd0d02) (w 0x8b426788650559 0x18433180010eb6 0xac414580bd0d02 0x171c356400180c2)))) (q (q (q (w 0xc2c22d406189ea 0xc7c3f18061060a 0xa4c32d81530d0a 0x1b4435086dd0c7e) (w 0x19842b886db0d1e 0x22f205ec0010d22 0x21cc2d388a112a6 0x161c19682ff0e6e)) (q (w 0x2f42528463055e 0xa4c140865b02a6 0x1b6c47e86d11072 0x1a4434082b10ae2) (w 0xaba05ec28b0002 0x8b43af85ad16ae 0x2f614580bd0eb6 0x1d42087c1f712b5))) (q (q (w 0x46605e82b10326 0x2f415880050cc9 0x19413081b88237 0x8b426a814f152e) (w 0x46c3ad8119003e 0x1a3458141258516 0xb74111809d0036 0xa4c15782b90492)) (q (w 0x7c11684d5038e 0x1d6c01586850232 0x10ac092828b0236 0x2f605e80010d22) (w 0x7a087c10f0515 0x8b43af884b0f62 0x1a4454b82930522 0x198c14580bd0002))))))) (q (q (q (q (q (q (w 0x1c34426874c8233 0xe0c0bf82b300fe 0x1d7c42584d9003e 0xa04148865b045a) (w 0x4641528a970526 0x434880bd0516 0x1a42000c10f0f6a 0xeb45e180bd82be)) (q (w 0x43e00f8001039a 0x40e6806d0d01 0x7dc5f0410f821e 0x57c34888070eb6) (w 0x1a040688001039a 0x7c0878663007e 0x13c40c0410f8cca 0x6c24683710446))) (q (q (w 0x194c60685570ab2 0x1cdc33180d10532 0x17d41168bc30b62 0x1b4c41088590dba) (w 0x40e686610ae2 0x12a421282a28233 0x123416b82d308b2 0x1f8c57885e900c2)) (q (w 0x6dc26586850902 0x1cfc00d80650446 0x5340a9822d181a 0x1b742fa863f029e) (w 0x1b4435086d31042 0x1a442b886db0d1e 0xa04087865b0232 0x199400081cd0cc2)))) (q (q (q (w 0x32412381ce80c3 0x43c0a6815100c2 0x43c332822d020a 0x18426c810480c3) (w 0x186332822d021e 0x8b2082c15f003d 0x133c018410f97a2 0xf5c087806d0c62)) (q (w 0xbcc17c80050d9e 0x1994116806105da 0xc41a083a28063 0x1b3c14780010522) (w 0xbe41768665000a 0x412018c06105e6 0x16b447b84cf09aa 0xa3c14683ce80db))) (q (q (w 0x120418a8c3e820b 0xb5c17486051186 0x115422c8403069a 0x1a3c5c581050842) (w 0x1b6c07080711042 0x15d4543873f0da6 0x201c00f81cb0cc2 0xbcc14082910cb6)) (q (w 0x1b43da82ed05f2 0x2f0c348822d00c2 0xc434086650002 0x3840e9810880e3) (w 0x1a3c22a8421020a 0x1b7436d83530bea 0xa0432d85751776 0x1a44116806d0f6a))))) (q (q (q (q (w 0xc434080cb1786 0x1c406483a907fe 0x4030828f0cca 0xfc5f080bc8063) (w 0xb945e8801f0cc6 0xbcc17682f90062 0x7dc116866500c2 0x1c601f812e80db)) (q (w 0x18205ec03f0349 0x3e41b04061802e 0x29622280a4820b 0x2182087c38b04d9) (w 0xa1419a41198056 0x860f280208237 0x26c2021c4810085 0x135400f41258a22))) (q (q (w 0x4be0ae801e8257 0x7a098c4d1003d 0x98400f41458996 0x536111801e8293) (w 0x7a0a7c1ad003d 0x58c00f407d80fa 0x54e123801e82a3 0x7a0aec189003d)) (q (w 0x6ec00f4163830e 0x5960c98190803f 0x13720b5c19302e5 0x64c26b416d8326) (w 0x2060c9808082e3 0x198a0b9c0d1053d 0xbe4172828d07ee 0xa3c176803105e6)))) (q (q (q (w 0x1b43da866500c2 0x57c0a9893a82fb 0x9d438a80a5020a 0x20e40be84210b52) (w 0x198c02e85710da2 0xbe417285690b0e 0x8bc176803105e6 0x1994030828f0522)) (q (w 0x1d32036c06d0f6a 0x602052c1050406 0x9d434885b106e2 0xd24052871500fe) (w 0x8bc2b485870b1a 0x1b742eb88db0036 0x4c40aa87b50ae6 0x13e424d84a1099e))) (q (q (w 0xa44140865b00da 0xa3c146822d0002 0xbe4172866300ba 0x184176803105e6) (w 0x16cc4bd40018cca 0xc62d9896e8037 0x197a02ec07b0499 0x146c4214061822e)) (q (w 0x1bbc354814680db 0x11e023808c814b 0x6840bd802705bd 0x23044698b6112d2) (w 0x231c603807b0572 0x2bc02780aa804f 0x9bc2b287f8809f 0x16dc070825904ae)))))) (q (q (q (q (q (w 0x23641c882902ba 0x2ca400040ab93c2 0xec12e40af9802 0x3e438d403b81b2) (w 0x9540fd8164822f 0x4c611b80f30af2 0x51e28882fb135d 0x7a039c0730489)) (q (w 0x8fa0a2c15d028a 0x5440978c6718b6 0x2eaa0bec1350e8a 0x5f438d417f8256) (w 0xac3ef81af0872 0x5f60a4817f0fca 0xf3a0c0c3370a85 0x1ee45314187948a))) (q (q (w 0x61a0c4c4810a46 0x6400041818302 0x1044007c00f002a 0x4bc0fc40158832) (w 0x58c07d831c8033 0x54c00c40fb82a6 0x61e1f286ca8033 0x5920c6c17b07f1)) (q (w 0x187a02cc05903fa 0x3dc1634191949e 0x1de03b821481ef 0x2007c413001d) (w 0x3600b800d0026 0x3ec0a98023049d 0x79c4a18bb68027 0x8444b4827f1812)))) (q (q (q (w 0x155455c4017900e 0x8e466851b056e 0x10bc1a6851b172d 0x65e2b0859a8327) (w 0x316c0e8823504a9 0x112c4b141a3801a 0xac0088130834b 0x4c60a48be08023)) (q (w 0x69e13f890d12a9 0x78c3ea806b0149 0x6f45cb86870d1e 0x218a0d5c51108b2) (w 0x6aa0d6c70710da 0x24444c641b78862 0x159c02c825a8373 0x74202cc1d90e9a))) (q (q (w 0x3442941bb801a 0x6fe0068302837b 0x25c20e3c00d18b5 0x3458041cb801a) (w 0x74600686e2839b 0x3c20e9c00d0691 0x3401440f1801a 0x3600680ae8053)) (q (w 0x2be07c80590271 0x4e60bc8021033d 0x40204ac1490129 0x19f4214410190da) (w 0xafc08180a50aae 0xc2460b40a58856 0x1aa435088fd0d7a 0x83c521410386aa))))) (q (q (q (q (w 0x105c022417986ba 0x1f6c037880e833f 0x6cc060406f8056 0x76602a87da8367) (w 0xa0c5c1882b180d 0x139417b8a8e83b7 0x62c3ff41e189c6 0x12a403584aa8317)) (q (w 0x3fc29282d083c7 0x1de513807681ff 0x2f0c20381d10721 0x42402582dc83a3) (w 0xaf402182d08097 0x187c32385c90222 0x1a8436e85f50c42 0x15b436d88fd0da2))) (q (q (w 0x47608e873e8223 0x18ba0f2c71d0fd1 0x2e2c50f83bb042e 0xde186803683cf) (w 0x2aba007c41b001d 0x2e940c841ef838e 0x7ee05e80b68323 0x1f5a0fec0bd0fa5)) (q (w 0x79c3104035806a 0x179c301813a8403 0x4240598a0703ce 0x16c2fa85d70d1e) (w 0x1ec40386dd0db6 0x2c3ff80130aea 0x1f6c40487b70912 0x301c5e6805c80b7)))) (q (q (q (w 0x71447e868f02a6 0x1b7436886db0bea 0xeb40c5842b0ada 0x16c1c784890016) (w 0x201c065811080b7 0x1ffc0098021140e 0x1a8441c800b118a 0x1b441c6863f0bea)) (q (w 0xe3c3ed85750dba 0x4e02d88090f6e 0xae4084802501fd 0x17d403d8c07100e) (w 0x15d436d88fd0dba 0x2c0c58113004b 0xe3c2448013075a 0x35c00040138f6e))) (q (q (w 0x54c07d80730306 0x35401b405b845e 0x2a40a0403789f2 0x2040b281f30136) (w 0x2bc02c805f10a2 0xe0c15581a50e9a 0x8bc0f781c701f2 0x1a3c5a5820080bb)) (q (w 0x1b7431f8ba50db6 0x17e08981fb0aea 0x281c3ef80b30221 0x7444038109174a) (w 0x2d2c03d838f0016 0x15d436e85f50c7e 0x14089805f016e 0x63400b40738026)))))))) (q (q (q (q (q (q (q (w 0x1b74065863f0bae 0x8443cb8575100e 0x1f3401a800b0316 0x44c03981fd00be) (w 0x32009c013000a 0x8bc0fb803b0022 0x20441e9809500bf 0xd2c01440738026)) (q (w 0xa9443486cf03a6 0x2a442c3858b0b1a 0x2572014c4f90b36 0xcec28e809581ce) (w 0xa41ff81c90372 0x10c413a81790e0e 0x1ecc4028727027e 0x1ff4227805b00f6))) (q (q (w 0x4c1178185006e 0x86c054402980e6 0x214404081650282 0x59c07b80af00b2) (w 0x106c0078a410112 0x1740f781c70752 0x6140b788d50052 0x113c02d83830486)) (q (w 0x4c1178073006e 0x1a4c09c8200801f 0x17d435088390c26 0x3a014c5eb0be2) (w 0x1ff4014810b0192 0x1ecc4028073006e 0x3e009805b00f6 0x37c28881231635)))) (q (q (q (w 0x1ff201bc35b0422 0x3c40680370016 0x1f9a007c05b0026 0x1cc009800f03a2) (w 0x3c1e9805e801f 0x2e9430f400f80b6 0xb43ca86930c7e 0xb63d988050856)) (q (w 0x44c009800f0fb2 0x1f9c20b8ba8806f 0xde0098811006e 0x9c21986c1028d) (w 0x122400587fd035e 0x1ec30e82110f66 0x203400787d9071e 0x4e0098113006e))) (q (q (w 0x93c0d183a10709 0x209c39480e1054e 0xd0c15c807b023e 0x7dc2158113099e) (w 0xac3ff800f03b2 0x3c03780130352 0xca2013c0130352 0x76c0f081f70052)) (q (w 0xca201bc42b00f6 0xd6c0fb8459102e 0xac21580370ff6 0x9dc078403780f6) (w 0x7dc0c18c670072 0x6bc21c871b045e 0x38c01b87e50fbe 0x3c0ec802b0226))))) (q (q (q (q (w 0x3e013801303fe 0x762009c5d10375 0x5ec56c4027807e 0x34c06686050b96) (w 0x16e0d4881080b3 0x11202ec34f0c6d 0x259a02fc14b004e 0x844462406f81a2)) (q (w 0x95413a88dc80e7 0x2e9408840af84de 0x1b7406780cb0c7e 0xeb405b8573100e) (w 0x2c3e081130f26 0x38c3e440d5801e 0x3c3e587c701aa 0x1b0c5d2810c81ab))) (q (q (w 0x122436e86d90c7e 0x37e28881130422 0x3543e480e38aea 0x39e005800f0f82) (w 0x7dc5f081150f79 0x44c3e580d501ce 0x356005800f0f82 0x8c134805905d1)) (q (w 0x44c244807b100e 0x44c4d080d48047 0x344014895480b3 0x7ba014c07b0f66) (w 0x69c0bb80c9030a 0x44c03d822f1192 0x2dc014811281cf 0x1f9c00587fd075a)))) (q (q (q (w 0x602014c05901aa 0x273400a855f06ca 0x5627c85b11752 0x9d42d385871399) (w 0x1c1c1b8854f0a1e 0x13e42d88207041e 0x3444aa85eb1072 0x27ea078c11301aa)) (q (w 0x273412180f79846 0x3c451e81550082 0x13e42d8822f001e 0x3444aa85f10c26) (w 0x52078c11301aa 0x3da00ac0f9040e 0x7040c281bd0082 0x28f40bb815503de))) (q (q (w 0x3c4393801512d2 0x2b1c4aa85f10c26 0x20442d884f901a2 0x8bc0078059101a) (w 0x56089802901aa 0x9fc1378c1f155d 0x37c31f85d70e3e 0x8bc4fc856f0dba)) (q (w 0xa608982110016 0x26bc29c83051101 0x10ec35086c3068e 0x18d431d85550b12) (w 0x9d4462887710ea 0x1ba020c5110422 0x39c1378aaf02ee 0x1ecc3fe80410e4e)))))) (q (q (q (q (q (w 0x2dc005822f0052 0x5410880d5075a 0x3740cc40158226 0x44117800f018a) (w 0x56089801503ee 0xa615389ef02c9 0x15d43cb803503d9 0x52c02281fb0286)) (q (w 0x1f2202cc015001e 0x17a037c7bb0286 0x231431c86d50ae2 0x84400a800f00de) (w 0x2c8a02cc11300b2 0x7dc00787c7166e 0x54013805900bf 0x156c3dd406f80b2))) (q (q (w 0x54005800f0f82 0x84446286351072 0x54013811300de 0x2884011405980b2) (w 0x2c3e88797016e 0x1b4441c86db0d1e 0x18c2b886dd0bae 0x3c3dd814b006a)) (q (w 0x93a011c0150fb2 0x8bc00782570052 0xa60fb81130016 0x8e00a81d90045) (w 0x10ac05a8c5f06fd 0x12243c98024806b 0x3c3e4800b0f82 0x8a012c1130046)))) (q (q (q (w 0xfc02f8025007e 0x38c3ec40238046 0x8c00a800b0fa2 0x15d406f8022804b) (w 0x2c00787c10f92 0x412005c025007e 0x5438c8029018a 0x200ac00b00b2)) (q (w 0xa407a80ef018a 0x2c00780590e2e 0x2005c015007e 0xca007c33f0442) (w 0xe9200ac0b700fe 0x298407d83ff05de 0x54389800302be 0x1fa001c00b0706))) (q (q (w 0x2dc00187170f26 0x35c06c80008007 0x3ec011c24f002b 0x640d1402582a6) (w 0x3e40af8153054e 0x73a001c00b0006 0x2014c0d902a2 0x54c07d8029067e)) (q (w 0x8bc00187c902be 0x58c00740038016 0x8bc00c81c704b2 0x1c64082800f82a6) (w 0x57c0a9802900fe 0xc3dd87970fb2 0xe00580b7045e 0x2e9440380b70129))))) (q (q (q (q (w 0x1b7403d8a810c7e 0x1244ae40598ae2 0x1e6c1218155033a 0x2dc11780c900f6) (w 0x1b742eb863f174a 0x201c03d8a810ae2 0x1ef43f387cd004a 0x19c04740038006)) (q (w 0x5ca024c0a30142 0xe74019405f8d1e 0x18e2b886db0d1e 0x3e412a8019038d) (w 0x57c0a9806300cf 0x18e0058003045e 0x1f7c4f282d3005d 0x38418e817702ba))) (q (q (w 0x54c0688a870216 0x1b742fa879b0fba 0x1a84369882110b2 0x1be00585710da2) (w 0x1b742fa863f0321 0x2684037407f8ae2 0x2ba031c00300c6 0x19c393406f845e)) (q (w 0x54c037892f0862 0x8bc03187e702be 0x17a031c00b0006 0x1b4c36d85f510b2) (w 0x1f4c3e685710dba 0xc03187d90f9e 0x54412240038016 0x17e19f800101b2)))) (q (q (q (w 0x18e350809d0311 0x414033c1c70071 0x1be09a80c5025e 0x1a6c3448a1f0311) (w 0x21641a986a1013a 0x17144a6866b0cde 0x1edc3ff808f81a2 0xac59b89ff0fea)) (q (w 0x25942bf800b0a5a 0x256001812b0292 0x28612b81630029 0x256001809503b1) (w 0x2c3e589ff0385 0x16e40ec8149111a 0xc0d48003012a 0x2540128054812b))) (q (q (w 0xa542e240a38006 0x21643618535044e 0x116c10686890d1a 0x14441ad84091636) (w 0xac3df87eb0fe2 0x2be005814902fe 0x3240aa81070dd1 0x161c03a81b1105e)) (q (w 0x23a03ac59b032e 0x1ebc3fd87c70532 0x6407c8066811f 0x2dc0db85470e2e) (w 0x5fc057808f06b6 0x19e01580550292 0xd6c03385470f81 0x5240bf802b011e))))))) (q (q (q (q (q (q (w 0xc04a80a3015e 0x2ec226810e80cf 0x31403780750002 0x9ac07d808b09e2) (w 0x1f9401287bd045e 0x1e6c3f087df02fe 0x15403381490fba 0xc0158487012a)) (q (w 0x45c01c406f8016 0x19c037826f04ea 0xe6001809500aa 0xf4c117803b0019) (w 0xee0af8038801b 0x103403140558016 0x1eb42f585f1080a 0xa6404b807b0216))) (q (q (w 0x4400687bd01a2 0x1e6c3ee803903ee 0xac02a87df0fc2 0x259a006c00b0006) (w 0xc7412781770192 0x7dc020871b01f2 0x1e6c00680390422 0xac02a87df0fc2)) (q (w 0xec3e640038006 0x1b42001c00b0006 0x360a9856d038a 0x54c00680ab0315) (w 0x13a006c42b075a 0x404d81ad029a 0xf7415a83a30572 0xeb402280291146)))) (q (q (q (w 0x2c0a98019045e 0x54c0b1805e8023 0xd2c1ff80108073 0x9bc0748b0f02b6) (w 0x3c12c8727027e 0x11401c81530856 0x195a008c003075a 0x3f430686a7007a)) (q (w 0xad415c81e70cf6 0x1c34383dd00a6 0x120400880e103e2 0x1fcc40287b30856) (w 0x1140a9822f0052 0x460058003075a 0x15c028814d0159 0xad458180fd0e0e))) (q (q (w 0x4fc22c834b07ba 0x23412b81c70d0e 0xe400887fd04a6 0x11400c822f02a6) (w 0xeb4006880d1022 0x3600580030856 0x540b1807d003d 0x4845ed814d0332)) (q (w 0x1edc3ff822f0902 0x524015842b0fea 0x5240bf800b0256 0x11c09640118006) (w 0x19fc17485fb0bbe 0x7541ae835303d6 0x1c9442a8b39076e 0x71c07081210326))))) (q (q (q (q (w 0x273c129825704de 0x120411780390032 0x1ebc40087f10ff6 0x524015842b0022) (w 0x2c001800d075a 0x52c0bf87c68023 0xc1d680270022 0x61a006c00d0292)) (q (w 0x4624086d10c36 0x8f200fcbcd00c1 0x23ac00f8bc50022 0x1a3c5d28545016a) (w 0x18fc2fa88291072 0x15c436e86d10db6 0x20443fa88090f6e 0xb2008c00b0856))) (q (q (w 0xc008801f800a 0x2e9401a4011801a 0x1b4436d863f0d1e 0x1f0c3c9856f0dba) (w 0x3401f80110f92 0x30ec2f540118006 0x1ec47f832904de 0x1fd43ff822f03ee)) (q (w 0xb6005802b0856 0x4d201ac1f7049d 0x3641cf8ba102d6 0x2c2d68035036a) (w 0x34001802d006e 0x9c060400d8022 0x44006800b075a 0x584406400d8006)))) (q (q (q (w 0x1fcc06187f48023 0x2340c5402d8016 0xc4464186d1006b 0xee0a983ad1022) (w 0xffc0e581df0c41 0x1a1c50f84550c5e 0x6ac60180a506b2 0xf600c81530856)) (q (w 0xf43fe808d11e1 0xec00287b3100a 0x14b42dd842b02a6 0xc1d6802d001a) (w 0x10ac43f8810800b 0xc0068005003e 0x54c6418034800b 0x1a3c05a8c1d075a))) (q (q (w 0x1e4c2ba86d10db6 0xfc00287c90f86 0x1600680030856 0x71c0708b0f0065) (w 0x64129825706b6 0x140a4822f0072 0xc01b8003001a 0x7e002800d0a5a)) (q (w 0x15ac013827b0131 0xc1d6800d000a 0x5ec0eb4005803e 0x279c0368c070e8e) (w 0x1a8404e8b61120a 0xca42f585f11052 0x7dc0be807b0572 0x1f7c3f0879b0fba)))))) (q (q (q (q (q (w 0xc0f287e70056 0xe00580050fd2 0x93a002c0e511e9 0x92006c22f0142) (w 0x8403b401f8452 0x9bc0e388730066 0x2a1c08580e104aa 0x1e7c166801901a2)) (q (w 0x1b4441c822f0d42 0x1efc2b886dd0bea 0x1fd400187cf003e 0x7c3df89a10016) (w 0x2c3fa87cf0006 0x5741f6831c8043 0x1fac4d0800b059a 0xc00f87bf0042))) (q (q (w 0x7e00587f50f9e 0x7c3f981f70061 0x2c3f880030f9e 0xb405c8266803f) (w 0xc3fa801f075a 0x27fc017401f8016 0x17d43db80250f96 0x1b74369882110b2)) (q (w 0x86005801f0ade 0x15e40df815d16a1 0x884000838b01e6 0x8bc0a980fb0032) (w 0x8601080018016 0x9e0108b4b00b1 0x23ec0ce81550485 0x2a0406480cb0bce)))) (q (q (q (w 0x1e4c03d8807140e 0x17d4117803301da 0x26842b786dd0bae 0x860018021004e) (w 0x3843dd81bf0b01 0x5540648a87020e 0x6411781f90332 0xc3ed85b102a6)) (q (w 0x7c010856f0da6 0x31c402187d0804f 0x1c640e680e10bce 0x105c54080cf0196) (w 0x24403d880700b2 0x1b442fa86a1004e 0x1f6c2d8856f0dba 0x8bc3cb801f0006))) (q (q (w 0x512010c00b0042 0x2a044398065040e 0x94c137825701c2 0x9e117815302ba) (w 0xc640780010fad 0x29ec02540358042 0x2bbc3e3829900fe 0x201c54080c90166)) (q (w 0xc407803500f6 0x17d440087af0fae 0x15bc36d88fd0dba 0x2fa010c01f0042) (w 0xd6068807b0532 0xc227800100b5 0x7c01a87c8806f 0x16c2d883890162))))) (q (q (q (q (w 0x840018037089e 0xd404387d8806b 0xc227805b0b62 0xc601880358042) (w 0xf5401bc1710409 0x74005802b0fae 0x8440680030062 0x257408e4021806a)) (q (w 0x1f8c2fa80430902 0x1b4435086dd0c7e 0x62c00f80210ae2 0xeb405e8071004e) (w 0x1c00740278042 0x17ac14e8620800f 0x9d437283810d5e 0x1c393843901d2))) (q (q (w 0x7340ef822f0052 0x16c2d8819f008a 0x20141d68003089e 0x8401381530f66) (w 0x188400285c8801f 0x1a403880bd140e 0x1b7431f8ba50bea 0x1600780210ade)) (q (w 0x3a455685eb1509 0x1400780210e4e 0x1e455d8168804f 0x2e72018c279045e) (w 0x2be43638081026e 0x86c0498b6d12e6 0x9e41178371027a 0x55c12540358016)))) (q (q (q (w 0x187c27785c31446 0x7c01083810d5e 0x1d9409480488077 0x2f1c1ab8297010a) (w 0x13bc2ee803b086e 0xd4383820f0062 0x16c40cf81cd03be 0x1ecc4028021075a)) (q (w 0x7c0018027024e 0x14408800f000a 0x6c01f80c0800b 0x141d6800303ee) (w 0x82002c00b0042 0x36a007c0050022 0xc00783d70b5e 0x3c001801d0016))) (q (q (w 0x3c01f87c6801f 0xba002c021000a 0x1b7436985f510b2 0x1f8c0f1400f8532) (w 0x1b4435085110902 0x3a008c0050ade 0x1f2c2b786d31042 0x9400087f50f6e)) (q (w 0x2a8c557400f8016 0x1cc13f803304de 0x8bc002800f0422 0x23f4025400f90e2) (w 0x185c06980cd0be6 0x1ec4b4829912ce 0x3b455787c902ee 0x1cc13f872704de))))))))) (q (q (q (q (q (w 0x8bc00280010422 0x3c02d87b30fe6 0x6e0058003089e 0xf4415a84070265) (w 0x1429680030706 0x46c48e401f8016 0x1f244aa829911f6 0x2c3f987fd003e)) (q (w 0x42c06687c8803f 0x494393894301da 0x1ec4b4805d003e 0x1b0c0008211153a) (w 0x18ec46388d30bde 0x1ecc02d801b0c72 0xc227800f0fe6 0x600580b7000a))) (q (q (w 0x14b400e80370261 0xc1ea802b000a 0x662000c0010016 0x57412b80e11516) (w 0x1b7431f80110fa2 0x1f3c0ec87d90ade 0x54c11780010fa6 0x288c403400f8016)) (q (w 0x2ae44ef804d09de 0x1f4c3cb85110902 0x18fc13f86d10d42 0x7643ec856f0dba) (w 0x3c10880010f9e 0x90a00dc00b000a 0x4dc0488015147e 0x9fc137801b0fa2)))) (q (q (q (w 0x1b7438c863f0bae 0x7643ec856f13f2 0x140078211045e 0x652000c00b0002) (w 0x442898c6b05e2 0x18fc35088390fc6 0x1c42b786dd0da2 0x142b5802d017a)) (q (w 0xca007c001075a 0x6c409781c70286 0x8bc0a9815d04a6 0x41d6800f0316) (w 0x168c2a28016801f 0x20a405e80710a6e 0x175c36c86c30da2 0x84431f827f00d2))) (q (q (w 0x142b786dd0bea 0x1722008c00f0002 0x13cc2778bc70a8a 0x9fc54e80690022) (w 0x2f40388ba50422 0x1b742eb85f50c7e 0x142b786d11052 0x15ac00083ad005a)) (q (w 0x7a4035400f801e 0x2f7437885fb025a 0x143fe855b013e 0x9d421c87f3100a) (w 0xa4003872701d2 0xfc3e48153045e 0x460058001001e 0x14b44cb89b50231))))) (q (q (q (q (w 0x640e585f9000a 0x54c1178003082e 0x5e0a980230016 0x404109835f12a1) (w 0x1784002870710da 0x1c9c0748aad0bd6 0x54c1178029000e 0x4007803f0f92)) (q (w 0x20942748374800f 0x20c08c8563175a 0x14296800302ea 0x158c08c401b8016) (w 0xc640098bad0bf2 0x1429681dd0112 0x2c0018417045e 0x2bb448b8158803b))) (q (q (w 0x7d40fc8013029e 0x6c239801d0152 0xc20b80050a5a 0xe412980190052) (w 0x15c028822f132e 0x6e0058153001a 0x29c0fa81dd0025 0x6c2378471015a)) (q (w 0x14296805100ae 0x94c00c8003082e 0x54c0068039045e 0x5c003805f0016) (w 0x113c02d81530022 0x3c01f87c90006 0x18fc4a040078002 0x10cc35581030c5e)))) (q (q (q (w 0x201428881af110e 0x8444d587f30f66 0x40078005000e 0x66c000400d8016) (w 0x17bc57680c68023 0x15742b186390b36 0x31c4137815904fe 0x2407a818f026e)) (q (w 0x105c11780050a5a 0x2502004c00b0006 0x3ac3098a230c76 0x55430a81a1154e) (w 0xcc00480150486 0x1ec00687fd0022 0x1f24003821102da 0xc227803f00b6))) (q (w 0x8bc00080050a5a 0x2c00787b3100a 0xfc0d9805a800b 0x41d68003089e) (w 0x2c00281f7001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h14 h16 h27 h28 h30 h32 h36 h44 h52 h58 h59 h63 h64 h91 h96 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4154,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),Z2330,Z3493⟩,⟨(R (R Z191 u76 76) u100 100),Z1659,(R u57 Z2490 57),Z3733⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u37 Z1906 37),Z2794,Z3912⟩,⟨(R Z962 u27 27),(R u57 Z2080 57),(R (R Z3101 u122 122) u123 123),(R Z4040 u26 26)⟩⟩,⟨⟨(R u1 Z39 1),Z1224,Z2382,Z3524⟩,⟨(R Z377 u16 16),Z1732,(R Z2592 u122 122),Z3784⟩,⟨(R u30 (R u14 Z688 14) 30),Z1957,Z2838,Z3975⟩,⟨(R (R Z1015 u28 28) u52 52),Z2158,(R u63 Z3226 63),Z4088⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1337 u94 94) u122 122),Z2412,Z3620⟩,⟨(R u65 Z446 65),Z1785,(R Z2646 u123 123),Z3828⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u101 Z1996 101),Z2889,Z3998⟩,⟨(R u85 Z1060 85),Z2205,Z3319,Z4117⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1429 91),Z2467,Z3668⟩,⟨Z512,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z922,Z2031,(R u121 Z2941 121),(R Z4017 u26 26)⟩,⟨(R u21 Z1130 21),Z2276,Z3392,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1187 32),(R u14 Z2342 14),Z3501⟩,⟨(R (R Z298 u69 69) u78 78),(R u37 (R u1 Z1678 1) 37),Z2541,Z3759⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 Z1911 37),Z2799,(R Z3916 u62 62)⟩,⟨(R u91 Z971 91),(R u121 Z2102 121),(R u63 (R u57 Z3117 57) 63),(R Z4044 u26 26)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1232 u96 96),Z2387,Z3546⟩,⟨Z402,Z1757,(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨Z743,(R u37 Z1961 37),(R Z2856 u127 127),(R Z3979 u62 62)⟩,⟨Z1020,(R Z2168 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4092⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1369 91),Z2421,Z3641⟩,⟨Z459,Z1810,Z2678,Z3832⟩,⟨(R u21 (R u1 Z847 1) 21),Z2009,Z2906,Z4002⟩,⟨(R u85 Z1066 85),(R Z2219 u123 123),Z3325,Z4121⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1490 85),Z2474,Z3689⟩,⟨(R u12 Z519 12),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨Z926,Z2047,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4024⟩,⟨(R u21 Z1141 21),(R u37 Z2285 37),Z3430,(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4165 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1200 32),Z2358,Z3509⟩,⟨Z331,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨Z657,(R u101 Z1933 101),(R u63 Z2811 63),(R Z3964 u26 26)⟩,⟨Z985,Z2135,(R Z3155 u127 127),(R (R Z4048 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1268 121),(R u63 Z2392 63),Z3560⟩,⟨Z406,(R Z1762 u100 100),(R Z2620 u59 59),Z3816⟩,⟨Z753,(R u37 Z1972 37),Z2863,(R Z3984 u26 26)⟩,⟨Z1033,(R (R Z2191 u44 44) u59 59),Z3304,Z4096⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1378 91),Z2437,Z3653⟩,⟨(R u14 (R u12 Z472 12) 14),(R u36 Z1819 36),Z2686,Z3858⟩,⟨(R u85 (R u65 Z873 65) 85),Z2019,Z2910,Z4007⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2250,Z3333,Z4126⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1561 32),Z2480,Z3713⟩,⟨Z551,(R u101 Z1892 101),Z2753,Z3886⟩,⟨Z930,Z2057,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4028⟩,⟨Z1154,(R u101 Z2307 101),Z3436,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1215,Z2369,Z3515⟩,⟨Z343,(R u36 Z1726 36),Z2583,Z3776⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1938 101),(R u63 Z2815 63),Z3971⟩,⟨(R Z1010 u28 28),(R (R Z2143 u44 44) u58 58),(R (R Z3207 u94 94) u122 122),Z4084⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1280 121),(R u63 Z2401 63),Z3616⟩,⟨(R u65 Z434 65),(R u36 Z1773 36),(R Z2641 u123 123),Z3823⟩,⟨Z775,(R u101 Z1986 101),(R (R Z2884 u52 52) u64 64),Z3992⟩,⟨Z1039,Z2198,(R (R Z3314 u96 96) u127 127),(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1392 91) u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3660⟩,⟨Z505,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2697 u100 100),Z3862⟩,⟨(R (R Z904 u22 22) u26 26),Z2025,(R u57 Z2926 57),Z4011⟩,⟨(R u85 Z1108 85),(R (R Z2271 u76 76) u100 100),Z3341,Z4130⟩⟩,⟨⟨(R u36 Z160 36),(R u91 Z1596 91),Z2484,Z3719⟩,⟨(R u91 Z557 91),(R u101 Z1898 101),Z2790,Z3904⟩,⟨Z943,(R u57 Z2067 57),Z3095,(R Z4032 u62 62)⟩,⟨(R u85 Z1159 85),(R u101 Z2320 101),Z3463,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4155,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1171 85),(R u14 Z2333 14),Z3495⟩,⟨Z247,(R u37 (R u1 Z1666 1) 37),Z2511,Z3752⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u37 Z1907 37),Z2796,Z3913⟩,⟨(R u91 Z967 91),(R u121 Z2093 121),(R (R Z3102 u122 122) u123 123),(R Z4041 u26 26)⟩⟩,⟨⟨(R u1 Z43 1),Z1227,Z2383,Z3525⟩,⟨(R Z379 u16 16),Z1737,(R Z2593 u122 122),Z3786⟩,⟨(R u30 (R u14 Z690 14) 30),Z1958,Z2839,Z3976⟩,⟨Z1016,(R Z2164 u122 122),(R u63 Z3231 63),Z4089⟩⟩,⟨⟨(R u1 Z91 1),(R Z1338 u122 122),Z2413,Z3632⟩,⟨(R u65 Z447 65),Z1791,Z2674,Z3829⟩,⟨Z830,(R u101 Z1997 101),Z2898,Z3999⟩,⟨(R u85 Z1062 85),Z2207,Z3321,Z4118⟩⟩,⟨⟨Z139,Z1435,Z2471,Z3670⟩,⟨(R u12 Z513 12),(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨Z923,Z2035,(R u121 Z2942 121),Z4020⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3399,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4159 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1189,(R u14 Z2344 14),Z3503⟩,⟨(R Z322 u5 5),(R u101 (R u65 Z1692 65) 101),Z2560,Z3760⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 Z1913 37),Z2802,Z3961⟩,⟨Z972,(R u121 Z2106 121),(R u121 Z3137 121),(R Z4045 u26 26)⟩⟩,⟨⟨(R u65 Z63 65),Z1235,(R u63 Z2388 63),Z3547⟩,⟨Z403,Z1758,(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨(R Z747 u16 16),(R u37 Z1969 37),(R Z2858 u127 127),Z3981⟩,⟨Z1023,(R Z2169 u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4093⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1372 91),Z2426,Z3645⟩,⟨(R u14 (R u12 Z460 12) 14),Z1811,Z2680,Z3833⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,Z2907,Z4003⟩,⟨(R u85 Z1068 85),(R Z2220 u123 123),Z3327,(R Z4122 u62 62)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1493 85),Z2476,Z3707⟩,⟨(R u12 Z521 12),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨Z927,Z2051,Z3052,Z4025⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3432,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1202 32),Z2361,Z3510⟩,⟨Z334,Z1712,(R (R Z2567 u52 52) u58 58),Z3764⟩,⟨Z660,(R u101 Z1934 101),Z2812,Z3967⟩,⟨Z989,(R (R Z2138 u44 44) u58 58),Z3187,Z4081⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R u63 Z2394 63),Z3613⟩,⟨(R u1 Z408 1),Z1765,Z2630,Z3817⟩,⟨Z759,(R u37 Z1974 37),Z2869,Z3989⟩,⟨Z1036,(R (R Z2193 u44 44) u59 59),Z3307,Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R (R u91 Z1389 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨(R u12 Z474 12),(R u36 Z1822 36),Z2688,Z3859⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2022 36),Z2911,Z4008⟩,⟨(R u85 Z1103 85),Z2252,Z3335,Z4127⟩⟩,⟨⟨(R u36 Z157 36),(R u63 (R u32 Z1562 32) 63),Z2481,Z3715⟩,⟨(R u91 Z554 91),(R u101 Z1894 101),Z2765,Z3899⟩,⟨Z932,(R Z2058 u100 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4029⟩,⟨(R u85 Z1156 85),(R u101 Z2310 101),Z3437,Z4145⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1218,Z2372,Z3517⟩,⟨Z346,(R u36 Z1727 36),(R Z2588 u122 122),Z3780⟩,⟨(R u30 (R u14 Z677 14) 30),(R u101 Z1939 101),(R u63 Z2823 63),Z3972⟩,⟨(R (R Z1011 u28 28) u52 52),Z2144,(R (R Z3209 u94 94) u122 122),Z4085⟩⟩,⟨⟨(R u65 Z71 65),Z1317,(R u63 Z2402 63),Z3617⟩,⟨(R u65 Z437 65),(R u36 Z1774 36),(R Z2642 u123 123),Z3825⟩,⟨Z776,(R u101 Z1987 101),(R (R Z2885 u52 52) u64 64),Z3995⟩,⟨Z1040,Z2200,(R (R Z3315 u96 96) u127 127),Z4114⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 Z1393 91) u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3661⟩,⟨(R (R Z506 u76 76) u78 78),(R (R u36 Z1840 36) u44 44),(R Z2698 u100 100),Z3863⟩,⟨(R (R Z908 u22 22) u26 26),(R u36 Z2028 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4012⟩,⟨(R u85 Z1109 85),(R (R Z2273 u76 76) u100 100),Z3384,(R Z4131 u62 62)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1603 u96 96) u127 127),Z2485,Z3721⟩,⟨(R u91 Z558 91),(R u101 Z1901 101),Z2791,Z3905⟩,⟨Z946,(R u57 Z2070 57),Z3097,(R Z4036 u26 26)⟩,⟨(R u85 Z1166 85),(R u101 Z2322 101),Z3467,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1180,(R u14 Z2336 14),Z3496⟩,⟨(R u14 Z262 14),(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3756⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u37 Z1908 37),Z2797,Z3914⟩,⟨Z969,(R u121 Z2096 121),(R Z3104 u122 122),(R Z4042 u26 26)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1229 u96 96),(R u63 Z2385 63),Z3539⟩,⟨Z400,Z1755,Z2594,Z3787⟩,⟨(R (R u14 Z693 14) u16 16),(R u37 Z1959 37),Z2842,Z3977⟩,⟨Z1017,(R Z2166 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4090⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1339 u94 94) u122 122),Z2415,Z3635⟩,⟨(R u65 Z450 65),Z1808,Z2675,Z3830⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),Z2903,Z4000⟩,⟨(R u85 Z1064 85),Z2211,Z3322,Z4119⟩⟩,⟨⟨Z141,(R (R Z1446 u76 76) u96 96),Z2472,Z3677⟩,⟨(R u12 Z516 12),(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨Z924,Z2045,(R u121 Z2943 121),Z4021⟩,⟨(R u21 Z1133 21),(R u37 Z2281 37),Z3424,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4162,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1191 32),(R u14 Z2347 14),Z3505⟩,⟨(R Z323 u5 5),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u52 52) u58 58),Z3761⟩,⟨(R u14 Z619 14),Z1931,Z2803,Z3962⟩,⟨(R u91 Z980 91),Z2112,(R u121 Z3138 121),(R Z4046 u26 26)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1256 u26 26) u27 27) u29 29),Z2389,Z3557⟩,⟨Z404,(R Z1760 u100 100),(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨(R Z749 u16 16),(R u37 Z1970 37),Z2859,Z3982⟩,⟨Z1028,Z2170,Z3301,Z4094⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1373 91),(R Z2432 u127 127),Z3651⟩,⟨(R u12 Z463 12),(R Z1813 u100 100),Z2682,Z3835⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2016 36),Z2908,Z4004⟩,⟨(R u85 Z1069 85),(R Z2221 u123 123),Z3328,Z4124⟩⟩,⟨⟨(R u36 Z151 36),(R Z1496 u94 94),Z2477,Z3708⟩,⟨(R Z538 u27 27),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨Z928,Z2052,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4026⟩,⟨(R u21 Z1143 21),Z2299,Z3433,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1205 u22 22),Z2366,Z3512⟩,⟨Z335,(R u36 Z1723 36),Z2579,Z3774⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 Z1936 101),Z2813,Z3968⟩,⟨Z990,(R (R Z2140 u44 44) u58 58),(R Z3205 u122 122),Z4082⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1274 91) 121),(R u63 Z2398 63),Z3614⟩,⟨(R u1 Z417 1),(R u36 Z1770 36),Z2636,Z3820⟩,⟨Z764,Z1983,(R (R Z2880 u52 52) u64 64),Z3990⟩,⟨Z1037,(R (R Z2194 u44 44) u59 59),(R (R Z3312 u96 96) u127 127),Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 Z1390 91) u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3656⟩,⟨(R u14 Z477 14),(R u36 Z1825 36),Z2691,Z3860⟩,⟨Z883,(R u36 Z2023 36),(R u57 Z2923 57),Z4009⟩,⟨(R u85 Z1105 85),Z2255,Z3337,Z4128⟩⟩,⟨⟨(R u12 Z158 12),(R u63 (R u32 Z1563 32) 63),Z2482,Z3716⟩,⟨(R u91 Z555 91),(R u101 Z1895 101),(R (R Z2777 u22 22) u62 62),Z3900⟩,⟨Z934,(R Z2062 u100 100),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4030⟩,⟨(R u85 Z1157 85),(R u101 Z2313 101),Z3439,(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨Z35,Z1220,(R Z2377 u78 78),Z3519⟩,⟨(R Z352 u69 69),(R u36 Z1728 36),(R Z2589 u122 122),Z3782⟩,⟨(R u14 Z678 14),(R u101 Z1940 101),(R u63 Z2824 63),Z3973⟩,⟨(R (R Z1013 u28 28) u52 52),Z2154,(R (R Z3210 u94 94) u122 122),Z4086⟩⟩,⟨⟨Z88,Z1328,Z2404,Z3618⟩,⟨(R u65 Z440 65),(R u36 Z1775 36),(R Z2644 u123 123),Z3826⟩,⟨Z812,(R u101 Z1988 101),Z2887,Z3996⟩,⟨(R u21 Z1052 21),Z2201,Z3317,Z4115⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1422 91),Z2462,Z3663⟩,⟨(R (R Z507 u76 76) u78 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2699 u100 100),Z3864⟩,⟨Z920,(R u36 Z2029 36),(R u121 Z2939 121),(R Z4013 u62 62)⟩,⟨(R u85 Z1112 85),(R (R Z2274 u76 76) u100 100),Z3388,Z4133⟩⟩,⟨⟨Z173,(R u32 (R u30 Z1608 30) 32),Z2486,Z3722⟩,⟨(R Z560 u76 76),(R u101 (R Z1904 u69 69) 101),Z2792,Z3908⟩,⟨(R Z957 u27 27),(R u57 Z2074 57),(R (R Z3099 u122 122) u123 123),(R Z4037 u26 26)⟩,⟨(R u85 Z1167 85),Z2325,Z3488,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,Z2340,Z3500⟩,⟨Z286,(R u37 (R u1 Z1677 1) 37),Z2537,Z3758⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1910 37),Z2798,Z3915⟩,⟨(R u91 Z970 91),(R u121 Z2100 121),Z3105,(R Z4043 u26 26)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1230 u96 96),Z2386,Z3545⟩,⟨Z401,Z1756,Z2613,Z3789⟩,⟨Z724,(R u37 Z1960 37),Z2851,Z3978⟩,⟨Z1019,(R Z2167 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4091⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1340 u94 94) u122 122),Z2417,Z3639⟩,⟨Z455,Z1809,Z2677,Z3831⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),Z2904,Z4001⟩,⟨(R u85 Z1065 85),(R Z2217 u123 123),Z3323,Z4120⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1488 85),Z2473,Z3680⟩,⟨(R u12 Z517 12),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨Z925,Z2046,(R u121 Z2944 121),Z4023⟩,⟨(R u21 Z1140 21),(R u37 Z2284 37),Z3427,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4163 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1199 32),Z2356,Z3508⟩,⟨(R Z326 u5 5),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨(R u14 Z625 14),(R u101 Z1932 101),Z2806,Z3963⟩,⟨(R u91 Z982 91),Z2117,(R u121 Z3150 121),(R Z4047 u26 26)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 (R u91 Z1265 91) 121),(R u63 Z2390 63),Z3559⟩,⟨Z405,(R Z1761 u100 100),(R (R Z2619 u52 52) u59 59),Z3811⟩,⟨Z752,(R u37 Z1971 37),Z2862,(R Z3983 u26 26)⟩,⟨Z1032,Z2188,Z3302,Z4095⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1375 91),Z2435,Z3652⟩,⟨(R u14 (R u12 Z470 12) 14),(R Z1814 u100 100),Z2684,Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2017 36),Z2909,Z4006⟩,⟨(R u85 Z1073 85),(R Z2222 u123 123),Z3331,Z4125⟩⟩,⟨⟨(R u12 Z155 12),Z1553,Z2478,Z3712⟩,⟨(R u91 Z550 91),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨Z929,Z2053,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4027⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3434,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,Z2367,Z3514⟩,⟨Z336,(R u36 Z1724 36),Z2580,Z3775⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1937 101),(R u63 Z2814 63),Z3970⟩,⟨Z1001,(R (R Z2141 u44 44) u58 58),(R (R Z3206 u94 94) u122 122),Z4083⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1277 91) 121),(R u63 Z2399 63),Z3615⟩,⟨(R u1 Z421 1),(R u36 Z1771 36),Z2639,Z3821⟩,⟨Z771,(R u101 Z1985 101),(R (R Z2881 u52 52) u64 64),Z3991⟩,⟨Z1038,(R (R Z2195 u44 44) u59 59),(R (R Z3313 u96 96) u127 127),(R Z4099 u62 62)⟩⟩,⟨⟨(R u65 Z125 65),(R (R u91 Z1391 91) u123 123),(R (R Z2459 u16 16) u64 64),Z3658⟩,⟨Z495,(R u36 Z1831 36),(R Z2696 u100 100),Z3861⟩,⟨Z899,(R u36 Z2024 36),(R u57 Z2924 57),Z4010⟩,⟨(R u85 Z1106 85),Z2261,Z3339,Z4129⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u91 Z1591 91),Z2483,Z3718⟩,⟨Z556,(R u101 Z1896 101),(R (R Z2778 u22 22) u62 62),(R Z3901 u26 26)⟩,⟨Z936,Z2064,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4031⟩,⟨(R u85 Z1158 85),(R u101 Z2316 101),Z3458,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1221,(R Z2379 u78 78),Z3521⟩,⟨Z353,Z1729,(R Z2591 u122 122),Z3783⟩,⟨(R u30 (R u14 Z681 14) 30),(R u101 Z1941 101),Z2829,Z3974⟩,⟨(R (R Z1014 u28 28) u52 52),Z2156,(R u63 Z3225 63),Z4087⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1336 u94 94) u122 122),Z2409,Z3619⟩,⟨(R u65 Z441 65),Z1782,(R Z2645 u123 123),Z3827⟩,⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R u101 Z1995 101),Z2888,Z3997⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),Z2203,Z3318,Z4116⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1424 91),Z2464,Z3665⟩,⟨(R (R Z511 u76 76) u78 78),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2700,Z3866⟩,⟨Z921,(R u36 Z2030 36),(R u121 Z2940 121),(R Z4014 u62 62)⟩,⟨Z1129,(R (R Z2275 u76 76) u100 100),Z3390,Z4134⟩⟩,⟨⟨Z179,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2488,Z3724⟩,⟨(R u12 Z567 12),Z1905,Z2793,Z3911⟩,⟨(R Z960 u27 27),(R u57 Z2076 57),(R (R Z3100 u122 122) u123 123),(R Z4039 u26 26)⟩,⟨(R u85 Z1168 85),Z2329,Z3491,(R Z4152 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
