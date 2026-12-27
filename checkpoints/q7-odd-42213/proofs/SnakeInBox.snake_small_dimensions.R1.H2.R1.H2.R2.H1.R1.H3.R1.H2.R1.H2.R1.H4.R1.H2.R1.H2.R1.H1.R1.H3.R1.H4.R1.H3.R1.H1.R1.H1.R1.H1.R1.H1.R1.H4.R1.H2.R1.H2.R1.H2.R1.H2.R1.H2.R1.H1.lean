import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2752164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981408) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 6107603027) (lf 16980599003)) (node (lf 86321394720901) (lf 1532083) (lf 16846151899) (lf 3260709)) (node (lf 1237015) (lf 17114325167) (lf 1876069) (lf 3309947)) (node (lf 55528088969221) (lf 745551) (lf 8389500973) (lf 13087604776))) (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 892973) (lf 50583239688212) (lf 2089087)) (node (lf 88520417992845) (lf 12416508055) (lf 68725987057693) (lf 3277107)) (node (lf 1270046982634954770) (lf 11953868503918561476612) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 69826438291535) (lf 125356405981236))) (node (node (lf 13221798021) (lf 11879702695) (lf 52232641372183) (lf 1153061709118423230)) (node (lf 10134659219) (lf 1007675) (lf 139103053652125) (lf 3227975)) (node (lf 720662262378037388) (lf 12027736546106338197510) (lf 127008828350631) (lf 136349911810076)) (node (lf 127005338427527) (lf 6376005711) (lf 60480387940400) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 3288702993) (lf 136903762043093) (lf 3350935)) (node (lf 5704491029) (lf 1024045) (lf 17114587355) (lf 3211615)) (node (lf 10805813393) (lf 15638143175) (lf 16712016041) (lf 1335392)) (node (lf 101716168335497) (lf 16040714383) (lf 137454121795762) (lf 15772319828)))) (node (node (node (node (lf 548883) (lf 15301697636) (lf 548883) (lf 548883)) (lf 1925293) (lf 14430150867) (lf 2072701)) (node (lf 112710479093893) (lf 3557072917) (lf 1810525) (lf 3227943)) (node (lf 1237139) (lf 565315) (lf 59930162274341) (lf 10939924496)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 139104127590605) (lf 125355600674856))) (node (node (node (lf 2483200005) (lf 138555109113976) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 117112149942421) (lf 69826438225983)) (node (lf 7674566190327676371080) (lf 101167016493206) (lf 68725718491165) (lf 3309885)) (node (lf 102814874558611) (lf 13758931077) (lf 1062977070777794724) (lf 10940022812)) (node (lf 1368103) (lf 7315628109) (lf 140203773452463) (lf 136351522422836))) (node (node (lf 2617319431) (lf 11745419407) (lf 51682885550102) (lf 17249059068)) (node (lf 12013723795) (lf 12550824091) (lf 53332690034775) (lf 3195211)) (node (lf 990878240020267148) (lf 15503909063) (lf 1044962122311188646) (lf 11275624488)) (node (lf 22542605918217) (lf 5302181903) (lf 1007699) (lf 1925315))) (node (node (lf 1140924421) (lf 401425) (lf 1794139) (lf 3326217)) (node (lf 46732801187861) (lf 8388976669) (lf 17114587343) (lf 3342691)) (node (lf 319523) (lf 14564237449) (lf 909419) (lf 15436374118)) (node (lf 101716705222793) (lf 53331750412305) (lf 140754200363192) (lf 14362083414)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 1925307) (lf 14430134419) (lf 141304224768237)) (node (lf 9731956871) (lf 101716973625493) (lf 68725718605909) (lf 3162411)) (node (lf 14429642887) (lf 1614019) (lf 59380406452260) (lf 13087408144)) (node (lf 125905692598437) (lf 1925325) (lf 1067481769849749676) (lf 136350717116456))) (node (node (lf 10000343173) (lf 1433647) (lf 990910679573217428) (lf 69826371108926)) (node (lf 7674638256168252833928) (lf 16711622837) (lf 105181121517887267174711324) (lf 3326271)) (node (lf 981886983818403986) (lf 125908377247941) (lf 61029808136231) (lf 13087506460)) (node (lf 10847144907794593103878) (lf 14027432077) (lf 1076488969238724782) (lf 14228676692))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 122609976631447) (lf 3187075)) (node (lf 7748434236364146507923) (lf 483357) (lf 69825498701903) (lf 3342667)) (node (lf 10805764239) (lf 118211393151111) (lf 15638257893) (lf 1597475)) (node (lf 26391030841352) (lf 4058707078566841466894) (lf 679987) (lf 16913031292))) (node (node (lf 92918464454791) (lf 1466419) (lf 6376087635) (lf 3211543)) (node (lf 117110136283283) (lf 8523341871) (lf 6510329948) (lf 3342701)) (node (lf 1368227) (lf 1044953874766020804) (lf 1958123) (lf 1925283)) (node (lf 8560118005452542083208) (lf 5436448785) (lf 2056315) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 401453) (lf 51132995510293) (lf 140754468946156)) (node (lf 13892722831) (lf 99517749035156) (lf 68725987057749) (lf 3309867)) (node (lf 180244) (lf 1613893) (lf 130307766132933) (lf 125353990062096)) (node (lf 99517413499013) (lf 1925339) (lf 7449927759) (lf 13087703092))) (node (node (lf 11074117765) (lf 4228243495) (lf 1761367) (lf 141304358887615)) (node (lf 1812127763) (lf 1531963) (lf 139103053766813) (lf 3227973)) (node (lf 121506840682651) (lf 1630279) (lf 60480052314150) (lf 125354795368476)) (node (lf 15503532199) (lf 15906480269) (lf 7449747505) (lf 1597536))) (node (node (lf 11208351879) (lf 401455) (lf 972895731106496662) (lf 3260675)) (node (lf 5704425491) (lf 434221) (lf 12913288357932669026382) (lf 3178845)) (node (lf 999903581619568790) (lf 14027382981) (lf 15638257833) (lf 14228414548)) (node (lf 92919941079177) (lf 14966972615) (lf 2056371) (lf 14227865684))) (node (node (lf 9731907717) (lf 11289668610479358230546) (lf 14967087323) (lf 3244315)) (node (lf 117110136283269) (lf 17114325179) (lf 6913040483) (lf 3252619)) (node (lf 29140078370853) (lf 1044953874766020744) (lf 8389501029) (lf 17046683683)) (node (lf 483373) (lf 14027432081) (lf 8523833403) (lf 15301640288))))) (node (node (node (node (node (lf 155653) (lf 16912449632) (lf 155653) (lf 155653)) (lf 1433773) (lf 5704933395) (lf 16980598971)) (node (lf 95118293082253) (lf 1466515) (lf 14967070875) (lf 3309861)) (node (lf 5838659603) (lf 516145) (lf 59930162520133) (lf 3342715)) (node (lf 55528894341157) (lf 876623) (lf 68726792429645) (lf 116559507521576))) (node (node (node (lf 1409359877) (lf 16913358972) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 121510599237843) (lf 69827243663455)) (node (lf 97316511015053) (lf 12013854871) (lf 68725718556749) (lf 3309875)) (node (lf 10537361555) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 138548129792016)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 69826438291503) (lf 126455917625396))) (node (node (lf 7231862348606289805445) (lf 11879702671) (lf 51682885648454) (lf 1153061708313116862)) (node (lf 10403094675) (lf 4228341811) (lf 995415378645057692) (lf 3293511)) (node (lf 8117288054694580748428) (lf 14430101703) (lf 131407143297191) (lf 138548935098396)) (node (lf 15503515783) (lf 7449747535) (lf 7382630448) (lf 876611))) (node (node (lf 1122313) (lf 3288670225) (lf 16711885015) (lf 3178761)) (node (lf 3556941829) (lf 1024029) (lf 140202699579599) (lf 3244383)) (node (lf 10805805200) (lf 14564253833) (lf 1117020816129425576) (lf 15301640227)) (node (lf 128105521160359) (lf 8781650092566125265038) (lf 2039929) (lf 136353669906516)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 14698586323) (lf 8389615725)) (node (lf 112711552966797) (lf 29140413874196) (lf 53332555817045) (lf 3260711)) (node (lf 14429642899) (lf 581699) (lf 59380406698052) (lf 92368640737296)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 139104127590573) (lf 126455112319016))) (node (node (node (lf 4630683653) (lf 139654620758136) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 121510599237781) (lf 69827176546398)) (node (lf 7674638247921714299016) (lf 104465954029718) (lf 105180088500219139439820828) (lf 3326269)) (node (lf 120407060603027) (lf 15369674949) (lf 1892455) (lf 92369446043676)) (node (lf 56628003282983) (lf 14027432133) (lf 131407143362735) (lf 138550545711156))) (node (node (lf 4764803079) (lf 16040452263) (lf 119311441748167) (lf 17249059064)) (node (lf 14161207443) (lf 16845856923) (lf 69825498701915) (lf 3244363)) (node (lf 990879889489035404) (lf 14430036103) (lf 1071984270166769830) (lf 12080021539)) (node (lf 26940786647049) (lf 7449862223) (lf 1007667) (lf 16643981379))) (node (node (lf 2751537157) (lf 97318524493969) (lf 6376104027) (lf 3211535)) (node (lf 83418980840616371454885892) (lf 11658900732827557789724) (lf 1144036915530088654) (lf 3178861)) (node (lf 417827) (lf 14564335753) (lf 876643) (lf 876579)) (node (lf 128105521225897) (lf 5436465169) (lf 140754200232120) (lf 125358687682646)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 14698569875) (lf 141304224768221)) (node (lf 96216999387271) (lf 101167217918116) (lf 51133398294557) (lf 3195179)) (node (lf 1761431) (lf 1630403) (lf 128108474425509) (lf 116557896908816)) (node (lf 99517145063557) (lf 1695939) (lf 1135037413930401964) (lf 138549740404776))) (node (node (lf 11074084997) (lf 3288719399) (lf 972894631594852500) (lf 141304358985967)) (node (lf 1204243) (lf 16711622825) (lf 105181121531399715324264476) (lf 3350935)) (node (lf 1286173) (lf 117111747289221) (lf 60480052543558) (lf 116558702215196)) (node (lf 11745435815) (lf 14832738501) (lf 1144045712696787118) (lf 14362001475))) (node (node (lf 10134560903) (lf 1450033) (lf 122609976533143) (lf 3195139)) (node (lf 1220629) (lf 1024059) (lf 69825364451415) (lf 3211601)) (node (lf 14966546575) (lf 127007486173319) (lf 128108608659625) (lf 1335363)) (node (lf 26391030824968) (lf 14027448519) (lf 67076786634802) (lf 17046683715))) (node (node (lf 9731907719) (lf 3959857203) (lf 8255168603) (lf 3277079)) (node (lf 99516339626117) (lf 1432213954964701230) (lf 6510329936) (lf 3211631)) (node (lf 1466531) (lf 972891882010476680) (lf 1925347) (lf 16644333688)) (node (lf 8560118009301034123400) (lf 6510223377) (lf 8523849851) (lf 136353804124246)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 50583239802948) (lf 140754468946140)) (node (lf 13892968591) (lf 101167217803412) (lf 53332555767837) (lf 3326251)) (node (lf 1476558856) (lf 55531042086981) (lf 130307766132901) (lf 126453501706256)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 7449927727) (lf 116560312827956))) (node (node (lf 13221601413) (lf 7449468967) (lf 52232641470535) (lf 140204578824383)) (node (lf 3422740499) (lf 516155) (lf 139103053717709) (lf 3293509)) (node (lf 121506572230805) (lf 56630687948871) (lf 495452590436827174) (lf 126454307012636)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 7315529777) (lf 15301640259))) (node (node (lf 11208417415) (lf 3288719377) (lf 999917878962077846) (lf 3293443)) (node (lf 46732801122323) (lf 434205) (lf 12913288357382577635406) (lf 3277149)) (node (lf 999903581619568782) (lf 14564253893) (lf 16712016101) (lf 14362001443)) (node (lf 128104447402149) (lf 16040714439) (lf 1859795) (lf 125358553464916))) (node (node (lf 11342520453) (lf 1482931) (lf 16846135515) (lf 3178789)) (node (lf 810733704834072708) (lf 1564847) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 55528357437477) (lf 1044953874766004360) (lf 7315693645) (lf 17046986878)) (node (lf 876589) (lf 114912791199888) (lf 8255135803) (lf 15435874400))))) (node (node (node (node (node (lf 155655) (lf 17046683744) (lf 155655) (lf 155655)) (lf 1417379) (lf 6107619411) (lf 17114816731)) (node (lf 112710479126669) (lf 1482805) (lf 14698569883) (lf 3326245)) (node (lf 5838659591) (lf 507952) (lf 59930162520101) (lf 85771570872336)) (node (lf 55528894275589) (lf 745539) (lf 68726792429613) (lf 117659019165736))) (node (node (node (lf 2483101701) (lf 17046683755) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 119311307530437) (lf 69827243663423)) (node (lf 97317584773263) (lf 104465954128038) (lf 51132995575837) (lf 3178813)) (node (lf 12550643867) (lf 14295867589) (lf 1044961022799544484) (lf 139647641436176)) (node (lf 8412526037914533249156) (lf 6241755205) (lf 110621361574202983892762670) (lf 12080472116))) (node (node (lf 1105927) (lf 16040468655) (lf 51682885648406) (lf 1148555359906676926)) (node (lf 12013707411) (lf 3959840795) (lf 1135028616763637916) (lf 3342663)) (node (lf 990879889489084564) (lf 15503843527) (lf 1071984270166999238) (lf 139648446742556)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 7248412720) (lf 1925187))) (node (node (lf 1140924423) (lf 401449) (lf 16711885013) (lf 3211529)) (node (lf 5704425477) (lf 3557138461) (lf 14967038159) (lf 3318163)) (node (lf 1335331) (lf 15637995657) (lf 1925227) (lf 15302156388)) (node (lf 97318121808009) (lf 1712209) (lf 141303956185273) (lf 138552693194836)))) (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 14295916691) (lf 8389501021)) (node (lf 918828892453707908) (lf 101716973740197) (lf 68725987057755) (lf 3309863)) (node (lf 14429642899) (lf 680003) (lf 59380406698020) (lf 98965710602256)) (node (lf 99517413531813) (lf 1679555) (lf 130307497500845) (lf 11275165736))) (node (node (node (lf 4630814725) (lf 139654889193596) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 121510330671253) (lf 69827176546366)) (node (lf 7674638256168252850316) (lf 104465551376534) (lf 105181121531399715726983196) (lf 3211583)) (node (lf 120409073885339) (lf 14295801989) (lf 61029808365639) (lf 98966515908636)) (node (lf 56627600613383) (lf 14832771277) (lf 140203773255855) (lf 139650057355316))) (node (node (lf 2617434119) (lf 16040583343) (lf 119311441748119) (lf 17249042680)) (node (lf 12013756563) (lf 1126004372998078618) (lf 53332690001999) (lf 3260747)) (node (lf 10805797015) (lf 15503777927) (lf 1071983720075411622) (lf 12080930868)) (node (lf 26391030841380) (lf 6375989263) (lf 811091) (lf 16644595832))) (node (node (lf 2751602697) (lf 97318390276241) (lf 6241869907) (lf 3277077)) (node (lf 99516339626131) (lf 1564735) (lf 53332690051153) (lf 3260781)) (node (lf 811043) (lf 15638077577) (lf 1007723) (lf 1925155)) (node (lf 8560118009301034123428) (lf 6510223437) (lf 136904768684216) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 15772467302) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 8043744303020015894674) (lf 141304224653533)) (node (lf 113809185431687) (lf 101167217918100) (lf 68725718605853) (lf 3244331)) (node (lf 14429642887) (lf 1728707) (lf 130307497681093) (lf 117657408552976)) (node (lf 125906229469349) (lf 1794255) (lf 1957999) (lf 139649252048936))) (node (node (lf 13221568645) (lf 4228259887) (lf 990909030104334484) (lf 141304358985919)) (node (lf 1543675923) (lf 136901614280873) (lf 139103053766869) (lf 3178821)) (node (lf 6241361941) (lf 125908377182341) (lf 60480052543526) (lf 117658213859356)) (node (lf 127005338443943) (lf 15906480325) (lf 7449976913) (lf 14362894422))) (node (node (lf 11208302727) (lf 3288719401) (lf 999917878962176198) (lf 3227907)) (node (lf 1946329107) (lf 8389091381) (lf 69825364418639) (lf 3244369)) (node (lf 855771900466610318) (lf 127008023044231) (lf 16712016103) (lf 1597603)) (node (lf 97318121824421) (lf 14966989007) (lf 2056419) (lf 17047249022))) (node (node (lf 11342520455) (lf 3557187603) (lf 6376087579) (lf 3293463)) (node (lf 117108525670533) (lf 1564859) (lf 6510313552) (lf 3285391)) (node (lf 1859747) (lf 1044949476048404616) (lf 2056427) (lf 16912449571)) (node (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 8389615707) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 16643981419) (lf 1597587) (lf 1597587)) (lf 368677) (lf 50583239802900) (lf 139105000063196)) (node (lf 927837190414786694) (lf 12416606375) (lf 68725987057741) (lf 3195187)) (node (lf 180232) (lf 55531042021381) (lf 128108474179749) (lf 9664552976)) (node (lf 125905692565637) (lf 1679437) (lf 8523735119) (lf 117659824472116))) (node (node (lf 11074183301) (lf 4228243471) (lf 52232641470487) (lf 1153061709118554334)) (node (lf 5570224147) (lf 483379) (lf 121510330736797) (lf 3342661)) (node (lf 88521223348365) (lf 56630687883271) (lf 131407277777063) (lf 10469859356)) (node (lf 11745419399) (lf 1695823) (lf 7382859856) (lf 15302418532))) (node (node (lf 13355901063) (lf 3288703017) (lf 999917328870719638) (lf 3318163)) (node (lf 1946329093) (lf 1024053) (lf 140202699612375) (lf 3293533)) (node (lf 999903581619536014) (lf 13356277897) (lf 136904835899561) (lf 14362632278)) (node (lf 101716705222823) (lf 13893165199) (lf 1859763) (lf 126458065109076))) (node (node (lf 11342585993) (lf 12550840499) (lf 14832853147) (lf 3195173)) (node (lf 954848892909928580) (lf 17114325167) (lf 15504023779) (lf 3219847)) (node (lf 29139809902597) (lf 647245) (lf 7315693613) (lf 98967321215016)) (node (lf 876591) (lf 1728595) (lf 114248139091603012690067514) (lf 876640))))) (node (node (node (node (node (lf 548871) (lf 126459138850916) (lf 548871) (lf 548871)) (lf 1532077) (lf 5839151123) (lf 17114816699)) (node (lf 95118293049477) (lf 3557187621) (lf 9224371956933029675162) (lf 3211559)) (node (lf 1252047976952643590) (lf 1597507) (lf 55531981545509) (lf 9663963152)) (node (lf 88253503491431971867082756) (lf 876635) (lf 110016824868412175078228012) (lf 11275075624))) (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 119311307530389) (lf 69827243532351)) (node (lf 6493974569610265067656) (lf 104465954128022) (lf 68725718556701) (lf 3277117)) (node (lf 14698127515) (lf 15369609413) (lf 1062975421309026468) (lf 10469269532)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 140203773452495) (lf 15772057652))) (node (node (lf 1543577607) (lf 12819226791) (lf 47834259308566) (lf 141304359002361)) (node (lf 14161191059) (lf 16845889723) (lf 1826911) (lf 3162443)) (node (lf 990879889489084556) (lf 13893165191) (lf 1071984270166999206) (lf 11274616867)) (node (lf 1384489) (lf 7449731143) (lf 1007715) (lf 1597547))) (node (node (lf 2751537159) (lf 3288670225) (lf 136354006221012) (lf 3293449)) (node (lf 5704687637) (lf 8389042205) (lf 17114587351) (lf 3342687)) (node (lf 303139) (lf 15638143173) (lf 893035) (lf 15435874339)) (node (lf 101716168319113) (lf 6510223439) (lf 140754200363224) (lf 139652204838996)))) (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 14698602707) (lf 68727664902236)) (node (lf 1216014783430647814) (lf 99517816152213) (lf 53332555816989) (lf 3326247)) (node (lf 1237127) (lf 811075) (lf 55531914428452) (lf 9664225296)) (node (lf 95119098552453) (lf 1794253) (lf 139104127393965) (lf 15771959336))) (node (node (lf 2508919334607006007301) (lf 1062946280693858444) (lf 990910679573217476) (lf 69827176415294)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 105181121531399715726917660) (lf 3277119)) (node (lf 12550627475) (lf 15369543813) (lf 56631493189671) (lf 10469531676)) (node (lf 10846892702916925472774) (lf 15906513101) (lf 1144045712696983726) (lf 14227767363))) (node (node (lf 4764917767) (lf 16040452239) (lf 122610110881943) (lf 3162371)) (node (lf 14161240211) (lf 483381) (lf 69825498701911) (lf 3293515)) (node (lf 14966595739) (lf 127008023109831) (lf 136904835916005) (lf 548899)) (node (lf 22542538801160) (lf 7449731087) (lf 811059) (lf 16912449603))) (node (node (lf 9740061023700435124228) (lf 97318457409704) (lf 8255152219) (lf 3326229)) (node (lf 117108525670547) (lf 8523341883) (lf 53332622934096) (lf 3309933)) (node (lf 1351843) (lf 15638143113) (lf 1941739) (lf 1335403)) (node (lf 8560081976655523119240) (lf 53331750395921) (lf 1153058409375531192) (lf 14362173526)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 1744981) (lf 1153060609606910172)) (node (lf 11745239183) (lf 828761849185206420) (lf 53332555767885) (lf 3260715)) (node (lf 1543675913) (lf 1859779) (lf 130307497681061) (lf 9664462864)) (node (lf 125905424130181) (lf 1794243) (lf 8523735143) (lf 12080144436))) (node (node (lf 10000375941) (lf 7449485359) (lf 990910679573102740) (lf 141304358887647)) (node (lf 3422724115) (lf 136351858458792) (lf 121510733455517) (lf 3195205)) (node (lf 88521223397525) (lf 8412670172895966150788) (lf 56631426072614) (lf 10469769244)) (node (lf 11342766215) (lf 15906611405) (lf 7449976881) (lf 786499))) (node (node (lf 13355786375) (lf 3288719401) (lf 999917878962176150) (lf 3252619)) (node (lf 3556941843) (lf 8389091357) (lf 12913153249393756520526) (lf 3293521)) (node (lf 999887088542466190) (lf 8486466157489704943750) (lf 136904835915945) (lf 14227767331)) (node (lf 101716168335525) (lf 16040730831) (lf 2056403) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 3959840787) (lf 4501428942933745877018) (lf 3326231)) (node (lf 117110136348821) (lf 17114325179) (lf 1859683) (lf 3309935)) (node (lf 1351717) (lf 1044953874094915720) (lf 1941613) (lf 16912769148)) (node (lf 385069) (lf 14027448465) (lf 8523833435) (lf 139652339056726)))) (node (node (node (node (lf 873787397950718084) (lf 16644923512) (lf 873787397950718084) (lf 873787397950718084)) (lf 368653) (lf 46734747664404) (lf 140754468831452)) (node (lf 360314359609671688) (lf 12819308711) (lf 53332555702301) (lf 3227955)) (node (lf 163848) (lf 11953940565911115702338) (lf 130307497435301) (lf 15771762704)) (node (lf 125906229436549) (lf 5436448837) (lf 8523735087) (lf 12080382004))) (node (node (lf 13221666949) (lf 7449600047) (lf 47834326425623) (lf 1153061709118554302)) (node (lf 3025491222364862709779) (lf 483355) (lf 139103053717661) (lf 3211591)) (node (lf 121506572181645) (lf 12027664488512300269574) (lf 128108608413863) (lf 15771861020)) (node (lf 15503581351) (lf 5436465223) (lf 7382859824) (lf 15435874371))) (node (node (lf 13356032135) (lf 401453) (lf 14564384981) (lf 3326211)) (node (lf 3557007381) (lf 368669) (lf 14967070935) (lf 3342685)) (node (lf 999903581216882830) (lf 14564335815) (lf 15638241449) (lf 786467)) (node (lf 128104984289447) (lf 16040845519) (lf 1728691) (lf 14227955796))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 14967070931) (lf 3227941)) (node (lf 954862087049461892) (lf 2089151) (lf 8634112179769926238370) (lf 3277179)) (node (lf 55528894308389) (lf 745549) (lf 8389501005) (lf 11274838056)) (node (lf 876603) (lf 5839167571) (lf 17114833147) (lf 1925216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110a2fec56d0bf9 0x1d02417c33b099a 0x20c616d861d097e 0x20ce07981990535) (w 0x18ba41ac27b054d 0xffc22248378be6 0x20ee2e4862e9073 0x115241ec55906e9)) (q (w 0x1274278483f89c6 0x19c035800a9083 0x21162ee85469087 0x2aa423c5970c59) (w 0x2361cd808d012a 0x10c401f80ef003d 0xffc20e4849885e 0xa640f382949097))) (q (q (w 0x48c076814083cf 0x213e1968432909b 0xa04098485181f2 0x1bd434548538506) (w 0x215627c85328d17 0x215e3d484650f35 0x1bb242cc6fd0d91 0x17fc30d46ed8dea)) (q (w 0x217632385e690b7 0x201440188010aaa 0xbfc155485f8ff6 0x218e17f82a690c3) (w 0xd24432c1b90a91 0x21a61a4854890cf 0x18aa435c34908b1 0x21be221886d8b92)))) (q (q (q (w 0x1862438c325085d 0x9ec43148738bfe 0x21de1a5845a90eb 0x202c109487989ce) (w 0x21ee0b7818d032a 0x187243ec325086d 0x2206244887f8aee 0x23e11e83cd011d)) (q (w 0x19d211ec5610bd9 0x176430c43cd8cba 0x19d619587a08cbb 0xe2434c86e50d9d) (w 0x6dc15448838402 0x221e13f8294910b 0xf3c437488981e2 0x122430d43c98792))) (q (q (w 0x804330869a879f 0x21be30182128d37 0x10c2445c2ed0609 0x12f41cd488d897e) (w 0xeac1bc488f896e 0x198433b43ab86ee 0x1dcc3e6801e8cef 0x22461a584588f9b)) (q (w 0xaaa449c1b90a95 0xbdc10948958366 0xa642ef8434912f 0x226e32385e89133) (w 0x7c244ec5df08b1 0x187a44fc16f02e2 0xffc20f48a18aee 0x22962ef82a89147))))) (q (q (q (q (w 0xe6a453c601090d 0x174420f48a98972 0x1a6634c82009157 0x22b62ac81bb03e5) (w 0x4ae209812b090d 0x1112457c2ff02b9 0x5cc15448b19076 0x9ec14a48b382e2)) (q (w 0x21264478848916b 0x17b415882db0f39 0xc9407a8436911f 0x10341cd801f097a) (w 0x1cd4424c8490816 0x12f443e488f911e 0x22e630985e0916f 0x5541ec848309d5))) (q (q (w 0xcac292448382ba 0x22f615885ec9177 0x17fc31e48bf88ca 0x230e37c86549183) (w 0x164a462c00b0d2a 0x231e29085250456 0x164c113822b03e9 0x2c46186ca9193)) (q (w 0x58442948c38712 0x232e153815d02be 0xa0c2f08635054d 0x233619a88c68c6b) (w 0xa5a467c6f90d95 0x133c22148d184f6 0x49c25c848691a7 0x235e2c4852091ab)))) (q (q (q (w 0xeea454c4c11151 0x84c00f858f007e 0x49c09280c30736 0x2366454814b028e) (w 0xe6c00f86010255 0x22a446c80850102 0x5fc287412b82c2 0x197e330865e91b7)) (q (w 0x142a330c27f01a1 0x7a46ec41b0b9a 0xa042f048df81da 0x106c18c852091c3) (w 0x221e076888691c7 0x84a472c17f0399 0x3cc45a48e78502 0x23ae1ff844291d3))) (q (q (w 0x1782476c5f30c1d 0x13ac23f88ef8c02 0x126c074841c88ff 0xe6c2c7821281d3) (w 0x187c30d86010c06 0x139c31e44eb9152 0x148416e87a09153 0x23c630785770af2)) (q (w 0x17c42f3835b0932 0x23ce14f82b10c7e 0x17a247ac2ff0c7d 0x15042a1853f11e6) (w 0x23de23285e691e7 0x17a415882dd10ad 0x23e629f85e30bce 0x23e247dc2650609)))))) (q (q (q (q (q (w 0x181c10948f391e6 0x23fe23287d691fb 0x1cba480c26503a1 0x115a481c70f02c2) (w 0xfcc279490589be 0x24262bc860e920f 0x2a485c0e10e59 0x1072486c6570caa)) (q (w 0x562487c28b0ba2 0x133c4754911824a 0xce41a4879d1227 0x23e416e85e90562) (w 0xac43d648f98a7e 0xb742f488f9122b 0x472479c53f11e6 0x40408c48f980da))) (q (q (w 0x24661d3860e922f 0x5c40df88e7054d 0x247613d82929237 0xa0448fc2c70bc1) (w 0x6fc0b882131236 0x248e0da82129243 0x2472462c8c50401 0xac446849258336)) (q (w 0x24a6073890e924f 0x10840bb83190a49 0x1df2494c0e71252 0x1a54100492b85ba) (w 0x10742e4860e925b 0x24c62e5860e925f 0xe22499c5c70a15 0x191c40849358d96)))) (q (q (q (w 0x49c2434937901e 0x24ee30284e11273 0x18c08f493d881e 0x250613288e4927f) (w 0xa524a1c8ab0515 0x39c1454945807a 0x242e073890a928f 0xb324a4c2b11239)) (q (w 0xac441a494b824a 0x253e2c58522929b 0x106a4a8c5cb0c5d 0x193c0054953892e) (w 0x34c14a464f8ca2 0xa5401e88de8ca3 0x237e13d82b11292 0x1d0c4aac49b1095))) (q (q (w 0xc4c0b8805f11be 0x1fd4158827b0ca2 0x210c08f49578692 0xe2436586570caa) (w 0xd141cd839d12b3 0x132441686450c0a 0x234c08184c7099a 0xce418984470886)) (q (w 0x1dd441188210a86 0xc6420f495b8f9e 0x20b417f895a92bb 0x6e43c983ff11a6) (w 0x255c3d5833901ce 0x13c24abc3490fea 0x404224495b8936 0x258617f864492bf))))) (q (q (q (q (w 0x30431a4963898e 0xa5401e801f018e 0x18d613d82b11292 0x18d247ec57511f9) (w 0xc64478496582e2 0x131c32285f10836 0xc4c4b282ff11d6 0x15042a1853f00be)) (q (w 0x23ae19c849907fe 0x237c478c2e30e89 0x5c418988eb0f5a 0x23ae19c891300be) (w 0x25960b3816b128d 0x23aa4b3c4e10c89 0x131c27848eb85ba 0x25ae171873492d3))) (q (q (w 0x17c0b8831311be 0x23cc47582dd0f3a 0x237a475c34912ae 0x23ce39a88df82e2) (w 0x24a4487817f0fd5 0x14fc0dc878501ce 0x24a6073884b0a82 0x5dc0bf8525126d)) (q (w 0x13344ac49578c12 0x255c4a382750886 0x6e43ca841f0632 0x14fc41287790fa6) (w 0x122c24b86470a82 0xce407383ff1252 0x255e19c83ff11a6 0x51c1fc81270735)))) (q (q (q (w 0x7c040816111b2 0x13ca46cc7f10166 0xe24268895987ce 0x210c32a86570d96) (w 0xc4c036871511b2 0x47c3d9875b0fde 0x6e40df8785068a 0x122c4ab87f70e6a)) (q (w 0x24a4244849b092e 0x191c02f817101ce 0x1e7448987ac8cab 0x23a400f46578672) (w 0x34c08c46cb910e 0x1d1246cc1011087 0xc4c15886cb11a6 0x195c02f81710672))) (q (q (w 0xd2447586470caa 0x38442546cb87fe 0x23ea365c6cb0936 0x25343c2892985da) (w 0x191c32a86570372 0x245c47583490d96 0x195c36588f301c2 0x17c18986470caa)) (q (w 0x18fa32ac34911d6 0xb6c39a46cb8bfe 0x1d12479c7f109d6 0x209c275895785b6) (w 0xc4c32b88f31226 0xa7c36581710672 0x17a42a181bf0562 0x14fc4758655068a))))))) (q (q (q (q (q (q (w 0x3a43a246558692 0x23ae1a488fe8caf 0x13ac479c2db0e65 0x215c1a284650fc2) (w 0xac42f383130bc6 0x195429f85e902e2 0xf9427944eb837e 0x191c3f384cf11ff)) (q (w 0xc4c09588f29227 0x13cc1f987130fc2 0x1f5c23f84cf1226 0x6fc14e8349068a) (w 0x150402f81710f36 0x195427586470fce 0x84486412b8562 0xa0c100801f0d2a))) (q (q (w 0xbc449082a7042a 0x40408282ed05de 0x112441d83fd080e 0xc4c47584cf11a6) (w 0x150402f81710672 0x1f843ef87af0eae 0x4ac2f686470fce 0x4ae32a84eb0a7e)) (q (w 0xc4c3f88345111d 0x11fe29f805f02e2 0x4c234ac4650255 0x21c41cd41318186) (w 0x15d42f086010c26 0x11fc46983fd0bc2 0x17b414e8349068a 0x14fc19c83130d2a)))) (q (q (q (w 0x11fe275812b0a82 0xd14232884912ad 0xc4c23f87ad104e 0x13ac323805f02e2) (w 0x14fc45f447f8256 0x4ae095847f09d7 0x149223fc4650bd9 0xb8c3f24695866a)) (q (w 0x223e095865509d6 0xc4c44788df0e65 0x13ae32a84eb00be 0x4ac447c2dd0fc9) (w 0x195632a84eb0f36 0x51246fc0e3023d 0x119442448eb8246 0x212602f81710626))) (q (q (w 0x2124489c2db0e85 0x4ac4118655068a 0x1e1426787949243 0x103414185e092db) (w 0x25c609180d092df 0x1034141897381de 0x25de171872c92eb 0xd1427587a71092)) (q (w 0x1eaa32ac2dd0caa 0x4ac27586551242 0x98e13187228257 0x10720abc0c302ad) (w 0x102422b44eb81a6 0xb2c16485e08cab 0xe2442c86e08593 0x27226dc4db0597))))) (q (q (q (q (w 0x404223409d8492 0x212606584148493 0x200a42cc59f0c55 0x1b2c3cf892185ba) (w 0x4ac2a1829f0562 0x4ac402853f0bd2 0x25e615885e88a7f 0x148a4bdc2dd1059)) (q (w 0x16fa4bec525076a 0x4ac402497f8aee 0x260432389209303 0x1e7a4c1c12b0a7e) (w 0xc4c0b889830c6a 0x14fc4c0854100be 0x1024219453f8256 0x424097815e8a83))) (q (q (w 0x173c286463585ea 0x21242f049818516 0x15d41cc85730f92 0x260e2e685329093) (w 0x129c4254985888e 0x2ba4c4c0e1130f 0x165c315498b812e 0x153c27e8548931b)) (q (w 0x2646041814a931f 0x251613d89451291 0x4344c9c41108b1 0x265e18c8526932b) (w 0x17b235bc6fd0d6d 0x17c15449998ab6 0xf6c2d9499b80ba 0x16842d18882933b)))) (q (q (q (w 0x268627e8546933f 0x14d24d1c5550bd9 0x14ca4d2c4f90b2e 0x17cc31549a78b8e) (w 0x165419c854c9353 0x26b604b82509357 0x143a4d7c1bf0549 0x186441149b18632)) (q (w 0x26d62cb87dc9367 0xa4a4dbc0570a91 0x197c00549b98bba 0x26ee04b815c8cbf) (w 0x225a4dec091015d 0x67c14b489785fa 0x27062ca863e937f 0x18fc4e1c24b0549))) (q (q (w 0xaa24e2c5ff05fa 0x271e13d8835048e 0x14d24e4c6030426 0xbb415549cb89f2) (w 0x273e31889cd8352 0x19124e8c5970b7d 0x225c41a49d38b2a 0x275e01c814a93ab)) (q (w 0x9ba4ecc4f90a6d 0x2641f149db8446 0x277e06385e093bb 0x278600a800d01f9) (w 0x10a4f1c05b0549 0x233c35c49e58632 0x15fc467c3230712 0x8a40d149e78af2)))))) (q (q (q (q (q (w 0x16404e49e98072 0x27a60b789e8813b 0x16c21abc31306ad 0x15c42d745b18ae2) (w 0x13fe18b84fe8b5f 0xcda20ac3150829 0x5c40e243378622 0x16ce2b885b2838b)) (q (w 0x164a2c8c56f0b21 0x5bc0d145938ade 0x6860b781a08347 0x69a0d2c16f0349) (w 0x15c44ce41a782de 0x161e2b38586933b 0x6c20d7c169035d 0x5ac13c41b182d2))) (q (q (w 0xc7e184831e84f3 0xcfa191c3090645 0xc2c1a0433f8616 0x61e0b381868683) (w 0x1692190c3090641 0x15ac27d45a58ad2 0x6260b3818889f7 0x21e20c5c1670315)) (q (w 0x1d445648798222 0x25161588944915b 0x23224f5c2b30479 0x13541e448c98ade) (w 0x279e2b389e68793 0x2324cfc569133d 0x196c005408d8032 0x194e329800a8cb7)))) (q (q (q (w 0x802005c6590015 0x1a4c10046598d22 0x80634b82008d23 0x9e2349c69f04f1) (w 0x1a7413c46978d42 0x9e635182788d3b 0xe2234fc6c70711 0x1b341c446a18d92)) (q (w 0x1b1e36783888d47 0x13ea1c4c6d10711 0x1bfc2fe44fb8dd2 0x1b3638185fc8d93) (w 0x19622fec7010bf9 0x1bec34f46598df6 0x19f637e867c8d3f 0x1a42329c6fd0ca5))) (q (q (w 0x1bf434e46918dfa 0x1a8637e86a08d3b 0x1a2233fc6f90cfd 0x1be435c46898df2) (w 0x1b0637c86c08d73 0x1a02349c6f90d25 0x1bd400546818dea 0x80637a82008017)) (q (w 0x199a351c6f50d45 0x1b9435d46678dca 0x1b0e37286c28d77 0x1b72367c6e50dad) (w 0x1b9432d46d18dca 0x1b1e37286c68cb7 0x1a12358c6b30d61 0x1acc34746858d66))))) (q (q (q (q (w 0x19a635986688d1f 0x1aaa337c6b30cdd 0x1f2400f46ab8d66 0xe4e1c9801e8d67) (w 0x7a18ac315003d 0x1d4400f43118622 0x1b763e3801e8daf 0x7a183c307003d)) (q (w 0xc5c00f43138626 0xe361c6801e862f 0x7a1cbc397003d 0x1ef400f46e58f02) (w 0x1bd63d8801e8dd3 0x7a37cc7d1003d 0x1ed400f46fb8faa 0x1bfe3e0801e8dfb))) (q (q (w 0x7a380c7b9003d 0x1c4400f47038f32 0x7e398801e8e23 0xe6a00ec01d0735) (w 0x4c1cd47318eaa 0x6600c839a8027 0x1aca1cdc7710e61 0x5d427f46b38ee2)) (q (w 0x1b5e0b286d689ff 0xc1a36ec76f0db9 0x5d418b43078ea6 0x13ee0b684fa862f) (w 0x1ba2372c7490dc9 0x1d6437a46e98eca 0x1be63bb86f88deb 0x1bf237dc77b0df5)))) (q (q (q (w 0x1da437f46fd8eba 0x1c063b087008dff 0x1c42381c74d0e05 0x1ca400f47098e12) (w 0x1c4648d82aa803f 0x232398c30913cd 0x173c145408d801a 0x1d560bf89808ea3)) (q (w 0x14423b8c5770a4d 0xb743a1478182fe 0x743e6479985b6 0x1ec640f80130032) (w 0x1ed62cb89cf1395 0xa523dcc5d70c35 0x225c15347bd8bb2 0x86c1d388828f83))) (q (q (w 0x1f1e286850f0ace 0xc123e4c5970f45 0x64c14b47d184d2 0x207e16e89768fab) (w 0x74a48dc1b90a8d 0x10d24bbc26700da 0xf414949818632 0x279e35a8320939f)) (q (w 0x1434285869f0302 0x14342e3860e93db 0x100c20088c293df 0x27ce1f684f493e3) (w 0x173414d81770a1d 0x27d6210841b01a6 0x10724fbc22b0b21 0x47c035806713e2)))))))) (q (q (q (q (q (q (q (w 0x186c113886e93f3 0x6b4462486f8c3e 0x17fc32049fb8356 0x27fe2ca85be93fb) (w 0x21cc3658a018aee 0x6a40e64a038fce 0x2c2503c177140b 0x5dc4f481d300c6)) (q (w 0xd2422e4a09838e 0xf9c1f683889417 0x283e07686f4941b 0x284650685f70c55) (w 0xa642c885d90c39 0x52c4f48083010a 0x28562bd85bc9427 0x47a50bc5d708b1))) (q (q (w 0x19cc0834a1981ba 0x1bd405986738016 0x2bc156803700b2 0x1ac03381010162) (w 0x34c08f811900c6 0xfcc3898a090532 0x9943d7875707ca 0x171201bc27b05da)) (q (w 0xbca02cc4f51102 0x220615d86910d5a 0x56423e813b0261 0xa6427381130c3a) (w 0x9bc4ed8207044e 0x17fc13d82ed0462 0xab422885e08263 0x90409dc4f70c8a)))) (q (q (q (w 0x5ec137850d048a 0x4c444082150afa 0x18842ff8059006e 0xc1432582ed04f6) (w 0x1d5c3ed81c704ca 0x3f201bc7d70fbe 0x14f42088375007e 0xd2432282ad08ba)) (q (w 0x139c0b081130532 0x272c0bb80630fba 0x8e411f81cd03a2 0x4ea098c2ed04f6) (w 0x73428685950352 0x4ee2be817b0b7e 0x1c4c09d81311101 0x16417683e507e6))) (q (q (w 0x18842ff8265060a 0x1f6c01b864b04f6 0xde3eb87df0eae 0x13ca098c27d1295) (w 0x11da09dc5c30c52 0x283426585f7091e 0x2e405e82eb0276 0x34c48686a50232)) (q (w 0xa6449686590d36 0x5dc0bd818100ce 0xab40d481cd03a2 0x182414282f10226) (w 0x9ec3ef87af0eae 0x99418282bb05da 0x99418282ed1406 0xde3eb87db006e))))) (q (q (q (q (w 0x4ee2b385690b7d 0x11460b481670399 0x180426f840f11a9 0x104408580d088fb) (w 0x2356076812304fe 0x19ca501c0810dd2 0x74407280d9009a 0x286e228811f023a)) (q (w 0x27e624d80e113f1 0x9fc10980930df5 0x24e413877b04fa 0x1bec30080950031) (w 0xa6409f80ed0c3a 0x21404185910126 0x282405880af0102 0x1bbc2c34093904e))) (q (q (w 0x36408c413f8d8e 0x125c26883889413 0x287650684f509e6 0x13c250fc48b0835) (w 0x288e2458a218996 0x141c512c1b10399 0x16fc42c85d30b2e 0x187c30d85770be2)) (q (w 0x2ec24484ed0646 0x36408c841d083e 0x1ac03389f1121a 0x24d43478a1b0d72) (w 0x288c1f683e7143a 0x28a627389fc944f 0x1714515c4891141 0x15dc4394a2d89ea)))) (q (q (q (w 0xc3c3dd87d30a16 0x141c2e94a2f8612 0x6c419f85329463 0x73434686bf0472) (w 0x1424281865b0ca6 0x122420e841b01b2 0x140e2df85770c3a 0x14262ca84e70c89)) (q (w 0x1ac03389f10a06 0x1641f683e71436 0xa62519c2ed0bfe 0x1ba410980f30332) (w 0x5740928091012e 0x44c0b088d502b2 0x1c6439c84e704f6 0x27e451987651016))) (q (q (w 0x1641f683e707e6 0xa62519c2ed0bfe 0x143c13d80d302ee 0xc2418787bb083e) (w 0x28cc1824a35861a 0x122c2784a33946a 0x1ab426386a1146f 0x165411f82f30c8a)) (q (w 0xc1417f85030576 0x19c4f88a330fd6 0xfb451a8a1b00d6 0x18842ff805907ce) (w 0x140e01b813b08a2 0x13aa513ca271459 0x276c43782990912 0x44c12082ac9467)))))) (q (q (q (q (q (w 0xbb40498a330fee 0x1d14182816104f6 0x289c3bd88270e4a 0x18c035806713e2) (w 0xfb451a89f91436 0x28b41f283f307ce 0x114409d85030c96 0x74a01bc037038e)) (q (w 0x180c30d409380c6 0x289e04c80ac8a07 0x28ce17582010d4d 0x284a51ac49713e5) (w 0x1c5439a84bf01ee 0x19b6005866c9427 0xc82510c48f1441 0x28e6285850d0302))) (q (q (w 0xb7c15d82f10d35 0x28ee5108a0d08a2 0x1cea51ec3050276 0xab41a481a9134a) (w 0x9ec089845f08b2 0x10c251fc4090e72 0x290e07b8a4188be 0x28fa522c409097e)) (q (w 0x28fe3a2830505da 0xd241a582310389 0xb7c22c82ad1102 0x9ec089845f05da) (w 0x291451f8a3d060a 0x11440e3864b145a 0x28f601b84090276 0x117c51fc11308ad)))) (q (q (q (w 0x28f4522c40909ce 0x3e41834a3d806e 0x4044484a4781e2 0x3e408c83071493) (w 0x9ec14c80d301e2 0x1eec287845f02ee 0x102451e8309061e 0x5845094a3d806e)) (q (w 0x1c5451d8a138e6a 0x1fdc3258a2d07e6 0xc143d9813b038e 0xdca516c037147a) (w 0x1bf400c8a3b868e 0x12ec25a842b085a 0xa6430e80f101f2 0x16fc0bb80630aee))) (q (q (w 0x8e411f81cd03a2 0xb7c5094a4b8fe2 0xfcc38a8a4b1102 0x18842ff805907ca) (w 0x28f413d8305145a 0xdc0e384510276 0x12fc07b8430806f 0x284e1db861a9103)) (q (w 0x21c241fc343107d 0x137c3d848718976 0x35432d4a2d89ca 0x292e2cb8532947b) (w 0xf9c27a4a4d89f2 0x28d424d89f9149f 0x4c00c86fa94a3 0x1e40584a53904e))))) (q (q (q (q (w 0x1cc4de4a558102 0x4c1fb80b0937b 0x16f252bc08100f2 0x1d8a52cc5670ad2) (w 0x1d8e0b3816d0a1a 0x131c21888d908ad 0x102427a84f30912 0x296e2cb85bc91b3)) (q (w 0x21da52ec1150df5 0x99401b48778222 0x297e2bc850a806f 0xc2418787bb0f9e) (w 0x298e24c84f494c3 0x17d4160869b1419 0x27ba532c60f09ea 0x8ba533c5790932))) (q (q (w 0x3cc0a58199076e 0x1ba450182130026 0x26404b8127024a 0x1d940ae81590122) (w 0x13ca501c8d51016 0x28341c485c30796 0x17d44f64a698276 0x66402149ed8b8e)) (q (w 0x84c06983190102 0x49420e841b0df2 0x5644f88091012e 0x18c035806702ba) (w 0x286c46a811302c2 0x131c1f983e70e46 0x1ddc22884f109ea 0x13e40d84a6b9046)))) (q (q (q (w 0x15f40bd81cd0a1a 0x286c175806703ee 0x122c534868f0d56 0x1d0c51a828514d6) (w 0xaec228813b14a2 0x2984407830505da 0xc1411f8a6494a3 0x299c2bc817b0b7e)) (q (w 0x2792533c4990276 0x106c4ed86e901a6 0x28c1218091083a 0x19c501815d13e2) (w 0x44c0b0806300d6 0x131c0e38a1b11aa 0x1ce41f9871909e2 0xfb422883e713f2))) (q (q (w 0x299c18282ed09ea 0x11445308a510932 0x123453440a38276 0xfb411f869b14ca) (w 0x17142df82d305c2 0x1f943ed8579060a 0x994228813b0146 0x2062051c03714c2)) (q (w 0x279619c834910aa 0x128421880f70e71 0x44444849f98912 0x14dc0e4850c9123) (w 0x20642da811d09f2 0xce41a489e50202 0x1be24f2c45508ae 0x3c407c81191492))))))) (q (q (q (q (q (q (w 0x13c4244843101a6 0x117c46c89e5098e 0xc8246cc409101e 0x27960e9851100d6) (w 0x169434d82bb106d 0x286e11f83049407 0x13e44f2817b1406 0x1a8435a86f31472)) (q (w 0x12342768a690d3e 0xf9c1f689ed0c1e 0x11442bc85c50b7e 0x139422d46f38276) (w 0x18c196837a93cb 0xd2408e86e90ac6 0x1154080810d022a 0xf9422f840908ae))) (q (q (w 0x71c27884f5098e 0x105c13288d90de6 0x27e401b8a610146 0x99446c86f308be) (w 0x298405184170812 0x299c37940a3806e 0x1d6c3f587f504ca 0xde01b8a610146)) (q (w 0x28e52a89bd0f99 0x1f32379c2e30e81 0x290a46cc10b0222 0x8dc31649ed8812) (w 0xc2420d4235846a 0x9ec14c49f9861a 0x28e61a484549407 0xac190865f0d79)))) (q (q (q (w 0x117c22b4a438612 0xbec4d64a498812 0x294617f89fc935b 0x24b2532c56b0a19) (w 0x44c5244a678d26 0xe7c499860e94d3 0x19b407545838b06 0x24ce02785368cdb)) (q (w 0x29ae11b82331395 0x29b603580e5023d 0x27c2537c4f90a19 0x27e420e84210636) (w 0x29ce1e5853294e3 0x1af41904a75878a 0x24ce026893294ef 0x20b253cc39f0641))) (q (q (w 0x13e42854a7b89ce 0xe941d4851094fb 0x36406a84b094ff 0x24d4351890d0db6) (w 0xa642ec861a9503 0x15b42b4862a9507 0xbbc2fc862e950b 0x2a261d4850a950f)) (q (w 0x24ca545c3490a89 0x15dc30b4a8d89f2 0x13cc1e1862a951f 0x159c5324a9189a2) (w 0x2a4e05a866c94cb 0x107254ac0410621 0x1ba254bc0d9017a 0x2a66009801d0032))))) (q (q (q (q (w 0x190254dc39f0835 0x1ac0e94a9d8c9a 0x117c4354a9f8302 0xbb43174aa18812) (w 0x2a560b78a949547 0x116a552c1130559 0x1442553c101098e 0xe8c46e4aa982ee)) (q (w 0x15ac2854aab873e 0x17e43164aad8ace 0x2ac60d482ac955f 0x2312559c01d0625) (w 0x97434c48c585c2 0x3dc5014ab584aa 0x4c00c86fc956f 0x28a55cc7f1003a))) (q (q (w 0x1abc17940a382c2 0x2aee2ea86448d5f 0x1ec255ec4010835 0x187255fc4c10972) (w 0x28b422d4ac18c06 0x102451c48d991b2 0x16543154a3988be 0x2c40a880aa9587)) (q (w 0x24744a281a282a3 0x5ec2884ac58562 0x2b2600c8a94958f 0x2b2e26884cb0d8d) (w 0x2b3626884cb1269 0x294a50fc401143d 0x1f9a529c827003a 0x11842184acf89ce)))) (q (q (q (w 0x44c4314ad18812 0x2b56323887295a7 0x22d256bc27b15a5 0xf6c3224ad981a6) (w 0x2b760e282a895b7 0x13d256fc49909e1 0x12842784ae187de 0x5cc0b7829295c7)) (q (w 0x2b9e0bb897695cb 0x237624c857911b9 0x2ba607b80f9003d 0x2ace1a1834b1565) (w 0x2bae14c89e90281 0x2142576c0f10625 0xca41bd48518812 0x17d43074aef87f2))) (q (q (w 0x2bce272845495e3 0xcdc1bb4af58686 0x3c457443ab8756 0x5cc477839a95d3) (w 0x2bba57bc3170626 0x15cc27f4aef80f2 0xde401a837089ff 0x2bee19b837095f3)) (q (w 0xc4a57ec2b1006d 0x44c22c88b31112 0x21442048afd1122 0x10ca57fc03708c6) (w 0x2bf456b4b0181e2 0x3f4260861c9607 0x82414a822b0032 0x103c272891d0346)))))) (q (q (q (q (q (w 0x34448845b0bae 0xaa40e2805f002a 0x2c0c3248113138e 0x17b42aa81c704f6) (w 0x2bfc01b846315fa 0x273e4e7829495fb 0x16c257fc22b0c39 0x284c56a4b03849a)) (q (w 0x17ae15885ea9427 0x2bf601b8afd08c6 0x1e419483f906e5 0x2c1e2ca89ca960b) (w 0x134456686c1067d 0x2c2e20883149613 0xa524d7c2fb135d 0x8ac4a44b0d81ee))) (q (q (w 0x191c2ff8ac50c32 0x222e445894c961f 0x43c08489450df9 0x2bf401b82651116) (w 0x10b62168298806f 0x1e22445c3d70b65 0xf9427a4afd855e 0x2c4e4fc87ae9623)) (q (w 0xcfa53aca7509e5 0x1aec3774b1580a2 0xefc29946ef8646 0x115253aca750786) (w 0x3942104b1789ba 0x14fc2a34b19863a 0x68a29fc6210a8a 0x165c4d44b1b8656)))) (q (q (q (w 0x2c7e1ec8356963b 0x2652590c5790b7d 0x1544db4b238692 0x2c9625f872a936f) (w 0x17c12585430389 0x2ca61f985c4964f 0x18c2595c3f309e9 0x131c43b4b2d8b2e)) (q (w 0x2c6e1968b1a965f 0x1ad632786b50645 0x4ae2a2812b0a8d 0x2cc62a784fd0a41) (w 0x1b924e1c24d1385 0x1162599c109021e 0x3b43724b358812 0x119458d8436966f))) (q (q (w 0x3e407886e49637 0x2cee0e1898e9673 0x278e13d89e31299 0xaaa59ec05b0389) (w 0x13f40954b3f8352 0xf241e84b418a9e 0x118c1a483708793 0x2d0e204842e87a3)) (q (w 0x156c5a2c4630bd9 0x268e23189a2968f 0xaa25a4c1151669 0x3cc59b4b4b821e) (w 0x2d362f9862c966f 0x11c623584710839 0xc2c4518117088d 0x107a5a7c309061a))))) (q (q (q (q (w 0xc241868b5181ce 0x2d5627e85e096a7 0x2d5e217803f0861 0x4625acc49913f1) (w 0x126c2104b5b81be 0x133c4ad4b5d81c2 0x3d4196843696bf 0x2d8e10086c896c3)) (q (w 0x2d9618783090a15 0x2d9e2d383450a89 0x2da6186830b11a5 0x2dae00e8013060d) (w 0x236a5b6c32b0865 0x6825b7c30f0612 0x147c21a4b718456 0x2dd61a4837696e7))) (q (q (w 0x2bea5bbc4bf0c39 0xd0c22c4afb95f2 0x2dee230845696f3 0x179a5bec64713f9) (w 0xecc2194b7f8aaa 0x156c2f34b818862 0x2e162a785e69707 0x2e1e22a805d08ad)) (q (w 0x2e2623084091121 0x2e1a5c5c3b50b21 0x142a5c3c40908c2 0x2c0c3204b8d8c16) (w 0xcac290463d8c7a 0x102422f88709607 0x2e462728876971f 0xd3427e81bb0a91)))) (q (q (q (w 0x2e562bb8b769727 0x10c25cbc06d023d 0x645b54b99881a 0x8b42c94b6b8f8a) (w 0x2e762068b6c9737 0x152a5cfc4fd0a49 0x2140a34ba18692 0x2e9613285c29747)) (q (w 0xdc25d3c0850161 0x5dc2944ba98656 0x2eb61a283789757 0x7c25d7c3d506e5) (w 0xcac5a14bb18376 0x241620789049687 0x14825d9c40f08ad 0x2dc62ed852516e2))) (q (q (w 0xab25dac1b903e1 0xc2c2234bb785fe 0x225c3884bb9861a 0xab25ddc7c50ea6) (w 0x18945dec5d304e2 0x2efe187830d05da 0xaa25e0c2ff0549 0xc2c5254bc38372)) (q (w 0x1a240d84a4b861e 0x8a611481a0978b 0xab41a68283060d 0xadc0eb8865032e) (w 0x1494290822b1776 0x2d8a5ddc4fd0aa2 0xb0416e82d90462 0x9c414085d30426))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c18687c50ea6 0xe161c2830f0f86 0xa9c15681d7056d 0x1494290822b070a) (w 0x6a429d4385850a 0x177432282ad0b2a 0x14ee187830b0baa 0x157c29b82b7167d)) (q (w 0x2eec3df853b070a 0x234c3e9832b05fe 0x131c0808285061e 0xc2c18684470886) (w 0x1ebc2f187b70f66 0x2ddc397438596a6 0x19345b2857705b6 0xbfc15685d90c82))) (q (q (w 0x6e43db88d30fa6 0x4045a987af0bc6 0xc342238443098e 0x14ee5b7877f0616) (w 0x6bc34382cf0d21 0x14cc287823b0306 0x2dbc29d87bf13b2 0x1d3c18583850f76)) (q (w 0xc3c18480070f86 0x25843e943858f66 0x165426385f10c46 0x1d3c15e8a668a77) (w 0xbca311c0090f86 0x6bc12e8305177e 0x1a5c34e868b0d5a 0x24003862303f2)))) (q (q (q (w 0x14ec2e9823b0352 0xc3418585330a6e 0x111c2218101061e 0xe143d9830d0616) (w 0x1ecc5b487b6800f 0x14ee2f1846683f3 0x23f4183812f0599 0x22ec0cd819f0426)) (q (w 0x1f143a984fd0aa2 0x280a097c2ff04f6 0x1eec311c50f02ee 0x14ec523812f0d3b) (w 0x1f4c5db81bf0386 0xc3c184810103f2 0x1efc1c2879704f6 0xc341858447000e))) (q (q (w 0x4be22f80078f66 0x7e6157819511a1 0x17fc156844f0c89 0x292c18287d305da) (w 0x1edc5ac87cf04ca 0x14dc29981a90b2a 0xc3c18581f90efe 0x2d4c3cb827b000e)) (q (w 0x1ebc184841f01a6 0xc3c34e830d025e 0x107c0698b530f2e 0x4bc3d7830d0612) (w 0x1e5c1878622870b 0xc2420f80d316a6 0x113e09787af061a 0xb3229dc2af1169))))) (q (q (q (q (w 0x84c18386030252 0x280c14f819b033e 0x6fc0e187cf116a 0xd243db854916b2) (w 0x113c3dd84fd0aa2 0x38439783850f7e 0x1e5c13d841f01a6 0x1c09787af16a6)) (q (w 0xc2418687c50ea6 0x156403d81f0800f 0x4be03c83728253 0x64009801d0de9) (w 0xbe409843858fc2 0x115c1aa8b0a8263 0x9142d942f988b6 0x65413e8292889f))) (q (q (w 0x1a761ff84468c47 0x23461d4846b0711 0x6ba523c0410341 0x8ee29985370476) (w 0x2772533c4fd10c9 0x2b0410949dd87ee 0x55e06081569583 0x7ba585c40f162d)) (q (w 0x1de03b818f04da 0x16c2533c55314cd 0xd0258bc24f07c2 0x1b1c2fe4b3f877e) (w 0x2d6626788388bfb 0x10c2228c26508a1 0xb1c4ef4b6388ca 0x2bc09e80aa93bf)))) (q (q (q (w 0x1f5607c87d4827b 0x2142442c1151109 0x44c154485188be 0x84c27f891e9777) (w 0x1db40b2818d032a 0x20d44e380c70526 0xabc13d82a90372 0x247c4e786d6923f)) (q (w 0xabc13d82a9036e 0x247e29d80d3122e 0x1d1a4d0c1bf1341 0x117248fc91f08a2) (w 0x2f1e2638bbf8226 0x1b5a436c86d0889 0x1b5e0098019003a 0x2db25e4c19b129d))) (q (q (w 0x22ea5e5c40908be 0xfcc02c4bcd8bb6 0x13f45454bcf84d2 0x1654263864297a3) (w 0x19142eb845c97a7 0x137c27286d697ab 0x131c4c646d78eda 0x17cc267862a97af)) (q (w 0x2f6e24c884a97b3 0x2f7648f82dd0e95 0x15225efc32b0869 0x9220ddc1bb069a) (w 0x2f861fe82498672 0x14825f1c3af06f5 0xacc2f64be5875e 0x247c4b2874a97cf)))))) (q (q (q (q (q (w 0xee4116859092cb 0x59c0b5828a97d3 0x17a25f5c91f0e96 0x10d25f6c2b30ac2) (w 0xbfc5be4bef8bae 0x2fce135898a97e3 0x174a5fac4cf09e1 0x5b40b584050bee)) (q (w 0x2fe61d084b097ef 0x234a5fdcbf50ebd 0x2ff654883bf0b92 0x2fe41d086d90d3e) (w 0x2fac06f8bf709e6 0x2f743b5874f099e 0x2fec48f874b12ca 0xa044a5474f8ebe))) (q (q (w 0x151c2d482130ed7 0x225c27e81b90aa6 0x23fa5f5c76d02ca 0x1f43228375098e) (w 0x165419c832b0abe 0x2fac3b385350a6e 0x162c44b8bcf0e0e 0x15dc22887470ec6)) (q (w 0xa2c06f872716ee 0x1d3c3bc85ff0ebe 0x1db40b2816b02d2 0x25943ab816d02ce) (w 0x247c3a58bdd0eea 0x44c36b8a4882cb 0x1dd40b2875b171e 0x25943ab416597ba)))) (q (q (q (w 0x13f4433416582ca 0x5a630188e082cf 0x12fc0b5c4091481 0x11461db859282db) (w 0x2e6a27dc30f09f5 0xac44f146d78772 0x1c9e2048b7a8e0f 0x23423a3c45f1685)) (q (w 0x154c0b3474b8ace 0x1d3e2ff8a1282cf 0x1d3a09fc567027d 0xe84555474f8c8e) (w 0x160e1d085828eaf 0x1d6e3c880750f99 0xe223afc0c11325 0x236a3b1c48b092e))) (q (q (w 0x37451e476789f2 0x175c5b940dd82ca 0x1db630d861f1506 0x2b223bac0f7097e) (w 0x2e2c21a4779803a 0x2a0c30f85d70456 0x219e25f80f70c36 0x187c468cbe90295)) (q (w 0x23fe0c2828a91b7 0x247e0d68067039d 0x17a235ac1650d69 0x12e430d49658566) (w 0x278e27f85e09327 0x111a509c3b50c3d 0x2a6251ec4070206 0x17fc2f04a419016))))) (q (q (q (q (w 0x47405a8a429507 0x111254cc165023e 0xcec4614aab8206 0x59441c84430206) (w 0x1a8437084d89187 0x2d0e3e988251593 0x10c2576c0f915d9 0x2dce576843506b6)) (q (w 0x106a5bdc40f08b9 0x231248cc4a31232 0x59420e841b0056 0x2e6e10b818a918b) (w 0x19125eec5a90a95 0x191c4604beb8b52 0x2fee24c84ee97ef 0x4fa5ffc0e70ea9))) (q (q (w 0x30062de85c30436 0x300e029805708b5 0x18aa097c32d025d 0xd02602c5f709a6) (w 0x13544414c078d8a 0x10d2604c16509a6 0xe842784c0b8bb6 0x5944cf4c0d89e6)) (q (w 0x27ee0b289fa933f 0x193a3e3c1650f8d 0x594005464f82ca 0x194e0b286528017) (w 0x197a4f8c16513e1 0x594486465f82ca 0x196e0b2865a921b 0x1a6a34cc1650d31)))) (q (q (q (w 0x594496469b82ca 0x19660b28658925b 0x802348c1650d21 0x594538420182ca) (w 0x19ce0b2867294e3 0x2ad2441c1651105 0x5945194ab582ca 0x2a060b28a809467)) (q (w 0x2a4a336c1650cd9 0x5945214a9382ca 0x290e2ae8be682cb 0x2fe4607c6a30db5) (w 0x304e2a88bd09823 0x6ba60ac65b0d31 0x151a60bc65b0d1a 0x306627e81b90aa6))) (q (q (w 0x2a841a482a10a95 0x1fac0bf87849837 0x155460d89a2983b 0x17640d982a89837) (w 0x198a60fc61d1582 0x6ba327c06f0c9e 0x2f9a331c92d0d12 0x17f2610c56108c6)) (q (w 0x17f62e98a7108de 0x1c0251bc4c9146d 0x1ffc00e80130032 0x309632f83889847) (w 0x309e208810d08ad 0x53e0a4814f0295 0xa2a509c3b31425 0xeb41b94c2982fe))))))) (q (q (q (q (q (q (w 0xc945c08b570062 0x7cc01981ec875b 0x39c06f87329857 0x17742ac8546985b) (w 0x30c6116814a985f 0x12aa491c1711245 0x16f2255c69f0db2 0x30ce2ce862b0782)) (q (w 0x2472357c2010d5d 0x132449a4c35855e 0x6cc4734c37899a 0xacc15582a711cf) (w 0xaac47387c09873 0x30ee44b864491cf 0x15323eac2af0fa9 0x15d430c4c3d8372))) (q (q (w 0x187c4114c3f8ade 0x31062b784890932 0x15cc2b785511605 0x178406386b29607) (w 0x15cc2ba89cf052a 0x24d436083409887 0x311e2f98846988b 0x2c82624c27b0bc1)) (q (w 0x39c08d4c4b8b2e 0x313e2c08882989b 0xa9a628c1c50549 0x314259ec2a5167a) (w 0x2c72628c70704f6 0x10242f04c53899e 0x315613d85730aea 0x257a603c65f180d)))) (q (q (q (w 0x15344afc2ad0672 0x208c5bb873e98af 0x15c42b9891a98b3 0x15bc2ba86169237) (w 0x148c523852098b7 0x15cc2b7820918bb 0x318624484f498bf 0x83c104855904dd)) (q (w 0x15c42ba896298c7 0xfc061831298cb 0x83c104826e98cf 0x202c43d852298d3) (w 0x15cc2b78211041e 0x31a4631891a8423 0x26c64d8843490f7 0x15d416d82dd18b1))) (q (q (w 0x39c2104c598ade 0x148430e83190912 0xb7462c88230fc2 0x318e2b9856f0aea) (w 0x31ae62c80e70fc1 0x46453a8a8d13e1 0xc7418d8c6b083a 0x205427c87c50aca)) (q (w 0x122462c87e110f6 0xb7441187ff0c3a 0x1082636c5750ade 0x1224636850f0512) (w 0x13e42b785750c3a 0x208c43d88151016 0x21ee62c87e105ba 0x64c3594c6398c6))))) (q (q (q (q (w 0x109c214837698db 0x17840f288491336 0x14ec48e82a91886 0x15cc2ba82af04f6) (w 0x14320f2cc630f4e 0x7c2637c21d0442 0xabc13d888518da 0xabc13d82a9021a)) (q (w 0x31b60f28c630f4e 0x31b40f4827b1775 0x79663187a703ca 0xaa20f4c23f1105) (w 0xaaa424c27b1092 0xb6434d4bbb8226 0x31b63b18c63859e 0x31c6139827513f5))) (q (q (w 0xcda639c11308b5 0x15cc2b783910a46 0x31d617088828723 0x83c10481e504dd) (w 0x31de0e3826e83cb 0x46263cc2530609 0x9ec08087a718d6 0x31e417682a50556)) (q (w 0x824107826f03d6 0x124430741e583ca 0x31ae53c81eb8bea 0x26ca5ddc2ed1775) (w 0x26ce2b7857505ba 0x1e9a63cc60d1465 0x75462c8c7b986a 0x14a2634c1e518d2)))) (q (q (q (w 0xe4263ec1df03aa 0x15bc0ea8c7d065e 0x8241378c6903ca 0x77c1374391841e) (w 0xe440f2820f0412 0xe462cd888283bf 0x75463d81df10f5 0x83c104826f03ca)) (q (w 0x77e073841c83ab 0x7964bc89b30f4d 0x540e289a50421 0x21242f081a9082a) (w 0xe64107857504f6 0x4ac40a8647104e 0x15cc2b881e50ffe 0x46408087b48423))) (q (q (w 0x14823dac4cf01ce 0x39c3da880b12ba 0x1f841ff82110f4e 0x20542b7843908fe) (w 0x209c2b985710256 0x8460f287ff0c8e 0x8461088b450fe1 0x13d2424cc590f4d)) (q (w 0x122427884cb141a 0xb640d5861d0d36 0x99440588e5059e 0xacc3d3878f18be) (w 0x4ac40a82110562 0x15d432387ff104e 0x15cc2b785650ae2 0x10520f2c1e50f8a)))))) (q (q (q (q (q (w 0x310c23f80ed110a 0x9ec56285e1052a 0xe642ba82090a02 0x208c171873f0ae6) (w 0xffc20d421183ca 0x1f8424c84630fe2 0x202c290831908fe 0x794411856f0422)) (q (w 0x8463ff85ed0ae6 0x8441ccc2dd0f4d 0xe6415881e51046 0x312a0f2c1e51046) (w 0x15843c7421184ca 0x15c447a439983ca 0x314c41345738aea 0x205461f88230ae6))) (q (q (w 0x21ee3f881e50aaa 0x82416e8ac50f4d 0x191c4118399038e 0x8260f2855b10f6) (w 0x1e9c3da8c590fc1 0x83c18282ed18a2 0x202c1cc8265038e 0x7942aa88150ab6)) (q (w 0x8263f88209104e 0x23940d48bbb0609 0x10e440580370f4e 0x1ed6244861c841f) (w 0x83c104487b89e2 0x7942ad839904ca 0x15f42bd88828413 0x82610487fe841f)))) (q (q (q (w 0xe6616e82b10f4d 0x79410485e5187d 0x208c1cc820883cb 0x24435941e583ca) (w 0x168431542098166 0x124455e439989a2 0x5ec12e81d28d67 0x2a34220823a91eb)) (q (w 0x82432f49b389f2 0x18c0358067015e 0x25ca104c1d50f8a 0x25ce20682830212) (w 0x2eee08180d90235 0x30fe0c0831d0a1d 0x31460d6833d13b1 0x1a72629c2ef155d))) (q (q (w 0x82408281d100a2 0x159449a8389121a 0x8245dd4c598f8a 0x1f142b2838918b2) (w 0x220c15d8b4c98b3 0x15e4581880a98bf 0x1ac32d4b03902a 0x1a6c5064c69823e)) (q (w 0x310417782f109ea 0x192c1828a230442 0x79431087c50aca 0x107407288ce98f7) (w 0x18ac2e485f70836 0x13bc1f683e70b6a 0x31ea63ec7c50aca 0x31fe3c787ff04ca))))) (q (q (q (q (w 0x13c4244864b18b5 0x316e41181e50c42 0xc8451c87671029 0xdc56687a70d72) (w 0x15942808a9f0af6 0x1fc426387e10f8a 0x12243a34c81899e 0x88409f4c8389ea)) (q (w 0x202c64183ed190b 0x134426587c51902 0x1f8462d84cf0fe2 0x1e3c3ff8c7f04ca) (w 0x2d4026810698ff 0x82408e811f03a2 0x19dc0b08a5518b2 0x29b44ad8a0d0e7e))) (q (q (w 0x7543e285651446 0xfb41f285bf0b3a 0x1362e283f30e3e 0x202c01b8bff0f4d) (w 0x13426787f11826 0x9942b889d1102a 0x274451c8814809b 0x131c26787f104ca)) (q (w 0x31fc02687e118b6 0x317a026c78f0ffe 0x134463d82570b6e 0x159424c8c7d0996) (w 0x15fc2c085790f8a 0x17cc4c68b0283ab 0x1fc42638a688413 0x7543f08209099e)))) (q (q (q (w 0x216415d8c7483ab 0x1f142b28209906e 0x183c24e848d1866 0x17122c0c5f303aa) (w 0x1604276867784ca 0x1342f981d50c1e 0x1912026c78f0ffe 0x209c2b8857505da)) (q (w 0x183a0eac4c7009a 0x21ea2c0c5f508d6 0x15be3ff856f0aea 0x15d438fc64d0c7d) (w 0x79402688270ae2 0x2832026c56f05da 0x1cfe27884f3091a 0x202e08181050cbd))) (q (q (w 0xc140ea804d0609 0x246a026c78f04ca 0x198c29a41d58ab2 0x216610c88828f1f) (w 0x16f20eac1d50099 0x1a3c50685c30436 0x8e40288663035e 0x17dc2fc85350a66)) (q (w 0x20544c685970b8e 0x71c3e2856503aa 0x15bc41141d5809a 0x7560ea87fe8437) (w 0xbb40ea871f104d 0x86c30485710aea 0x15cc41341d583ca 0x75441b86090c9a)))))))) (q (q (q (q (q (q (q (w 0x197a0eac1e50436 0x47c0818105004e 0x310a10dc3890232 0x15be157827b110a) (w 0x15ce2678c65104d 0x15cc3f8856f0099 0x192c620404d83aa 0x27c20f2c1e50c42)) (q (w 0x108448783ed005a 0x13440f284f5083a 0x11c0ea87c50aca 0x1e9c0738119023e) (w 0x2584413404d809a 0x131c2b88575009a 0x752026c7ff03aa 0x1fc20eac7ff0ae6))) (q (q (w 0x1343f081d518aa 0x13602687e11092 0x16f20eac3a10b89 0x7962bf860f0742) (w 0x1a622b2c64d0c85 0x2b2c2b7c2f105de 0x15ce4d388468ae3 0xe222bac3ff1231)) (q (w 0xd7429447a7878e 0x6a429c47c586ca 0x1fc62e385348fc3 0x220a3ffc597131a) (w 0x127457048158992 0x209e11f85c29047 0x212611c823f0a69 0xdca43dc28312e1)))) (q (q (q (w 0xf1c2e1488587ca 0x194c35f8b3f0682 0x20e42218103020a 0x41408d490f87fe) (w 0x246e32f891980ce 0x29a6025805103a1 0x2ac40e64ae18682 0x202c57084469607)) (q (w 0x310635083890d7e 0x310e1e583c10b85 0x243e48784711882 0xe9418482650276) (w 0x31061ff841d083e 0x107c1d28309121d 0x243e09d83ff083a 0xffc20f831d1881))) (q (q (w 0x315616f856e9883 0x3166035802d03a5 0x8e415d821d0d31 0xc140e881d30cb6) (w 0x62a62dc117020a 0x106a62fc1cd043a 0xe8c3a58c658d6a 0x317c29885c30b7e)) (q (w 0xcf432d865f0d06 0x316c41c84471886 0x4ec06c80e507fe 0xcf42234c7b84ca) (w 0x2af263ec80b0cbe 0x1af41c4832308d6 0x744023869c98ff 0x9e2640c1ad067a))))) (q (q (q (q (w 0x1d2c2854c83857a 0x11cc49a831b0836 0x316c41c8447078a 0x15b406c80e507fe) (w 0x196c4868c830ba6 0x36407283ff18fa 0x31e2640c4f91902 0x23d40d583050576)) (q (w 0x27e45a78b6513b2 0x384640830b0f86 0x174c3058a6e98f3 0x1aa464182eb030e) (w 0x196c15d8c6f0d06 0x1aa627c8a8d060a 0x106a162c2c508ed 0x174a544c31b1512))) (q (q (w 0x1a5e2b681ff0d2e 0x320c257846f0ba5 0x320663e865b0dbe 0x15a453281c91395) (w 0x12bc36c869f190f 0x20e42238471078a 0xa1464081031776 0xc7420e83a50612)) (q (w 0x314427c83ff083e 0x230c19d8a729903 0x320c2e9856d0712 0xffc63e8a738cb6) (w 0x220c2c28a6e9913 0x267a2c2c1ab0392 0x322e4e581cd02f6 0x322c0e48a650b09)))) (q (q (q (w 0x13e42f985d304ee 0x1b8464386a08393 0x111c1e281c909b2 0x32240818bbb1072) (w 0x314427c83ff0922 0x40c4058a728393 0x72464084930232 0xc2414284f918a2)) (q (w 0x107c18e841d074a 0xf1c4d441c987fe 0x1a8c36d84ae84ef 0xc740e4890e8927) (w 0xd5a0e4c3ff083e 0xdd405783dd0122 0x72613281c88b0b 0x202c23886df095d))) (q (q (w 0xe9418484470886 0x1a8e1ff841d083e 0x73236dc381095d 0x2cfc22146e18472) (w 0x20bc3b14a7389e6 0x99409d890f1777 0xc2420e81191016 0x243e1ff841f063a)) (q (w 0x19a403741c98392 0x321e0e487869903 0xe2461b882f14e5 0x414405890d0d8a) (w 0x321c24581190206 0xe9418e81c90f1a 0xffc20e841f0612 0xa141328c788393)))))) (q (q (q (q (q (w 0x29a42234a738392 0x2b82534c80b0cbe 0xffc41c8447078a 0x6c40fe8c5a98f3) (w 0x4140e886530d0e 0x29a43628c79022e 0x31e606c80e507fe 0x316a34bc56b0d2d)) (q (w 0x99463c4c5b84ca 0x28ca539c1c914e6 0x74418282390576 0x2d3c1328a5f11ea) (w 0x29cc3e18309061e 0x23d60e480e1050a 0x13c41df848b1269 0xffc2798443181a))) (q (q (w 0x1d8c3ab84f494bf 0x1a5c52f84cd186e 0x414405890d0016 0x12c08e475787fe) (w 0x2d3e47a878694e7 0x1d8c1c4831b0835 0x12c26684c90cbe 0x1d5c08e8839088e)) (q (w 0x23d43bf878d169e 0xffc0e480e501b2 0xb1413c41c9850a 0xb0c13c42c58b96) (w 0x74c11981b08587 0xf1434f48f5839e 0x11c425786a30db2 0xffc20e841f074a)))) (q (q (q (w 0x1b6640587628d47 0xffc20e84cd0232 0x111c02881ce969f 0x1ad263cc10500ce) (w 0xc2c0828c878206 0x18aa645c3a50886 0x323e30e8c8d8be2 0xb4648c26503a5)) (q (w 0x2eda64ac0271927 0x322a64bc82d04f6 0xffc20e841f192a 0x7dc0d84c999072) (w 0x23d45cd818b03a2 0x196c343868318f6 0x39408b88f58ca6 0x40c0e482851932))) (q (q (w 0x110c1858839020a 0xc2435a4c7b87fe 0x325464ec1031937 0x72420f8919074a) (w 0x327e08c83ff083a 0x41407280d911e9 0x72464f8117050a 0x24060d4890091eb)) (q (w 0x1edc26787d3176e 0x40408b88f504f6 0x31e247acc9f18f6 0x1a14534865f1736) (w 0x2c0c58c7894d3 0x2e6e0fd86970d02 0x2abc29682bd0ba5 0x97455a856f0bf2))))) (q (q (q (q (w 0x189c29785d29943 0x32841828c5f1906 0x19c32d8c070d06 0x1b9c26c8c5f823a) (w 0x3645dc8a691736 0xf1414281c901ca 0x11ac1ff88f5088e 0x2e6c3b18c9f18f6)) (q (w 0x29a463d8447078a 0x39406c88f51772 0xffc14281c9193e 0x13641bf8c7e9907) (w 0x111c1e28c5e89b3 0x39406c8bb91736 0xf145cd84d907fe 0x2ee453486e7088e))) (q (q (w 0x31ec1ff80e501b2 0xa140e48c9f11ea 0x13d41cf832289b3 0x2ee453486bd09b2) (w 0x327c07280d911ea 0x320c20d82850392 0xe9435a44d987fe 0x23d601386b48dcf)) (q (w 0x40c0828b9b823e 0x1dfc0e488391773 0xffc20e841f074a 0x72435a4c5f89b2) (w 0x107420f83a50efe 0x1364082810307fe 0x31ee013811e8d6b 0x1ad61ff841f0d6a)))) (q (q (q (w 0x46c1e28027119d 0x31ec5a74c7f888e 0x31fa641c3ff083e 0x72462f84710d6a) (w 0x107c1d2878d0efe 0x72626c83ff083a 0xe9441c847118fd 0x1ad61ff841d083e)) (q (w 0x2a6e3b18a9b09e9 0x1e1c52f84cd186e 0xffc082880b121a 0x364072878d0efe) (w 0x197a62fc4d90392 0x13643c34a7394e6 0x32861cf84f4993f 0x197c54dca9b0711))) (q (q (w 0x327c264811d0096 0x364072878d0efe 0xffc22383c50392 0x72626c8c5f1072) (w 0x9e4602853111c9 0x13661c38a87156a 0x2502298c8630f59 0x14c413982d913f6)) (q (w 0x13e42e9827109b2 0xe041c3846f180e 0xe1e185865b095e 0x310226cc60d17fd) (w 0x124426c87a51186 0xe940828101070e 0x246c36f841d083e 0x40c1ff84430616))))))) (q (q (q (q (q (q (w 0x20e464581331072 0x31061ff841d083e 0x1e7a62acc550609 0xe94080838705b6) (w 0x246c36f8105083a 0x20e408184430616 0x1cb21c3c3ff083e 0x10741c3898709b2)) (q (w 0x20e46458c4107fe 0x32541ff841d083e 0x316a1c3c3ff083e 0xe1c07380e50f4a) (w 0xc2c41c8103056e 0x178c0e483ff0886 0x159c16d86a2870f 0xffc20f830917fe))) (q (q (w 0x327463f491b8f3e 0x261e18489190f4a 0xe941848919190d 0x31061ff841d083e) (w 0x15b42b582750ba5 0x310408d86b511ea 0x246448d86b5930e 0x107c1d2830908e2)) (q (w 0x1e7a47ac3ff083a 0x23d41ff841d09b2 0x1ad226cc1c9070e 0xe9418484711232) (w 0x13641ff841d083e 0x1e7a1c3c3870392 0x196c13c44d981ce 0xe1c0e484d884f3)))) (q (q (q (w 0x394649841e870f 0xe1e1c3806b07fe 0x107c41c890f1915 0x1ad653683ff083a) (w 0x297a47ac31b12a5 0x1ad4072890d0f4a 0xc2c41c8103020a 0x13ca35ac3ff0886)) (q (w 0x246e3b1890f877e 0xc745ff880b0ace 0x107c221830b1072 0x2e6c1ff80e7083a) (w 0x39c20e841f092e 0x40c082830b0d6a 0x1ad61ff88390886 0x202c4a9c0670239))) (q (q (w 0x133461b8389121a 0x320c06c80e50992 0x23d43cb86b50f4a 0x29a454d48f587fe) (w 0x320c07280d911ea 0x13341ff87970f4a 0xe1c0e486b50992 0x9c415b886291eb)) (q (w 0x209408c85d30202 0x39c641856d0ad6 0x1ad426788f516a6 0x178c0e483ff070e) (w 0x18c423787a6870f 0x1e4a35ac56f0c5e 0x196c35a47a785ba 0xc7416c880b0d6b))))) (q (q (q (q (w 0x23d60828103074a 0x4624c3c3870f0d 0x243452f4a699016 0x40c1ff841f063a) (w 0x261c6418839020a 0x1dfc3c6877d01ce 0x4145cd83870392 0x261c64188390206)) (q (w 0x39c20e841f074a 0xe1c3be877f0f1a 0x19120e4c3ff0392 0xbfc4c3c15d162e) (w 0xd0429685d294bf 0x2a6e1c0846f180a 0x4ea5ffc18b0399 0x197c35a4c4184ca))) (q (q (w 0x2f165e2892c8d6b 0x27363ff89cd1659 0x272262dc65f0ec5 0x70c2a449c9809a) (w 0x17c455182a698bf 0x8c01481d298ff 0x15b42b585d2990f 0xefc1e385bc9917)) (q (w 0xf1c2fb83889927 0x18264ac6310c5e 0xf1c36340618122 0x172c4a8862b0586) (w 0x124449a42c3950a 0xdf436d4c9d8946 0x24b42fd85d28db7 0x301c1c48a6b058a)))) (q (q (q (w 0x1a5c32d890d0cbe 0x1b9c20f42c58016 0x1b6c63245fb883a 0xb0436646e786fa) (w 0x1b7c37346cd88de 0xf8432246e78cbe 0xea40ea4c6582ba 0xe411441d58926)) (q (w 0x310c23581d48453 0x5cc0b882a483ab 0xf041e58ba4993f 0xc8c35d86829947) (w 0x32962ea85208d07 0x84a653c58b0341 0x1340464213809a 0x233602688cc811b))) (q (q (w 0x231a388c04d0e21 0x13444b48c7809a 0x275602689d4912f 0x4a3e0c04d0f81) (w 0x1344374013809a 0x66026801890df 0x295a00ec04d0039 0x1345594a57809a)) (q (w 0x2b060268ac09567 0x30e23bcc04d0ef1 0x13460f4c39809a 0x30ee0268c3a983f) (w 0x239a491c04d1245 0x874512404d809a 0x2896009870291cf 0x732654c10f0555)))))) (q (q (q (q (q (w 0x71c1c34cab8356 0x32b64e18c3a870f 0x18741dc8c310b21 0x186a1dcc5ff0296) (w 0x7437c4c318c96 0x32c619c8446995f 0x289600e80191449 0x32ce0b9816f052d)) (q (w 0x1b92026c2ff0099 0x8ea65ac013003a 0x2040214cb79266 0x197c02584469973) (w 0xffc06c880b023a 0x32f615781c89977 0x13d465d839f0711 0xffc20d802b13f2))) (q (q (w 0x27e626684c91096 0x32ba5cfc553173d 0x1a62657c0130032 0x1eaa65fc2cf05b2) (w 0xb8c3954cc181ce 0x34c65e82949987 0x143a662c27b1096 0x2c5c0ae4cc789f2)) (q (w 0x32b62ff8cac9993 0x187404180850b21 0xc045f54ccb8296 0x333626c884a97d7) (w 0x3332667c2d91105 0x32ea4fcccc513f2 0x6dc1524cbb81ca 0x6542c88897071a)))) (q (q (q (w 0x30d430e8ae5031a 0x17fc13d888711d2 0x107c1848c82998b 0xffc0e4853b01a6) (w 0x33462af8528999b 0x1fea669c5790a21 0xa940d481b90a72 0x2b2417f83c50796)) (q (w 0x11ac2518ac98f6e 0x1e1c65e827b13f2 0x2b2266acccd070e 0x200c6628737094a) (w 0x27e4235848919aa 0xe1c3c38cbd04f6 0x25c0534ac9999a 0x1d8c65d8c82998b))) (q (q (w 0x1e5c4fc8ccd899a 0x2b26564879f1592 0x39c6414cd585ba 0x1a8a641cac916a6) (w 0xffc20f86a398f6 0x320c26c82db0f6e 0x2b2666a8ac9050a 0x17f2641c23f05e5)) (q (w 0x13e44868275059e 0x84a2fec41f063a 0x5140418cd5824a 0x2fae5f58cd78296) (w 0x84a66cc1951869 0x249417ac2fb05ea 0x21540d488110556 0x4045e1881b0a72))))) (q (q (q (q (w 0x1dec1e283cb088e 0x32f45a18cdb84f6 0x1e5423583ff0f5a 0x27e424c84a3070e) (w 0x107a5a1c2dd1592 0x336c0698493074a 0x11ac1ff8133116a 0x1f4c1c3879513f2)) (q (w 0x11ae65e8ac91686 0x1a1c4d98cd91021 0x9c5e186531036 0x47c08081050206) (w 0x1d14070841f0232 0xffc13d8cbd08d6 0x1f4c66683870f2a 0x1a8a235c9f91592))) (q (q (w 0x27e43e98ccd1686 0xffc073841f1592 0x2b2423587ad05b6 0x202c63d841e88d7) (w 0x246c351c3ff1976 0x13c441c84430616 0x221248dc46b07fe 0x221608f84f300c6)) (q (w 0x197c28386cd0ba5 0x1b3620f828b11fe 0x4c00e8019003d 0x27e6042814a9367) (w 0x21d2564c1770a19 0x1e7c23588390202 0x32f43cf48759236 0x308a43ac91b10ea)))) (q (q (w 0x17ea5a1c4e109d2 0x32ee14586cd005a 0x107c3db886304e2 0x9c43664ccd87fe) (w 0x78c2af82ad0ff2 0x24fc1bb46cd8f6e 0x333420f83190d9a 0x110c19c82ff05ba)) (q (w 0x20e408081050206 0x105c23384d903be 0x11ac2f183ff0872 0xe1c3c38875050a) (w 0x6cd9236 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14563614787),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(27,1026920227353051177),(38,9408668234492650209430),(44,1139548151188422704),(48,7305658333200229924999),(59,8560068465856640852101),(70,4422080338314117699579800034803847),(71,1216024130420334598),(73,75319768064036),(78,113260906021007),(81,74961075454361527884324984),(110,1823994134915096582),(116,436895898602479645),(148,8523224517305122979973),(149,9187550532977523703905),(151,7969952820925654245509),(152,1148555356483788957),(157,876592),(158,62870636581021727692275848),(159,307042076661112988414421516332),(167,1004423673719980172),(168,7674638251220450508936),(171,999887088206897294),(178,3099395315889445421062),(179,127008962699433),(180,139103389237435),(181,120960709206164),(182,1139528917520195732),(195,10773132750418941878276),(196,10773348923201055662084),(197,10773348927599370608644),(208,810742502202318980),(209,1026915284316102788),(210,1026919682362613892),(211,1026919682631049348),(215,1324083581899038726),(216,1324114368627269638),(221,1044962122310951047),(226,1035923583082487942),(228,92367097618517),(234,307041169819196851096666898460),(239,50583239802933),(242,68727664918605),(243,815249400431542409),(244,2251609936497372893390938420232236),(245,68726725238869),(252,125906229469332),(256,1806001728584532012),(260,2576175541549732120287690179051586),(263,269902968825080357342314709038),(264,572025879065829417),(265,102266259734690),(269,262470492369526738817515012116),(276,98967322140813),(282,69827176046639),(285,10847149439983603220486),(286,136903694680233),(292,109411541114962),(305,1134986279256465449),(315,572025878461669447),(316,19949416080169151068422148),(353,2576098779594782961553203148513298),(354,619201539403321879385360904835706575695334727645191520260),(356,124258908332187),(357,12950091770787864870978),(378,12819202210),(380,69823657410009289765077124),(387,80273342496835),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(399,1459221260487196741),(400,1459212463857246212),(401,1459221259950268420),(411,1026937276964839556),(415,1468220762757849094),(416,1468229558850871302),(427,1035945575865442438),(450,981901280825409620),(451,66526292647977),(452,15053020595190753755202),(454,923326993851793540),(456,2251609940426824538008949281472556),(457,932334193106534532),(459,986377388634980484),(460,572024229798355023),(461,119860593524899),(469,70126110225840184721735812),(470,7969952822025636069509),(476,77078356079875578978869396),(484,38387453479846891496267846),(486,3318039),(487,140754468946013),(488,9187523510828929777860),(522,981902380739747986),(534,8154420255614295228580),(551,139654017433777),(552,138554371711148),(565,4649124500410211164245),(568,52232909922324),(574,139102919516317),(575,136904768659640),(577,76774685648313290471948430),(585,2515281263158786803703400460992540),(597,2150173130585465956269840052797468),(620,98962489647125),(621,311992929939422362203222278210),(629,81919790981202),(637,224307217989731),(639,15436906723),(641,140754468700347),(644,1148555358362910831),(664,6789212564924643917876),(669,12148088980),(671,9408961004756541432034),(672,972895731307806868),(690,9408974521053384261822),(695,1819524075560099884),(696,314468810091802611547632033836),(697,572017632728367166),(698,563017029469773901),(704,68726725271643),(705,68726255394893),(706,4706088545150464891001834642219144),(707,13429788191944442740780),(712,130307430383788),(713,138554371571884),(722,13503584176538181550126),(727,139654017630382),(728,131407076245678),(729,139654017433774),(757,140754200232117),(765,247613700556306142509884555268),(766,297082179518613130774566940114376414374339308209471494),(785,1031427131354554537),(794,122058341245070),(798,9445881521098660233422),(807,19948751844240868136501252),(808,101167217917973),(809,1769950938648330244),(810,999917878962200726),(811,76772545497186835041501237),(812,1751958533056086060),(813,1823994134176776196),(814,140754468831411),(815,1842008532686258180),(816,7748447747163028619411),(817,32038674249289998237229062),(819,3318025),(820,3350793),(822,207993875794555023565875363844),(823,3350805),(825,3173137230899041058820),(826,959375034605666356),(827,7248412713),(830,3219749),(831,3252517),(832,3285285),(833,1319609671501783044),(834,3350821),(836,3252519),(837,3285287),(839,3350823),(840,1769972931565568044),(841,1787960941393371154),(842,8560320698775009263749),(843,1801498680323637266),(844,1819512527466643500),(845,1842030525603495980),(846,47834460635158),(847,14352044320389790793794),(848,14499618272979467206722),(849,1842020082055135255),(852,140213118338194442812235116366621021716484),(853,3350845),(855,4649056922773817245740),(856,3350847),(857,68725584339012),(858,172881056573557672137484684199246769995780),(859,3219781),(860,3252549),(861,3318085),(864,3252551),(865,3318087),(867,14942340130748496445506),(868,14757962780698666025018),(869,1153061709319880894),(870,9408406997672487739477),(871,3318097),(872,3318109),(875,16913375373),(876,2150175606465433851069546549665796),(877,12839492374438441771036),(878,80273342496875),(880,283753167957860388),(882,756685010740740136),(883,168796671290054585869378163136593479647236),(884,1026900988382969956),(886,3285357),(887,1643868844672458756),(889,136349911851128),(890,954843394345042004),(892,1134987379439861884),(893,1143994578694602878),(894,963850593599782998),(895,1035908187637710950),(896,80273342496864),(897,810728206269186100),(899,136901949825159),(900,657604719426961424),(904,1040435979876663446),(911,9408974522153567109310),(915,1121518367436087446),(920,4612176960270029594628),(927,15053106172381042032706),(931,125908847091925),(933,15053034108739421585474),(935,140204713124045),(936,54429382639636),(938,486444288650321940),(939,2048763556633712896968882236047364),(941,9150242661430939549736),(943,972895730300788883),(945,123314344747336099095494722),(947,463926291520200745),(949,137451705688221),(950,77380587539282839456882836),(952,1031448572636463213),(954,9445872502353392214173),(956,981897982156251301),(960,486444289657053225),(967,2231327530823467925401694684643334),(972,16912711733),(979,138549739823144),(984,1117012568181407864),(986,139105000063069),(988,140754468700371),(990,138001058799764),(992,9408668237791386419350),(994,1062975419496824969),(995,2048766033420227578026672261546020),(996,1035926878865449012),(998,1116972980930379896),(1000,507921),(1002,959366238378991749),(1008,91816603738182),(1016,67627347927078),(1023,69825901346854),(1029,1842020080779714564),(1034,17614238573116594006839822205619388460),(1039,12080873597),(1041,68725986926609),(1043,43984693362735),(1047,463924093772251215),(1048,76473782579684614331105333),(1049,828761848849604741),(1050,104465954152598),(1051,69827377741886),(1052,51682885672982),(1053,69825297276990),(1054,8523332619641111781512),(1055,1148536666665402575),(1056,68725987065933),(1057,1220630),(1058,1071984270166614182),(1059,69827176489022),(1060,56631426015279),(1061,50583374045204),(1062,815239504021577868),(1063,972894631594459269),(1064,118211795656837),(1065,119858781192347),(1066,60480052568134),(1067,977380083239649332),(1068,262470492037476332793191866414),(1069,140754603188444),(1070,1148557009912398040),(1071,7969560961573349802080),(1072,140200081932438),(1073,140200082030742),(1074,1044962122311188649),(1075,9445872501803636400285),(1076,1044962122311327910),(1077,1040450275608510614),(1078,572017632124526614),(1079,9445872497403173912738),(1080,1139529467276443853),(1081,140754603188460),(1083,122060287959175),(1084,140202229817479),(1085,945842243478126739),(1086,990910679573176468),(1087,139104999932013),(1088,9335025395928627847325),(1089,262470492037476332793191841836),(1090,7969885260327395508244),(1091,101167217746067),(1092,117110337872019),(1093,139654017458350),(1094,9335025395928627650708),(1095,138552692867125),(1096,118761685926023),(1097,1071984270166769833),(1098,855785096015585430),(1099,140200551743650),(1100,8117526766917120196756),(1101,1148557009912398008),(1102,972895730301034646),(1103,1044936279962443912),(1104,140754468700269),(1105,47834460618772),(1106,116010826121366),(1107,9335052421375286984858),(1108,1153061709118554327),(1109,46733808001044),(1110,1040432680804884615),(1111,1148539961508806798),(1112,572008835561537558),(1113,12349366422),(1114,12349513876),(1115,972894631258988692),(1116,9482765988852080984242),(1117,1044961022799683748),(1118,136904768684213),(1119,136904768659637),(1120,1153061709319880926),(1121,144296839291692997547935750815164783443972),(1122,20771337597363957518927002729615343622),(1123,9298203974172413624516),(1124,76171071437359852419358856),(1125,67103426624813150898364558),(1126,76170886956420413016080517),(1127,262473514794756239832709087236),(1128,8744783632610385698964),(1129,572010484829143110),(1130,118209647976595),(1131,9335097462319832735940),(1132,74961370777932934717407352),(1133,77380587534779236272545940),(1134,563005485268770884),(1135,3556835333),(1136,137454121795771),(1137,71335183677961888196108370),(1138,454892702644117542),(1139,88859811093664354990891014),(1140,101167217746053),(1141,990879889489035411),(1142,69827377856604),(1143,1139534965237235890),(1144,139648446742653),(1145,116558702215221),(1146,1416241616613679270966477313500772560546471959),(1147,140754200363221),(1148,2751643665),(1149,507945),(1150,1148555905367113890),(1151,454892702778163205),(1152,11207516168),(1153,88515182559248),(1154,120411020517526),(1155,6510329873),(1156,68727664844892),(1157,98966516178965),(1158,1787965337157812228),(1159,53332622827591),(1160,8191210155471317213334),(1161,138548935098421),(1162,1144051206965936180),(1163,1237012),(1164,47831507435527),(1166,12349513892),(1167,56627600588807),(1168,16912220213),(1169,1040433780048076967),(1170,125906430894253),(1171,136901345706132),(1172,1564713),(1173,98967321813032),(1174,1783483730447679532),(1175,563009333223923732),(1176,68726725247027),(1177,56631425687559),(1178,14610298737421724516418),(1179,9482747975546707083364),(1180,9224371956933029675165),(1181,1148538865957093533),(1182,1148538865957134493),(1184,55528894308390),(1185,382843355278901268),(1186,16711590021),(1187,46732801359908),(1188,16711590052),(1189,1126004372998078621),(1190,136901949825174),(1191,9335097462319832473764),(1192,69825297104947),(1193,2751643655),(1194,436896998315237396),(1195,139648446742581),(1196,6510329935),(1197,53332622876701),(1198,108307600261140),(1199,7342659923133277651031),(1200,140204511707358),(1201,140204511707231),(1202,140754200363177),(1203,1148555359906652350),(1204,14966071388),(1205,117658214178902),(1206,9371909852130196578344),(1207,137454121820307),(1208,7748434238013413949587),(1209,14295474323),(1210,117108525678739),(1211,2751758353),(1212,140754200363189),(1213,139654889193525),(1214,1044961022799618212),(1215,15905701936),(1216,990909030103941189),(1217,60480052420678),(1218,495452589698629654),(1219,77078245408419437501218966),(1220,68725315903517),(1221,7674638264415596716168),(1222,69827176489054),(1223,1121523316177813670),(1224,8117346603139205333137),(1225,1153060609606770845),(1226,118761685827731),(1227,1062975421308764229),(1228,136904567357624),(1229,109413756452999),(1230,139654017376430),(1231,314470321470415540720478142508),(1232,1071984270167023791),(1233,136904701567160),(1234,69825901404198),(1235,67627347927110),(1236,69827377872990),(1237,1040455769877504071),(1238,1071953480082833553),(1239,127005942497455),(1240,66498779337617297264885796),(1241,981897982155915292),(1242,1035944471051493460),(1243,1044962122310688903),(1244,124806919266468),(1245,8191210148874247389329),(1246,936845490254913671),(1247,8449437547608159715461),(1248,1153061709118161007),(1249,131403989008559),(1250,9445881522744840306863),(1251,101167217893526),(1252,76473819184912146277613718),(1253,60480052568102),(1254,828744803331924062),(1255,101167217918085),(1256,69826236964912),(1257,1148555358832672879),(1258,9408668239440653861014),(1259,8117310574342186369157),(1260,56631627399206),(1261,97318457376933),(1262,1071978770998018193),(1263,8338788611661828890771),(1264,116558702747783),(1265,1126026365982359730),(1266,972895730905170070),(1267,1747442840008957956),(1268,125355601207437),(1269,16711876777),(1270,990910129817165981),(1271,563009333827960868),(1272,262468981064678267941168398340),(1273,6510313549),(1274,6789217026189180969028),(1275,130307430383781),(1276,8117490718327281189009),(1277,2150190453584585897409895756611588),(1278,1153061709319749822),(1279,16039903280),(1280,16040960048),(1281,12148048020),(1282,91812442480676),(1283,91820294275113),(1284,5704433683),(1285,1040453574143393942),(1286,15053020599039849799746),(1287,64079746868077093224218708),(1288,1010197459510404199903207759938),(1289,140754468577477),(1290,60479918178381),(1291,1130522268155822230),(1292,1946222597),(1293,7449477167),(1294,123315119551121790901854274),(1295,53332421550148),(1296,69825498669085),(1297,69825498669141),(1298,981897982156111924),(1299,7674777876553801015436),(1300,1153061709319692478),(1301,140754467790941),(1302,1117015317564457080),(1303,1153060608129613891),(1304,4501460462632102674469),(1305,37480611379034499618013212),(1306,6510256205),(1307,53332421566549),(1308,127008492937429),(1309,7969930302377627287687),(1310,5839044627),(1311,122060287959250),(1312,1026940575633997924),(1313,136904567357609),(1314,17114521813),(1315,887308094182588581),(1316,122060220833942),(1317,8523669571),(1318,69825901404230),(1319,6510313551),(1320,140754603188446),(1321,1144034165945630846),(1322,7674638256169058181253),(1323,65893984233300869403254917),(1324,876624),(1325,69826236964944),(1326,9371914346387263750270),(1327,9408965503957450621078),(1328,16913301571),(1329,68725986992208),(1330,7181475876),(1331,127008962560169),(1332,1842020080779689988),(1333,56631627227183),(1334,5704589317),(1335,59380540940324),(1336,262473817100029646078455365636),(1337,15089756444153316786180),(1338,56631426293839),(1339,1837514832556367876),(1340,1459212464192790532),(1341,1135029716073300092),(1342,59380540940356),(1343,55531578957860),(1344,20605184100368234123130393486312914948),(1345,1148557008368713906),(1346,8523702366),(1347,8523595835),(1348,454917444139106381),(1349,1071984270166999255),(1350,56631627014151),(1351,1153060609606778989),(1352,69827176439887),(1353,207993875794555024665588318212),(1354,108312969494662),(1355,50583239319571),(1356,378344154771554310),(1357,6612379995671306050116424070217734),(1358,9408974522153566978238),(1359,55528558764037),(1360,127008023158934),(1361,105011884277854),(1362,118210252128422),(1363,972895730300346391),(1364,90716957876292),(1365,51682885648403),(1366,7181475908),(1367,69826370846779),(1368,104465551245351),(1369,8043748802220791185540),(1370,1819512527466668073),(1371,117110136406173),(1372,981902380337037398),(1373,1148548762098712766),(1374,50583642480708),(1375,9335169515514481582200),(1376,9335115471767049961634),(1377,131400163344478),(1378,1121521663688933544),(1379,486444289656987689),(1380,90716957876322),(1381,122408425186410819356295234),(1382,119688342092277903713206338),(1383,1004420928631717972),(1384,1121517267924459668),(1385,140202162454706),(1386,140204713124076),(1387,140202162454709),(1388,12349513749),(1389,9408965499558397796542),(1390,69520023831396705119682694),(1391,68725987065941),(1392,12027736546106338050089),(1393,68725987065885),(1394,12349513891),(1395,11073298449),(1396,959366236432547868),(1397,564555368375268550273622294676),(1398,7859209291242790887558),(1399,1044953874564259973),(1400,68726725247067),(1401,972895731106570438),(1402,118761685926095),(1403,626461136084909589234153734276),(1404,1044953874766020741),(1405,70126110225840185393381574),(1406,1026922432013565992),(1407,1139548159443574949),(1408,7969952822025031950483),(1409,7010564471209895206948),(1410,972890232742617221),(1411,131398552559654),(1412,2576128492272047038839695990079494),(1413,1148538315999994054),(1414,959367887847833757),(1415,9408979025202096021672),(1416,14026547292),(1417,14227832899),(1418,1468220762757849127),(1419,16040902799),(1420,55531511914501),(1421,75263749797764388233715860),(1422,69827377815646),(1423,1035950524204638342),(1424,68726859538480),(1425,127008090284179),(1426,9335047913923944972316),(1427,131404995559591),(1428,59380137852945),(1429,6510313489),(1430,69825901346878),(1431,118761685311583),(1432,1121526065091354820),(1433,92369111253032),(1434,972895731307823254),(1435,6678478045741919027240),(1436,7859128219301800099880),(1437,1121523316177813639),(1438,8486358059002610696360),(1439,1468229559052197894),(1440,1121527164602982497),(1441,140202699489376),(1442,136904768676024),(1443,136904567349432),(1444,972895731307823239),(1445,101167016493191),(1446,69827377872958),(1447,262472608284899506942170529796),(1448,46734747664437),(1449,5704802357),(1450,1126026915805282482),(1451,990910679573217413),(1452,572010484829167638),(1453,3557007382),(1454,53332018757661),(1455,572010484829167645),(1456,990910679572783237),(1457,1121517267790217364),(1458,7248584771),(1459,1148545463832297679),(1460,69825498636355),(1461,119860593524803),(1462,1031443076219551892),(1463,55529833930793),(1464,70126147096801536703266948),(1465,66498779337645340180627590),(1466,8560329700476840345736),(1467,1139548160517644445),(1468,972895731106570390),(1469,999919528229519510),(1470,1148557009912316094),(1471,140754200355032),(1472,972894631594926228),(1473,140754200338648),(1474,1153058409308528856),(1475,1121518367436087431),(1476,136903627808903),(1477,130307430326444),(1478,563017580165218372),(1479,139102651064525),(1480,118761685901447),(1481,1044962122512277639),(1482,1139548158973681773),(1483,2751627281),(1484,990910679572709523),(1485,30225949706249592734105606),(1486,1031443076219043987),(1487,1040457421158686884),(1488,1071984270166909094),(1489,8117490718327281238161),(1490,7382630441),(1491,62871706577752443885592712),(1492,8560320693277451485382),(1493,1062977070777794597),(1494,8560329700476370673800),(1495,8228220748206714683528),(1496,70126220762165797121491079),(1497,999919528296767638),(1498,8560329682881567031432),(1499,140199679279254),(1500,30226355566146064090325012),(1501,8275485592711628975898357846917186),(1502,7010510428019333283922),(1503,122060220809414),(1504,140200082030758),(1505,1040432680939102358),(1506,32040297616812779986280454),(1507,118211594469471),(1508,9335097462319832539309),(1509,125908511531156),(1510,1044961021927252132),(1511,139104998924305),(1512,1071984270167023831),(1513,1153061705090981983),(1514,77077802650529023699435670),(1515,122604070322279),(1516,572025879535558743),(1517,563003285574426644),(1518,9408884439712303276198),(1519,1031445275242807444),(1520,116011832631383),(1521,8744801644812892143752),(1522,8560320698774741164228),(1523,136904768684201),(1524,15906668685),(1525,42374213540040508016546199325153329297),(1526,17181909161),(1527,1130524467044843668),(1528,140204713124062),(1529,7674633757517434462344),(1530,69825498677335),(1531,1148557009912447198),(1532,105181121517887267174752284),(1533,563003286044188752),(1534,572010484829134927),(1535,722987208006830026910370938884),(1536,307042378892567893171361120322),(1537,999917878961578119),(1538,69826371084375),(1539,30830486412040401280090116),(1540,2576128491667288936085707345477676),(1541,1022438075987951764),(1542,6510329933),(1543,12876304794493026664514),(1544,20605184100368234344513846969725632540),(1545,130857387729111),(1546,262463237744553761983627837444),(1547,19948973304261589440970756),(1548,130857387729065),(1549,1121527164602867925),(1550,8412679160296561352741),(1551,626468994619155831553246118038),(1552,16711868585),(1553,119860593524832),(1554,262470492037476332790507159556),(1555,122060287959187),(1556,454892702778335252),(1557,8560118009301034123397),(1558,116558701961237),(1559,1071983716921057446),(1560,1144053410352267484),(1561,69827176529999),(1562,12148088996),(1563,119687567288493311217205314),(1564,9187334327205899813014),(1565,9408965508355497230498),(1566,1071983720075411625),(1567,454917444138770437),(1568,876585),(1569,6375989296),(1570,262474119257666047147430658054),(1571,69827377815614),(1572,137454121795765),(1573,572025879065829424),(1574,46732801130504),(1575,2535571103424878000936832075251758),(1576,463926292795170823),(1577,8523726907),(1578,1819524075559976989),(1579,589329282504707858800415850583),(1580,37936372719621),(1581,2150175606465360032561454028734468),(1582,71335183677961894102401192),(1583,1044962122311188615),(1584,14831853648),(1585,224857241853998),(1586,77078245372382394145046678),(1587,7342691439533838475398),(1588,14942159959821473955846),(1589,97927603561242183510564868),(1590,262472608211103519599787155502),(1591,6778798125),(1592,2150190453584401461496005454520324),(1593,122060287959238),(1594,309517049676330112222436474926),(1595,97318457409577),(1596,391858250309730311),(1597,4630675461),(1598,123616465476733269268643844),(1599,9261094285200233324638),(1600,15089616805076205092868),(1601,1432213958185967674),(1602,37480722248671019093557314),(1603,26391030702085),(1604,140212620040007303754317273397699731832836),(1605,7181320242),(1606,137997233012830),(1607,9335115471763895337054),(1608,2751758344),(1609,7248404551),(1610,1010197459362776192571587182654),(1611,9297974255951700541564),(1612,3689772200941343547412),(1613,3689691126247949647876),(1614,119688268305299409180672066),(1615,12752191651),(1616,53332488593477),(1617,6375989289),(1618,1130533264413204676),(1619,76473302878739515617616004),(1620,104465954029703),(1621,463897153052680228),(1622,631425892784817694420610941090),(1623,1135026966690889852),(1624,109407246106646),(1625,101167217795220),(1626,8043708269822064246824),(1627,10847149439983603220503),(1628,59243416400319521383055493),(1629,1405115743015421702253608347874578959792488454),(1630,833265444986740821),(1631,222108462784558),(1632,1135006070466060309),(1633,92369446740008),(1634,6494042131851214160008),(1635,56631627382820),(1636,8818579617206003564694),(1637,626473226154834510923420565649),(1639,262470492037476332793191899182),(1640,1062975419295539364),(1641,68726255288356),(1642,783720904035377307),(1643,66497340275413366634348689),(1644,15369412777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752164,get4 s2752164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d620f8cbb0839 0x32d248dc4e11845 0x1a8c3b1493f8032 0xb8416246a389e2) (w 0x27d4354831b09f2 0x7e44868811193a 0x206c3e980d301ca 0x4043d6827b1786)) (q (w 0x31ec46142c58f2a 0x107c20e83a50922 0x40c0828989058a 0x9ec5e1881b0676) (w 0x1e5408087ad197a 0x20e41ff8443070e 0xb16366846b0fa6 0x6345378577183d))) (q (q (w 0x3364149881102ee 0x9ec5e1881b0ef6 0x20b456c841d0912 0xffc3d68cbd058a) (w 0x40436683870f2a 0x170a162c46b1072 0x212418246a98b36 0xb6434c898994d6)) (q (w 0x9cc2e785fb0cb6 0x40c16e80e710ea 0xb143e98839020a 0x31ec23583ff0d9a) (w 0xb141ff80e7083e 0x301c1de85b293eb 0x20442a582fb063a 0x299c0dc8559055a)))) (q (q (q (w 0x21d413889f51036 0xb1407382dd083e 0x41408184430672 0x11ac1ff88390202) (w 0x1b343e983870f2a 0x11ae13d8bc2858b 0x2f0c366c5dd10c9 0xefc1c448758ab2)) (q (w 0x13cc5118c0d1016 0x27d618584cf01ca 0x1bfc60fc55910c9 0x32d60dc82a4993b) (w 0x84a654c1b71951 0x180c1094cbb859a 0x4240878700999b 0x72629d81c899b7))) (q (q (w 0x337606c80e50cbd 0x1cea64ec3171939 0xe9410d4c1f983e 0xc2426a84d31096) (w 0xb141ff80d3083e 0x63417a41c98392 0x6bc4e5421b986a 0x3386178862519bf)) (q (w 0x12441c480e51015 0x110c18585f30aea 0x20e41ff841f0836 0x110c4d483c7058a) (w 0x2a22671c2c507fe 0xe8452d4a8989f2 0x12bc6038ce58752 0x1b1436f8a9b0db6))))) (q (q (q (q (w 0x3940708cdd04f2 0x13c543830b07fe 0x107c05a841b0886 0x338c162883907fe) (w 0x20e420f89f50392 0xb141ff81c90886 0x2d420c88c499cf 0x174c05d82c2918b)) (q (w 0x212c2488c450a5a 0x15d417883c7118a 0x2a1c2f988371352 0xffc221804f0616) (w 0x11da161c2c51072 0x32f456c452d99c2 0x23162fb898c8aeb 0x1b7c54d82df095d))) (q (q (w 0x197c13c86b50d8a 0x110c027830b150e 0xe9435acc7b07fe 0x20e416185751096) (w 0x40c67382c50392 0x17ea670c1c91072 0x40c63d83ff0eae 0xc2c673857519c2)) (q (w 0x20e41ff8443009e 0x133c3cf41c98392 0x30622bac1c9058a 0x230a3abca67133a) (w 0x1b6c6038a9b19ca 0x337413c86c50dbe 0x2d44fa80e501c2 0x1e5c20f841b19c6)))) (q (q (q (w 0x110c0278a870392 0xb142ba883907fe 0x106408186b49537 0x243c35146b5874a) (w 0xe22351c3ff0886 0x194c3438c070a5a 0x156436682ac8a5b 0x14b419d87a30372)) (q (w 0x40418d8c9505da 0x19e40908cdd0672 0x384027802b121a 0x1e5c35186b5083a) (w 0x2a6c3be84430586 0x72408183ff070e 0xb142ba8a871072 0xe7c1d38a5a8243))) (q (q (w 0x4843738323180e 0xac0708cdd0d7a 0x40c35186b5083a 0x110c0278a9b0586) (w 0xb141ff85751072 0x2d42090c1c90f2e 0xb0e09081c987fe 0x14b617a89110425)) (q (w 0x16fa2bac2dd0241 0xb6c09046798b3e 0x134c26783a50926 0xb0c18482c509aa) (w 0x4841ff81df0aea 0x23d40818b9a8aeb 0x13c1d284190612 0x48441c83ff0886)))))) (q (q (q (q (q (w 0xb0e16285750586 0x77a162c6891269 0x48416181df87fe 0xa2c10e81888243) (w 0x42423588128313 0x840d786dd0a6a 0x7fc34b82790d16 0x1f0c2b5856903fa)) (q (w 0x28220ffc7a50f1a 0x299c40942798206 0x299419c833d1012 0x40828187088e) (w 0x7ec34b81ff0d02 0xbb465482790f1a 0x15b41ff85d30c5a 0xe1c3c6856b0ad2))) (q (q (w 0x7ee09087a5197a 0x6a40dc85351025 0x2f040ffc56b0ad2 0x7ec41283870f1a) (w 0x4843d28cbd04f6 0x9e63fe812083f7 0x209408c8101176d 0x7fc1388279099e)) (q (w 0x174c1c380e70f1a 0x7ec2b583ff0ada 0x2edc41241fb8242 0x7ec41c862b0202) (w 0xffc2e9827103fe 0x1e342b585690ada 0x1dca090c3870242 0x7ee0b7874d124e)))) (q (q (q (w 0x9e608781090f99 0x1d02161c99d0a8d 0x38439b438781c2 0x34c45a879e8aeb) (w 0xc641ba4681899e 0x10541ca85b08d17 0x242234bc5e10c8a 0x140427f86970be2)) (q (w 0x10a351c439082e 0x1b3629486b58dae 0x1a8c3d0832f032e 0x6e4381856100f6) (w 0x14c415281090366 0x2df43d584991952 0x4843d487ad05fe 0x88c10946a38f3e))) (q (q (w 0x1ec61581f1048a 0x1c0c14082a30ac2 0xfcc2e146d78506 0x232c38686e784d2) (w 0x6e42d88b17072a 0x165436b8861112a 0x32a435185d90c8a 0x1ea43d6879f05fe)) (q (w 0x131c09081fb116a 0x1cda0fdc0d30d02 0x2672253c4a70932 0x30bc1558681849a) (w 0x1a8e0dc88751786 0xffc41c89f50885 0x2b640fd879f0daf 0x191c56f87aa8f87))))) (q (q (q (q (w 0x1eb43cf856112ca 0x7ec3e18ad90f52 0xe9424941fb8242 0x9e410d82aa8f87) (w 0x3b407987cd036e 0x21d60908773116a 0x48413d89cf04f1 0x272444a8cba91eb)) (q (w 0x3f40c680c305ea 0x105c47a89cf186a 0xb8c414877304f6 0x21d445a81210e82) (w 0x23d624c8bf490eb 0x336c1f284cf17f5 0xa940ed81d906ea 0x43c17a8a950626))) (q (q (w 0x33320ecc18d04f6 0xc5415285e10366 0x43c17a83170df2 0x2524572818d03b2) (w 0x9ec45a80ed01e6 0x5c410d41d990ea 0x9ec0ec894d0552 0x6cc47e41d990ea)) (q (w 0xc5c18a82a50bc2 0x63408782f50df6 0x3cc076827b1292 0x1dec17f8c9e83b7) (w 0x6344ea41db83b6 0x5c40db86fb1292 0x3b407981db0552 0x21d413d81d9116a)))) (q (q (q (w 0x1d0c5af880283b3 0x3044a280fc83b7 0x76443a8417116a 0xb8c47a8736921f) (w 0x27242f041db83b6 0x3f40c684ff018e 0x76c4a2894919b2 0x11ac1548171116a)) (q (w 0x21d413d8417121e 0x277c37d41d983b2 0x63427f804d0426 0xa544a2894919b2) (w 0x271c1548171036e 0x764487846b129a 0x1e7a0ecc27b10ea 0x2c5c0ad41db96b2))) (q (q (w 0x21d6323885a88d7 0x1eac487c4990839 0x24464b286470f3e 0x4042b081db0f5a) (w 0x7643d481fb07fe 0x1a0443241db8242 0x17741558557108a 0x133c59646818552)) (q (w 0x1e8c176879f124f 0x7643d486210d02 0x277e0ed82ab0242 0x7644ef88610f59) (w 0x85444149df83b6 0xbc417784971872 0x249c2788a3705da 0x14e419d879f099e))))))) (q (q (q (q (q (q (w 0x1f243d1874d0f2e 0x4843d481db0352 0x76e0ec89df0372 0x76c3d685611221) (w 0x7643d481fb07fe 0x336440641d98242 0x7ee0c8894e83b7 0x76415982af0f51)) (q (w 0x23f409841d98242 0xc6c24941318426 0x84c13680ae8637 0x244627087b08927) (w 0x84a493c597134d 0x253c10949a78b16 0x27d62ac8bb093bf 0x90431189b913bd))) (q (q (w 0x164a0f8c1f103ea 0x9062928523076a 0xe2c1e9833706f5 0x227c0f843378756) (w 0x8d433c41f1832a 0x188e03a89f48757 0x84a41bc2f1106d 0xa5414d827d031a)) (q (w 0x133419d844884fb 0x277e2bf8c4e9373 0x27d62e283c30b7d 0xc12043c0870085) (w 0x16b43224a0984b2 0x24ec3d884e914b7 0x169c3d84a9b8bbe 0x2446274891095b3)))) (q (q (q (w 0x7625a8c3470031 0x4844148b5985ba 0x2ec612c86789737 0xddc1bd83d306ad) (w 0x2fee0dc868087a7 0x157c0cb832f0a51 0x65c19786b5185f 0x313e17a8c388d6b)) (q (w 0x211264ac2f10cc5 0x6e45e182ab0c72 0x32f64cd83129977 0x245a65dc5571975) (w 0x33860ec8ccd81ce 0x6a42ec8b070c89 0x131c17f886110c6 0x1be401088c299c7))) (q (q (w 0xbfc4318ca90506 0x125c6718119020a 0xffc0738a370f9e 0x32ec40c841d03b2) (w 0xffc1598ce10c92 0x764073880f0c9a 0x14a2461cb591006 0x43c37c495d92ba)) (q (w 0xcbc37c4ce18212 0x32a42ee82830a4a 0x1340c882ff10c6 0xacc66686490eee) (w 0x1934461855d03b2 0x154c5da404d96b2 0x2d662ce88829187 0x338e25184911105))))) (q (q (q (q (w 0xab2283c507083d 0x1345f64ce585f6 0xd8c0f9404d9736 0x30925cdc1b910ca) (w 0xaaa612c33d0676 0x6e460c8757049a 0x33a6310864a99cf 0xa2c2fd802d083d)) (q (w 0x2a242fe8c3699d7 0x13430481d907fe 0x157c5c945fd899a 0xc24b88ce9513) (w 0x2e4e675841f083a 0xb6c20f831b0839 0x9b413582128637 0x124e5f9849299d7))) (q (q (w 0x1f0e20f87c30839 0x33b630483ff05b6 0x15ba677c1211001 0x39c08c4cf18cb6) (w 0x107418e86d899e7 0x33cc36cc3ff083e 0x13340ec80e70f96 0x46267ac12119de)) (q (w 0x16544b04cf7820a 0x33ee67981d899f3 0x76407383ff1725 0xde25c9c4c9099a) (w 0x6e42d883d707b6 0x218c5db81e10366 0x25842af8b9304e2 0x203467d8101020a)))) (q (q (q (w 0x119c41585ff19ea 0x105c2638cef099e 0x4843e5804d0872 0x1b7c16d84ae9727) (w 0x107c20e831d1016 0xc6c1be80e707fe 0x13430480e719f6 0x18ba257c3ff03b2)) (q (w 0xc7432d82d90ade 0x40c07383ff083e 0x12bc67ac5f7020a 0x1b62257c1d919f6) (w 0x1b6608c895901ce 0x39c0908cfd8f96 0x2e4e6778b9303b2 0x10741d287cb1771))) (q (q (w 0x33cc1ff80e7083e 0x2e4e09081d91726 0x27e25dcc2691651 0xffc5dd49f98982) (w 0x33be16d87409777 0x33fe07384cf0db1 0x1b6652884c70db1 0x16241938ca50c2d)) (q (w 0x133c528882a8c2f 0x162c4ae4ca5898e 0xffc3e1495d8322 0x136426984d50f6e) (w 0x2e4c3238805050a 0xb6c0ec804d0c12 0x6a429a4d0183b2 0x177427b82a91a07)))))) (q (q (q (q (q (w 0x1fec0c88597129e 0x33cc0808bfb189e 0xacc25787f90aba 0x20143db876103b2) (w 0x34045c9804d0c8e 0x39c3e985fc895f 0x2fec40d81d9020a 0x133c1598cfb0202)) (q (w 0x2e4c0268647095e 0x17f44ae89368bfb 0x33ec0808c4f0ac2 0x191c3bd860907fe) (w 0x2e4c25780e7099e 0x2fea2fec1d9009a 0x31ec2fd495d8566 0x4141ff8cff083e))) (q (q (w 0x2fee07381190206 0x7645a981d9095e 0x9b403e858499f7 0xf941f9872502c2) (w 0x4044ae8c4f09e6 0x15843bd84390232 0x33ec3a2841f0632 0x39c5c9804d0c8e)) (q (w 0x76425785fd01d2 0x2fb45c9404d87fe 0xcf44c240e9809a 0x97c33144af820a) (w 0x17f6561812a8b0b 0x1e024aec4970839 0x263a4c2c61f0aee 0x2732627c24f0906)))) (q (q (q (w 0x16c24e6c4450202 0xf7c4fe4cfb8462 0x186a31fc5ff0c7e 0x13c424489fd991a) (w 0x17ea680c4cf191b 0x39c1ff8d0594da 0x342612582aa9a0f 0x1d52685c4791449)) (q (w 0xfdc1ba48a19142 0x343e1f38a809a1b 0x14b2688c94b0425 0x6fc6274d1387be) (w 0x313c68985b2989f 0x5340a44c4f85ea 0x93c2414d138296 0x148465385249a2b))) (q (q (w 0xcbc0cf8524994f 0x34662d485469a2f 0x2e7e1978197173d 0x28ae20e8a2b0ea9) (w 0x152268dc2451341 0x26405442c38586 0xab40df8d109a3b 0x84c68a85489a3f)) (q (w 0x3456140829d108a 0x2eea690c03d0349 0x5fc287831d0cbe 0x248c68c4bbb89f2) (w 0xc9c46b49238426 0x346617a8d1e91af 0x32223b5c76b0425 0x4140818497187e))))) (q (q (q (q (w 0x13e408c8a3709e2 0x180425c861c9913 0x18ac177899e9a3f 0x13a4528499f8c5e) (w 0x77e24481de9a47 0x28aa692c3f70151 0x216c4084a2b87fe 0x17f2694ca2b1a4f)) (q (w 0x133c30d85d50be2 0x34a451587f90aaa 0x29bc40d45fd83be 0x187c30d85770bfe) (w 0x27f2693cd2702fe 0x1fe440384cf0b2e 0x77c2fe8d271456 0xa7c2a541df81ce))) (q (q (w 0x28ae16d87368bfb 0x1cea365c5b10d95 0x1e3436c4d2785b6 0x33fc3c487950efe) (w 0x1b663c4877f0f1a 0x1e54694c4c714a1 0x1b643c34d2b89e2 0x294a0efc1df01ce)) (q (w 0x51c05381270132 0x5842c88083044e 0x2a4121826e8db3 0x2142c782438162) (w 0x1b660b086d907f2 0x84c2d980831a39 0x294a68ec1611116 0x9142d580af07f2)))) (q (q (q (w 0x180c0958d1d049e 0x1b6468f861d0baa 0x1b662aa877b02c2 0x206c5dd8275128d) (w 0x1c9442584890db2 0x47c031806700da 0x20140bf88250fa6 0x24de3238609126e)) (q (w 0x34525ddc2f50e21 0x34565dd82f50bba 0xab430881bf1581 0x143a696cd151a32) (w 0x2a1467f8309061e 0x3fa697c4cf02fe 0x51c061812714ae 0x5842c78227045a))) (q (q (w 0x3fc68a8d1881ff 0x3fe0b08ccb0c3a 0x41469787bb1a0d 0x31fa52bc1190206) (w 0x33d418d4c7f8bb2 0x202c42586df0db6 0x1ff43db86091072 0xc6e1ff8265153e)) (q (w 0xc6c30481d51095 0x75613287fd0f6e 0x1fe218dc65b197d 0x4cc49b8a5703aa) (w 0x195e32b880483ab 0x28ac5af8d2f0e71 0x191c1ff81d50cae 0x167c5ac41d583be)))))))) (q (q (q (q (q (q (q (w 0x75607381d48caf 0x33fa36dc2d90add 0x1e1c3c4877f0f1a 0x77c32381d50f2a) (w 0x77e2c4861883ab 0x84c1de82311105 0x1804301858b14a6 0xb64167861b0c3e)) (q (w 0x216c3bd87d3104a 0x122424b855b0c2e 0x269a30bca3709e2 0x187c11889378c06) (w 0x125c3638cbf0c36 0x1f4c412884b0912 0x2fc42668a370ef6 0x294230bc617098e))) (q (q (w 0x20142ff81df1686 0x341a0efc1d50c2e 0x140408c81050206 0x1daa30bc6470fa6) (w 0x1dae30e858b05ea 0x77a2e0c23f0b81 0x77e07381d50c2e 0xf3a30bc4e1127d)) (q (w 0x13c24d3c6470bfe 0x191c3c389a71a52 0x33c20efc1df0f2a 0x269e132830514da) (w 0x33ca41cc1051071 0x1edc6764a578206 0x2d0e26984d50ffa 0x40c16c8a85134d)))) (q (q (q (w 0x2d4c26788390232 0x1e345a98bfa96b3 0x846534bf196b2 0xffc20f85fb0632) (w 0x2fee41c87b70a02 0xbec2cb8d030559 0x843b587fb19b6 0x177427b84fd0912)) (q (w 0x2fec20e85fb0baa 0x1d841ff82db0e6e 0x14043db8a571072 0xe8c09f45fb8ab6) (w 0x2fc45a185fa9073 0x7560ea81df01ce 0x18fc3a78d0b0c35 0x17fc18282ed16fa))) (q (q (w 0x7543be87ad04ca 0x27f42ce876283bf 0x13c454f84891016 0x17ee13284cf0232) (w 0x1cb42c58161189d 0x13c4244849b0c3e 0x18843a684391682 0x1f2464649fd899e)) (q (w 0x4042fd87a113fa 0x1e9448381190e1a 0x1b5a2fdc4cf0f2e 0x1e942fd86d7899e) (w 0x7543be81df0f3e 0x58410a8d2c83bf 0x122424d872d1466 0x1e7c3d2874d0c12))))) (q (q (q (q (w 0x133c21c855509e2 0x17ee32387ad0f3e 0x28cc4fec2210b7d 0x17ec3e484f10936) (w 0xc1417682ef05e2 0x241c08c870d0202 0x133c13287a50c12 0x1b5c32387ad0f3e)) (q (w 0x191c3d6879f0f4a 0x7560ea877d03be 0x77e30d89370c3d 0x33922fdc63f0d95) (w 0x18a42e146cb837e 0x295e12c8cbe926f 0x33f25a1c5a91341 0x202c6794bf1903a))) (q (q (w 0x2a7c5f884cd0ec6 0x9943e5881d1096 0x25825f8c7910f52 0x1ec44888bfb8b4e) (w 0x313e2ff84b90982 0x32b21c8c5990721 0x80c2c489111536 0x12243b582ff0c3a)) (q (w 0x1d043b9884b056e 0x2fc440687a905b6 0xeea5f8c1d50bfe 0xc9c26083f9010a) (w 0x2fc44004cad8b12 0x18725f8c1d51056 0x244455f8ccb8b12 0x2fc2672c5ff09d2)))) (q (q (q (w 0x2fc60ea87a901ce 0x2fc43c88b591001 0x1ea407381d50f52 0x121420a4b5983aa) (w 0x238416680cf819e 0x131c67c42cd8502 0x2dee26e8b7a890b 0x27c23eac27b0fa9)) (q (w 0xc2c60349f1861a 0x301e1598cba97e3 0x1ad213eccb304f9 0xc2446746b580f6) (w 0x233e1858c448613 0x277a5cdc5591735 0x159c10749df8ace 0x30961858c24841f))) (q (q (w 0x2a6a1c8c5690721 0x8ac5c54a9b8bb2 0x18742ef84350a3e 0xa6c25f82950bb2) (w 0x1dd4433451f81ee 0x219e1808a9a8eeb 0x1bec54dc1c31695 0x221c474827b161e)) (q (w 0x266c59d4b4b8562 0x2d2c2a7889b0df6 0x9ec15888e9110e 0x1d144aa88049337) (w 0x5a24aac99b161e 0x270c07e8213018e 0x66c44d88051682 0x2b944aa854f09fa)))))) (q (q (q (q (q (w 0x105c14a89cf123a 0x7544cd827b0562 0x20145a78c8882d3 0x2a7c41287d3050a) (w 0x25563ca881104ca 0x221c37d82f50e0d 0x1dec15888e9124a 0xbd406082a69337)) (q (w 0x251414a819b01fa 0x2cee13d82b1123a 0x206c3bd89551336 0xbfc59e4955882e) (w 0x9ec1588647138a 0x5a60b481d512aa 0x2d042448aff1589 0x18c463f859509e2))) (q (q (w 0x40441a82ed123a 0x255626782b10232 0x5dc66d8a050551 0x9ec132891d128a) (w 0x7540b489550562 0x105463f85e092ab 0x13fc562822b1a3e 0x3f448e84cf0872)) (q (w 0x3445a8417002a 0x271c13d82a9038a 0x66c17a499b8562 0x25340b8891d1336) (w 0xac408c81010552 0x281c154499b84f6 0x9ec4748cdb123a 0x80c00a8adc938b)))) (q (q (q (w 0xa5456280fd19b6 0x271413d82b1128a 0x266c20b82b104ca 0x336c17a894c938b) (w 0x1d8415888e9124a 0x105c4e287611676 0x5a40ea89551336 0x1cac0e18b3692ab)) (q (w 0x1e244d28b5f0f16 0x6a417a891d0336 0x40445a82a9129a 0xac413d87870232) (w 0x5a40ea89550e92 0x20e641c85c282d3 0x2fb432388250099 0x133c542404d82d2))) (q (q (w 0x7ec109495581d2 0x266e3b585d50c06 0x25564aa87fd01d1 0x5a24e2c7a503b1) (w 0xdd2026c04d12aa 0x16b43d84169868e 0x49c30e876b0b12 0x1dcc0ae815f0272)) (q (w 0x25562ff896105fe 0x271e026881d1725 0x17641564add96b2 0xf3e1e784f095ff) (w 0x9944d381f711cd 0x15f410e8a6e9677 0x196c34689a71676 0x99454f8103020a))))) (q (q (q (q (w 0x1f2c40e87910232 0x20745c9804d1056 0x180c16649a7809a 0x1b2c5e482f50426) (w 0x2cee2a8827b09fa 0x14b25a5c1031a09 0x2d2a296c2f51376 0x4642cb84af07fe)) (q (w 0x2cec68b8278895f 0x12bc40b84fd0aa2 0x105c21c81db0f22 0x20ac56e87730f96) (w 0x76e02689a7101a 0x1a9c098821505d5 0x126c00586cb0e82 0x32242788a9f102e))) (q (q (w 0x9ec14287730f96 0x339412589608017 0x122424d87410ed6 0x212c40085ff0ee6) (w 0xc1415d800b101a 0x9ec5db82650c12 0x1340ed880115ba 0x212c54f8c5a8017)) (q (w 0x1a5c28a861c895f 0x5402a84c306e6 0xe2c1ca83d712aa 0x2cec2d88b17038a) (w 0x92c59384af101a 0x2c26384cd12c2 0x119c4008103020a 0x105c21c82ff176e)))) (q (q (q (w 0x17fc3b987cb103a 0x9ec080879104ca 0x2e0ed804d15ba 0x13627485a713b9) (w 0x2472005c00b0231 0xa9444b81db831a 0x2e4e3800a895f 0x22d228ac12702b1)) (q (w 0x2c06986978562 0x156c1bb41d583aa 0x1b5c005484b865e 0x754400882b103a) (w 0x269e07087288daf 0x18740a6822b1a31 0x17fc62783b90292 0x280c4f4827b0ee6))) (q (q (w 0x75400580d3070e 0xcda0a6c6d716b2 0x3c00a816100fe 0x52425c8abf082a) (w 0x158c2f080cf15d6 0x119c2ff814d09fe 0x280c4f484170872 0x75400580d3070e)) (q (w 0x1fe36b8b5904f6 0x9e4322824f12a9 0x225c2ff8ce50262 0x1fc0cd819f0ee6) (w 0x2c06983871406 0x1fe0ea86d716b2 0x33e274830114b5 0x14fa0a4c0991a49))))))) (q (q (q (q (q (q (w 0x53627e854f0b4e 0x14320eac0e10e55 0x1fc442343378aee 0x1361a2804c870f) (w 0x2c03f80e71389 0x7cc1408cea88cf 0x34c29d453f854a 0x48403f84670016)) (q (w 0x122430a88e28017 0x119e2ee82a680ff 0x18c236bc34d0625 0x17742ca82ad05da) (w 0xce408085490a96 0x255626788d3088a 0x84a4ddc10f0df5 0x175430d45038a06))) (q (q (w 0x17741408922938b 0x6e444b82a5138f 0x1d5e126875693d3 0x18fa52dc48909e1) (w 0xe142d383450bfa 0x17fc3a7861b0972 0x133c52d45e98bd2 0x133c52d88a08bfb)) (q (w 0xb6c39985e90fce 0x1f6c3f1879b0f06 0x12fc45045e98016 0x20343d482db0e82) (w 0x17a62f488f70f22 0x180c09586cb1a39 0x3fe07f85d50bb2 0x17f407f81010889)))) (q (q (q (w 0x2c3f384cf0872 0x3fc2e8828a81ff 0xb6c03187130e66 0x5fc323811f172e) (w 0x1f6c3f1879b0f06 0x1b6207fc5e90016 0x18c3928745097e 0x17f608f8b9705b6)) (q (w 0xc1236cc2750515 0xb6455a8abf8ade 0xc342214ab5859e 0x1ac32d8add8616) (w 0x2a1408f8ab500ce 0x2bae267817f0db2 0x1b64182865b0db5 0x2aaa36dc06b00ce))) (q (q (w 0x196c55f4aab880e 0x1ac36d81791677 0x133c555826500ce 0x1b6e16c8abe82f3) (w 0x20240bcc179023d 0x17f62fe8aeb0f76 0x1b94077840d12e1 0x25c659982ad0386)) (q (w 0x4ac101899d0a91 0x25c42ee8d15053a 0x1c2c17681611666 0x196c0108069060a) (w 0x1e543c6877f0db6 0x1e5214ec2db0e56 0x23fc21c896d12a2 0x9641818cbf0cb6))))) (q (q (q (q (w 0x2aac3c6877f053a 0xa7621c896d19ee 0x1b1c59f846d0885 0x295c36d4abf8d86) (w 0x11b408284448db7 0x47a236c6c7157e 0x11fc2fe8789053a 0x15dc3aa429d8c8e)) (q (w 0x2d2e2ff8831167f 0xa743c8880d0c96 0x6c40bd81cc853b 0x1a3418282f10ade) (w 0x14ac033806b0cb6 0x1eb413287970f4a 0x11b61f3846c969f 0x133c5558b4f023d))) (q (q (w 0x1df43d086470f5a 0x17a407f829d0f52 0x1bd432385fc81ff 0x5c3b987490e9a) (w 0x17a407f801b0022 0x196c36d40ff8016 0x1ff43db8805053b 0x1b6408f806700d6)) (q (w 0x191c47b45e982fe 0x1fe42f487d91002 0x3fc3c3879f0016 0x2bac5a5882a81ff) (w 0x2c2aa87e3101a 0x17a42aa87908bd3 0x17a42aa87a88bd3 0x17a42aa88008bd3)))) (q (q (q (w 0x1240d840ff81fe 0x8e434886870363 0x99418282cf05b2 0x185401e8b1a8bd3) (w 0x23dc2908ca70456 0x29422fec32b1176 0x534323838509c2 0x13f42a788d70016)) (q (w 0x2bac0bc87e695d7 0x2c2fe87af0fbe 0x1f62575c54f09fa 0x2bac2a784fd0bfa) (w 0x1ec2575c0ff0016 0x2d9c10988e10816 0x5e441585ff1686 0xcac45d85210456))) (q (q (w 0x207427e855111ae 0x2c3f187730f96 0x2bae07f8aeb1002 0x2c6e25a84bb127d) (w 0x1e0c5a5c54f0bf9 0x13f40058aeb0f22 0x2d2c3cd4aeb81fe 0x13f40058aeb0f52)) (q (w 0x103444640ff81fe 0x1cc0304aeb81de 0x70c1a6810f1697 0x2d6601e8436969f) (w 0x31fa5afc3350d2a 0x28bc40a4b8b899e 0x16fc5fa84f1047e 0xf9c2bb858b0912)))))) (q (q (q (q (q (w 0x16430c861b07da 0x1c4415382150bb2 0x310417682bb0202 0x205613283050232) (w 0x186a5c9cbf51a55 0x122442d87951716 0x205408c81011726 0x205607f85e3056e)) (q (w 0x197c0e5813b1419 0x174418684050516 0x13cc1f38bf10886 0x2e2e32f8a0c8277) (w 0x13d403581030992 0x246408f811909e2 0x2e4e00587af0fbe 0x13c43a284c717f5))) (q (q (w 0x5625fdc9b317ea 0x40426382a710a6 0x329a0acc11909e2 0x1de432281a50a7a) (w 0x2641178a530026 0x58c46580a1014a 0x4040ac84670556 0x28627884c70232)) (q (w 0x29617f82db0f59 0x2fec05280a10e21 0x12ec25f84b5099e 0x184c30a8b9309e2) (w 0x46408082b70912 0x1d2c2df41598bc6 0xc1409d823f099a 0x197c32d8cbf04b2)))) (q (q (q (w 0x1ebc3ef879b1726 0x40c08f806b1232 0x4ee005852b0232 0x1de638187550dd1) (w 0x4c21a836716cd 0x24ec3bc80f516ae 0x1dac2bb858f0c96 0x177c14181c316ee)) (q (w 0xa9c15582030bb2 0xadc64f871108ce 0xbfc32548cb8bc6 0x56409d88cb1727) (w 0x178c08c8101102a 0x1d5439c4c4581fe 0xb446414c4f8e5a 0x313c13283050b7e))) (q (q (w 0x2d5c00386530d5a 0x162c32586210ef2 0x70c30e85e30aee 0xaac2ec85df0506) (w 0x2eec6228b93054e 0x1ac48c881502b2 0x22cc09d8103023e 0x178c15b81190202)) (q (w 0x294050413b81fe 0x12fc25a8bf50e56 0x122430986150976 0x4045dd800b0f06) (w 0x1d242f182b70232 0x96450d85be8143 0xb3c2bb865b0d32 0x1764145861d004a))))) (q (q (q (q (w 0x8543c6877f04e2 0x192a052c7491776 0x2842f180a510c6 0x46402381010206) (w 0xadc09d877d023e 0x28607f85e3102a 0x2960e1834d1695 0x7a209dc3c717e1)) (q (w 0x21b4202883b078e 0x2a1c60684450892 0x16d46474159899e 0xbc418241e98aee) (w 0x28aa3bcc255078f 0x24a41534815897e 0x1f6440a861b0bb2 0x178c08082b70016))) (q (q (w 0xbfc46549198f0e 0x205416d864b0e6e 0x40400587d90bc6 0x295c18248159232) (w 0x28440a87869197 0x464050879f01fe 0x20407a814a8143 0x1cdc66d84bf01ff)) (q (w 0x2640ae48158e2e 0x25d407f87009233 0x13f42a888ba9253 0x5741ea80ae94af) (w 0xcc42934b4b8132 0x3ec2184bbb8b12 0x1804205896f16ae 0x5fc52b87f8988b)))) (q (q (q (w 0x245c3514c4f82ee 0x1f8c2ab82b31136 0x155c4b246a38016 0x1a02641ccef18b7) (w 0x1a060dc82b3180e 0x320c30986151062 0x3292603c4bf0202 0xacc23f4c5b98b6)) (q (w 0x301c08c4c838aae 0xacc317882a980f 0x40457f8bc305da 0x17fc2f885d90372) (w 0x2f0e30d8c5b0232 0x2444322893b15b1 0x192a56cc58f0c96 0x6144068bbb10ce))) (q (q (w 0x84c1188cbf0cb6 0x5dc16d874115b2 0x177c140861d0516 0xab457f82710bba) (w 0x2e4c3b987cb103a 0x6e40808103020a 0x301c64181191786 0x1ec256cc0a10d46)) (q (w 0x2fca5c9c4b50976 0x320c4004bbb82c2 0x1a8e05086a315b2 0x1ea42ab885717cd) (w 0x1a8e050800b0d46 0x151c43286cb1339 0x6e430d89c50bb2 0x21945ab86d695b3))))))))) (q (q (q (q (q (q (q (q (w 0x1b5e2ee85df0506 0x20ec54882f1199d 0x2a1c60685c9080a 0xf3a5e1c4cf12aa) (w 0x17fc52883cf898e 0x1e6c3ec8bc30fce 0x2f0e00587af0fbe 0x301e25a84bb1365)) (q (w 0x12fc39b8bf50e89 0x245c57f4c5b8912 0x151c432899d049a 0x6e462d861b138a) (w 0x12d45fd87369913 0x186c1db8489097e 0xb6c64485ff10e6 0x2b625e1c1b91786))) (q (q (w 0x1eb45fa8489122e 0x13a42708a2495b3 0x21cc528861b076e 0x2f0c3cf8ad90bfe) (w 0x9b45e7871295b3 0xa2c491817703de 0x9c40b985dd0502 0x2f0e2ff81b9176e)) (q (w 0x89c30e8b77180d 0x248c2d3817703de 0x177414088450516 0x17fc0dc827102e6) (w 0x8ac11381ee97f7 0x6e45fd8bb6980f 0x4040318bc317f7 0x2f0e16d8119023e)))) (q (q (q (w 0x47c080806317f5 0xb6c5e187d90232 0xd343814bc38016 0x248c5e7870d00ee) (w 0x1774140828310ca 0x1e7c3a685ff0372 0x13f40cb869497f7 0x245c5fd8bb69913)) (q (w 0x6e42f1864b1786 0x1a8e05086a315b2 0x16542a5884512bd 0x172441d862b05da) (w 0x21924aac4cf12aa 0x2fc24afc3170626 0x1d5c60c4ad98096 0x54e0a980a88eaf))) (q (q (w 0x2f0e16882df0d31 0x28635185590141 0x2afa351c0270a1d 0x2fee26786db07ce) (w 0xa92038c07100c1 0x1654176854d0bba 0x1124436883b0672 0x3bc3814c19888a)) (q (w 0x4945d18590994b 0x9b413582131582 0x23ae07788ea9583 0x56a5d1c0ef0f99) (w 0x155423f4cb399aa 0x2c672c7d91977 0x33b62aa88f699d7 0x33b2678c4bf0c35))))) (q (q (q (q (w 0x1ee44464cf58c8e 0xd6c21a47b9897e 0x17542eb8cf790ca 0x12fc3dc861b0ab2) (w 0x37c069873719fb 0x2b0c62b4cff8142 0x2a8c2ea85d90be2 0xc42551ccf10be2)) (q (w 0xcc41cd8019003a 0x19c14e4331866a 0x74a561c0d701c6 0x1e1c1328ac3189e) (w 0x28467f87fd0f6e 0x33fe14481d2989f 0x1f62561c2651586 0x1b6a627c00b189e))) (q (q (w 0x13cc606846d88da 0x133c542872f17ea 0x133c0dc8aa29a07 0x37c2958d031a0b) (w 0x11b2683cc4f0142 0x11b62678c0d150a 0x11b2551c4cf1545 0x34c29587b9000e)) (q (w 0x1ee626784f317ea 0x424685c32d0621 0x33c42eb8c7f086a 0x12fc2678aa30386) (w 0x37c3dc8d029547 0x11b427947b98a56 0x9e2236c4cf17ea 0x175c63f8435065a)))) (q (q (q (w 0x1ee425f84cf19e2 0x37c069852b1a06 0x313c0508d07056e 0x1ee43d7846c8f73) (w 0x1ee6295800b189e 0x35c07181050539 0x1ee667487b8853b 0x58440a80a51251)) (q (w 0x29639b84bf0e2e 0x52c04081230de9 0x19c09d4815828a 0x4ee08e844910da) (w 0x284396813517e9 0x1e6a494c7b90f3e 0x313e3dc800b1a0a 0x34c62782b71545))) (q (q (w 0x1d34005879b0142 0x1ee649487b90f3e 0x1ee2494c10512a5 0x102c49c47b999d2) (w 0x2d8a49cc4bf0c02 0x25924a9c44507fa 0x1ee2340c5570d02 0x25543ec49659906)) (q (w 0x155c00589650372 0x1145f849658f72 0xff419684470e02 0x11944468aeb086e) (w 0x1cdc25f852b09aa 0x34c07180d701be 0x37c39b84bf12a6 0xa74050495381a6)))))) (q (q (q (q (q (w 0x2844a987fd0f6e 0x38c09d49538f72 0x1cac551c4cf01ae 0x11141fe8465111a) (w 0x133c06f80d30a56 0x2d8c5b4829c96c7 0xc4a5b1c4cf150a 0xc94206840b0736)) (q (w 0x10c41a2834d065a 0x1554232837906f6 0x26dc0b88314989f 0xd742ed840d0a92) (w 0x313c2188437006a 0xf941aec55508ca 0x313e27884f30912 0x25943dc8b630141))) (q (q (w 0x2c3ec495392a6 0x2d8c14e8aa296c7 0x1e0c3ef87af0a56 0x259405089530016) (w 0x254e4c98384853b 0xc524b2c26518a9 0x176c206835918be 0x10dc218835d065a)) (q (w 0x215c52d83598aaa 0x1e7c267874d0bc6 0x1ee4069800b0f36 0x25fa14ec29d0142) (w 0x32fc5bb835d847e 0x196c32782690fa2 0x131c0b08bea8f73 0x12c03284490e2e)))) (q (q (q (w 0x1ee24c9c5ff0ec2 0x17fc3fe87b7038e 0x1e1c03680a48f73 0x35c07189930f72) (w 0x1cdc402811d097e 0x284069829d01be 0x1ee62ff8cf0814b 0x17742ef8cf70dad)) (q (w 0x1b5e0dc8559176e 0xadc3c389010555 0x40408b82ff0dae 0x12fc3b08805014a) (w 0x34c14e80df0e6e 0x29600587d90142 0xa92480c64b19f9 0x186c0e685d90352))) (q (q (w 0x994182828905da 0x240432582b70f2a 0x37c3a284bf01a6 0x307a480c29d0142) (w 0x10d460583fd1962 0x424087801f065a 0x1ca429586d70202 0x19c11c831a9327)) (q (w 0xc1414481d3039a 0x38c3958aa384ca 0x37c397873d01ae 0x264e06f80d31326) (w 0x2d8e2d384e912c1 0x264c25a84bb1366 0x9424c9c5ff01be 0x6d413580970602))))) (q (q (q (q (w 0x26ce0b08cd70b52 0x302c1fe824910c9 0x43c4af832d086a 0x12fc2ac86d70212) (w 0x32745f08a828493 0x4400b8175176e 0x6e4124801b02e6 0x2d9a124c0d30a56)) (q (w 0xbfc49f89710bba 0xa243708cbe92bf 0x99403383050cb6 0xc94003895f1882) (w 0x223449d8367065a 0x35c07180d3086a 0x133456c46e1897e 0x1b841fe8445088e))) (q (q (w 0x92406b852b023a 0x342c21a46e181c6 0xa9c15585df0386 0xbfc64f84bf12ea) (w 0x257c08086e092bf 0x264c0698249056e 0x92648080a1014a 0xc945bb8c070b21)) (q (w 0x12fc2ff843517be 0x10d444683690ab2 0x23c2794591897e 0x9a41f987d1013e) (w 0x27e1928434811f 0x18e40448d130559 0x151c1a683130f62 0x1034205886516ce)))) (q (q (q (w 0x15642c885df0bb6 0x1dcc3dc84bf0372 0x1b864bb87208b23 0x2034468817f02c2) (w 0x177c4d7876b16ee 0x257c13c832d086a 0x1e443b984bf0bfe 0x34c2c882b70b22)) (q (w 0x240405089930492 0x252c2c782128493 0x13343a585c08b23 0x13cc32d865f197e) (w 0xfcc59587d100ca 0xfdc1f145c184d2 0x131c2d38099068a 0x27e425c8449070a))) (q (q (w 0x193c0b089b30096 0x1ebc08e85c10e26 0x71c00587590fbe 0xc4c03b87128b83) (w 0x2194491808f069a 0x177414082830cd6 0x41408b8bb70ca6 0x6e42ac85c10202)) (q (w 0x1ebc06b80e301a6 0x2c06f87330eb2 0x35c0718aa2811f 0x1f7c3d7808f0f06) (w 0xa74124800b0fce 0xd62047c0a50142 0x37c3a284bf08ca 0x284069808f0ef6))))))) (q (q (q (q (q (q (w 0x13a45fb40a5853a 0x33d405242498b4e 0x1d3c4a940a5811e 0x1ccc32385ff0492) (w 0xa7400580a50fce 0x23e04780a101be 0x302c1fe8cb110c9 0x43c381832d086a)) (q (w 0x156436b81010212 0x33e42df40a58e9a 0x18742788577098e 0x2943be8265026a) (w 0x1e7c05085ff01a6 0xa743d6800b0f36 0x2d8c5124249811e 0x1e6c12484b50976))) (q (q (w 0x23c3d685ff0016 0x12ec5124249853a 0x1c340b080fe8503 0x42408788f90e06) (w 0x1df415b895f0202 0x12fc05080d3014a 0xa743d682490e5a 0x286047800b0f36)) (q (w 0x1eb2052c4b50501 0x23c3cd80a119ea 0x16fa050c00b053a 0x1112124c629041e) (w 0xd662698281880a 0x110a2e0c16119ad 0x9a4385466b9356 0x19ac31846d784ca)))) (q (q (q (w 0x244054466b9076 0x1dce06989808153 0x10ba3dcc577132d 0x1b2241dc4b50816) (w 0x5fc53742018402 0x23462ef82a48d93 0x26c23b9c7730f01 0x149a3c0c3fd0b9a)) (q (w 0x18c055442d885a 0xe6c20585e09203 0x1fea4a9c17302ea 0x1e7c3c387f90d92) (w 0x12d425d8c228d93 0x7041a9854c92bf 0x30407d41c18b56 0x25c625f873686a7))) (q (q (w 0xc824c0c39b0629 0x127c27a43a7874e 0x59424489849327 0x2d40058c0d09e2) (w 0x34c3c0844518f2 0x5fc27884891142 0x3745558c68816b 0x4ee082813a82cb)) (q (w 0x594002800118a2 0x6c40e647819786 0x1dce3b988a0930b 0x17fc30d8d231635) (w 0x101402788d29143 0x5642b78883157e 0x315c0df8213042a 0x263417685950f16))))) (q (q (q (q (w 0x17c4301862f0c56 0x186c4e28bb10bb2 0x303424481e917fa 0x1d243bf84f109e6) (w 0x25b40acca870f1a 0x265e21c88a10f2a 0x1d1424786c71785 0x8fc05a87ad0eea)) (q (w 0x17fc2df88110fa6 0xf9c30f861b0aee 0x13c42798c0d0912 0x2d613283051882) (w 0x1eb45e187750e89 0xfb411f87730d8e 0x19dc2df88110fa6 0x186c2bb85d70bfe))) (q (q (w 0x26ae1328c410c3e 0x29a24d7ca510f59 0x18642ec829901a6 0x16fc0bb81810aee) (w 0x220c11c823f039a 0x26bc1328a2f141a 0x133426483ed05b6 0x16fa4d7cc41098e)) (q (w 0x4fc44189b3847e 0xb7c4d787bb13f3 0xaec1328c410c12 0x26be1f684c9099a) (w 0x1d144398a010c85 0x122425f84f5135e 0x131c26684c91356 0x99418282ed016a)))) (q (q (q (w 0x288436340b5932e 0x239a4b2cc0d12ca 0x2fec55f8a330d1a 0x10144698445009e) (w 0x26344b28c110d1b 0x186c2f8862f0606 0x13cc606848917fa 0x2c304877909e2)) (q (w 0x2a1c5428b69132e 0x2f7a05ac0b5099e 0x17c4547462f81a6 0x26342e489cc91a7) (w 0x2286450879491cf 0x12242df8bd309e1 0x17fc439861b0aee 0x13241f689f890e7))) (q (q (w 0x122427884f5099a 0x26ae11f86ae932f 0x265c30f85770b7e 0x3104280860905be) (w 0xbb443987d30576 0x1aba4cbc265060a 0x77c3d6823105b2 0x265c62d87450eea)) (q (w 0xaec17688730ef6 0x22846208265060a 0x133c0ac40b5816a 0x30444e8868c82b3) (w 0x12241f381e912ca 0x1de42788c0d09e6 0x2da4132800b0c12 0x5642678a85150e)))))) (q (q (q (q (q (w 0x234c4e840b5816a 0xb9409f4159931a 0x274460285c30746 0x2843fd41e98b2e) (w 0x18fa0f4c1e90d1b 0x1e1c132830505da 0x2d42ff861b12be 0x22861a3837690e7)) (q (w 0x21ce05a88731009 0x1c040e089d10ff5 0x3c407c85031846 0x15dc2c585890c02) (w 0x187c30d89c50eda 0x175c3b941c18ec2 0x12fc30f861b0aee 0x2d43c382db0e6e))) (q (q (w 0xc1431487808edb 0x187c2bb8bb10b7e 0x99443987fd0f6e 0x1e7c3ba87370f0e) (w 0x1dce05a87f90eda 0x1e0416884d30491 0x257c1de8779060a 0x1e7c3ba87370ee6)) (q (w 0x1ff43db87f90eda 0x2d43c3826510e6 0x15dc4e8868c8493 0x1a363c3826510e6) (w 0x7a23b6c0b5050a 0x1db430f895f077a 0x21cc3db8609050a 0x140405a878704ca)))) (q (q (q (w 0x409d41e98492 0x2f0c3148165000a 0xc143bc85bf13a2 0x9943fe87b70aee) (w 0xbd466d8b028277 0x10b40bb819b033e 0x4ec30c85d50bb2 0x1d840f4879f0382)) (q (w 0x2d43c3826510e6 0x1a3430f413b8492 0x4ec39b84bf0eea 0xd7430e40b5816a) (w 0x706182813b9786 0x7040f4c2591785 0x123c1f382498d8e 0x1dfc60684f109e6))) (q (q (w 0xfb402c435d8f1a 0x264a0e0c1c10d8e 0x12241ae442d87da 0x7a40e0435d89e2) (w 0x10b43bf84cd0d8e 0x192c2ff835d0992 0x1a363c680b50bc6 0x272c4b085a70f15)) (q (w 0xc145e1823f0472 0x1a3458d81e90f1a 0x131c26684c90d8e 0x192c2ff842d06ba) (w 0x1e343bf80b50bc6 0x26f4372435d8f12 0x182346c16114aa 0x1b941378073037a))))) (q (q (q (q (w 0x1a345bb80ff044e 0xce4080816112ea 0x30442028443088a 0x13c427983e507ce) (w 0x1dfc0058609181a 0x17fc39584bf0f1a 0x18605a85e30c96 0x1db625f80f70771)) (q (w 0x3fc17f8b33130d 0x131c0b0876d0142 0x17fc5e7870b00c2 0xd7439584bf0c96) (w 0x12c21aec0b50bc6 0x6fc5ee44b1981e 0x1e06035880a8ee7 0x237a439c06b1431))) (q (q (w 0xcec42a48d380d6 0x2ff427949978b32 0x26f65428824935f 0x32fa4e6c57b0ced) (w 0x4ea50cc9410472 0x9941f383050d8e 0x13c42798489091e 0x4ee6208add181a)) (q (w 0x202c32f8407088d 0x60457080671443 0x8fc0e681d11396 0xe2444186c10472) (w 0xc1426484cd186e 0x28be13282d105be 0x12ec3df85a716d5 0x16d430e8855096a)))) (q (q (q (w 0xc2c5b289610aee 0x31041328059145e 0x10b42ff813b098e 0xd7405a85e30c96) (w 0x2fc453c8a7c8277 0x15dc02781030d7a 0x187422184451016 0x12242588405153e)) (q (w 0x2c30484f109e6 0x310409d826515ba 0x178c32585ff06ba 0xfb44e64a2f816a) (w 0xd744ac8a2f139b 0xbac2be8ac6945f 0x1ae43528a1914f2 0x133461b869f0d8e))) (q (q (w 0x1db2352c2bb0992 0x2dbc39787971206 0x13d454f86a49433 0x28642588265060a) (w 0x178c32585ff179e 0xd7462084cd016a 0x2c51784c90276 0x4ee1ae89cd0c12)) (q (w 0x706244848f0381 0x70427884c913f1 0xb7c168805907ce 0x1eec4048609060a) (w 0x2d42f1864b0bfe 0x1a961ae813b04ca 0x1ab43d082d90d21 0x20240b082f30eda)))))))) (q (q (q (q (q (q (w 0x8fc15d87390c42 0xc145bb85770b7e 0x17fc5e7871904ca 0x192c1ae86a50e72) (w 0x4ee09d80b50bc6 0x19dc352c3a909e9 0x4ee1ae813b07da 0x110c222804f119d)) (q (w 0x19c63e8bf086bb 0x111c08c811d01aa 0xdd24e6c8731016 0x295c2a881770126) (w 0x18bc08c40938656 0x277221ec3fd087a 0x17040578245848a 0x111c06980630672))) (q (q (w 0xfdc04c8119023a 0xfe41fb893e8c5f 0xfe41fb8a529433 0x132424784f0945f) (w 0x26ce09f89b294a3 0xc1416f82d10d36 0x13cc1328a0d07ce 0x26cc5e14a55981a)) (q (w 0x1e3412449b385be 0x122456e842d14a2 0x92627983e709e2 0x2b741248c4114a9) (w 0x7a2124ca510c12 0xc120f4c42d0d8e 0x1e3436381e91366 0x26ce21686090efe)))) (q (q (q (w 0x14cc59380930f7d 0x9ec0808595176e 0xc3c3cb844712c2 0xf944fc830b061a) (w 0xc1416f82d100b2 0x26cc620826505b6 0x17fc12484c7099a 0x1824528842d0c96)) (q (w 0x4ec28080b50bc6 0x24c030870a8127 0xba030c4f307e6 0x87c10e806b190e) (w 0x1adc3488653063e 0x8fc08182f30d5a 0x110c2bb804f0b7e 0xaec202861d088a))) (q (q (w 0x99462083051822 0x192c31085ff00c2 0x303456e848907ce 0x2c30484f109e6) (w 0x4ec28080b50bc6 0x404457402f8126 0x32b449f80990c5e 0x24e425f8749087a)) (q (w 0x2f3c3858161098e 0x10e44b6872b0bfe 0x18601780930276 0x28340fb86b105e5) (w 0x87e1f682bb13f2 0x2ddc080858b0a59 0x1cbc3878903088e 0x87c1858753061a))))) (q (q (q (q (w 0xc142ff8059179e 0x1841328c410c96 0x131c26784cd0992 0x178c3048093005e) (w 0xbe09d8501016a 0x1862f0828f17bd 0x13cc278848f1419 0x4ee2cb8c048127)) (q (w 0x235a10fc3f71759 0xea425842498bb6 0x35c32f428f8b7a 0x123c540430d81c6) (w 0x13c46068449077e 0xfbc4c9431f89e6 0x1994037831f186e 0x8c06a890d0ca6))) (q (q (w 0xa3e14784f4863f 0xfbe0d4852f1779 0x10f62af832b06e9 0xa1e2da828714dd) (w 0x14ca0f8c55f03e1 0x193a223c5cd0876 0x474203852f81c6 0xcf456e84450232)) (q (w 0xe4429a462f8892 0x173c13982e507de 0x193c012828b0b96 0x9ce06f848f023e) (w 0x46420280e31501 0x30342788add088a 0x47422483e90096 0x3042172c4f30c5e)))) (q (q (q (w 0x173420282db14ea 0x101416d8c1087d3 0x6dc03845cb8886 0x272c14385d280e3) (w 0x1c4374428789f2 0x1ce438c816101fe 0x1c62ff84ff12de 0x1ec38489750e09)) (q (w 0x1c421e807500fa 0x304423783ef050e 0xce421f82ff04e6 0xbc0e3800b0c12) (w 0x17fc5e7848907ca 0x40c082810107ce 0xf9c6068add0b96 0x13cc2788bcf0c5e))) (q (q (w 0x1824005802f038e 0x10fc1f740718bfe 0x15ac299853505fe 0x404038856d0ad2) (w 0xbc0e38bcf0c5e 0x19b2038c5ff0142 0x8c025831f080e 0x47408c84450892)) (q (w 0x1a3c66f427395ba 0x70404985b904b2 0x70627983e709e2 0x13a45128ac1174d) (w 0x30440b08469130e 0x2b743d081c10e5a 0x13c424483e5181a 0x1f427983e70e9a)))))) (q (q (q (w 0x4042ff8bcf0e1a 0x1e9413982ff020a 0x706304800b038e 0x173420282c5196d) (w 0x70421e83390886 0xf9c386807d04e6 0x17fc03887a5179e 0xbc0e3800b0c12)) (q (w 0xf946068add0142 0x614351407189e6 0x24437d41c191be 0x170443780ff027a) (w 0x25d403e816117e6 0x26343bd87450e4a 0x192c16d8c1108de 0x4041f4882f07e6))) (q (q (w 0x178c005860905ca 0x303456e802f038e 0x13c424484f307ca 0xc0c0ac4287937a) (w 0xa1c3d68b2d0c96 0x13c424485e300e2 0x4f40488c9c80e3 0x1dac4ba8ac101fe)) (q (w 0x2fcc08083390b82 0x10140b084450886 0xb6c03e8c110e76 0x17fc1f383f30e36) (w 0x2b74017800b0c12 0x122427983e5181a 0x1e8c3b4881309e2 0x9ec0a100e2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14563614787),(5,16979255381),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,9335011860384760733783),(27,1026920227353051177),(38,140203236384913),(44,1139548151188422704),(48,619039238984782305316635582629),(56,626462041819669756824219533399),(59,8560068465856640852101),(63,636377653311096785368995504210),(67,59243748473242993550229637),(70,4422080338314117699579800034803847),(71,1139537711398051893),(73,15053020599040118112285),(78,113260906021007),(79,990909030104408212),(80,139103724535895),(81,74961075454361527884324984),(82,9335047913926496256052),(84,7674566190327542120583),(90,1153060607123325015),(103,140204511453359),(110,1823994134915096582),(116,92915846799445),(127,8117526747124300128389),(144,8120885333),(148,8523224517305122979973),(149,9187550532977523703905),(151,7969952820925654245509),(152,9408654724793481052317),(157,69825901322327),(158,631425892452758255354013007959),(159,307042076661112988414421516332),(164,932333093527847048),(166,1148554809681158351),(167,1004423673719980172),(168,7674638251220450508936),(169,67405289009711401925705864),(171,999887088206897294),(178,122407207615716515551354886),(179,127008962699433),(180,8560226112736332939399),(181,120960709206164),(182,1139528917520195732),(188,314468810091766577252182335508),(195,10773132750418941878276),(196,88255274419400942389723140),(197,10773348927599370608644),(208,810742502202318980),(209,1026915284316102788),(210,1026919682362613892),(211,1026919682631049348),(215,1324083581899038726),(216,1324114368627269641),(221,1044962122310951047),(224,55531914305541),(226,1035923583082487942),(228,47834460618805),(234,756690505009790997),(236,761166616981053492),(237,101167217877161),(239,9445872502353861918882),(242,68727664918605),(243,815249400431542409),(244,32040113293504824629141533),(245,68726725238869),(248,9335083926778918805640),(252,125906229469332),(253,9335097462319832473769),(255,11342766187),(256,311998371138700355953962106924),(260,2576175541549732120287690179051586),(263,32946955232168386186657838),(264,572025879065829417),(265,102266259734690),(269,105015508541602),(271,8560329700476303057032),(276,98967322140813),(282,69827176046639),(285,10847149439983603220486),(286,136903694680233),(288,9298203974172413362340),(289,62870489056614781230874760),(290,8191286722713437462673),(292,1139538264443216077),(305,1134986279256465449),(313,2515281263461055138587703215718422),(315,572025878461669447),(316,136349576364152),(318,828761848916811924),(320,51683154124822),(327,20605265262195205814174196290206318620),(334,1139537711398379607),(353,9371990951566763212966),(356,124258908332187),(357,12950091770787864870978),(358,9224389968032534347963),(378,12819202210),(380,69823657410009289765077124),(387,80273342496835),(388,32040223973969267557703684),(390,1842008535035191302),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(397,32038969428721473016610820),(400,1459212463857246212),(401,1459221259950268420),(408,1031444175731146949),(411,130298906689572),(415,1468220762757849094),(416,1468229558850871302),(425,810733704968315012),(427,1035945575865442438),(428,69825095983126),(430,262474119405294048980687765580),(450,981901280825409620),(451,572017632728301606),(452,15053020595190753755202),(454,923326993851793540),(456,33551491928950896100589612),(457,932334193106534532),(459,986377388634980484),(460,572024229798355023),(461,119860593524899),(467,1459226208289464324),(469,69827176529967),(470,7969952822025636069509),(476,77078356079875578978869396),(483,8523218991),(484,38387453479846891496267846),(486,3318039),(487,1153060609606803553),(488,9187523510828929777860),(489,70126184012817578937352326),(522,981902380739747986),(534,6510190621),(542,8449568166842102784136),(547,495452590235639891),(551,139654017433777),(552,138554371711148),(563,124807321944214),(565,8818579617206003564698),(566,4685932415216370860085),(568,52232909922324),(574,139102919516317),(575,136904768659640),(577,76774685648313290471948430),(578,140204510666847),(585,515039277629059442638784151688),(595,85770296336469),(597,2150173130585465956269840052797468),(599,77075810217501135434203298),(600,2515281262251981731506388558430236),(620,98962489647125),(621,311992929939422362203222278210),(629,81919790981202),(637,224307217989731),(639,15436906723),(641,9445872497402972569762),(643,3726688205987186515988),(644,1148555358362910831),(650,8191340761509778399382),(655,1139527816062607517),(662,67101729398244386383511697),(663,163424104928614201508866629638),(664,6789212564924643917876),(669,12148088980),(671,574461608994011161171470721160),(672,972895731307806868),(690,9408974521053384261822),(695,1819524075560099884),(696,314468810091802611547632033836),(697,572017632728367166),(698,85768350113813),(704,68726725271643),(705,68726255394893),(706,32038674262801896630968326),(707,13429788191944442740780),(712,5132068671379934140414901068513437),(713,138554371571884),(722,13503584176538181550126),(727,139654017630382),(728,131407076245678),(729,139654017433774),(736,8117351107838344331409),(756,3911169139928226652169),(757,140754200232117),(765,9445881522747927412910),(766,626472924070994128540091711656),(779,9408843893572164190248),(785,1040432680335081607),(794,122058341245070),(798,9445881521098660233422),(799,1153061709319626942),(807,19948751844240868136501252),(808,101167217917973),(809,1769950938648330244),(810,999917878962200726),(811,314470321581096005162735452204),(812,1751958533056086060),(813,1823994134176776196),(814,140754468831411),(815,1842008532686258180),(816,7748447747163028619411),(817,32038674249289998237229062),(819,3318025),(820,3350793),(821,69823804758733514997424190),(822,207993875794555023565875363844),(823,3350805),(825,3173137230899041058820),(826,959375034605666356),(827,7248412713),(828,69826236514351),(830,3219749),(831,3252517),(832,136904701190294),(833,1319609671501783044),(834,3350821),(836,3252519),(837,1044949476047913029),(838,62870636630565721706995752),(839,3350823),(840,1769972931565568044),(841,1787960941393371154),(842,8560320698775009263749),(843,16711590036),(844,1819512527466643500),(845,1842030525603495980),(846,47834460635158),(847,14352044320389790793794),(848,14499618272979467206722),(850,59929893929037),(852,56630217932847),(853,3350845),(855,4649056922773817245740),(857,68725584339012),(858,1135033011521355909),(860,3252549),(861,3318085),(864,3252551),(865,3318087),(867,14942340130748496445506),(868,8486529193588755890272),(869,127005539819670),(870,623991905946860888497117528197),(871,3318097),(872,3318109),(875,11275468849),(876,29139474219027),(877,222109872504885),(878,80273342496875),(880,1116971880478482468),(882,756685010740740136),(883,7382769681),(884,1026900988382969956),(886,3285357),(887,1643868844672458756),(889,136349911851128),(890,954843394345042004),(892,1134987379439861884),(893,1143994578694602878),(894,963850593599782998),(895,1035908187637710950),(896,80273342496864),(897,810728206269186100),(899,136901949825159),(900,657604719426961424),(904,1040435979876663446),(911,9408974522153567109310),(915,1121518367436087446),(920,4612176960270029594628),(927,15053106172381042032706),(931,125908847091925),(933,15053034108739421585474),(935,140204713124045),(936,54429382639636),(938,486444288650321940),(939,1144041314314608809),(941,9150242661430939549736),(943,972895730300788883),(945,123314344747336099095494722),(947,463926291520200745),(949,76473782494107422701142173),(950,77078356079871732097482909),(952,1031448572636463213),(953,1148545463832068271),(954,1153060607123431581),(956,8523210793),(960,15089828501748629823497),(967,2231327530823467925401694684643334),(972,16912711733),(979,138549739823144),(984,1117012568181407864),(986,139105000063069),(988,1031448570488528965),(990,138001058799764),(992,9408668237791386419350),(993,20605184107795874617124120365495451668),(994,1062975419496824969),(995,2048766033420227578026672261546020),(996,1035926878865449012),(998,1116972980930379896),(1000,507921),(1002,117110136447109),(1008,91816603738182),(1016,67627347927078),(1023,69825901346854),(1029,1842020080779714564),(1034,544757696257672146404020109396),(1039,12080873597),(1041,68725986926609),(1043,43984693362735),(1047,463924093772251215),(1048,76473782579684614331105333),(1049,828761848849604741),(1050,104465954152598),(1051,69827377741871),(1052,2515291170608368254910175734267948),(1053,1139531116745236676),(1054,8523332619641111781512),(1055,1148536666665402575),(1056,68725987065933),(1057,1220630),(1058,1071984270166614182),(1059,69827176489022),(1060,56631426015279),(1061,9187509991782569017477),(1062,815239504021577868),(1063,972894631594459269),(1064,118211795656837),(1065,119858781192347),(1066,60480052568134),(1067,977380083239649332),(1068,262470492037476332793191866414),(1069,140754603188444),(1070,1148557009912398040),(1071,7969560961573349802080),(1072,140200081932438),(1073,140200082030742),(1074,1044962122311188649),(1075,631424381553846272381607452792),(1076,1044962122311327910),(1077,1040450275608510614),(1078,572017632124526614),(1079,9445872497403173912738),(1080,1139529467276443853),(1081,2751700997),(1082,140204713124060),(1083,122060287959175),(1084,140202229817479),(1085,945842243478126739),(1086,990910679573176468),(1087,139104999932013),(1088,9335025395928627847325),(1089,262470492037476332793191841836),(1090,7969885260327395508244),(1091,101167217746067),(1092,117110337872019),(1093,139654017458350),(1094,9335025395928627650708),(1095,138552692867125),(1096,118761685926023),(1097,1071984270166769833),(1098,855785096015585430),(1099,140200551743650),(1100,8117526766917120196756),(1101,1148557009912398008),(1102,972895730301034646),(1103,1044936279962443912),(1104,8560262141533351903367),(1105,47834460618772),(1106,116010826121366),(1107,9335052421375286984858),(1108,1153061709118554327),(1109,46733808001044),(1110,1040432680804884615),(1112,572008835561537558),(1113,12349366422),(1114,12349513876),(1115,972894631258988692),(1116,9482765988852080984242),(1117,1044961022799683748),(1118,136904768684213),(1119,136904768659637),(1120,1153061709319880926),(1121,8523427187534893187208),(1122,69825901346907),(1123,9298203974172413624516),(1124,76171071437359852419358856),(1125,222108462858293),(1126,76170886956420413016080517),(1127,32040297760945562395926534),(1128,116011228922022),(1129,3557105669),(1130,118209647976595),(1131,1139538264443338957),(1132,74961370777932934717407352),(1133,77380587534779236272545940),(1134,563005485268770884),(1136,137454121795771),(1137,71335183677961888196108370),(1138,454892702644117542),(1139,828732157337518167),(1140,101167217746053),(1141,990909026748571795),(1142,69827377856604),(1143,1139534965237235890),(1144,139648446742653),(1145,116558702215221),(1146,572025878663061589),(1147,140754200363221),(1148,2751643665),(1149,507945),(1150,1148555905367113890),(1151,454892702778163205),(1152,7674638247921714298889),(1154,120411020517526),(1155,6510329873),(1156,68727664844892),(1157,98966516178965),(1158,1787965337157812228),(1159,563003285440184340),(1160,1148554259388268664),(1161,138548935098421),(1162,1144051206965936180),(1163,1237012),(1164,8191286718314249896081),(1165,1148540514352070752),(1166,12349513892),(1167,56627600588807),(1168,16912220213),(1169,631419546256495266526410383522),(1170,125906430894253),(1171,69827243597894),(1172,5838807047),(1173,98967321813032),(1174,1783483730447679532),(1175,563009333223923732),(1176,68726725247027),(1177,56631425687559),(1178,14610298737421724516418),(1179,572009384847597616),(1180,1139532766214004893),(1181,1148538865957093533),(1182,1148538865957134493),(1183,981897982156013608),(1184,55528894308390),(1185,382843355278901268),(1186,16711590021),(1187,46732801359908),(1188,16711590052),(1189,1126004372998078621),(1190,136901949825174),(1191,9335097462319832473764),(1192,69825297104947),(1193,1126017018657079459),(1194,8560329672983143260247),(1195,139648446742581),(1196,6510329935),(1197,53332622876701),(1198,436895898602676244),(1199,1139532216055480416),(1200,140204511707358),(1201,140204511707231),(1202,314468810091798109047516110877),(1203,1148555359906652350),(1204,14966071388),(1205,117658214178902),(1206,9371909852130196578344),(1207,137454121820307),(1208,1139532216054579228),(1209,14295474323),(1210,117108525678739),(1211,2751758353),(1212,140754200363189),(1213,139654889193525),(1214,1044961022799618212),(1215,15905701936),(1216,65894242622850078675615876),(1217,60480052420678),(1218,88859811093664354722414601),(1219,77078245408419437501218966),(1220,56631627628591),(1221,7674638264415596716168),(1222,69827176489054),(1223,1121523316177813670),(1224,8117346603139205333137),(1226,118761685827731),(1227,56631627538511),(1228,136904567357624),(1229,626467786025539740936940306589),(1230,139654017376430),(1231,314473646016437503046470615084),(1232,1071984270167023791),(1233,136904701567160),(1234,69825901404198),(1235,89620667342869),(1236,69827377872990),(1237,4649079464411789738028),(1238,1071953480082833553),(1239,572010485298946127),(1240,66498779337617297264885796),(1242,1035944471051493460),(1243,1044962122310688903),(1244,463924093772226582),(1245,1143997328278978686),(1246,17046528094),(1247,8449437547608159715461),(1248,1153061709118161007),(1249,131403989008559),(1250,140754468757724),(1251,77077581330112742876848290),(1252,76473819184912146277613718),(1253,60480052568102),(1254,123615875158402713403072541),(1255,101167217918085),(1256,69826236964912),(1257,1148555358832672879),(1258,9408668239440653861014),(1259,8117310574342186369157),(1260,56631627399206),(1261,97318457376933),(1262,1071978770998018193),(1263,37782953658532082238308398),(1264,116558702747783),(1265,1126026365982359730),(1266,972895730905170070),(1267,1747442840008957956),(1268,77077581330115491655917730),(1269,16711876777),(1270,990910129817165981),(1271,563009333827960868),(1272,32039670540121858879045636),(1273,6510313549),(1274,7248404528),(1275,130307430383781),(1277,2150190453584585897409895756611588),(1278,7382368301),(1279,16039903280),(1280,16040960048),(1281,12148048020),(1282,91812442480676),(1283,91820294275113),(1284,507951),(1285,1040453574143393942),(1286,15053020599039849799746),(1287,64079746868077093224218708),(1288,1010197459510404199903207759938),(1289,140754468577477),(1290,60479918178381),(1291,1130522268155822230),(1292,981899629007347752),(1293,7449477167),(1294,123315119551121790901854274),(1295,53332421550148),(1296,15089828503949330661380),(1297,69825498669141),(1298,981897982156111924),(1299,7674777876553801015436),(1300,1153061709319692478),(1301,10469769269),(1302,1117015317564457080),(1303,1144034166146474110),(1304,4501460462632102674469),(1305,37480611379034499618013212),(1306,6510256205),(1307,53332421566549),(1308,127008492937429),(1309,7969930302377627287687),(1310,5839044627),(1311,122060287959250),(1312,1026940575633997924),(1313,136904567357609),(1314,17114521813),(1315,887308094182588581),(1316,122060220833942),(1317,8523669571),(1318,69825901404230),(1319,6510313551),(1320,53332421566493),(1321,1144034165945630846),(1323,127008962683044),(1324,876624),(1325,14831853662),(1326,9371914346387263750270),(1327,9408965503957450621078),(1328,16913301571),(1329,68725986992208),(1330,7181475876),(1331,127008962560169),(1333,56631627227183),(1334,5704589317),(1335,59380540940324),(1336,262473817100029646078455365636),(1337,15089756444153316786180),(1338,56631426293839),(1339,1837514832556367876),(1340,1459212464192790532),(1341,1135029716073300092),(1342,59380540940356),(1343,55531578957860),(1345,1148557008368713906),(1346,8523702366),(1347,8523595835),(1348,127008962322567),(1349,1071984270166999255),(1350,56631627014151),(1352,69827176439887),(1353,207993875794555024665588318212),(1354,108312969494662),(1355,50583239319571),(1356,378344154771554310),(1357,127005942497415),(1358,9408974522153566978238),(1359,55528558764037),(1360,127008023158934),(1362,118210252128422),(1363,972895730300346391),(1364,90716957876292),(1365,6308945939),(1366,7181475908),(1367,69826370846779),(1368,104465551245351),(1369,8043748802220791185540),(1370,1819524075560017961),(1371,117110136406173),(1372,981902380337037398),(1373,1148548762098712766),(1374,50583642480708),(1376,5132014196879237738068114572288145),(1377,4685950412570168205333),(1378,1121521663688933544),(1380,90716957876322),(1381,122408425186410819356295234),(1382,119688342092277903713206338),(1383,1004420928631717972),(1384,1121517267924459668),(1385,140202162454706),(1386,140204713124076),(1387,140202162454709),(1389,9408965499558397796542),(1390,6308945987),(1391,68725987065941),(1392,12027736546106338050089),(1393,68725987065885),(1394,12349513891),(1395,11073298449),(1396,959366236432547868),(1397,1139529467276009619),(1398,7859209291242790887558),(1399,1044953874564259973),(1400,68726725247067),(1401,972895731106570438),(1402,118761685926095),(1403,626461136084909589234153734276),(1404,1044953874766020741),(1405,70126110225840185393381574),(1406,1026922432013565992),(1407,138001461330070),(1408,7969952822025031950483),(1410,972890232742617221),(1411,131398552559654),(1412,2576128492272047038839695990079494),(1413,1148538315999994054),(1414,959367887847833757),(1415,9408979025202096021672),(1416,14026547292),(1417,14227832899),(1418,1468220762757849127),(1419,16040902799),(1420,55531511914501),(1421,9335047913926496157736),(1422,69827377815646),(1423,1035950524204638342),(1424,68726859538480),(1425,127008090284179),(1426,9335047913923944972316),(1428,59380137852945),(1429,6510313489),(1430,69825901346878),(1431,118761685311583),(1432,1121526065091354820),(1433,92369111253032),(1434,972895731307823254),(1435,6678478045741919027240),(1436,7859128219301800099880),(1437,314468808947892792199745683460),(1438,8486358059002610696360),(1439,1067408640581115924),(1440,1121527164602982497),(1441,1148545463832322223),(1442,136904768676024),(1443,136904567349432),(1444,972895731307823239),(1445,62568921720526574835605640),(1446,69827377872958),(1447,15503335559),(1448,119860459266183),(1449,5704802357),(1450,1126026915805282482),(1451,990910679573217413),(1452,8117540287062857785477),(1453,3557007382),(1454,53332018757661),(1455,70126147164368727669645445),(1456,990910679572783237),(1459,1148545463832297679),(1460,69825498636355),(1462,1031443076219551892),(1463,55529833930793),(1464,70126147096801536703266948),(1465,66498779337645340180627590),(1466,8560329700476840345736),(1467,1139548160517644445),(1468,972895731106570390),(1469,1148538315932745878),(1470,1148557009912316094),(1471,140754200355032),(1472,972894631594926228),(1473,140754200338648),(1474,1153058409308528856),(1475,1121518367436087431),(1476,136903627808903),(1477,262472608100405034158728986628),(1478,563017580165218372),(1479,139102651064525),(1480,118761685901447),(1481,9335169515514951745656),(1482,1139548158973681773),(1483,2751627281),(1484,990910679572709523),(1485,8523413694878959665321),(1486,1031443076219043987),(1487,127008962322565),(1488,1071984270166909094),(1489,74961259836229473207877752),(1490,7382630441),(1492,8560320693277451485382),(1493,1062977070777794597),(1495,8228220748206714683528),(1496,8523710511),(1497,999919528296767638),(1498,8560329682881567031432),(1499,140199679279254),(1500,7248551953),(1501,7674633757517233135752),(1503,122060220809414),(1504,140200082030758),(1505,222108462727197),(1506,32040297616812779986280454),(1507,118211594469471),(1508,9335097462319832539309),(1509,125908511531156),(1510,1044961021927252132),(1511,139104998924305),(1512,1071984270167023831),(1514,77077802650529023699435670),(1515,122604070322279),(1516,572025879535558743),(1517,563003285574426644),(1519,1031445275242807444),(1521,8744801644812892143752),(1522,8560320698774741164228),(1523,136904768684201),(1524,15906668685),(1526,17181909161),(1527,1130524467044843668),(1529,7674633757517434462344),(1530,69825498677335),(1531,1148557009912447198),(1532,105181121517887267174752284),(1535,722987208006830026910370938884),(1536,307042378892567893171361120322),(1537,999917878961578119),(1538,69826371084375),(1540,2576128491667288936085707345477676),(1541,1022438075987951764),(1542,6510329933),(1545,130857387729111),(1546,262463237744553761983627837444),(1547,19948973304261589440970756),(1548,69822255232231323395088406),(1549,1121527164602867925),(1550,8412679160296561352741),(1552,16711868585),(1553,119860593524832),(1554,262474421489161483201370275844),(1555,122060287959187),(1556,454892702778335252),(1557,8560118009301034123397),(1558,116558701961237),(1559,129757741392005),(1560,1144053410352267484),(1561,69827176529999),(1562,12148088996),(1563,119687567288493311217205314),(1564,9187334327205899813014),(1565,9408965508355497230498),(1566,1071983720075411625),(1567,454917444138770437),(1568,876585),(1569,6375989296),(1570,626465972304764445159476068508),(1571,69827377815614),(1572,137454121795765),(1573,572025879065829424),(1574,46732801130504),(1575,9187518997329200554078),(1576,463926292795170823),(1577,8523726907),(1580,37936372719621),(1582,71335183677961894102401192),(1583,1044962122311188615),(1584,14831853648),(1585,224857241853998),(1586,77078245372382394145046678),(1587,7342691439533838475398),(1589,97927603561242183510564868),(1590,262472608211103519599787155502),(1591,6778798125),(1592,2150190453584401461496005454520324),(1593,122060287959238),(1594,309517049676330112222436474926),(1595,97318457409577),(1597,4630675461),(1598,123616465476733269268643844),(1600,15089616805076205092868),(1602,37480722248671019093557314),(1603,26391030702085),(1604,8560329707623531487365),(1605,7181320242),(1606,9445872446271386296414),(1607,9335115471763895337054),(1608,2751758344),(1609,7248404551),(1610,314468808837257363755238744070),(1611,9297974255951700541564),(1612,3689772200941343547412),(1613,3689691126247949647876),(1615,12752191651),(1616,53332488593477),(1617,6375989289),(1618,64381941429492603098791988),(1619,626467786025566774630070681732),(1620,104465954054279),(1621,463897153052680228),(1622,1139536613564719249),(1623,1135026966690889852),(1625,549702807839382182799021940878),(1626,1040435979876712617),(1627,10847149439983603220503),(1628,59243416400319521383055493),(1629,136904701550776),(1630,7342632901535245418628),(1631,222108462784558),(1632,1135006070466060309),(1633,92369446740008),(1634,6494042131851214160008),(1635,56631627382820),(1636,8818579617206003564694),(1637,1139548160047939789),(1638,10134134837),(1639,262470492037476332793191899182),(1640,1062975419295539364),(1641,68726255288356),(1642,783720904035377307),(1644,15369412777),(1645,10134519904),(1646,1842018981268070406),(1648,138548599619708),(1649,2535563671855448907461402672087084),(1650,1121523313157079124),(1651,9371986446864805601430),(1652,17249009791),(1653,9335174024610190196823),(1654,140754200355029),(1655,136349911810101),(1656,1153060609606721693),(1657,5704687638),(1660,140204511576175),(1661,131407076245551),(1663,238717171281338376),(1664,9445872446271386296407),(1668,1076464776895651990),(1670,8560221604188903317640),(1671,168797668231353643618488548762674710757380),(1672,75564874290398735776366749),(1673,990878239818940556),(1675,1044961022799421573),(1677,1044962122512343215),(1680,1026919682362613909),(1681,140754603188431),(1683,126454307012661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752164 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8c09e846d1035 0x1c60508add00e2 0x202c0128751196d 0x4f608c811f0882) (w 0xe24258868901be 0x56626484cd186e 0x133427a828f085a 0x1a3c09e42878992)) (q (w 0x38c06b8c7c827b 0x2834143413d827a 0x4f6223813d0992 0x4f42ca85ff12c5) (w 0x2c01781c700e2 0x1b1c65f42878c12 0x14bc08c42c587da 0x110419e8275023a))) (q (q (w 0x15ac22385331916 0x17fc5e782870ad2 0xa1e038802f038e 0x266c39281b31359) (w 0x204412982690abe 0xea43a28a7d0b8a 0x12240ac849f074a 0x4f42ca877b09ea)) (q (w 0x2c0e388250c12 0x4f42cd82c5099e 0x2c3048287104a 0x1334267802f038e) (w 0x274a09ec0710992 0x1f4c17f85330bfe 0x170a0acc30b061e 0x1324266828f03d2)))) (q (q (q (w 0x161c27c8848850f 0xc142df8bc305be 0x1a7c37586c703d2 0x2bc3b58ac083d3) (w 0xb1625f816117e6 0xfb403e81e90e5a 0x2f3c386828707ca 0x17fc3228595162e)) (q (w 0x1eb43d2874d05fe 0x2c3048159027a 0x133c26380a1005e 0x4f603884c9099a) (w 0x1cea0acc2db051d 0xf9403e82db058a 0x2c5c5e7871b02b2 0xbfc2ff86450b2a))) (q (q (w 0x1e8c3df87691036 0x1334264813d1026 0x28403884c7099e 0x1c6017800b0c12) (w 0xabc45981db13a9 0x2c30482730202 0xbc0388285038e 0xabc13d84ae827b)) (q (w 0xbc09e876f03fe 0x2724618413d80e2 0xabc48e8ae5031a 0x122408081598bc6) (w 0x4f44de84f104e6 0xbc0e3800b0c12 0x226209ec071050a 0x29bc28581770632))))) (q (q (q (q (w 0x76e27c861d0aee 0x1f020f4c55f1175 0x2b94069818d122e 0xabc13d853b123a) (w 0x26ea139c02f00e2 0xbd465442878212 0x294c078818d0726 0x12d425d853b123a)) (q (w 0xabc3ea828702b2 0x4f426782730ef6 0x1442017c071005e 0xab2038c025004e) (w 0x4f62ee846703ae 0x56652b81950141 0x37432d81030231 0x5dc2eb89b084e7))) (q (q (w 0x76e27c8a0303b6 0xfd2147c80b0d79 0x15bc36982c58fa2 0x15f42bd86c70d42) (w 0x1e1a172c5bf0b86 0x21fc364430f805e 0x4641478a78863f 0x34c2bb8a7d0cee)) (q (w 0x2c18f81db0c3a 0x192c2ff8265153e 0xbc18787b70ff2 0x1a620edc0b50bc6) (w 0xb4416f884904e6 0x76c25f8737060a 0x13e46288265153e 0xbc3fe87b70ff2)))) (q (q (q (w 0x102c49d41db861e 0x1dac067891a84e7 0x30ec147c5ff0ec2 0x16242c585bf0b2a) (w 0xb6c39b861d0aee 0x17fc132802f0ec2 0x131c48f8164863f 0x19fc61d818b02cb)) (q (w 0x16542cd8bc3125a 0x18742bb858b0b7e 0x1edc43982d105be 0x99428087610ffa) (w 0xf940b443a58bfe 0x74c33b8c2300c6 0x1624206840b062a 0x5dc0cf851b0aee))) (q (q (w 0x3dc55b861d17be 0xc7c3cf83a50e6e 0x178c132864b0bfe 0xcac01780b50ec2) (w 0x10144e686f082d3 0x16fc1d1813f0b0e 0xc7e13282df174a 0x19fc0c581650c89)) (q (w 0x16542cd8bc3125a 0xb4416f82ed063e 0x192c16d8873060a 0x184c39b83bd04ca) (w 0x14040b484bf12be 0x1edc3fe80b503b6 0xc3c01785e30c12 0xdec02b837082cb)))))) (q (q (q (q (q (w 0x76e08782ac82d3 0x59601781650ff5 0x174c34382750ca5 0xc3e4248627035e) (w 0x83c18fc25f13a1 0x272c602833d0cc6 0xbbc2cb8a4d132e 0x3c413e43a585e2)) (q (w 0x32a466d8701112a 0x305213ec2af0faa 0x168c16c8a8d0206 0xea63188a871162) (w 0x25441d480e311fd 0x1d8410d827c8753 0x9f654283a88437 0x272c42a833d182d))) (q (q (w 0x41419e84488753 0xfbe67c83a887d3 0x1ff43db8aab0635 0xfbe3db83ee8637) (w 0x174c15f84750401 0x9d406b80bf05b2 0x131c1f784070206 0x13e40e386090636)) (q (w 0x70440285ff0ffa 0x12141d440bf89f2 0x2fc002800107d2 0x20142ff87b7038e) (w 0x166c5ca85be817f 0xb6c39b80bf04b2 0x2fe01788050bfe 0x2fc100c21b0f3d)))) (q (q (q (w 0x1fe205fc165005e 0x2fe05f82bf805e 0xcf40c2843b061d 0x29344e58a65150a) (w 0x61627c8597074a 0xb641728a6b0cc5 0x272c557833d0ada 0x134c2cb8a4d108e)) (q (w 0xbc0c2827d09aa 0x1b720c2ca4b038e 0x1f541558ca90212 0xe943d281ff055e) (w 0x7fe52581c705da 0x15b41728a6b0b09 0x30144e58aaf067a 0x165c4cb8a4d108e))) (q (q (w 0x71c017818503fe 0x2fc0b282bf1496 0x14a466d813c817f 0x4f62af8c2f0a42) (w 0x162414789391845 0xbfc3b5813d019e 0x12fc3b085ff0656 0x61601782db0e6e)) (q (w 0xf9438b807d1775 0x165c4e885bd04d2 0x266c17d813d0aee 0x614402832b0abe) (w 0x1d8416d8737097e 0x4f60178201005e 0x7dc12c88391761 0x59409e80be830b))))) (q (q (q (q (w 0x2f0a05fc02f0ff6 0x46406e83050472 0x1cdc0b0876c81bb 0x6a4156810101ba) (w 0x74c0e6871700ce 0x9943fe87b712ee 0x37617f827b0f0e 0x336c38081c3176d)) (q (w 0x5dc50180f101f2 0x2014050827b01ba 0x2d206ec02f017e 0x37606e85e319d2) (w 0x37209ec0a1017d 0x37609e802f0436 0x5962ed85590375 0x76a0ddc3b50c39))) (q (q (w 0x1de449641db8386 0x308c1a68d0c83ef 0x10342058315136e 0x18444bb871700c2) (w 0xbc05a87870c2a 0x235c0ac817702de 0x13f42a8832b0a42 0x2fc52b813d033e)) (q (w 0xf6c2d8402f81ba 0x1174125854300c3 0x190432185d715fe 0xd242ac8548816b) (w 0x31040b3878c817f 0x3763f788131012 0x1c741a4807d1079 0x1ff452c83e507e6)))) (q (q (q (w 0x31043c68aad0632 0x37640980dd0fde 0x28e460d863719d9 0x56607c89be827b) (w 0x2b543a7851b13ed 0x6ba0ffc9791292 0xcfc362868f1882 0xe0c299853500a2)) (q (w 0x3742b5856903fa 0x6be2ae899a81bb 0x15120fec4c718e5 0x5d42f042018aaa) (w 0x17c156421b82e6 0x1e6c005879c84fb 0xbc00586f4851f 0xb9657c8314857f))) (q (q (w 0xc3e55c800b0709 0xc6e29285db08a9 0x3342139c4b704e5 0x11e4559433d8656) (w 0x15121c1c75f1492 0xc421d2c5a7069e 0x4621d4c115021a 0x29c2011c11d0046)) (q (w 0x2c6408c811f008e 0x18742ff864a87df 0xd40f7443b8c3e 0x73201ac1970a4a) (w 0x12341c4443f843a 0x2a442678bf5181a 0x1a4435682f30be6 0x9c4f842f38d36))))))) (q (q (q (q (q (q (w 0x47c210841d008e 0x12c29b44478232 0x119e546811d0092 0x11b6189831508a9) (w 0x11be34d86f10b0d 0x149223ac3ed1429 0x155c5da44858a9e 0xbc3ec449f8566)) (q (w 0x5d42a444af8016 0x1d741a4852f82e2 0x138c26e8a248a87 0x1e74017828e8abb) (w 0xcfc360892c8ad3 0x29bc4e88c93042e 0x15ae32385fa842f 0x15b62ff84090435))) (q (q (w 0xe6a165c2cb09ad 0x1624293458589ca 0x172e0ba816f064e 0x5741ee83e117a9) (w 0x1846201841c87bb 0x25f22c2c4df0b09 0x148c2c9817502de 0x5c40b98aa48c27)) (q (w 0x814309462f85da 0x1152309c17502de 0x117c5c783430b0a 0x4415f86fd0812) (w 0x30c22c2c0170036 0x16141cd84b50c02 0xafc37e8b8f0ada 0x5c00d80110f9a)))) (q (q (q (w 0x13d41e084468adb 0x269c24d842d12b6 0x1bf43b7847d003e 0x5c00d8011057e) (w 0x1dbc3a98b08803f 0x85c53a820e8b0b 0x17e42fb876f0ea6 0x14cc0288b2d1092)) (q (w 0x1ffc2cb862b0b8e 0x24d466e895c842f 0xef419f86c10d8a 0x85c3b285cb0736) (w 0x17242fb853300a2 0x1d4c31587ff0b8e 0x6c00b82bf0ede 0x85e00f85970022))) (q (q (w 0x1c241f98a351801 0x172c1cd834313ba 0x5c008801b0eca 0x16122fcc6090ea6) (w 0x293423a89cb00a2 0x131c26584d10bf2 0x16bc2cb801f042e 0xafc37e820b0ef6)) (q (w 0x14ac00b801b0022 0x1a8466e8470803f 0xf1419f86bf0d8a 0x215423a89cb00a2) (w 0x1d3210bc76f0ea6 0x34c07385858532 0x30022d7c16f02e6 0x107423884ed092e))))) (q (q (q (q (w 0x103c1cd83bd0b5e 0x1d942e5821b07fa 0x1bf43048753042e 0x85e00b801b0022) (w 0x125c1de8c7b0611 0x103c20e841f0736 0x14042e5821b07fa 0x4415f86fd0ede)) (q (w 0x7c2ff80170036 0x14d458a85328737 0x1d942d7839a8b97 0x24d436085cb09f2) (w 0xf9c51a876f0ea6 0x7c2ff821709e6 0x4400d8017057e 0x17fc10b84f10916))) (q (q (w 0x6c00882bf003e 0x140401b4217802e 0x107c013830900de 0x17fc10d83fd179e) (w 0x47c08c80470916 0x16bc22387630cd2 0x4415f801f146a 0x1d4c3b780170036)) (q (w 0x32fa00fc2170b32 0x1d4c2cc86c70b36 0x122c00f87030ede 0x85c2cc85af088e) (w 0x6c008876f146a 0x17a408f401f802e 0x16bc01b87031282 0x1ba42ac86e50ede)))) (q (q (q (w 0x1da415f85430aa2 0x5c008801b003e 0x443e6856d0eb2 0x161200fc0170036) (w 0x85e069816f02e6 0x1d744058c370889 0xc8422f86bd0d72 0x127418c85cd086e)) (q (w 0x27bc288850d0912 0x4437a876f0ea6 0x38c14480170036 0x1ddc2bc821701ce) (w 0x2bc210bc0d3003e 0x31f41c4821b891a 0xedc5ef83fd105e 0x149c2bb8593073a))) (q (q (w 0x295c195875d0dfe 0x38c06b86f51796 0x4400d820501ce 0x1d4c0ba816f002e) (w 0xe6e06987770ede 0x14460b781730531 0x85c3b2839b0b09 0x7c0b7817301a6)) (q (w 0xc643b8860e842f 0x126420e84210b92 0x1d721cdc17502de 0x1d1c1f38a0d139a) (w 0xedc27a85c90bea 0x15dc2c984a10c1e 0xcac288852715d2 0x157c372839b0dea)))))) (q (q (q (q (q (w 0x5d40b782050c26 0x7c3bb876f0ea6 0x85c00b801b0022 0x7c16e877682eb) (w 0x6c00881750e06 0xb743814175802e 0x5d60ba87648737 0xb4c170823f05e5)) (q (w 0xdc13283051642 0x1d4c37287550e9a 0x5d42bc85010ede 0x4400f8777042e) (w 0x22ca0bac0170036 0x464080839b055e 0x4400f8777042e 0x7e0ba80170036))) (q (q (w 0x4400588bf0de9 0x5d600f80170036 0x150a10bc06b023d 0x1d321cdc5550142) (w 0x1ddc0b782dd1292 0x1f43844511803e 0x6c129826903de 0x5c40b780170022)) (q (w 0x7c13287490ac2 0xe6c0ba854282df 0xc120bac01f0aaa 0x175c4a9416f82de) (w 0x2bc44680850132 0x1ca403181610162 0x474232870907ca 0x241c27980d301be)))) (q (q (q (w 0x2c26781790dea 0x1b94137862f0eba 0xacc080877b0e06 0x327c156856b0562) (w 0x14440ba816f05da 0x440b9801b040a 0x1d4c1058171002e 0x463b0801f0ede)) (q (w 0x46a00bc113176d 0x44c296401f8092 0x5c6273845c82df 0xc54189845f08b1) (w 0x2b7c37a41738022 0xc4c22e8173098e 0xe4c61186f9062a 0x44c0088397071a))) (q (q (w 0x81613d8a8282eb 0x4418b831502ea 0x4422f846c82eb 0x82c67986f48417) (w 0x40427381750e06 0x4418a831302e2 0x5d63238a2882e3 0xc4c089846308b1)) (q (w 0x30f2105c011062a 0x2cb431886ff0b2a 0x1b940088313062e 0x2f1a137c30504ca) (w 0xe6e00883150626 0x140c4e886cb0dfd 0x1b6c381822104f6 0x220c363821504be))))) (q (q (q (q (w 0x288c37c83e70912 0x2b7c51a84f309e2 0x308c32581730dea 0x9bc17882ef0226) (w 0xe5c18386dd0736 0x1bec008838d0726 0x196a0b8c20b02e2 0x16ca0b9c0d901ca)) (q (w 0x82e2a485450496 0x9be49a86c10b95 0x1be21cdc55b118d 0xc3c1ff80e7121e) (w 0x5c455c84650dea 0xe5c1c683931846 0xb7437c446d8022 0x5c4288c30f0a07))) (q (q (w 0x441cb838d0726 0x15e44988c288a87 0xc5c304839b0dd2 0x122421980d3071a) (w 0x441888315085e 0x3ea2b5c46d0a86 0x10bc2b586f9097e 0xc4423685430866)) (q (w 0x11b60088285062a 0x140a2a1c5790ea9 0xe4c0b88ab9057e 0x1f340088397071a) (w 0x40c327446d88da 0x13e408f811908ce 0x15ae26688828a07 0x13cc246825b04c2)))) (q (q (q (w 0xfcc59588230b8a 0x1274246856a84b7 0x171427a84f3046e 0x35c28142618b7a) (w 0x119c0e08a990c9e 0x20f437f84f914fa 0xc4c18883e507da 0xb5412d870900fa)) (q (w 0x2ae415f86f90af2 0xe5c36e830702e2 0x1b94008838d0726 0x864130425b88da) (w 0xc1c36e825b0b8a 0xafc37c857905aa 0xe341c981711572 0x96e6118011072e))) (q (q (w 0xe4c1cb84650f9a 0x98620b8011071a 0xe5c1c6839304b5 0x1f41fd425b8022) (w 0x1ba216ac37106ee 0x15843e6855f04b6 0xe4c189831105aa 0x11b43728011071a)) (q (w 0x157c463425b882e 0x9843e68a41057e 0xc4418b825b08ca 0xe4c1cb81711572) (w 0x11b43728011071a 0xe341cb81710a22 0xb5212dc0110726 0xe4c2b083130622)))))))) (q (q (q (q (q (q (q (w 0x1bd2130c011071a 0x1b74130846503b2 0xe4c1cb81711572 0x98612d8011071a) (w 0x12242508ae90869 0x27bc0bb8c3485ab 0x231c236c6e90af2 0x1bd4611831505aa)) (q (w 0x96c38186dd03b2 0xafc37c83170622 0x9843e681711572 0x441c68393072e) (w 0x140c2af846c8a07 0x1be418a8c2305aa 0x1f3415f81d90dea 0x5c455c831104c2))) (q (q (w 0x441cb838d0726 0x98612d87030dba 0xbb41798cfb0c85 0xb8418286fb098e) (w 0x9945fa82d309e2 0xc1c36e8c230c9a 0xe4c1cb81711572 0x9843728011071a)) (q (w 0x231c2a885e30c12 0xe3418b86090622 0x17c462442618022 0x984179c6e91212) (w 0x1c0c0088315062e 0xe6c179426184b6 0xc4418b82610f62 0xe341c98397062a)))) (q (q (q (w 0x182412d87030022 0xbce232842e84c3 0xbcc37a84991845 0xe4c1cb83150622) (w 0x9842448011071a 0x1bd416a8c22860f 0x98418387cd0242 0x5c455c83150622)) (q (w 0x441c68393072e 0x17aa130c25b0e06 0x1194179827b1172 0x1be415f830f0f62) (w 0xc54188831704c2 0xe4c1cb81711572 0x96c3818011071a 0xba41d5888284b7))) (q (q (w 0x986254849505ae 0xafe20285810885 0x231a16ac3f906e9 0x26a216bc37117ca) (w 0x6ea174cc430b3a 0x9820ddc5d50766 0x15e42f988ed1866 0x160c33b818684c3)) (q (w 0x1964441860b0cf6 0xb0400180091466 0x61e27c89888013 0x28cc004860b0a19) (w 0x11cc1608c6f030e 0x35c05b85d31916 0x96a004c4f90232 0x1cc05443078026))))) (q (q (q (q (w 0x15541a28afa861f 0x35c0bf86d8871b 0x119407387e6872f 0x61c441446d8f5a) (w 0x119415a823c88e7 0x8f641587ad0fce 0x1e5215ac49d09e9 0x1bec38382ed11f6)) (q (w 0x8f448a8889128a 0x8f63f3882b0f5a 0x1256020851d0349 0x25ea254c32b0349) (w 0x12a2281c957097e 0x10da254c42f16ae 0x125624a855b1a42 0x2dc2288c04116b1))) (q (q (w 0x69425484950656 0xa1428184958a22 0x12a641584651056 0x1bea281c10b14b9) (w 0xaa43a281b712ea 0x11b4145827105b6 0xa140bb82b313d6 0x12fc6894287850e)) (q (w 0xb7416d882d0e8a 0x63c01e82f51872 0x12a43bd82870072 0x8f63f3882b047a) (w 0xa1e4428aa70231 0x1d1425d82e71059 0x1bec06080ef0706 0x117c204877b1122)))) (q (q (q (w 0x1bec1a5828685cf 0x201417387ad01e2 0x34c3a3832b08be 0xb9e3f38bcb007a) (w 0x116423c83d90661 0x115217cc40905f2 0x116a1c1c54507be 0x4a236c3db07be)) (q (w 0x10ca254c4bd096e 0xdc0d24511807a 0x69617387950872 0x117c01e80410a81) (w 0x14420d2c7e7034a 0x69440245118812 0x21ac663881a834b 0xc64408840902ee))) (q (q (w 0xb9c22f80410a06 0x1d7c21940418fce 0x15641bb80750df6 0x29ba28ec4090692) (w 0xa1a2b5c82d0af2 0x20ec43888051566 0x206c21980d30ad6 0x5dc3bd85110a3a)) (q (w 0x69402088110812 0x1f9c22f87e705ce 0x6962068b008083 0xa1e1a6807306e9) (w 0xc14173c2390d5d 0x1e540bb8825039a 0xb8c3a280f70a76 0xb743d682e105a6)))))) (q (q (q (q (q (w 0x1043fb802f105a 0x2c32288c7e7047a 0x1e5228ec27b055e 0x1eb428e851104ca) (w 0x1f9c017882d05ba 0x23c411e80410fee 0x1043fb802f105a 0x1212020c23d0fce)) (q (w 0x171c5c6423d89fa 0xe2c1ca84c4890b 0x14462ad8ba8898b 0x4a28ec07d0e19) (w 0xb9229dcab30686 0xe0c1eb805b0196 0x13f44c7820b08da 0xb961a484631682))) (q (q (w 0x82c1c583d70719 0x27ac3be42018402 0xcf619e87a08707 0x216a1c6cb2b0e19) (w 0x1eac323863f014a 0xbfc0ba456b85fe 0xa3c17f8a2882eb 0x15ae3d586470ad6)) (q (w 0x1b043508acd1189 0x235c29d456d8d7e 0x131c2ad845b1766 0x13dc27c898d0f42) (w 0x15ac3d6874d0b8e 0xab22c2c7ab08c6 0x14cc0d48339113a 0xbb42c285af8a6a)))) (q (q (q (w 0xa3c1328463060a 0x1eb43d187c90f56 0x105c147856b0226 0x176c10045858f56) (w 0x15541a4886b05ca 0x118c3a681130b0a 0x1eac20b828f0ad6 0x28d453a826e85cb)) (q (w 0xb94610877c84df 0x1e7c3d58417051e 0x16162638c8c85cb 0x16143938d010f39) (w 0x1eb4172879b0f56 0x4bc38645858ad6 0x13cc483833907ca 0x1e7412d84cf0892))) (q (q (w 0x404089810f0212 0xcb403c83d28b93 0x17c44c645e9801a 0x28940b08c448bd7) (w 0xd1c2418325014a 0x1cc048837906f6 0xf9438685e90e06 0x120e3cf84f3120e)) (q (w 0x292426f853b08b1 0x120a2f4c409171e 0xc1417685eb12de 0x17942f4879d099e) (w 0x13fc3cf85c90b0a 0x215c3cd87ab0e9a 0x1eb43e485e305ca 0x1e8c3be82650ad6))))) (q (q (q (q (w 0x18c00a83d28907 0x14a401e811f01f6 0x34c30a84bf0bd2 0x1e7c5b682f30b92) (w 0xcac2fe85e70bb6 0x1eac3a684830ab6 0x215c3cd856b0f5a 0x17a201ec5e305ca)) (q (w 0xa743ce83d38226 0x215c3d6874d007a 0x1eac172879b0bc6 0x133c3ff403d8ad6) (w 0xbb42e482aa853b 0x99414e81a9060a 0x1e8c3be85e310ae 0x1e7c2b587ad1976))) (q (q (w 0xf6172879b007a 0xf43ce874d07a5 0xb9442b879b0f56 0xb9442b89eb0bc6) (w 0xd3c579403d8bc6 0x454086870285cb 0xcac27b85208907 0x11742ed88e28ad7)) (q (w 0x172660183148b0b 0xce41a48a4d0f45 0x179e1f384da8bcb 0x5022b6c56d0b95) (w 0x12042f045e9824a 0x30406284570903 0xbe406485e0818b 0x314218843308f6)))) (q (q (q (w 0x3e00784fd0812 0x28e217cc3551691 0xbe43818b5708f2 0x3e204874d001e) (w 0x10bc1db85510a41 0x10240078a250662 0x117c20482e509fa 0xb962ae8456801f)) (q (w 0x1e7a17cc19703d1 0x2c42198c3e518c2 0x11ac322447b8912 0x17ae0898bb288d7) (w 0x17e6230840908a9 0x96a305c22313d1 0x176c1cd46138122 0xe6e2328b6d0656))) (q (q (w 0xcf62bb85790679 0x111a2b9c5970ae5 0x2892317c7a51216 0x1fa31fc4df09ca) (w 0x2efa03fc5cd09ee 0xac18446a387fa 0x165460987c88d5b 0x28d45118c008d63)) (q (w 0x1ac4280879707e6 0x182401e87a90ad2 0xcac29d83708d6f 0x96a364c45f171e) (w 0x116c03986d38216 0x1ea42b4837915f2 0x34236ec609007a 0x42c09181570bba))))))) (q (q (q (q (q (q (w 0x1cc12d8b71194e 0x3461b4807900fa 0x55e20d86ad0839 0x1ea42b480a50e8d) (w 0x55a1b4c609007a 0x9bc60085cd09da 0x2a443158157946a 0x1ab6511826f0b8e)) (q (w 0x1224068868b0835 0x2f0c39681df02c2 0x61436386a30e1a 0x13941eb83e10d6e) (w 0x1524105824b077a 0xd2460984fd0aa2 0x288c32586ad0f46 0x1d343d287970c42))) (q (q (w 0x1e6c51a85010872 0x1ea42b4879f08be 0x96a068c609007a 0xa8c2f04185973e) (w 0x1a2e512840f16f6 0x15442a485a711ae 0x15a41a48c1309fa 0x17fc304803d0f52)) (q (w 0x15a42ff868a8d47 0x1a2e304803d0f52 0x1ade2ef82a308b9 0x2ac292803b0629) (w 0x7740eb81e1036e 0x2c5c31c82a7056e 0x7ec04a81c48077 0x17fc61d83e30406)))) (q (q (q (w 0x12242c58584812b 0xec2fd861b112e 0x104422680950496 0xee2ff86b70bc2) (w 0x256396849b0c5d 0xce434583f70075 0x6a429a85390b9a 0x1c3422f879b0e9a)) (q (w 0x1e8c3cf85ff179e 0x15a446b855d0d46 0x1eb4304803d0f52 0x44c2b4403b81a2) (w 0x2ae304803d0f52 0xab415b81fb112d 0x2ac22e85df114a 0x15a446b855d0e9a))) (q (q (w 0x1eb4304803d0f52 0x1df20eec03b01a2 0x94c1328af7006a 0x15dc24385bf019a) (w 0x18f429085e100fe 0xd6c225853b0a66 0x77419c83430696 0x1d3446b855d0076)) (q (w 0x17fc2b4845f0f36 0x3443d686a30f46 0xd6304803d0f52 0x14cc19c84e7177d) (w 0x1e8c2b485db09ee 0x1ea406887ad0d46 0x32aa01dc609007a 0x884293846f02ee))))) (q (q (q (q (w 0x16fc18282bb0aee 0x157c1b3877d04ca 0x1a8c3d1803b006a 0x14043d280d10f5a) (w 0x1e7c22f879b146a 0x182401e87a90ad2 0xee24584da806b 0xc142dc84f509e6)) (q (w 0x32b42ae864505da 0x16645e780950e1a 0x304c3d687a30bfe 0x28d401a85950d62) (w 0x1e5c22f879f0f36 0x1ea42b484390f4a 0xea01ac609007a 0x13cc01dc4f5146a))) (q (q (w 0xc143a385b90f36 0x191446082ed0c2a 0x1e943cb85890aba 0x17fc3cf85990872) (w 0x304c3d186b10f5a 0xf43d485690b2a 0x1ed427a407f8c12 0x12244b440cd8bfe)) (q (w 0xbb421d864501a3 0x1fc06685b9060a 0x1ac43d6879f0bfe 0xf43d485690b2a) (w 0x20fc052407f8c12 0x1ea42b484090e8e 0x29601a8609007a 0x256c27a83e702ad)))) (q (q (q (w 0x1e5c23484b90e5a 0x14042b484390f4a 0x1e8c052879b00fe 0x182401e87a90d46) (w 0xf9c31740cd8912 0x28941ce8cad09ea 0x1c343cd8489019a 0x20fc05285ff179e)) (q (w 0x182401e87a90ad2 0x32b44854157806a 0x77638680a50f36 0x14ec1b980790b91) (w 0x106c18c81dd0aba 0x55c1fe8411083a 0x1d342448331019a 0x1c343cd80350ad2))) (q (q (w 0x1ea405285ff179e 0x96a066c609007a 0x15a403c8c03184e 0x17fc5e7870d006a) (w 0x55e304803d0f52 0x16fc1f683e71909 0x11a43be8265174a 0xdcc1bd853b0abe)) (q (w 0xd4280874d0f2e 0x15a42ae815700fe 0x55e304803d0f52 0x1e6c20d83191622) (w 0xce429941dd814a 0x7861fe85cd08aa 0x3343a6893d0a75 0x7840ee849b0e5a)))))) (q (q (q (q (q (w 0x1fc35187a30aba 0xf43d48569006a 0x296052879b0c12 0x55c36e85190875) (w 0x2945858a2507ee 0x1c342b480350aba 0xf43d485ff179e 0x33466580cd0c12)) (q (w 0x1e6a052c79f0bfe 0xd241b487a30d5a 0x10e43d287970686 0x1eb403f85010ad2) (w 0x182401e87a9014a 0x1ea40fe8568819b 0x3346468609007a 0x1fc01a879f0c96))) (q (q (w 0x182401e80a50f5a 0x1ea46398568806b 0x289a03fc609007a 0x5bc512822d044e) (w 0x1c341db833102c2 0x175c5e786190c36 0x15a423e874d177e 0x254304803d0f52)) (q (w 0x192c3cd84d1146a 0x15a403f845f0f3e 0x182401e87a90c42 0x1e842b485e5098e) (w 0x182401e87a9006a 0x2960f182b680ff 0x13cc5068c6f0d35 0x1e843d287970f3e)))) (q (q (q (w 0x17dc2e382f1150e 0x1fc01a86310c56 0x2a2c052854c819b 0xc1417689c50e22) (w 0x220c24485b9042a 0x28d427884f31446 0x1e943cb879f0c96 0x2a1c2ce859f0b2a)) (q (w 0x1e6c310834900fe 0x15a406687c91542 0x44c304803d0f52 0x182401e87a90ad2) (w 0x15f428485be80ff 0x310c04a40a58f5a 0x1a6c51981330126 0x33651a87a50f2e))) (q (q (w 0x169c21d84c11449 0xf9c2bb8645012a 0x8fc2e185bf09ce 0x2dec3cd8a35019a) (w 0x29415d83491542 0x2ac18282ed0f3e 0x1e8403f87ad0bfe 0xf43d48569006a)) (q (w 0x131c52441578c12 0x28cc06680930f36 0x55c3d181870d36 0xbb415d879f014a) (w 0x1e843d28797060a 0x1eb405585ff0ad2 0xf43d4803500fe 0x2e3c17240a58c12))))) (q (q (q (q (w 0x1ea42b4840908be 0x7ba066c609007a 0x21540d485b71592 0xd243d184f90a6e) (w 0xb9422e83610672 0x1eb401a87a10aba 0xf43d4856900fe 0x1f412980ab0c12)) (q (w 0x9a438682650efa 0xc742db8a7c82af 0x174c20089f104de 0x4cc51982c1057a) (w 0x13e453a8467012a 0x15a421c87a50f2e 0x2ac066879b0f42 0x1ea401a807f0f5a))) (q (q (w 0x96412f8609007a 0x18dc5454035814a 0x20f422e81bb1426 0x1e7a04ac3490ab2) (w 0x2543d181bb806a 0x15a40ab839d07f2 0x1ea403f87ad0156 0x1df403e8609007a)) (q (w 0x294134870d04ca 0x55e1ce81ba812b 0x59441e83290629 0xfe40ab87a30692) (w 0x9943be807d0e9a 0x104405282690e1a 0xf43d48569012a 0x15641d241578c12)))) (q (q (q (w 0x1e7c51a80350f46 0x176c2078157144a 0x3343cd8569012a 0x1ea403f87ad0156) (w 0x9943be8609007a 0x288c1374035814a 0x25623689dc80ff 0x106a052c16102dd)) (q (w 0x1162055c0e513e2 0x43415440cd86aa 0x3bc21a41578506 0x3ea0b2c32b081a) (w 0xc945c0842f097a 0x3400a845b0c7e 0x444204845f0696 0x6ee01a87aa82df))) (q (q (w 0xc4a0eec0f51949 0x17e45c387270182 0x78e08880cc83c3 0x18fa068c0d10f3d) (w 0x115a068c0d110fa 0x344204832d0906 0x822068c4090866 0x13c424681fb8be6)) (q (w 0x1e943cb8457098e 0x2a443cf839d0812 0x245c0dd879f0be6 0x19520fec0d101a6) (w 0x34406981190202 0x10bc633848681a3 0x7f431f80d08413 0x7f610c830481a3))))))))) (q (q (q (q (q (q (q (q (w 0x18f2068c45f01a1 0x77421842198c0a 0x5be204845f02de 0x11845ab81e115a1) (w 0x12240b741e18812 0x1e7c25081ba82df 0x16ca0b7c16f0e5a 0xea4550422d849a)) (q (w 0x133c4d7426f865a 0xb061fc830e857b 0x1e74172c0df0e69 0xce43f08aa486cf) (w 0x44c22b845b0bbe 0xc86013832086d3 0x112e259837f0959 0x11363e7802f0f5d))) (q (q (w 0x10d2256c34d18bd 0x3c4290819b08a2 0x1be41958a57081a 0x10d627e84ad1a2e) (w 0x228c3fa89ff1515 0x3364069879304ca 0x148c18c85770532 0x9ec27e819b0a4a)) (q (w 0x10d62a884350fca 0xa7c44b822d0a8d 0x114613d82cd052a 0x9ec14a82a10cc1) (w 0x268412682ac8543 0xf6c22844b3837e 0x81c00d84fd0a92 0x31c208840d0bae)))) (q (q (q (w 0x9ec14f829488a3 0x175c27e82cc853f 0x151a284c411081a 0x31c284829f08a2) (w 0x23f4161429f89fa 0x13f413d829f0bc2 0x836103820d0036 0x30441a82910481)) (q (w 0x180c163820d0542 0x81c14f85e10592 0x1cca103c27b09fa 0x183c253820d85c6) (w 0x31c21a85e10be2 0x15dc14c80ed01e2 0x84c0cd8bc90a46 0x6c13d84fd037e))) (q (q (w 0x18ec1164241840e 0x30406382ad0bc2 0x151c2a483db04f6 0xa62060c4fd0482) (w 0x424259422d8336 0x81c060822d0426 0x12b200dc27b0036 0x2c37e40c189fa)) (q (w 0x345c00d80c10dea 0x345c189420789fa 0x148c2568a948483 0x10541c78593118e) (w 0x9ec27e88fd0bc2 0xc42103c2070036 0x8b4292803f095a 0x6c13d84fd0336))))) (q (q (q (q (w 0xc4c1c9820a853f 0x81c00d84fd0182 0x81e27e8d17053e 0x12cc2a4805d0481) (w 0x9ec27e8207037e 0xc42103c0110036 0x67c105c5250d2a 0x151c2a281c30626)) (q (w 0x81c008801b09fa 0x82c0cf825a8483 0x8b421485248417 0x18ec44b85e10336) (w 0x17425982ad133a 0x13f410581c30a92 0x81c008801b04f6 0x44c55042078482))) (q (q (w 0xa7e1aa8c5e8483 0xc4401f8a950531 0x14940cf8170807f 0x6c13d852f007e) (w 0xd2427e8207053e 0x103c477401b840e 0x6e2a8801a807f 0x81e07680f304b5)) (q (w 0xa863c1800b0f09 0x1e6c3d481210f39 0x1f8c00587f28587 0xaac13d82b6858f) (w 0x24a448642c9855a 0x181c491435590e6 0x2ac210438f8baa 0x496092815a8157)))) (q (q (q (w 0x7720adc5531911 0x119428841dd81ee 0x7fe32381fe8727 0x11ba1eec4e907b9) (w 0x119424a44158ace 0x10d60b0852c8853 0x1b62228c89f0a7d 0x58440a446f81ae)) (q (w 0x6be00881ae892b 0xa920fdca8503f5 0x1d5c25683130192 0x13f45338ce70372) (w 0xa0c0c240c98022 0xc4e0088896830b 0x129e0938123060d 0x1f6a259c01b0ef9))) (q (q (w 0x222c1b845098016 0x155409583450b56 0xdc62f98908868b 0x14462a8832f0a49) (w 0x146627e855110d1 0x2e62160c0850581 0xbc3ee452781de 0x11c4165452d8016)) (q (w 0x9de1e2827688e3 0x14be1e183c11351 0x14fe3c9802f0f05 0x151611c823f0a71) (w 0x2392074c82101d1 0x484414454d98e2 0x33042678c988abb 0xaf440145679006)))))) (q (q (q (q (q (w 0x13c451b849706ba 0x200c26783ff1042 0xb5619382d486bb 0x49e302812708d5) (w 0x29bc2be854d1851 0x72418e80e702fe 0x155440c81c984ca 0x15743e78821101e)) (q (w 0x1574235c55b0f26 0x218c4a28ce08a9b 0x9ec1588585905a 0x15362ae854d007a) (w 0x20622cfc5550ab9 0xf4158859f11ce 0x153440184cf0aba 0x159a235c55d08d6))) (q (q (w 0x19244bc87930a02 0x1536235855d0c42 0x20842a681c9101d 0x25e43d587930f9e) (w 0x11ac2ae86210c92 0xac413d858506ba 0x47a0e4c55d007a 0x13344ac435d80ce)) (q (w 0x197a2a6c80308d7 0x28d41848389072e 0x1ac2a6841f146e 0xffc3e7882100ce) (w 0x72440180e70f26 0x3a40e480e7023e 0x13841d88cae81d3 0x2d2c053815d015e)))) (q (q (q (w 0x103c26f8bbe8393 0x24e61b8092872f 0xec6336890d0cbe 0x111a2a6c27b0551) (w 0x77440f455d81c2 0x106c1cf8a628acf 0x1e7414780e907fe 0x30dc278428f8f36)) (q (w 0x1e5c3d28929121a 0x107407280d9051e 0xa3e3ce879b07fe 0x161608c8781023d) (w 0x13241c48a0d0569 0x20da15ac73f099a 0x281c2a3459f899e 0x16ae2a884fd14ae))) (q (q (w 0x16922dbc4e71471 0x86c36386f71436 0x9942bc87970f4a 0x16960dd85830786) (w 0x17d4242869f13cd 0x15e44f789090302 0x1b5411f82c4890b 0x2b8435f86c10d22)) (q (w 0x12ac17082d3057e 0x18842d2848505c6 0x160c1328b210786 0x1e6c2db879d0cee) (w 0x1e940dd85790f46 0x12643cf42bf8f2e 0x17c42ca88a8858b 0xb1432689091642))))) (q (q (q (q (w 0x182415f84170586 0xafe2f182650376 0x160c441848d0f3d 0x30cc1b886770cf2) (w 0x1eb42f982e105a6 0x15e43cb87a5057e 0x33b215fc2650376 0x2c82162c6090c92)) (q (w 0xd340e1854b0b2a 0x2d842aa85270e06 0x1cb4244879b08ca 0x1e7c13281bb0942) (w 0x121615f87a90f46 0x25cc0ee884f04b5 0x772255c79b169e 0x2d9c51288b70582))) (q (q (w 0x12ac13981610bb6 0x11941c685550f36 0x1e7c162881f0f36 0x1ea40dd879b090a) (w 0x1e7a0eec7a3057e 0xf42162c1bb11ba 0x126414743d18aaa 0xf443cf828f882e)) (q (w 0x6ec1f282c50632 0x1e8c15f87a903ba 0x6ec2bc82650b8a 0xc1416986ae83bb) (w 0x220c35d8c6a857f 0x14d2162c39f0d32 0xafa1e8c59b0356 0xf4413281bb0f4a)))) (q (q (q (w 0x6ec17081dd09f2 0x6ec62581dc857f 0x2c820eec2bf04ca 0x5bc3cd42bf84ca) (w 0x338c055416f8932 0x12160ee87a08157 0xccc21b44ab8ab6 0x160e0de82128667)) (q (w 0xb5a2d2c9c31679 0xf22dbc4550bb6 0x1e7a0b7c79f02de 0x3443cd84c715be) (w 0x16e6273803d0f5a 0x1e841978c270e05 0x27ac3be834b03ba 0xcbc24245c98b72))) (q (q (w 0x1d342e4845b0752 0x17262dc89eb0efa 0x16dc3a685eb0a75 0x27ac3be81dd0f42) (w 0xf430485b90b92 0x1784577838c8bc3 0x16dc1a58c270e06 0xf430481dd0f42)) (q (w 0x16e43be816f0f3e 0x1df425585c913d6 0x10a45e6416f93d6 0xcc45d438d85e6) (w 0x10ca214c5db16e2 0xdec02b84290ace 0x1e841c683310726 0xa3c3cd81c703ba))))))) (q (q (q (q (q (q (w 0x12ac3cf803d02de 0x15c33a879a80af 0x1e7c01e828f03ba 0x110a02bc38302de) (w 0x1df20b7c4c9080a 0x1e7c01e828f03b2 0x118c3ce85e310ae 0x4a201ec7a500ae)) (q (w 0x12340fd4057831e 0x17cc54884f1181a 0x7663cb8129899e 0xa3e3d680a10f56) (w 0x1e7a198c8450559 0x1264165428f851e 0x30cc1b881eb1352 0x17cc2ca857903ca))) (q (q (w 0x15643d588930f42 0x1e9401a834902ce 0x1e74068879b0f2e 0x1c32165c7ad051e) (w 0x25dc0e782231202 0x1df40bb8229148e 0xaec12b8ce2839f 0x164c30785bf042a)) (q (w 0x18241de838b0aee 0x73c29143838be6 0x18245a68383118e 0x1e6c3be87970f4a) (w 0xf840dd838b01a2 0x6fc29e85b31116 0xb2c2ca84fd0352 0x14643d6828f0f3a)))) (q (q (q (w 0x304c3d0828f0f3a 0x774147879d0f42 0x1f120e7c2cb0efa 0x6440f688c3044e) (w 0x6e4533855313d2 0xa0c0848bb683db 0x2eda147c1b9039e 0x6e42ac84ad0bba)) (q (w 0x1e6a165c10f039e 0x8fc1f883c30156 0x171418c832d00ca 0xc1408e82d30b7e) (w 0x1e9408c80d30086 0x19601a87ab0f2e 0x16fc17685950661 0x15e40328101060a))) (q (q (w 0x8941138c2f0f42 0x1dc0f7870d04a6 0xb2c381818f00f6 0x15640dc8215051e) (w 0x1e72032c0350f56 0xd2426380778892 0x16a43b98c3b0672 0x1da055c1cf0e9a)) (q (w 0x224c26384530672 0xab4080838f1876 0x225c0dc8559138e 0x1de0e7874d00ca) (w 0x7bc386803902a1 0x16f4129826907ca 0x56c3d085790b7e 0xb1201cc03d0586))))) (q (q (q (q (w 0x142c1f3825f04b2 0x15e43cf85bf0b7a 0x2fc0b384f70f42 0xae403b85950072) (w 0x1e5c3d280ab0426 0x4041c780350f56 0x6e42ac89c7055a 0x73c3a68065112e)) (q (w 0x1e6a01cc07b0042 0x56c19c879d0d3a 0xab40808a6702ce 0x225c0dc8559138e) (w 0x2ae0e7874d00ca 0x2ac38180cb16a9 0x271c156838f1512 0x19444b81b90ab2))) (q (q (w 0x7ba055c1cf0e9a 0x69c12982690a3a 0x1e842bc80390b7e 0x6e403b85950156) (w 0x19401a87ab0ab2 0x19657f86448073 0x1de01c81dd0ef9 0x2ae10988fd11c1)) (q (w 0xcac2d58a010a41 0x1df416182650aa2 0x1e8427e803d0072 0x3c242407780ee) (w 0xe5c512400f8efa 0x2cac386807905aa 0x1e7c0e784fd16ce 0x1df40ee87a10aa2)))) (q (q (q (w 0x1e7c24c83490072 0x2fe3cd80350f56 0x2fa08ec5ff0c99 0x3e01c8077001e) (w 0x2d401e80350c99 0x1dc0078483039e 0xbfc03b81cf09ce 0x2dc2e9400f839e)) (q (w 0x139c32680b48073 0x1e7a03bc11305fe 0xb840f2856f1596 0x1f2458e85f3188e) (w 0x6ec30480770f5a 0x1e5c3d284170586 0x2de01e800f0f46 0x1e743cf87c917b1))) (q (q (w 0x1e6c06885690f56 0x1e7205fc03d0f52 0x3442b487ab03b2 0xf43d480b70f36) (w 0x2dc00780be81a3 0x190c0b08cc8817f 0xf41f9864d0e1a 0x13d440f81518f3e)) (q (w 0xbfc00780350f56 0x25820adc79f0f5a 0x2f7c2ec87a1160e 0xb2406985310352) (w 0x1e5c0e38585056e 0x1e7417f803d0f46 0x2fc3d6800f148a 0x16f20b3c0b70f36)))))) (q (q (q (q (q (w 0x165429881d7067a 0x190432185d915fe 0xe240b3877d0c9a 0x56c244849d09da) (w 0xd43d587970f4a 0x132426682ff007a 0x2fc3d68a450f3a 0x56e3cf80b70f36)) (q (w 0x2b8c27981510e59 0xbfc01a87ab02b6 0x2fc3d6800f0f3e 0x584160870282a3) (w 0xfcc32f870d0042 0x28943968973056a 0x2aac1f48ae309e6 0x54426384e909c2))) (q (q (w 0xd43d587970f4a 0x1e7c522879d0f46 0x1e6c05f87ad001e 0xadc2d24151816e) (w 0x190432186b50bb2 0x2aac00484c70f42 0x193433780eb080e 0x1e9417182b51372)) (q (w 0x34c01180b70f2e 0x1e8c01a87ab0232 0x2601e879f001e 0x40408781090e06) (w 0xbfc522879d02a2 0x2fc3d680b70f36 0x8cc11b8538806b 0x19205fc545060a)))) (q (q (q (w 0x14cc29b85950352 0x175c17f871e80cb 0xf43d484090ad2 0x1eb405b879b006a) (w 0x272c2ca879f01a2 0x6dc38182f90f42 0x176c00787a30352 0x2dc3cd8035081a)) (q (w 0x1eb417f8008801f 0x40408787030252 0x1eac3ce840d0f2e 0x1e6c01a84090ad2) (w 0x1e7c01e87a9016e 0x3445db87ac8013 0x1e7c01a85df0012 0xadc2984009801e))) (q (q (w 0x177c222810101a2 0xd4204879d07fa 0x1e7c00480b70f36 0xbfc54e4009807a) (w 0x2426384cf0f5a 0x10242b4879d0bae 0x1ea405b879b006a 0x183a004c79f007a)) (q (w 0x3e24e84ef0746 0x1cd201ac3950431 0xdda01ec7e912b6 0x233c51e405f80be) (w 0x126c3f24005800a 0x3460178508816f 0x22075c2dd101d 0x584160412985ba))))) (q (q (q (q (w 0x1e00387ca82a3 0x6e415281ed0ead 0x59e137837682b7 0x2632066c0cd04b5) (w 0x1ef4004418f924e 0x1fd407487e4834f 0xd626e80348377 0x73e07a80ef04b5)) (q (w 0x326a0ecc0f5109d 0xf0427a41dd808a 0x86652783ee83db 0xf4a112c0791971) (w 0x454369428f88be 0xb0618c8baa8573 0xb0e24c84a10e65 0x12c2162c53b08b9))) (q (q (w 0x14b43f642cb981a 0xcc625787e885ab 0x6ea068c0d10fd5 0x118c591433d88c6) (w 0xe3e0b087348707 0x2cc2060c54f0181 0x2d7c4668335076e 0x4a219ac54f09fa)) (q (w 0xcd412d43938036 0xb5a19ac4fd12de 0x309c0b88349065e 0xe4c06083350376) (w 0x13f409586330c6e 0x3065c286490a9e 0x5c6302841316a9 0x2ac0d080cb1871)))) (q (q (q (w 0x2cc411e858d112e 0x2d0c0b8801d064e 0x6c2a784fd029a 0xb740dd40cb8506) (w 0x3042328463029b 0x2dd2060c01b0012 0xb6c1c7417188c6 0x346c12780a705af)) (q (w 0xddc4ce834507f6 0x6c004885d06f6 0x13f406088d70256 0x1c52053c54f02e2) (w 0x90c0738b9705ae 0x39c5cb871506be 0xbdc166424f8fae 0xfdc10985b30c06))) (q (q (w 0x93c2a48375037e 0x39c0538b970e2a 0xcc0b882a10fae 0xcbc2888229033a) (w 0x153c05080110256 0x6c00484fd0182 0x2b616b80ac814f 0x88c0568b970e29)) (q (w 0x18d4109894f0452 0x16cc44583df07c2 0x1f5c07381090d96 0x28400884fd0542) (w 0xe0c141801b0012 0x4ac053825b0196 0x153c25680c10022 0x226c06440a789fa)))))))) (q (q (q (q (q (w 0x153c05382b3173e 0x290c2fe40a78182 0x13f400d80a708ca 0x2d52053c0c10a9e) (w 0xa7c54a82830822 0x1452056c54f09fa 0xcc0b840c189c2 0x2cc411e822b0342)) (q (w 0x2f42064c54f0036 0x18cc4ce40cb8a9e 0x31740568203142e 0x6c2a784fd0a46) (w 0x241461140ad970a 0x118c23680ad076a 0x29c06481130196 0x32605087e8815b))) (q (q (w 0x32e05383931005 0x32a095c00b0fd1 0x29c00d80ad0192 0x56c2568184814f) (w 0x153c05382b30022 0x182c24f40a789fa 0x2e6c1ed8363089e 0x155c00888650a8e)) (q (w 0xc5a056c1b90566 0x88c31180c98212 0x4417a81b900ae 0x32202bc5dd196a) (w 0x6e402b8c2b115a 0x155c5f380ad0d02 0x23ac12d40578566 0x2b2c36d40ad81fe)))) (q (q (q (w 0x2d84293825a8193 0x56e26484f08197 0x1cd20c2c2e10d35 0x96a0cec7330016) (w 0xac44a288871536 0xae4066422984f6 0x33625f8aeb16ae 0x96a11ec5db0959)) (q (w 0x23c3d3424f92e6 0x2402b829f8f0a 0x19c0e942cd8562 0x13d217bc65f05af) (w 0x1334506838914fe 0x6ec17b8c4f0992 0x34c132808f1042 0xb740bf80d701c6))) (q (q (w 0x8f421842f78012 0x1f5c25f84650196 0xb7417b87f506ce 0x2407380d30aaa) (w 0x23c075423d8562 0xac4004823d0fd6 0xb7404787ce847b 0x32ba17bc0090f66)) (q (w 0x32c25b84bd043e 0x1e643918063169e 0x6ec2328b97023e 0xac4004808f0aaa) (w 0xc5e2c282b4843f 0xac400482dd043d 0x46436c8672843f 0xc9e08f806700d6))))) (q (q (q (q (w 0xbdc11e821f183a 0xac40048057014e 0x12fc568421f859a 0x118c1a48200847b) (w 0x44c43542cd8aaa 0xb3417bc5db08c6 0xcd62318b7e859b 0x29c166821f0c8e)) (q (w 0x441e942cd843e 0xb3610f82cd08c2 0x33620484610199 0x5c209ec13d043d) (w 0x47c03189430632 0xb74073880f02fe 0x1e9c09e8555111e 0xac40048057014e))) (q (q (w 0x87a09ec2cd043e 0xb3409e8649066a 0x220b8c9a3027b 0x2c075421f806e) (w 0x3ae3f58cbb0fb6 0xa1416e80a10375 0xb3609e81711976 0x3ac0bf80e7064d)) (q (w 0x32ec3eb87b3014e 0xa7c1668171027a 0x3ae0b88057050a 0xa843c18adf0f25) (w 0x107214fc96d1976 0x9ec1ff84990ca2 0xb3465d8782859b 0x1e1414f8b0f0f26)))) (q (q (w 0x1ac0338b3a853f 0x2aac5628215023e 0x99426788b501a6 0x2c3ef87af0fce) (w 0xdc2aa89790c92 0xc9e004829f1976 0x1c1c1a686390a95 0x83414a82070386)) (q (w 0xcd613d855512f2 0xcd2166c2cd01d1 0xb3658782cd1976 0x2c3c1668cbb0375) (w 0x2414f8327006e 0x29c09e817101d6 0x3780ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,32040297760950510332510227),(3,16644776003),(4,1474612),(5,16979255381),(7,563017030140936269),(8,163),(9,119860593524869),(11,140202162405542),(12,119860593524871),(13,15504023733),(14,119860593524883),(15,21441953300487),(17,180229),(23,139102516093015),(26,1153061707776221399),(27,16711999585),(28,549493036112060435),(29,2555846082668395368420697145196610),(30,963856088473190485),(31,1139534965237276850),(32,139649050722388),(38,140203236384913),(44,1139548151188422704),(47,8560262135484091793543),(48,131407076188334),(50,77077212210567736413929542),(56,59380405968901),(59,140204646006999),(63,2576138398512739617974731586314306),(67,59243748473242993550229637),(70,4422080338314117699579800034803847),(71,1139537711398051893),(73,1010278759624158793230117781533),(74,67103352950439494349406353),(78,113260906021007),(79,990909030104408212),(80,139103724535895),(81,74961075454361527884324984),(82,8191322737215798485137),(83,16711999717),(84,7674566190327542120583),(85,9408857406568056324258),(86,8117526747124300128390),(90,9445881505704490549398),(91,9298113844446847803421),(95,6912786479),(96,9408825870374608806038),(98,68312389455026564260602003),(100,38387305919409498479935541),(101,990910679572783238),(102,9335174024612271530141),(103,140204511453359),(104,1139536064412590180),(110,876630),(116,138546787311701),(127,8117526747124300128389),(142,141304358985976),(144,8120885333),(146,8191210155471317213326),(147,77077507502626042832748701),(148,1474685),(149,139102582997077),(151,7969952820925654245509),(152,9408654724793481052317),(157,69825901322327),(159,307042076661112988414421516332),(164,932333093527847048),(166,138552828133429),(167,1004423673719980172),(168,112710479126663),(169,67405289009711401925705864),(171,118209849376915),(172,8449568153646822473861),(173,53332488708183),(178,1031445275242373267),(179,574474001664461023261721116808),(180,1044953874766004359),(181,120960709206164),(182,1139528917520195732),(183,53332421566534),(185,1824004582758588422),(186,140204713124055),(188,314468810091766577252182335508),(194,1842040974185283630),(195,6913040431),(196,88255274419400942389723140),(197,10773348927599370608644),(199,69825901346886),(206,1139528367697264668),(208,810742502202318980),(209,1026915284316102788),(210,972894630655205523),(211,138001058529332),(215,76473745600619275282096285),(216,1324114368627269641),(221,138552828133500),(224,55531914305541),(226,1035923583082487942),(228,42374254003334727237896956154400014460),(231,117108525670534),(234,756690505009790997),(236,972894631594532997),(237,127006345150599),(238,4981071301650388500484),(239,9445872502353861918882),(240,9187478468785342161058),(241,1040450275608510599),(242,68727664918605),(243,815249400431542409),(244,1031448573777354916),(245,68726725238869),(246,53332690042959),(248,9335083926778918805640),(251,14610393321808649879593),(252,125906229469332),(253,38388006882170751916015682),(254,507949),(255,140204713124021),(256,5152348603593309367415021887979718),(258,1148557008368713909),(259,99516339626118),(260,340319257460493890709275695937201821098118),(261,574473397570477072627467960454),(262,116558702551124),(263,32946955232168386186657838),(264,572025879065829417),(265,102266259734690),(267,2751627269),(268,3911164660521278021652),(269,68726725288027),(271,1026874047126208553),(274,7231862353554629075077),(276,136904701288605),(278,1031423832416952468),(282,69827176046639),(285,10847149439983603220486),(286,9335174015816043831444),(288,15503909077),(289,62870489056614781230874760),(290,8191286722713437462673),(292,1139538264443216077),(295,117108525547652),(301,9798992004),(304,4686036002956542230557),(305,1134986279256465449),(311,1040449725718372514),(313,140202431127709),(315,69827377619015),(316,136349576364152),(318,896320791397974151),(320,51683154124822),(323,8560329696077518348423),(327,139102651064482),(334,572013784035156006),(336,1139528367697362984),(346,15053106172381041975362),(348,14429642884),(350,69825498636367),(351,68726859538473),(352,1062977070776754213),(353,954848891298914397),(354,67103426737417438857805974),(355,1139547059529613432),(356,1116997172468170902),(357,20605184110272963916698432820180697116),(362,1139537163924217958),(363,26391030824967),(370,963856087936049173),(371,4649056922773817229351),(372,69827377618992),(377,1121517267790217412),(378,12819202210),(379,136904701665495),(380,1031448573777354885),(387,981897982155833478),(388,32040223973969267557703684),(390,1842008535035191302),(391,936836693155217543),(392,887298196832829572),(393,17114325164),(394,950348591616016516),(395,37782843009597785174777876),(397,574473397422916649530787659940),(399,69826236964909),(400,1459212463857246217),(401,1459221259950268420),(408,139102583201888),(409,8117540287063461625989),(411,130298906689572),(414,1135044009859383420),(415,1468220762757849094),(416,1468229558850871302),(425,810733704968315012),(426,14647106643979600633874),(427,1035945575865442438),(428,69825095983126),(430,2751627271),(436,8191327264456804515943),(440,69827377799260),(450,981901280825409620),(451,572017632728301606),(452,15053020595190753755202),(454,616564265711256720180036141224),(456,33551491928950896100589612),(459,14698602694),(460,572024229798355023),(461,9298280535365206507668),(466,9408884439714182652111),(467,1459226208289464324),(468,968382232652865668),(469,69827176529967),(470,7969952822025636069509),(472,144295842228704433029750840075680219185156),(476,77078356079875578978869396),(483,8523218991),(484,38387453479846891496267846),(486,3318039),(487,1153060609606803553),(488,56631425884201),(494,9408807865323961450646),(500,56631157776391),(522,37480722248663321169739820),(534,6510190621),(538,8191129076933927813265),(541,139104865845468),(542,8449568166842102784136),(543,26391299301414),(547,3911124121526622322708),(549,12839492374438441811996),(550,558512880086581315),(552,70124708129151753072550024),(563,56631627628551),(565,6510272591),(567,3557064723),(568,2150173131189781296628164591108116),(569,2150190464163867563800249042944044),(570,60479918317645),(573,14832771169),(574,139102919516317),(575,136904768659640),(576,1017936126030790834),(585,515039277629059442638784151688),(586,66498742205438372548231252),(595,927853683961716870),(596,995412629462950021),(598,127558852821127),(599,139096341872727),(600,2515281262251981731506388558430236),(601,1040457419278680104),(610,138553297854620),(620,98962489647125),(621,311992929939422362203222278210),(629,81919790981202),(637,224307217989731),(639,15436906723),(641,1144032512986611838),(643,3726688205987186515988),(652,127008962699430),(655,1139527816062607517),(663,69827377635407),(669,981902929958592674),(671,6198664521646495924264),(672,972895731307806868),(673,563005482315620372),(674,56629546967087),(678,101167217819798),(686,3911124121526622322717),(690,9408974521053384261822),(693,1062977070777933923),(694,21103725760616362950449001154617114690),(695,1819524075560099884),(696,314468810091802611547632033836),(697,69825901150270),(698,85768350113813),(704,68726725271643),(705,837764099899408519),(706,1842020080779862036),(707,13429788191944442740780),(712,5132068671379934140414901068513437),(713,138554371571884),(719,572025878663061551),(727,65289927214908070496624738),(728,131407076245678),(736,8117351107838344331409),(741,12027772588649064611918),(755,2555846082668395386435645477584962),(756,842261101785809036),(764,1121518367436087494),(776,50583239294995),(777,80274080784516),(779,9408843893572164190248),(798,9445881521098660233422),(807,19948751844240868136501252),(809,1769950938648330244),(811,314470321581096005162735452204),(812,1751958533056086060),(813,1823994134176776196),(814,140754468831411),(815,1842008532686258180),(817,32038674249289998237229062),(819,3318025),(820,3350793),(821,69823804758733514997424190),(825,3173137230899041058820),(830,3219749),(831,3252517),(833,1319609671501783044),(834,3350821),(836,3252519),(838,62870636630565721706995752),(839,3350823),(840,1769972931565568044),(841,1787960941393371154),(842,8560320698775009263749),(843,16711590036),(844,1819512527466643500),(845,1842030525603495980),(848,14499618272979467206722),(850,59929893929037),(852,56630217932847),(853,3350845),(855,4649056922773817245740),(857,68725584339012),(859,999917328065257639),(860,3252549),(861,3318085),(864,3252551),(865,3318087),(867,14942340130748496445506),(868,626467786025530756280627101858),(870,623991905946860888497117528197),(871,3318097),(872,3318109),(875,11275468849),(877,222109872504885),(880,1116971880478482468),(882,756685010740740136),(883,7382769681),(886,3285357),(887,1643868844672458756),(889,136349911851128),(893,1143994578694602878),(894,963850593599782998),(896,80273342496864),(899,136901949825159),(920,4612176960270029594628),(931,125908847091925),(933,15053034108739421585474),(935,140204713124045),(938,486444288650321940),(941,9150242661430939549736),(943,972895730300788883),(945,123314344747336099095494722),(947,463926291520200745),(949,76473782494107422701142173),(950,77078356079871732097482909),(952,1031448572636463213),(954,1153060607123431581),(956,8523210793),(967,2231327530823467925401694684643334),(972,16912711733),(984,1117012568181407864),(988,1031448570488528965),(992,9408668237791386419350),(993,20605184107795874617124120365495451668),(995,2048766033420227578026672261546020),(998,1116972980930379896),(1000,507921),(1002,117110136447109),(1016,67627347927078),(1023,69825901346854),(1029,1842020080779714564),(1043,43984693362735),(1048,76473782579684614331105333),(1049,828761848849604741),(1053,1139531116745236676),(1055,1148536666665402575),(1056,68725987065933),(1057,1220630),(1058,1071984270166614182),(1060,56631426015279),(1061,9187509991782569017477),(1062,815239504021577868),(1064,118211795656837),(1065,119858781192347),(1066,60480052568134),(1068,262470492037476332793191866414),(1070,1148557009912398040),(1071,7969560961573349802080),(1072,140200081932438),(1073,140200082030742),(1075,631424381553846272381607452792),(1078,572017632124526614),(1079,9445872497403173912738),(1080,1139529467276443853),(1081,2751700997),(1082,140204713124060),(1083,122060287959175),(1084,140202229817479),(1085,945842243478126739),(1088,9335025395928627847325),(1089,262470492037476332793191841836),(1091,101167217746067),(1092,117110337872019),(1094,9335025395928627650708),(1095,138552692867125),(1096,118761685926023),(1099,140200551743650),(1101,1148557009912398008),(1104,8560262141533351903367),(1107,9335052421375286984858),(1109,46733808001044),(1114,12349513876),(1115,972894631258988692),(1117,1044961022799683748),(1118,136904768684213),(1123,9298203974172413624516),(1124,76171071437359852419358856),(1125,222108462858293),(1127,32040297760945562395926534),(1128,116011228922022),(1129,3557105669),(1130,118209647976595),(1131,1139538264443338957),(1132,74961370777932934717407352),(1133,77380587534779236272545940),(1138,454892702644117542),(1139,828732157337518167),(1140,101167217746053),(1142,69827377856604),(1145,116558702215221),(1146,572025878663061589),(1147,140754200363221),(1148,2751643665),(1149,507945),(1150,1148555905367113890),(1151,454892702778163205),(1154,120411020517526),(1155,6510329873),(1157,98966516178965),(1158,1787965337157812228),(1159,563003285440184340),(1160,1148554259388268664),(1161,138548935098421),(1163,1237012),(1164,8191286718314249896081),(1166,12349513892),(1167,56627600588807),(1168,16912220213),(1170,125906430894253),(1172,5838807047),(1173,98967321813032),(1174,1783483730447679532),(1175,563009333223923732),(1177,56631425687559),(1178,14610298737421724516418),(1179,572009384847597616),(1180,1139532766214004893),(1181,1148538865957093533),(1183,981897982156013608),(1184,55528894308390),(1185,382843355278901268),(1186,16711590021),(1187,46732801359908),(1188,16711590052),(1189,1126004372998078621),(1190,136901949825174),(1194,8560329672983143260247),(1196,6510329935),(1197,53332622876701),(1199,1139532216055480416),(1200,140204511707358),(1202,314468810091798109047516110877),(1203,1148555359906652350),(1205,117658214178902),(1206,9371909852130196578344),(1207,137454121820307),(1208,1139532216054579228),(1209,14295474323),(1211,2751758353),(1212,140754200363189),(1215,15905701936),(1216,65894242622850078675615876),(1217,60480052420678),(1218,88859811093664354722414601),(1219,77078245408419437501218966),(1221,7674638264415596716168),(1224,8117346603139205333137),(1226,118761685827731),(1228,136904567357624),(1231,314473646016437503046470615084),(1233,136904701567160),(1234,69825901404198),(1236,69827377872990),(1237,4649079464411789738028),(1238,1071953480082833553),(1242,1035944471051493460),(1244,463924093772226582),(1247,8449437547608159715461),(1248,1153061709118161007),(1250,140754468757724),(1252,76473819184912146277613718),(1253,60480052568102),(1255,101167217918085),(1256,69826236964912),(1259,8117310574342186369157),(1260,56631627399206),(1261,97318457376933),(1263,37782953658532082238308398),(1264,116558702747783),(1265,1126026365982359730),(1266,972895730905170070),(1269,16711876777),(1270,990910129817165981),(1273,6510313549),(1274,7248404528),(1277,2150190453584585897409895756611588),(1278,7382368301),(1281,12148048020),(1282,91812442480676),(1284,507951),(1285,1040453574143393942),(1286,15053020599039849799746),(1287,64079746868077093224218708),(1288,1010197459510404199903207759938),(1291,1130522268155822230),(1292,981899629007347752),(1294,123315119551121790901854274),(1295,53332421550148),(1296,15089828503949330661380),(1297,69825498669141),(1301,10469769269),(1302,1117015317564457080),(1303,1144034166146474110),(1304,4501460462632102674469),(1305,37480611379034499618013212),(1306,6510256205),(1308,127008492937429),(1309,7969930302377627287687),(1311,122060287959250),(1314,17114521813),(1316,122060220833942),(1317,8523669571),(1318,69825901404230),(1320,53332421566493),(1325,14831853662),(1327,9408965503957450621078),(1328,16913301571),(1329,68725986992208),(1334,5704589317),(1335,59380540940324),(1337,15089756444153316786180),(1338,56631426293839),(1339,1837514832556367876),(1341,1135029716073300092),(1345,1148557008368713906),(1346,8523702366),(1347,8523595835),(1350,56631627014151),(1353,207993875794555024665588318212),(1355,50583239319571),(1356,378344154771554310),(1358,9408974522153566978238),(1359,55528558764037),(1360,127008023158934),(1362,118210252128422),(1364,90716957876292),(1365,6308945939),(1368,104465551245351),(1370,1819524075560017961),(1372,981902380337037398),(1373,1148548762098712766),(1374,50583642480708),(1377,4685950412570168205333),(1381,122408425186410819356295234),(1383,1004420928631717972),(1384,1121517267924459668),(1385,140202162454706),(1386,140204713124076),(1387,140202162454709),(1389,9408965499558397796542),(1391,68725987065941),(1395,11073298449),(1396,959366236432547868),(1397,1139529467276009619),(1398,7859209291242790887558),(1402,118761685926095),(1406,1026922432013565992),(1407,138001461330070),(1410,972890232742617221),(1414,959367887847833757),(1415,9408979025202096021672),(1416,14026547292),(1417,14227832899),(1418,1468220762757849127),(1419,16040902799),(1421,9335047913926496157736),(1422,69827377815646),(1423,1035950524204638342),(1424,68726859538480),(1426,9335047913923944972316),(1428,59380137852945),(1429,6510313489),(1431,118761685311583),(1433,92369111253032),(1434,972895731307823254),(1435,6678478045741919027240),(1436,7859128219301800099880),(1439,1067408640581115924),(1442,136904768676024),(1443,136904567349432),(1446,69827377872958),(1447,15503335559),(1448,119860459266183),(1449,5704802357),(1451,990910679573217413),(1453,3557007382),(1454,53332018757661),(1456,990910679572783237),(1459,1148545463832297679),(1460,69825498636355),(1462,1031443076219551892),(1463,55529833930793),(1465,66498779337645340180627590),(1467,1139548160517644445),(1468,972895731106570390),(1469,1148538315932745878),(1470,1148557009912316094),(1472,972894631594926228),(1473,140754200338648),(1476,136903627808903),(1477,262472608100405034158728986628),(1479,139102651064525),(1480,118761685901447),(1481,9335169515514951745656),(1483,2751627281),(1486,1031443076219043987),(1488,1071984270166909094),(1489,74961259836229473207877752),(1490,7382630441),(1495,8228220748206714683528),(1496,8523710511),(1499,140199679279254),(1500,7248551953),(1503,122060220809414),(1504,140200082030758),(1506,32040297616812779986280454),(1509,125908511531156),(1511,139104998924305),(1515,122604070322279),(1517,563003285574426644),(1519,1031445275242807444),(1521,8744801644812892143752),(1524,15906668685),(1526,17181909161),(1527,1130524467044843668),(1530,69825498677335),(1531,1148557009912447198),(1532,105181121517887267174752284),(1535,722987208006830026910370938884),(1538,69826371084375),(1540,2576128491667288936085707345477676),(1541,1022438075987951764),(1542,6510329933),(1545,130857387729111),(1548,69822255232231323395088406),(1553,119860593524832),(1554,262474421489161483201370275844),(1556,454892702778335252),(1558,116558701961237),(1561,69827176529999),(1565,9408965508355497230498),(1567,454917444138770437),(1568,876585),(1569,6375989296),(1571,69827377815614),(1572,137454121795765),(1574,46732801130504),(1577,8523726907),(1580,37936372719621),(1585,224857241853998),(1586,77078245372382394145046678),(1587,7342691439533838475398),(1590,262472608211103519599787155502),(1591,6778798125),(1592,2150190453584401461496005454520324),(1594,309517049676330112222436474926),(1595,97318457409577),(1600,15089616805076205092868),(1603,26391030702085),(1607,9335115471763895337054),(1608,2751758344),(1610,314468808837257363755238744070),(1611,9297974255951700541564),(1616,53332488593477),(1617,6375989289),(1622,1139536613564719249),(1625,549702807839382182799021940878),(1627,10847149439983603220503),(1630,7342632901535245418628),(1631,222108462784558),(1633,92369446740008),(1634,6494042131851214160008),(1635,56631627382820),(1638,10134134837),(1639,262470492037476332793191899182),(1641,68726255288356),(1642,783720904035377307),(1644,15369412777),(1646,1842018981268070406),(1648,138548599619708),(1650,1121523313157079124),(1653,9335174024610190196823),(1655,136349911810101),(1656,1153060609606721693),(1657,5704687638),(1660,140204511576175),(1663,238717171281338376),(1668,1076464776895651990),(1671,168797668231353643618488548762674710757380),(1672,75564874290398735776366749),(1675,1044961022799421573),(1681,140754603188431),(1683,126454307012661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752164 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e17182290e6d 0x1fa402b8ceb1005 0x1fa202bc1291346 0x15c401800b1346) (w 0x217a02bc03719ca 0x802075c5e308c6 0xd24231862105ee 0x1cdc06680eb0aaa)) (q (w 0x200c05087e905b6 0x15c158800905ba 0xde053852b006e 0x15e25c84c10709) (w 0x283a050c2dd043d 0x3a2053c73301e6 0x3a2066c00b05ba 0xa62075c00b17b6))) (q (q (w 0xa0209ec27f01e2 0x118421741718992 0x12a419942018812 0x3d412d42298026) (w 0x195a11ec23d15d6 0x4ac3ec428185b2 0xa7e25f87348257 0x2602166c019060d)) (q (w 0x330c3c940138026 0x7600e82cc85ef 0x1e12009c0190025 0x118c3eb401988c6) (w 0x119419e42cd88ca 0xc9e24d8218860f 0xcce25c84c10039 0xcd625a84bb0039)))) (q (q (q (w 0xc4219ec4df1845 0x10bc5ab84870186 0x17141d083908187 0x12742b643118b7e) (w 0x17cc27c839906e2 0x60c53743458b2e 0x139404a41838afa 0x2d8204ac01d0a76)) (q (w 0x824218434d897e 0x1e22104c601096a 0x13a430b435f9706 0xd9e4e7800886c7) (w 0x24621c1c4e918c9 0x175c219438589d2 0x126c6508446871f 0x1e3439581d516ba))) (q (q (w 0x116c08586e48723 0xe4e22f885110ee 0x180426f88770185 0x117c5c7816b127e) (w 0x14fc58d87850812 0x30e3c187490f26 0x173c2e68507128d 0x32b449f439981ce)) (q (w 0x4843c243a188fa 0x111a1e1c783076b 0xfcc64043d381ce 0xb7425943e1941a) (w 0x6e00d800887df 0x2ce41db840d013d 0x231c14385210dca 0x154427e832b1a2e))))) (q (q (q (q (w 0x2a640148cd2850f 0x144868071023e 0x162bc821b126a 0x143c482870251) (w 0xf9c38581210f06 0x1e343bf83ed07e6 0x1e4429583e50c12 0x1d7c3724005806e)) (q (w 0xa62048b81075a 0xa40188baf127d 0x15043af88910dca 0xa622f840908aa) (w 0x11e4014832d0751 0x2cd420484550e92 0x2d5c1d4402988be 0x1d2459a8029085e))) (q (q (w 0x22014c40908be 0x3de16e803181ee 0x1e0a094c60905ee 0x90a143c79314c6) (w 0xca403c80430332 0x2cdc0b080850dca 0x1c2c17b887911aa 0x1e5414383e507e6)) (q (w 0x10e3c9892b08c6 0x1884324834506bd 0x1e2c3c6877f0086 0x1e4c2318439006e) (w 0xa1e14a80088087 0x118420481291701 0x1a5a021c7930086 0xb743c980090252)))) (q (q (q (w 0x1a5c49542958f26 0x3ac3c243298f26 0x1e0c19480d3068b 0xbda021c043052a) (w 0x139422d8351166e 0x240898905127e 0xd46021879305ba 0x5721afc94d0011)) (q (w 0x1e0a1d6c15f026e 0x4a606983450252 0x4a421c801906a1 0x14ec4f241298f26) (w 0x44c3a48905127e 0x24fa021c04308c6 0xd4623c834589ca 0xca213fc27f0011))) (q (q (w 0x251400441298252 0xfee49b83048653 0x104e410802f0fbd 0x7ce0f7829103e5) (w 0x220ccc1990011 0xa4c004418d831a 0xa5e14b80088527 0x22214c8330011)) (q (w 0xa6400442b18562 0xa6e14d80088533 0x3ea219c84d0011 0x3cc00440fb850a) (w 0x3b6076800881e7 0x22078c0f10011 0xa4400440f981f2 0x64e0c980088523)))))) (q (q (q (q (q (w 0x220f3c1e70011 0x9ec00442af855e 0xa36146800884f7 0x220cac1950011) (w 0x67c004419b8336 0xade14282b6833f 0x220d0c2850341 0x2524004444f923a)) (q (w 0x11b645a800888a7 0x2223cc8e90011 0x26fc004448392f2 0x121e4408008890b) (w 0x2224fc8d50011 0x2c3400444a19406 0x12ce57480088957 0x2225cc7070011))) (q (q (w 0x2bf400444bb961e 0x141e56b800889df 0x22284c9ed0011 0x2494004450b966e) (w 0x145642880088a23 0x220fcc1f90011 0x1dd4004451d96e6 0x14b657680088a4f)) (q (w 0x22298c7d50011 0x325c00445399392 0x136614284d88a7b 0x222a0c2851215) (w 0x221c00441318262 0x155666c80088a9f 0x2228fc51f0011 0xa1404745579a2e)))) (q (q (q (w 0x7c60f88008811f 0x222b3c76d0011 0xa141a941ff83fe 0x15a6624800886a7) (w 0x220d2c1a50011 0x814004456d9112 0x82e1058008840b 0x22116c22d0011)) (q (w 0x5640044207840e 0x15362a6800882b3 0x22142c2850719 0x4f4004438d917a) (w 0x29e0538008827b 0x221c9c3930011 0x944a1400983e6 0xdc3ee41f3804e))) (q (q (w 0x165c2e5457d8fc6 0x3164398458d89f2 0x43c08486fc8b4b 0x12dc25e801c8b57) (w 0xaec11a88588b67 0x2d3461985bf0b02 0x16062f981e51352 0x476322811d0c85)) (q (w 0x16de2be800b0fd9 0x4be039812f0f99 0x10d22dcc9910261 0xb4c0c245c984f2) (w 0x17865b08ba2830b 0x1796204845f107d 0x17ae55587cb06a9 0x87a074c00b01d1))))) (q (q (q (q (w 0x1aac37845f18036 0xb6c14f87f48beb 0xcac142829f85ba 0x14a22fdc7d70ab6) (w 0x1aa22fec55f032a 0x165c2e1425784ae 0x18161fb8a3a8c07 0x4e206840b0025)) (q (w 0xdd402a80530559 0x17602e827c8c0f 0x2aea0fdc00f03f5 0x174303427d89d2) (w 0x1f32305c2f50c0f 0x7e60fc853101e2 0x1812077c0ef1739 0xadc154453180e6))) (q (q (w 0x14e029807500aa 0x12fc307c2dd1051 0x3d402987cc8c2b 0xcac30a81651816) (w 0x177c02946178bba 0xcac30a842f0196 0x12f425f88c680a7 0x6840e3875b02ca)) (q (w 0x22ec29080330456 0xcac30b805306de 0x185628b84a080a7 0x14a430bc17703a5) (w 0x79c3c882650c2a 0x9fc25e84bf118e 0xc4031832b02ca 0x1f3213fc36f00a6)))) (q (q (q (w 0x14a40cd80330c16 0x12fc46385dd0c2a 0xc41958011097a 0x9fc1b5836f00a6) (w 0x5dc370875a86d7 0x82c45d855700e6 0xdbc13f836b1816 0x14c018832b0022)) (q (w 0xbb44e0882a84ff 0xfcc3e886030b86 0x205c09782650e42 0x15441b683650f22) (w 0x2004463864d03ce 0x22dc25f85df0bb6 0x3bc21b8b6d071e 0xcac029803104fe))) (q (q (w 0x7e2077ccef00a7 0x2caa097c79100ea 0x4f209ac11f026a 0x1f340f3c2650c2e) (w 0x4d4390807900e6 0x14c3a08063025e 0x224412d405381de 0x4be171882881df)) (q (w 0xec2029c0531001 0x3c412d413581aa 0x32f20fccbcb0a2a 0x4400a800d04f6) (w 0x10341b0820a802b 0x14b428e84371816 0x561958011002a 0x9fe2ef8427050d))))))) (q (q (q (q (q (q (w 0x113c28d843b025d 0xdae216809286cb 0xd9601883650e81 0x15dc2e2436d97be) (w 0x99417188290876 0x23221b7c0310e82 0xcac2fe81f1075e 0xebc1b78790875f)) (q (w 0x2f7c1b6837507ca 0x54029832b04fe 0x10dc1b2837684ff 0x14c195801504fe) (w 0x181419a812e802b 0x2e5c3a087cd0e42 0xc407c80f10856 0x14c195846d01a6))) (q (q (w 0x22440fc412f802a 0xedc464427f88be 0x1e442af85fd03e2 0x14c1958015025e) (w 0x10ac02f87cc802b 0xa6409e800901f2 0x261db8593044e 0x3e421588a10f99)) (q (w 0x17e5c98299027a 0x17f40f485dd0012 0x14c195855f032a 0xa6401886f28013) (w 0x14c195805f1052 0xdd41fb86e080bf 0x1b40f3412f868e 0x243c883f70e42)))) (q (q (q (w 0x19c0358b8a827b 0xce40b781e709ea 0x82c059813d06ea 0x2f2c5c987f3025e) (w 0x66c14885170b26 0xcac008805f02ee 0x54029881d0f96 0x243c888010912)) (q (w 0xa3445d405f876e 0x30ec325412f8bba 0xdd209ec3d907b6 0x2e4c30c813d1622) (w 0x20020b7c8010912 0x16cc37941e788f6 0x13141a3824e83e3 0x20a40f3837503e2))) (q (q (w 0x17540cf819b02de 0x4bc02f85210a52 0x54029832b0022 0x108c30287cc80bf) (w 0x4f41f1412f881a 0x4c42d6809b0c86 0x200452d84c7112e 0x131c04d83e2827b)) (q (w 0x23f41b085ad09e2 0x2fd4415813d071e 0x7c426284891002 0xcac008882903ce) (w 0xa445e587f30336 0x58a04dc05f002a 0x17fc1028383025e 0x133c415889704f2))))) (q (q (q (q (w 0x13c425f8b931002 0xa445e587f30136 0x440cf819b0a26 0x122400a80530656) (w 0x20a202fc05f1002 0xc4250409b8de6 0x17c250409b8136 0x1f343028720825f)) (q (w 0x3e4078842b172e 0x26c5c9812f01a6 0x243c880530656 0x102413f400980be) (w 0x40c1aa836a80bf 0xabc3c881190b0a 0x1f2c06980310e82 0x1d1c3f98015103a))) (q (q (w 0xd5404940158012 0x10b443981031016 0x26c09a81188137 0x26e4398929085a) (w 0x1fcc40e87cb082e 0x4be3c880090e8e 0x1c8422284c70b91 0x4bc1fe874111f2)) (q (w 0x1e4400887470fe6 0x177c14c819f0336 0x4d6004801517be 0xbd4156894b0b05) (w 0x66c3e681350202 0x10342eb8299033e 0x2f7c09785df0e82 0x4be0088009002a)))) (q (q (q (w 0x302c097819503d1 0x2004004832b002a 0x1614494830c8013 0x4be3078008802b) (w 0x166419d89830885 0x2bfc30d4135899a 0x4432581df05f6 0x4f60db812f097e)) (q (w 0x1dac2ee88d710cd 0x6dc09e85ff176e 0x4bc25f80110202 0x5943e680230abe) (w 0x4f6010812f097e 0x38c09e82170f21 0x4f60048cef0012 0x5be5db85df17bd))) (q (q (w 0x1dac58b81bd075a 0x4413c896105fe 0x12fc0b287cd0bfe 0x99c2e14195825e) (w 0x205c3c887210b2e 0x15442af83e507ee 0xd0c415837706e6 0x1d1c22f8b930bca)) (q (w 0x79e09780530656 0x4bc25f8b5b0e81 0xbe415b41f18012 0x92c5ef8c0b11a2) (w 0x1dac17f896101ea 0x24195801104f2 0x4bc2ff810103e2 0x133c2cb886c8417)))))) (q (q (q (q (q (w 0x85c105882a842f 0x1fcc04788170202 0x37c3a0880103ce 0x82e0978009122e) (w 0x5ba113c3f70039 0x6543b580f50496 0x7c4105801112c2 0x1d0410b882b0bfe)) (q (w 0x4bc047881705b6 0x2440081e70fe6 0x4de09b8cee82df 0xa9c15b81d703d1) (w 0x2f7c60585df176e 0xa9a0cac2ff0656 0xf6c429843d056e 0x2e4c25a84bf07ae))) (q (q (w 0x261c0af8137032a 0x17fc4b082ff162e 0x4bc004808f00a6 0x14e0f387f30416) (w 0x196c02986db1055 0x1f2c0b781050206 0x79c3f9813d103a 0x162441840538012)) (q (w 0x4bc00485ff1222 0x207436d882b00a6 0x1f2c09e8aab0cb6 0x24047881707d2) (w 0x1fcc02984c7025e 0x1e412d405383ce 0x4de16d835e825f 0x1e445be874f06c5)))) (q (q (q (w 0xbfc304800b0a7e 0x4cc17b413d8f0a 0xadc0cc84a082df 0x1b942ec80f510c6) (w 0x6fc0e18a9d11fa 0x5bc39589730e92 0xb243c88785005e 0x16542b2419585fe)) (q (w 0xbc0ca878b1396 0xb240d487910f0a 0xadc018419585fe 0x175c2ec809f10c6) (w 0x3dc29f409f897a 0xb7429f40f7882e 0x1e442738785082e 0x4c4045814e837f))) (q (q (w 0x309401086e5037a 0x6fc2b483fd0886 0x1d243c683251816 0x12f41ce82ff0592) (w 0x131c278848d1556 0x3dc04f84170a7e 0xbc0b7872b12e6 0x1e1c1b184e70f0a)) (q (w 0x53a045c78b0f22 0x22c0e186e50112 0x1cac4b984bd01ee 0xd8c3c2802f02de) (w 0xbfc164879109ce 0x22e074853e8113 0x301426a89df0b01 0x22c3bf878d1352))))) (q (q (q (q (w 0x311c2cb82ef05e2 0x123463a409f8116 0x1e3413b8bf5150e 0x133c007859f0efe) (w 0x3e04585f30f0e 0x27c27980050f15 0x1124082808b099e 0x163c384cf001e)) (q (w 0x4c2007c46b0f0d 0xc404fc2990336 0xb743c481bd04f6 0x2240ca86e50592) (w 0x202c01082ff12e6 0x10e43bf87490202 0x11240118a728113 0x303424683890112))) (q (q (w 0x1dfc3c68aab09e2 0x1cac3ca808b0bc6 0xbc3c3800502de 0x61415a400f801e) (w 0x8c4045877f0f1a 0x1cac3ca87490262 0x1e1c017800502de 0x3dc0cc829881ef)) (q (w 0x6f404f40f784f6 0x1b940ca82c90f12 0x1d2413d80f71666 0x46406984c70bc6) (w 0x3c4b9879505fe 0x10e4002816f0e56 0x3e04582dd005e 0x1cac00780890569)))) (q (q (q (w 0x1e34002879502de 0xbc04585e30efe 0x137c1a240058f0e 0xf8c04c870a801f) (w 0x1e1425e85088113 0x14ec1c9408b800a 0x1e143a4808b001e 0x1422045c2dd000a)) (q (w 0x143c2808b096e 0x22e30482f705ba 0x1e4c58d83430051 0xa600287850116) (w 0x21dc1a189950dc9 0xa45ab800f0186 0x22c3c9845f10e2 0x105c00287850812))) (q (q (w 0x741048454800b 0x21c457a8891001e 0x1e4423084090e92 0x10c3c3400f800a) (w 0x3e0028791001e 0x143c8813d0251 0x4da014c787001e 0x21b4318810105da)) (q (w 0x1e1401b878b0b2e 0x10e0028791001e 0x1e543c3800f12da 0x20c05440298052) (w 0x1cc0b08a19086a 0x24e459989070e16 0x1194065834d12da 0x1cac25f8875001e)))))))) (q (q (q (q (q (q (q (w 0x1d243c381290052 0x2c92014c0050f22 0x131c1c682850086 0x21743ca832b0052) (w 0x143c884650ab6 0x10c09e87948117 0x1cac01484c7001e 0x18c46298c948153)) (q (w 0x30e2cb8183053a 0x3de2ff864719e1 0x32c02280c30f2a 0x1e143c680a9097e) (w 0x131c01b878b001e 0x22c3c484650052 0x1caa007c0050f22 0x12ec28f87950086))) (q (q (w 0xa4263800f0562 0x1e1c00287910116 0x160028791052a 0x9ea007c55b0719) (w 0x144552866305b2 0x63c0d4823905da 0x1e343ff8a870c62 0x1e0c07487850b2e)) (q (w 0x1443314029800a 0x14612f89fc8087 0xae2014cb1d0051 0x33cc06984a1033e) (w 0x143c181010232 0xadc28584a08117 0xa0c54182a70a2e 0x162c2f187950626)))) (q (q (q (w 0x58412140a98822 0x1b92061c08100f2 0xff420f40a98152 0x1bc2718027058a) (w 0x33745bd811f127e 0x1dfc3a480450696 0x4de33480050f06 0x10ec054858b0185)) (q (w 0x2834656808b026e 0x1c2c24583e50f26 0x241c27884f315be 0x256c39581210f0a) (w 0x1e0c3bf878d0bc6 0x22e0148795000a 0x22c3c888750251 0x1282014c0290f2a))) (q (q (w 0xa43c3408b833e 0x1456f87828053 0xdc1da87908153 0x229a061c0050f06) (w 0x24fc109840f025a 0x10ec5b386370b16 0x13f446b80370c96 0x304c125874903be)) (q (w 0x1e2c2a880c30a32 0x1e1c4ad872b0052 0x2a43c980050f06 0xd241cb40298f0e) (w 0x1d2432581de8153 0x13f446b893f074a 0x304c1258551006e 0x1e4a054c0a90a32))))) (q (q (q (q (w 0x472054c0a907de 0x30e01b87d105da 0x1e1a096c0d3050d 0x4de00287830932) (w 0xbc434c8acb0f0d 0x165c0f28c470576 0x17cc110877f0f1a 0x1e2c014813711da)) (q (w 0x2c543f841378152 0x1a4431685730d7e 0x2ec418f83030782 0x10ec2bb89d10b7a) (w 0x178c21c878d18a6 0x8cc3f8413d8b2e 0x4f4014414f846a 0x4dc3c980a90f16))) (q (q (w 0x131c2ed8a3e8153 0x1e4421c80190052 0x131c51f41378152 0x1e4421c80190052) (w 0xcc18d413d8152 0x5be197855b1096 0x149429d803317c5 0xc54197852102de)) (q (w 0x4f4208840f165e 0x1e4400c855b026e 0xa426387490152 0x4a43c340a98872) (w 0xe4424d81ec826f 0x4f600287830e56 0x136c0b7c3bd0741 0x1e4c2ff8bcf0e16)))) (q (q (q (w 0x13d4531848b092e 0x1e5421c877f0f1a 0x2a40028783027a 0x8920c7c0290f0e) (w 0xf4c385819f0a16 0xf042768a3507e6 0x1e34006832f031e 0x1e1c0028783027a)) (q (w 0x774372418f8052 0x127c55e80d901ca 0x1e341e984db088e 0x10e400287830efe) (w 0x4f428084ed07da 0xec01487870152 0x10e4014877f0f1a 0x143c180a90f0e))) (q (q (w 0x1b5c621403b831e 0xf04531879302de 0x1e1c0028783027a 0xf0a014c03b0052) (w 0xa41da403b800a 0x1e42054c0050f06 0x1415080a9026e 0x43422e40298052)) (q (w 0x22c37240a98822 0x1cac09e895a8117 0xc2206cc0050f06 0x106c20e839f01ca) (w 0x39c43d808a826f 0x22e002878301a6 0x4f6210839f088d 0x44c5df834b0115)))))) (q (q (q (q (q (w 0x134409b83fd027a 0x288c2788785098e 0x14043c68bf509ea 0x143c180290912) (w 0x28d4223408b81b2 0x1e344ad83c103aa 0x1401487830912 0xa424484f50e56)) (q (w 0x22c273879482df 0x1e3451a83d2831f 0x122427a84f10782 0x65600287830052) (w 0x1c2c069822d0149 0x1d243c683f3027a 0x122427884f50782 0x9ec00287830052))) (q (q (w 0xec0b7818f032a 0x2c00c8b828053 0xa43c881290c8e 0x143c1808b0f2a) (w 0x12641b840198f0e 0xaec10740298f26 0x17142e18c43047e 0x286201dc4f3060a)) (q (w 0x1e4c01d86d708fa 0x1dfc27a84990916 0x1e0c3c380190f12 0x29ba045c3e5000a) (w 0x1b140bb85cb0b6a 0xf4c0698cdd0942 0x1dfc3c684f5088e 0x1e0c27c8467146a)))) (q (q (q (w 0x4f600c8789000a 0x1afc08c833f196d 0x1d8c350868f19ba 0x13e4233813d0916) (w 0x643c4877f0f1a 0x143c18a350872 0x30c044413d877a 0x22c09e878b0b4e)) (q (w 0x1aba044c3430f0e 0x2cc32740c38462 0x94c36b82690d1a 0x11c24583e10076) (w 0x33cc0e0811f0432 0x1dfc3c680e70732 0x143c180190f12 0x16f41e586a08077))) (q (q (w 0x1bc1f0866509e6 0x86402380710916 0x1c651a8119023e 0x1c406981610771) (w 0x2f3c30e870b0aee 0x1e342ff80890666 0x143c187890efe 0x179a044c7870032)) (q (w 0x15e45318adf0436 0x2aa425040b3946a 0x15dc03880d30832 0x2f3c27883330c3a) (w 0x17fc04484c709c6 0x22c01d80b30f26 0x1dfc3c686210f0e 0x143c180190f12))))) (q (q (q (q (w 0x14ec122403b8872 0x130419989db06a2 0x127c46d868d0942 0x34c0738a1902c2) (w 0x1d245dc80710e16 0x178c32580190f12 0x143c1803b08fa 0x2efa038c78d0efe)) (q (w 0x13042eb83510a76 0x192c3a4861f0c32 0x15dc01d847d0bc6 0x143c1802900e2) (w 0xec3ca80190f12 0x1dfc3c6807e8053 0x1e2427c80050f06 0xdc3c585970032))) (q (q (w 0x1e5421c80290f22 0x1e4200cc7870076 0xa843c381290786 0x1e1c06c80050032) (w 0x15ec32f8a76800b 0x66287850d004e 0x9e469865b1569 0x79462982f11811)) (q (w 0xb842cb8c47163a 0x13541e440298be6 0xe1a01dc52f0b42 0x155400240718b2e) (w 0x22624c892e80ff 0x22e16180b70e85 0x2ce3f3800b0fed 0x66c2d582f5054d)))) (q (q (q (w 0x1d7413d844f0652 0x247c01340b78562 0xe2c1ca84c281b3 0x27ec06b8c288253) (w 0xa942d582710042 0x6a418282ed0556 0x1fbc167818311ca 0x1fac10f82650f66)) (q (w 0x4f600280370fda 0x5be09e855b1135 0xf9c0c7c6c70db5 0x165c24b848b174a) (w 0xfb406484f0832b 0x2dc0ca81998b86 0x1fdc2cb8999059a 0x1ecc3f7813d02de))) (q (q (w 0x1413280370fda 0x1ecc3f78198816f 0x1fb42cb800504ca 0xcfc526413d806e) (w 0x60c0d686910d7e 0xf9c2fd87eb11ca 0xc1427982ef05e2 0x1fb4002819504ca)) (q (w 0x5be3f787b3006e 0x4f40b784ed1749 0xdc3f68597000a 0x16541e78bf6827b) (w 0x191c56a85770b7e 0xac409e87f70bfe 0x1fa40028265016e 0x4f63238bed016f))))))) (q (q (q (q (q (q (w 0xd7c0b7c10904b5 0x63417a819b8972 0x2dc3ae84530652 0xb3c33189a4837b) (w 0xbc43c741bf9412 0x13e42cb82cf037e 0xc03741bf808e 0x6fc08f41c3820e)) (q (w 0x6fe073818319e6 0x26426381250925 0x122419984f107ee 0x158422881b3035e) (w 0x4960b0807d0566 0x6be0c8826d03e9 0x1f40d782f50249 0x322092c5610566))) (q (q (w 0x1c541f984f3146a 0x1d7416d8735024a 0x27ac16681bf0fd6 0x4f43fb81bd0fd2) (w 0xdc3f680b7038e 0x2ae205bc7ef0f66 0x4964b3864509d2 0x14ea09ec4e50679)) (q (w 0xd2c2048b8f0412 0x6f63bc8c62835f 0x74a0dfc3a30829 0x6c60bf88e50362) (w 0xafa0eac98503a5 0x3b40a241d79356 0x138c00e40ed8246 0x12fc02b414589ba)))) (q (q (q (w 0x776074844c80af 0x29a0efc0e90825 0x44c2d540a78966 0x7a616a85b683cf) (w 0x3a20f6c0f50451 0x118411e41f195be 0x82617180e883eb 0x312105c0371539)) (q (w 0x4436440c5818e 0x2b60b080ac818f 0x4720a7c237029d 0x1384093411d806e) (w 0x56e246815a824f 0xea10cc1610b71 0x23d4074403b8676 0x39607281f2844b))) (q (q (w 0x120f9c4f908cd 0x634002422984da 0x8ce2b08004831b 0x1211ac5530009) (w 0x156400242378abe 0x91615980048487 0x12127c26b0009 0x1d4002407d80fa)) (q (w 0x64e0c9800480eb 0x1212fc2af0009 0x6d400241b38366 0x6e60dc8004836b) (w 0x120c8c1910009 0x1ec0024197832e 0x6de0db800480f7 0x712002c1ef0009))))) (q (q (q (q (w 0x71c0d141c5838e 0x6860e381a08347 0xada0f7c1c70ac5 0x38419341c7838e) (w 0x149411581a084d7 0x6e42a441a18a42 0x9de494802684db 0x38c08d80250515)) (q (w 0x2a340248c4c804b 0x9e653a84728093 0x19f432982750311 0xa160db825a84ff) (w 0xa3618085a90239 0xa460b986110cb5 0xa5622e835b08ad 0xa7620e85d11851))) (q (q (w 0xa860cb832f0d99 0x117c44688910bc1 0x712157c409097e 0xbc0f440918122) (w 0x19aa159c439011e 0xaac15482ed0bba 0xade0dc8c190202 0x12e025804f0235)) (q (w 0x13e28a81a50e01 0x13fc14184810a75 0x9bc14a8701166a 0x1d8419683250752) (w 0x2d820d2c4091122 0x2f2c3ec42958952 0x200a15cc0d301ce 0x9142f640f781ee)))) (q (q (q (w 0x65c34a42c38466 0x59a0cbc23509fa 0x13a0b3c2430692 0xce4526404f834a) (w 0x22440fc804e834b 0x176c0d0404f8812 0xa9c12381c48343 0x91e141810d02ae)) (q (w 0x218c43082830509 0xb162d980ac850b 0x63412d88970971 0x8cc23f42c98326) (w 0xb0a17bc4390256 0x91417b42c388ca 0xcac0d082f285ef 0x31429d42f38ab6))) (q (q (w 0x2e3c568825b0ebe 0x11943b084091122 0x24217cc03709fe 0x8a41174091812e) (w 0x148a117c1910106 0x113a0c8c58b0322 0x139c52f42fb831a 0x6dc08a854c861b)) (q (w 0x97c17d411584be 0xbfc08980b485f7 0x97c28340b589ce 0xc6e19186b2862b) (w 0x3061ee80c10039 0xc2218fc5df0531 0x61c05f85c3077e 0x9fa193c6af0606)))))) (q (q (q (q (q (w 0x1bc3578665030e 0x47c16c80e5008e 0x1b9c07382cf19e6 0x188417686450b2a) (w 0x139c5a9843901ba 0x394023806e84ff 0x33cc465811f0cce 0x10e406e87d101ce)) (q (w 0xc340b0871a867b 0x19142ca81130dce 0x139c19e82ed04fe 0xc9c465427f8bfe) (w 0x1bc20f848b0cce 0x19cc37384030c22 0x28d407280470b2a 0x47c16c82cf12c2))) (q (q (w 0x9fc2a081190e76 0xb6c27380770bfe 0x10e406e86210bc6 0x1dac3fc427f96a6) (w 0x1f443578231030e 0x1cdc0b081390e2e 0x2c5c16c82db02be 0x19342ff830d12c2)) (q (w 0x139c05a82ff0226 0x178c13f87fb059e 0x10e406e80110c42 0xb43418188816b) (w 0xb620e841f092e 0xbfc13fc113130d 0xc9e2ff8621159e 0x1c4c19ec5950dcd)))) (q (q (q (w 0x1884567816112c2 0x1ccc2ff83270687 0x1f642f1807705b6 0x13e413c40b5816a) (w 0x100c308802d0916 0x11c339827508de 0x33cc08f8a3501ca 0xb616c82cf01ce)) (q (w 0x4843f487ed0fde 0x8ba05ac0b516a6 0x1d2c27a40e58b16 0x8be1f98bb909e6) (w 0x13a404c80cf1965 0x584093801d01ca 0x1f6c5e78713195a 0x39617f85ff0022))) (q (q (w 0x8bc03780d7023d 0x32fc63186670cb6 0x29d40e081f3030e 0xb6c39980e509f2) (w 0x223c3ef87dd0f5e 0xa82037c0b50fb2 0xcfc11d40b5846e 0xc52072c4f903e6)) (q (w 0x122c09f422f80de 0x2ee459585990442 0x4b408c42798dce 0x9ec17d87c10202) (w 0x4843ae806f04be 0x1834188412d845e 0xc7c22e42a18922 0x4461a5811113c2))))) (q (q (q (q (w 0x6cc12d84290261 0x218c152805b0212 0x1bc13d825f05fe 0x1f6a0d9c12d0eb2) (w 0x354242890d03e6 0x464011825b01a6 0xa94080805b0212 0x9ec12f82ff10c6)) (q (w 0x10b409a8a51126a 0x1f6439987af0fbe 0x1f5c3ee806f0366 0x1642011c12d045e) (w 0x17744e2861d0c72 0x16e2ff85490a96 0x6e413685dd002d 0x1be01183490486))) (q (q (w 0xa3444b85df1a21 0xccc00e893b09c2 0x1cd42ff819111ae 0xb745b380e90376) (w 0x8c121801109fa 0x2aa06ac06f05b6 0x16a400287150452 0x177c4228177179e)) (q (w 0x19cc156846f0bba 0xbfc03180470202 0x70408f81190bfe 0x1fac16e83990376) (w 0x4409087e90f66 0x35407380230372 0x1603780230486 0x96a055c0e70111)))) (q (q (q (w 0x2c203ac07500f6 0x2c60b080830452 0x97c06ac1b91781 0x14096c02304f6) (w 0x6463048076800b 0x1f5c011852b0565 0x1bc0a6800500de 0x93c1284005825a)) (q (w 0x16a40da8301012e 0xbf46848c3a8047 0x18435b406f8406 0x18615582a70c8a) (w 0x1abc1888187027d 0xb64167848b07ce 0x182418284f109e6 0x2d4c132800b01ba))) (q (q (w 0x1860378060825b 0x71c17f811309ce 0x17fc00280110bc6 0x584263898680df) (w 0x28d438a8101025a 0x1cd40738b9719e6 0x1fb43f482ff05b6 0x18842ff800b00de)) (q (w 0x178c03b400b800a 0x2e005814d00df 0x1de14582c10841 0x712030c5d900c1) (w 0x24404e4097812e 0xc341ee815d15fe 0x36c30840918226 0x24617f8090813b))))))))) (q (q (q (q (q (q (q (q (w 0x1914156824b0389 0x175c2ef805d80ba 0x16fc2bb843a81b7 0x11742ef8862825b) (w 0x139c666814d8692 0x178c00281c70016 0x6d6656801c8367 0x70627e855111ad)) (q (w 0x2504199876b0fd5 0x1abc1188239009a 0xb3c16c8305033a 0x18842ff826505b6) (w 0x1c543f7800b0022 0x4840d980e7172e 0x154403b41f3800a 0x243c2bb87eb0ba2))) (q (q (w 0x6ec24c80ab0a86 0x2c3f480e703e6 0x2e0d980050242 0x8842c385f505d5) (w 0xaec32285950b7e 0x99451a830505da 0x1dc280821e80ef 0x17fc00580050872)) (q (w 0x4a406185b080ef 0x16542df85770c3a 0xc1416882ed0c8a 0x188403b813305be) (w 0x17fc0028c4104ca 0x2ae376858680ef 0x28cc17581870d4e 0x170c2df83a30442)))) (q (q (q (w 0xbb415d86450b2a 0x3104061c265060a 0x1fec00585ff000a 0x1844339412980ee) (w 0x16fc2bb861d0912 0xbb403386450b2a 0x4644398305023e 0x1dc3db812901c2)) (q (w 0x17fc00282650872 0x4a64fa83f480ef 0x287a03bc4e700ed 0x88409f85870dde) (w 0x4fe2e185bf07ce 0x4fc2ca8a7b0c85 0x29b42808a3505da 0x1f3c326821f060a))) (q (q (w 0x178c13280771006 0x1421c800b0c42 0x740e0821e80ef 0x13c458984db08d2) (w 0x16fc2bb861d0912 0x4741f385950b4e 0x28d418282ed00b2 0x99403b84390c42)) (q (w 0x17fc00580051882 0xff450541b389ce 0x15d408c841d0202 0x15dc30e84890666) (w 0x4742ca85a70b7e 0x99418282ed0bfe 0x6cc03b800509ce 0x10e42f880768367))))) (q (q (q (q (w 0x140d988030016 0x10842dd85a480ef 0x243c20084990112 0x1ee40f5408987ce) (w 0x182403741b38d66 0x3cc4eb829880df 0x1be037807683d7 0x139c03bc1610121)) (q (w 0x1654656812483e7 0x9e409f85ff0e2a 0x140413287b30376 0x1409087e90fda) (w 0x34c118809e824b 0x298c17080890d5e 0x9ec0088621024a 0x87c17682bb146a))) (q (q (w 0x1fa4132830514da 0x22600281210fde 0x1cd4621849b0ab9 0x99451a8089007a) (w 0x1409087e90fde 0x1bc3f4800b0be2 0x9fa005c0050242 0x17fc3108acf0686)) (q (w 0x1ccc18282ed0fca 0x2c002826505b6 0x2b3c089814c807b 0x18842f181c7007a) (w 0xf6002800b0fb2 0x4cc65681450185 0x5dc088406f8bfe 0x8c411c81c5039a)))) (q (q (q (w 0xb7c56786af002e 0x1c4c3ee806f0e66 0x2f3c15d821f0be2 0x188401e827b060a) (w 0x9943ec84390fbe 0x2c3f285ff000a 0x27ca01ec5e30322 0xfb42c3406f893a)) (q (w 0x8fc0c382570b7e 0x1f9437886af0566 0xb7400a82d9059e 0x1ebc3ef8265060a) (w 0x2edc04b81548113 0x2c1412d82830246 0xe1400e815106ae 0xd5c5824097824e))) (q (q (w 0x1e40408149003a 0x25c087810904b6 0x18840444097824e 0x2c3eb80050fb2) (w 0x2ac2df4089807a 0xbac11f81870d4e 0x1f6a04fc2bb1466 0x4c453780cf036a)) (q (w 0x27c10a8221043a 0x442958161024e 0x2f3c389830505da 0x1f7c3d7809b0e66) (w 0x22402c83ed0fae 0x99401e87e50bfe 0x27e00587d9000a 0x13405380570929)))))) (q (q (q (q (q (w 0x1ccc04f87dd169e 0x1f7c5e7809b0e26 0xf43ec87d70f5e 0x1f942ff8089000a) (w 0xafc5ff409b8016 0x614643823f0472 0xad418b82e10d0a 0x288204fc265060a)) (q (w 0xf9c1f68a0d119e 0x22404f809a8157 0x143d787df0fb2 0x16005803d0fae) (w 0x107c61484970645 0xf6191841e8017 0x2e3c0a281af08a9 0x22622f80110812))) (q (q (w 0x18f40808843071d 0x74192845f1492 0x139c00285e5006a 0x142f180890c9a) (w 0x4403082a6806b 0x1451c803480c3 0x26e1de801c806b 0xd2030c11300c1)) (q (w 0x1394052403589ce 0x16242c5847d003a 0x175c30c40a58022 0x33e12386fa8187) (w 0x20b417f8a7b00c1 0x9145a24111848a 0x6e402d41238466 0x30410182430692)))) (q (q (q (w 0x17fc0b08435130e 0x4417f811309ce 0x16c3e8872080b7 0x1c82060c1231056) (w 0x139c02d8645067a 0xbb4091882b0bfe 0x18c202dc4890182 0x324060c2cf0502)) (q (w 0x122c09187cb024b 0x16c21c80dd092e 0x3741f38cce824f 0x13ca0a6c7cb0872) (w 0x48c3e5814d0192 0x122c09382ef05e2 0x16c21c80dd092e 0x125c245812480b7))) (q (q (w 0x4762d3811c824b 0x16e02d82af0fc5 0x16a093c8750fcd 0x2e2411e405b8246) (w 0x6bc46c415588c2 0x117c5c78b57145a 0x126c3f180110812 0x48c02d84890e82)) (q (w 0x7427f80c480b7 0x2de45c78747018b 0x2d5c204835301f6 0x6d6204846115a2) (w 0x1922110c05b0c1d 0x8cc47b8325028a 0x4424481e10402 0x91417f8060828b))))) (q (q (q (q (w 0x12643f38acf006e 0x9142f74061828a 0x1840a2c6210c92 0x16c110823308c6) (w 0x51401b811080c3 0x16c030823308c6 0xabc414405b8442 0xb6c3a0806185ba)) (q (w 0xbbc178814c8223 0x207441580c109e6 0x1f8c24b848b0f96 0x131c27381458222) (w 0x2dec151803e829b 0x70428c83a5003a 0xfe1a484fd0aa2 0x1ec40a3858f19a9))) (q (q (w 0xa340b0804d17d2 0x2e5c390843b08fa 0x4440b80e7007e 0x1f8c24d8741028a) (w 0x122416e88290222 0x10ea0a2c14d00b6 0xfe01f880d167e 0x20ac09286291749)) (q (w 0xfc27687cb103a 0x4443f180e7028a 0x205c24482dd1052 0x1dc390403f80b6) (w 0x139c29580e7172e 0x654415849b0e82 0x16c088803f0fc6 0x187201fc81d0f96)))) (q (q (q (w 0x5546934125967e 0x197c50e4145806e 0x29b408f806708de 0x32b404d414d82fe) (w 0xbc438d8c6d0137 0x1cec24b80c1120e 0x122c0a688070936 0x14ea060c8130f7e)) (q (w 0x131c22d84570492 0x534403855b0182 0x118c3df88130226 0x126c39d847d0916) (w 0x21d440d8011006e 0x12240a2857d01ce 0xdc16e881900b6 0x27ec47240c1807e))) (q (q (w 0x53613282cf0306 0x4423e8cad0129 0x2543738712812b 0x35c0a681c18fb6) (w 0x49c2cb811301c6 0x2b443d787df08c6 0x2b443f28c2d01a6 0xb7402d848901a6)) (q (w 0x73a0f0c0c1007e 0x10242308ad11122 0x49a114c7e50443 0x122411041278442) (w 0x18740d28a168443 0x70424487550aee 0x8844da8113059a 0x122421c8229024e))))))) (q (q (q (q (q (q (w 0x6963cc8127806e 0x23cc24480370369 0x16c0f08127034a 0x49e060803f05ba) (w 0x1da0d2c8751021 0x20b45cb872314f6 0x51a03bc0e7006e 0x2140a583bb18ce)) (q (w 0x224451785770a76 0x1d54089816108b2 0x49423185d70c02 0x445cb88750e4a) (w 0x1de073848900ee 0x44c22d80db08ad 0xdc1838a7b05fe 0x2e5c39240db905a))) (q (q (w 0x69443a8113012a 0x122403b80db08c6 0x3740ca407781ce 0x1dc52580770872) (w 0x256231809480ef 0x1cf443a81950e89 0x126c03b808b0e5e 0x16c2448127082e)) (q (w 0xfe060803f05ba 0xbe202dc8ab1851 0x11842048b570e8e 0x248401f84890fb2) (w 0x2e5c38b4077807e 0x1fe4060c113012a 0x31c461440db89b2 0x16c0c188e5063a)))) (q (q (q (w 0x1ff401b87fb01b6 0x48c13284d90f6e 0x24202dc03f00ee 0x16c490407789ce) (w 0xc94062405b807e 0xd4c07d8b790e8e 0x8042308ad116ae 0x28aa048c0370812)) (q (w 0x7202dc05b007e 0x16c40040c5810a 0x93c662403f807e 0xcc4bf852880b7) (w 0x220a019c32f06f6 0x2a5c08340db87da 0x33cc36d8047079a 0x10d207dc0e7023e))) (q (q (w 0x13d439083e50162 0x139c08f80631656 0x20ac073803f0226 0x1843f180fb0022) (w 0xfc21c82db0e82 0x31da030c801103a 0x5740578083049a 0x2641fb83e30292)) (q (w 0x5843d88a2d0a76 0xa7440640998022 0x11f404c40af995a 0x47c0808063015e) (w 0x1c8416e882919e6 0xb6c3a080e7172e 0x4443f18061007e 0x2bd414a825a80c3))))) (q (q (q (q (w 0x117c20489731122 0x1ee03d80b480c7 0x21ba04cc0110425 0x4429d40af8022) (w 0x3ee0088538816b 0x4c2088c01105e9 0x443b541258022 0x4c600885c0824f)) (q (w 0xa3a0a3c01104dd 0x4410c414b8022 0x65600881ae82bb 0x59a0d2c0110591) (w 0x17a404c40118022 0x30c22e405b80b6 0x187c199834f09ca 0x9940cc4099814a))) (q (q (w 0x2d41ea85f8814b 0x1d1c41d8335018e 0x118c20488710656 0x7d419a8090816b) (w 0x1024231889115ea 0x30e09180608123 0x1cec67981010129 0x39c5cb82db0e36)) (q (w 0xda2063c0370fba 0x18b4176859717ae 0xbb42d741678b2e 0x44c0b385c7060a) (w 0x2920b3c2650b2e 0x59a052c59716a6 0x171c2d7416788c6 0x99418282ed0b2e)))) (q (q (q (w 0x2d40b380c68333 0x118c5c1855b0c92 0x59e073829c818f 0xb7440c81450fba) (w 0x203a0a2c037100e 0x1d0a0d7c7db0122 0x24604881b580c6 0x2b2c08981990c55)) (q (w 0x6ac34c80910f5e 0x29bc0c188e50af6 0x6bc0bf82db059e 0x165c23182dd014a) (w 0x374063814504ca 0x184061803f0872 0x1d1408980948123 0x39c5cb82db0e4a))) (q (q (w 0x156c32480b50fce 0x1f9a04ac4631706 0x20b43a2815502ce 0x25440882dd05b6) (w 0x184061803f0122 0xb6c06087368123 0x46a04ac9210572 0x534015806b020e)) (q (w 0x19c42378b6f0ece 0x23940d581ad0d22 0x1fe40bf82cf0306 0x10e406e80370ff6) (w 0x30c048809504ca 0x7cc391402b80c2 0x39c16d8b970e86 0x291416e80918fca)))))) (q (q (q (q (q (w 0x118c01b8b830c8e 0x5d40508090812b 0xdc21c8095148a 0x1fe40b387d88123) (w 0x248404a80910112 0xfc061802b0122 0xcec526402b80c2 0x20743e5818e807f)) (q (w 0xb1c029880d007e 0x18601587f31056 0x203403084751001 0x20ac2cb82c700a6) (w 0xac3f9808f102e 0x23c40b813b1052 0xac3f9882b1052 0x2d3c162406185ba))) (q (q (w 0x2d3c056404d809a 0x205c047860e8123 0x215204ac02b0fe6 0x46407180d7184a) (w 0x203401587f3103a 0x25842ca847500a6 0x17fc40684c70992 0xac3f980531052)) (q (w 0x26e40b884b08143 0x28460684f105b6 0xac3f9881d0f96 0x110403240a1882e) (w 0xbfc08084f9098e 0x29616d84b080cb 0x96c0a1807902a5 0x1ec40a88085039e)))) (q (q (q (w 0x1c840b08385130e 0x1d04279890707ca 0x12240528469091e 0x17fc20b881d0f96) (w 0x14ac09a81011052 0x1e6278802b0fe6 0xfb44888cf90b79 0x19403c839d0af6)) (q (w 0x17fc4b780a105fe 0x203401587f31052 0xb74295805309fe 0x14c06687e280a7) (w 0x18401587f3012a 0x8d42a340539002 0x82a030c4fd0372 0x362032c1b915fe))) (q (q (w 0x4c203cc0d702fe 0x6dc1554085897e 0x202c4868092812b 0x24e21681050206) (w 0x914161889b0fc9 0xcc0d040a18466 0x1ce42ad832b16da 0xf940bc80d300f2)) (q (w 0x1cbc267859709e6 0xb0c13284650e7a 0xdc39d80e90e66 0x13e419b8ad48067) (w 0x191c5c1873902fe 0xb0c23280330e8a 0x1cec07487430e66 0x1cd402982dd006e))))) (q (q (q (q (w 0xce51582db0056 0x1fd203cc2c300a5 0x14c400e40a5816e 0x133c47340ad9076) (w 0x2be12780ae816b 0x5a205bc5f70d8d 0xe6c0e784f507ca 0x206a060c4650656)) (q (w 0x5fc2378875004e 0x32c1798045100e 0x1efc4098465069a 0x2b2061c4bf006e) (w 0x1af418c8321073a 0x1ac392865f0ece 0x5fc23781d300da 0x11413287d31022))) (q (q (w 0xd3406582f310ea 0x12fc074821708ca 0x45c67f40c78186 0x2a145b4826502f2) (w 0x5fc64840cd899e 0x54418c80ac822f 0x45c03687250ece 0xbcc43a80cd1022)) (q (w 0x31c232834d0196 0x29401984bf0186 0x2b603c80530056 0x5fc237801903a5) (w 0x114179880f09f2 0x99407480cb16c2 0xdc40c83070f9e 0x3062ad80c08033)))) (q (q (q (w 0xac17f8161012d 0x25e0198053006e 0x5fc0e9806d0e46 0x122425e80c1101e) (w 0xcc10b882d0032 0xdc40c830704ca 0x66029802b014a 0xe6a060cb6105e5)) (q (w 0x30425e8b9701a6 0x1c8c0368117101e 0x64066882d012e 0x29401980ad060e) (w 0x6603c802b00a6 0x29bc0d5813b041d 0x5fc167803f11ca 0x3dc06088050ff2))) (q (q (w 0x2943db826508ca 0x12fc01580370ff6 0xcc00c80531006 0xb2c278401980f2) (w 0x28405a80b2807f 0x1f9401b81e9048a 0x29407480190fb2 0x15a03cc02b00a6)) (q (w 0x2cc32388751a46 0x1f64019821700af 0x643f2803703d2 0xac02980a501d2) (w 0x25c0668056812f 0x1f643f2803300f2 0x14c05280e90032 0x5bc14240198056)))))))) (q (q (q (q (q (q (w 0x6616e80188057 0xae142810f0055 0x1ce2019c2c30fcd 0x262029c73b00c2) (w 0xb5440c40578226 0x1d0c017873480f3 0x2665a987ae812f 0x10e29980430a69)) (q (w 0x1fb2050c02f1059 0x1fd2056c81b006a 0x255205ac82d006a 0x6421c80790372) (w 0x30e01a88048183 0x53c1e340c78fd2 0x1fbc01a88248197 0x1ecc01a87d2819b))) (q (q (w 0x45e257880281ef 0x46e20a81290b89 0x47a094c5050ba5 0x4a41454143808e) (w 0x50e0a181188253 0x1f9a0a2c2431741 0x5363fb874502da 0x9a448383f307f5)) (q (w 0x47c0a181c2829f 0x2f2c4da41538232 0x1f6a0aac079100e 0x55403087eb00c6) (w 0x2832029c59500a6 0x28442de41558bee 0x314c34d84150192 0xfb435285bc82cf)))) (q (q (q (w 0x14e00c805302ce 0x1e439d80631369 0x21405789ac80c7 0x1fd439a8715097e) (w 0x18c0dc81450fae 0x55427940638b2a 0x11d434d80c90c56 0x39c029806318a6)) (q (w 0xf340a7815301a6 0x178c32586db0cce 0x14e00c82db0c42 0x1b1a030c0610ff1) (w 0x171422583f108ee 0x18942e981290732 0x9d405e80b90c52 0x54c08382690fa2))) (q (q (w 0x16741e6866705b6 0x1fec03081430232 0x6e42a540618b2a 0x18e3f482430692) (w 0x15ec09483eb016d 0x2f42df85c30312 0x41c134806904ea 0x4641e6866702a6)) (q (w 0x2be33f8143023e 0x2de3ec8a390fd1 0x24b436f8061015d 0x14c167869b0d32) (w 0x14c03187fa80c3 0xc0c4bf8c8e80c7 0xf7c4af80af8c62 0x200c05b87d9098e))))) (q (q (q (q (w 0x18407380630b2a 0x4c2029c0530ff6 0x2f3c25f87150046 0x1abc3e881528047) (w 0x18634c83cd0cce 0x18e40880350fd5 0x2de02982cf00c1 0x2e60cb816504b5)) (q (w 0x17fc39a80230fd1 0x8e0a68005006a 0xb6c05b80d301ce 0x6402980ad016a) (w 0x2de12c83c680a7 0x192c0028035053d 0xab42bb865d0c3a 0x4042df81b915fe))) (q (q (w 0xc1408c82ed047e 0x2d412c80190bc6 0x37c01141298032 0x2d409480d301ce) (w 0x6402980b7015a 0x34c244816a8047 0x374011405389e2 0x1d400887ae8047)) (q (w 0x1ecc1a4899516a6 0x642f187bf000e 0x1b1c0648958800f 0x462008ca23146a) (w 0x28e408084c700a6 0x12b405c40539542 0x1c01140b989fa 0x90c0608116800f)))) (q (q (q (w 0x8e00c843900f2 0x13f405c8b670b65 0x23fc32740b98486 0xab42638271120e) (w 0xbfc080810300ca 0x77408f81430232 0x9f2032c0190372 0x343a060cb670b4e)) (q (w 0x13c42798405020a 0xce426384430892 0x302c5f7826d0c82 0x16cc00e839d064a) (w 0x77c17f82730182 0x10e412181bb03ba 0x193403280e301a6 0x25c05c880f0bc6))) (q (q (w 0x10e40dd801905b6 0x1e4011882d022e 0x6400384390566 0x1f740b6873a800f) (w 0x8e06980e701be 0x1a032c1111549 0x3d402d400785b2 0x5844b9825b0102)) (q (w 0x2e627289188103 0xa4413a80bd0015 0xf3435d8047020e 0x234c08c811f0fba) (w 0x8c3fd814b156a 0x10e406e80070f7e 0x8e4b8842e8017 0x8a060c3f9044d)))))) (q (q (q (q (w 0x117c02982db028e 0xf45fc40238812 0x189c2798c0d09e2 0x13ec18285d30bee) (w 0x11bc05e8c290396 0x47c023802704ea 0x6f446982db0232 0x9e55a86d10d76)) (q (w 0x10e406e80539586 0x2c00380230132 0x100c0a1890c8193 0x5f41be837f0f86) (w 0x1a240d881d50236 0x2dc34c892d0d9e 0x2e5c06e82db04ca 0x10e43ec80df859e))) (q (q (w 0x1f6207ac0230132 0x8c06480f501ce 0x18a005c0070016 0x15c35782391282) (w 0x9943258305059e 0x39c5cb87250bc6 0x10e406e82db0e8a 0x9043f38019006a)) (q (w 0x6421c8035015a 0x2e16c80070016 0x96c0f68b5b0e85 0x2bd4080810b09be) (w 0x2a8451c845f03c6 0xb6406f40238812 0x8c3f280e7004e 0x1f3c4108819016a)))) (q (q (q (w 0x1c00c84390016 0x1ecc3f780528017 0x1e404780070fd2 0x1c52011c0190016) (w 0xa7c03687350122 0x1fdc002811f05b6 0x25dc38a40278032 0xa7c14482e50122)) (q (w 0x643fb8005004e 0x1e40038023011e 0x9da011c0190016 0x45c013c4cf1556) (w 0x1fd441087cf000e 0x14e00c800b0046 0x2ca400a84cd0e95 0x1c8c13189071656))) (q (w 0x2c01187f50f9e 0x14c416804d000e 0x8c0dd82db012e 0x45c00c800b00f2) (w 0x6400580230fea 0xf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114497145),(3,8322334773),(4,1117018615964434484),(7,136904567357492),(8,122408425186410818685124661),(9,117112150016204),(11,140202162405542),(12,983093),(13,15504023604),(14,14631420108),(15,21441953300487),(18,29140413759493),(19,38387305919405099762229289),(20,4686036002956676620354),(21,140200081653800),(22,262474421747411401581143695400),(23,139102516093015),(24,117108525670452),(25,1144051203006169128),(26,17114521721),(27,2040039),(28,549493036112060435),(29,572025879065714767),(30,97926681120450758465191940),(31,2515281263461055152098503842873372),(32,139649050722388),(33,272378848977474111987511558184),(36,3800484189479333322759),(37,4764893191),(38,1148544912867958929),(39,972895731306987572),(40,901165),(44,1139548151188422704),(45,425899736339899651345926389800),(46,5172633488472244526774694624542761),(47,125908511531060),(48,311992929607236831695859941396),(49,1026889992394014806),(50,118209446772902),(55,8389402701),(56,69825901084710),(58,9799016488),(59,1148544363246387241),(60,1035945570361876582),(61,1135033010111946792),(62,9731907624),(63,15368355880),(64,64381646281585224856944680),(66,9335011863685711954065),(67,59243748473242993550229637),(68,140204712845525),(69,1135023664799686749),(70,4422080338314117699579800034803847),(73,32040113279987426194022404),(74,855785094337585192),(75,7896165816038547464220),(76,14227628085),(77,9335083945469005668431),(78,50583239565331),(79,37782843009597785174868009),(80,9371905325442637176919),(81,74961075454361527884324984),(82,136903559970902),(83,671110017394835484),(84,122060220711059),(85,2150187987074863213960215494967300),(86,1035897191648772182),(87,1139531660527517790),(88,7674624743720103247912),(89,1144053407936053374),(90,1134976383652405334),(91,1040431),(92,7933032301282316173457),(95,6912786479),(96,14631444625),(97,118205956694112),(98,981897979001708685),(99,69277353508950),(101,8523669551),(102,69277353599062),(103,628943061124529708528982540329),(104,1139536064412590180),(106,1148544910921973800),(108,314468810313032923396891246610),(109,2150175605558518093897895155974188),(110,876630),(114,98538301448033911683268648),(116,8322211925),(117,53332153114644),(118,990879889489027124),(119,972895731106070660),(120,117107988783156),(121,86321663090740),(123,69277353427011),(124,117107988668468),(125,9335183005970116821044),(127,8117526747124300128389),(136,1564844),(138,118206560108584),(139,68177841881175),(141,55830091089374344350005606444557500432),(142,1148544913472348350),(144,8120885333),(145,16711868456),(146,1148513574035103796),(147,9335178527112722497693),(149,139102583947360),(150,1139547059931430960),(151,80274080735366),(154,56631359103055),(155,262473514868597264271750602830),(157,69825901322327),(158,122609976574048),(159,2515291167888174457793720185389060),(161,163847),(164,932333093527847048),(165,16980304085),(167,8523620369),(168,112710479126663),(169,10257578702565821022224),(171,118209849376915),(172,8449568153646620778548),(173,68725987041367),(174,77077138351537698848776244),(178,1031445275242373267),(179,172884047661098935552161057863136994246700),(185,1824004582758588422),(194,224858517356590),(195,6913040431),(196,88255274419400942389723140),(197,10773348927599370608644),(198,95118829191208),(200,140204377301117),(201,90718635196456),(202,9335052419175995318471),(205,136901949423668),(206,1139528367697264668),(207,125905155432500),(209,1026915284114505769),(210,9408960964618594189352),(211,138001058529332),(217,8449626689443103203413),(218,1135025317892554780),(219,11208286248),(220,15503515688),(221,138552828133500),(223,37480722248666069948809260),(226,1035923583015108649),(227,136351857418281),(228,42374254003334727237896956154400014460),(234,10847144908894574551076),(235,311998672742943428263587184681),(236,972894631594532997),(237,127006345150599),(238,68177841807427),(239,68177841971287),(242,68727664918605),(243,10134519894),(245,8117369121137342062644),(247,1117020816129425449),(248,53332622893141),(251,14610393321808649879593),(252,1031442526463115316),(253,314474553411792001818159595586),(254,507949),(255,140204713123892),(258,1148557008368713780),(259,86321663098932),(260,5839167517),(262,116558702551124),(264,572025879065829417),(269,68726725288027),(271,1026874047126208553),(274,69825498636373),(278,1031422182813761588),(281,16712015912),(283,15638241320),(285,10847149439983603220486),(290,16711622696),(291,8486470648991214256169),(295,97318524297256),(299,56630217924649),(301,9798992004),(303,12415565864),(304,4686036002956542230557),(309,477437092348731421),(313,140202431127709),(317,1466420),(323,101167016345652),(328,14942277077604128309252),(329,101167016476724),(331,828760198978109492),(332,97867541938228),(333,101166076821556),(336,309516143092677385392109256748),(344,16711622708),(347,8523224494210546327592),(350,69825498636367),(353,16711852072),(363,26391030824967),(371,4649056922773817229351),(372,69827377618992),(379,1139547601365557288),(381,11610259496),(388,32040223973969267557703684),(391,936836693155217543),(393,17114325164),(397,97927603525213386760093700),(399,116009483796532),(404,16711196724),(408,139102583201888),(410,139103053717710),(415,1468220762757849094),(416,1468229558850871302),(422,1139529467276009605),(426,14647106643979600633874),(427,1035945575865442438),(428,69825095983126),(430,2751627271),(431,136901949571124),(435,101167016222772),(450,9408771827179080302737),(451,572017632728301606),(467,1459226208289464324),(469,69827176529967),(486,3318039),(488,56631425884201),(522,37480722248663321169739820),(532,828757449729155124),(537,720662261908209716),(543,26391299301414),(551,12349374516),(553,16711450676),(566,12349243444),(567,3557064723),(568,2150173131189781296628164591108116),(572,101165606936628),(574,139102919516317),(575,136904768659640),(577,140754200363060),(579,9335025395928627650612),(591,118208037281844),(595,927853683961716870),(597,959367887646335028),(604,136901949448244),(629,81919790981202),(631,1026922426577354792),(639,15436906723),(641,1144032512986611838),(643,140202162454580),(648,125906430828596),(659,1153060607123234868),(670,9297906693159586332724),(674,56629546967087),(678,101166211055668),(679,101165607051316),(691,77078356079871730688172084),(693,1062977070777933923),(694,117110337593396),(695,1819524075560099884),(696,314468810091802611547632033836),(698,85768350113813),(702,116556286443604),(704,4686036005156035575874),(710,12027849149842931236942),(728,131407076245678),(729,121510330744989),(741,12027772588649064611918),(757,119995037722296143696961565),(771,8560226106688616677511),(776,50583239294995),(777,80274080784516),(809,1769950938648330244),(812,1751958533056086060),(813,1823994134176776196),(819,3318025),(825,3173137230899041058820),(831,3252517),(836,3252519),(840,1769972931565568044),(841,1787960941393371154),(844,1819512527466643500),(855,4649056922773817245740),(860,3252549),(861,3318085),(864,3252551),(865,3318087),(871,3318097),(877,222109872504885),(889,136349911851128),(931,125908847091925),(952,1031448572636463213),(956,8523210793),(995,2048766033420227578026672261546020),(1000,507921),(1043,43984693362735),(1056,68725987065933),(1057,1220630),(1060,56631426015279),(1073,140200082030742),(1083,122060287959175),(1096,118761685926023),(1129,3557105669),(1139,828732157337518167),(1148,2751643665),(1149,507945),(1155,6510329873),(1158,1787965337157812228),(1161,138548935098421),(1172,5838807047),(1174,1783483730447679532),(1177,56631425687559),(1178,14610298737421724516418),(1200,140204511707358),(1202,314468810091798109047516110877),(1205,117658214178902),(1207,137454121820307),(1209,14295474323),(1221,7674638264415596716168),(1231,314473646016437503046470615084),(1242,1035944471051493460),(1256,69826236964912),(1260,56631627399206),(1263,37782953658532082238308398),(1265,1126026365982359730),(1282,91812442480676),(1286,15053020599039849799746),(1304,4501460462632102674469),(1305,37480611379034499618013212),(1306,6510256205),(1317,8523669571),(1320,53332421566493),(1328,16913301571),(1329,68725986992208),(1334,5704589317),(1338,56631426293839),(1346,8523702366),(1347,8523595835),(1353,207993875794555024665588318212),(1359,55528558764037),(1362,118210252128422),(1365,6308945939),(1368,104465551245351),(1370,1819524075560017961),(1381,122408425186410819356295234),(1385,140202162454706),(1389,9408965499558397796542),(1391,68725987065941),(1395,11073298449),(1397,1139529467276009619),(1419,16040902799),(1422,69827377815646),(1423,1035950524204638342),(1424,68726859538480),(1429,6510313489),(1443,136904567349432),(1448,119860459266183),(1453,3557007382),(1460,69825498636355),(1467,1139548160517644445),(1469,1148538315932745878),(1479,139102651064525),(1480,118761685901447),(1483,2751627281),(1490,7382630441),(1506,32040297616812779986280454),(1509,125908511531156),(1511,139104998924305),(1538,69826371084375),(1542,6510329933),(1556,454892702778335252),(1561,69827176529999),(1567,454917444138770437),(1568,876585),(1571,69827377815614),(1577,8523726907),(1591,6778798125),(1595,97318457409577),(1603,26391030702085),(1617,6375989289),(1631,222108462784558),(1635,56631627382820),(1648,138548599619708),(1657,5704687638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752164 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x392005c1df01b9 0x9d40c484f914ea 0x1a240a9810700d2 0x199c1e686c30cfe) (w 0x47c0a18699125a 0x5616782d90232 0x117c1a68aeb01dd 0x16c05c80c48047)) (q (w 0x58406080b10222 0x34c089847d00fa 0x53c00a87330e26 0x10e436d80b70022) (w 0x2c0a5809905b6 0x8a008c019000e 0xb43f340238812 0x3dc16d87450046))) (q (q (w 0x10e401a800b0022 0x202008c019000e 0x1c5402280850406 0x1ecc36d814f0cb6) (w 0x38c06b8019005e 0x1d4065801501a6 0xbc16d873512e6 0x39c00a40238032)) (q (w 0x4ec01f402d8fae 0x3a42678053857a 0x26416d80cb005a 0x2c00880070046) (w 0x77c3f740238032 0x61c0938062805b 0x1fdc2ff80610462 0xbc25f82cf05b2)))) (q (q (q (w 0x93c4c540578032 0x9cc0b080850182 0x1c5402b80d300fa 0xbc3fb85ff179e) (w 0xb416d80970032 0x1405940578032 0x44011805700b7 0x59a008c0070032)) (q (w 0xb641f683e70b1a 0x1b0c13285970b86 0x11bc06c4023956a 0x2c3bc802280af) (w 0x10e400c8011000e 0x1840a5809880c3 0x1de4013802280c3 0x1eca011c0190016))) (q (q (w 0x64030802303ba 0x33a011c011000e 0x102422f81d91122 0x18c04d8308804f) (w 0x30a420f84970916 0x9d405e809d08fa 0x2e5c0a186730e4a 0x9c3f380e719e6)) (q (w 0xd406682db0e8a 0x64469852b0872 0x1abc11f812c804f 0x99418282d9059e) (w 0x16c16d8097097e 0x642f18027005a 0x9c0ee80f6804f 0x178c00881c70046))))) (q (q (q (q (w 0x1cda008c0070032 0x42c12d834d16b6 0x65443b845b0202 0x8e5c7845f027a) (w 0x39c025804913b1 0x6ac1788386804f 0x168419f40498b46 0x173c021c0430476)) (q (w 0xc0008107004a 0x1a1c34c86c3079a 0x606e82cf0d22 0x12c499801f0a6d) (w 0x6242e782750cb6 0x1a6432c867b0002 0x616c82cf01ba 0x1a1c34c86c30085))) (q (q (w 0xe9c28640038d22 0x32fc14486bb198e 0x8c3ec401f89f2 0x1b0437140238022) (w 0x14cc1e285cb09ae 0x18b431885c70bee 0xa012c5a305e2 0x427c802705b2)) (q (w 0x9401180e7059e 0x1c008843901ba 0x419880188003 0x91c12d40018022) (w 0x1024448873703b2 0x14ac3ec82db08be 0x170c1d1811a8047 0x1b3c132859713a2)))) (q (q (q (w 0x2e5c16782d90d32 0x124005802301ce 0x11bc32d40258032 0x5fc27c8c3f004e) (w 0xb3c16c8699004a 0x2c02487b70046 0x71c00c83310032 0x443db85e30002)) (q (w 0xcc2000c019000e 0x4400080190186 0x1f9416d81b48003 0xb6c029400b8002) (w 0x1fd426788210f9e 0x2e00380010016 0x441080cb0029 0x1c005822501ce))) (q (q (w 0x125c05e803c8023 0x1aec148865b02fe 0x29b455a80570286 0x2c073801119e6) (w 0x441087cf000e 0x722005c0011006 0x1c8c01081610c26 0xc143e8865b04a6)) (q (w 0x25cc17f86af0d32 0xb6c3a1882d000a 0xb6416788210f9e 0x46408181010286) (w 0x15aa008c019016a 0x203c2bb8849046e 0x9640c385bf060a 0x1d400880158b36)))))) (q (q (q (q (q (w 0x1d0c416800512e6 0x1a62008c01905b6 0x96c022865b059e 0x20843e7880f00f6) (w 0x34c41080e9003e 0xb6400a80d701c6 0xb6c3a189730022 0x2c05a882d000a)) (q (w 0x4600c80070002 0x7407f815104b5 0x4040b083850b66 0x9cc5cb81190e46) (w 0x5600c800512e6 0x73200ec821197d 0x740d582550512 0x234c00a80d70cb6))) (q (q (w 0x1f3c17f89131252 0x2d40038011105a 0x600080190016 0x1e3a280350e69) (w 0x2005c0050fcd 0x4141a0400185ba 0x134c20283590886 0x292c01440118702)) (q (w 0x660bb8770802b 0x2ac200ec1db04b5 0x17c3fa401f85da 0x259401f40218002) (w 0x4d44738c0504be 0x133c00d80790b2e 0x10e441087cf082e 0x3382011c0010042)))) (q (q (q (w 0x413d886302b2 0x33840d4853c804b 0x40bb819f039a 0x25c0358092804f) (w 0x34c0188119023e 0x97c13280270532 0x8c416827b004a 0x20843e780210872)) (q (w 0x403f40218002 0x8601088028047 0x4018831f090d 0x117c5c88334804b) (w 0x4010874703f2 0xfb40288414804f 0x314c5d2877913a2 0x6c03c859704ca))) (q (q (w 0x401380230a02 0x146c303825a8087 0x5945bb8299033e 0xcac13d84bf0062) (w 0x642df40458002 0x8e42cd84f7039a 0xb7c00cc6af07a2 0xf9419580450e6a)) (q (w 0xc1415d82ed00b2 0xbc3fb85ff04ca 0x8c021801b00f2 0x4013802d0042) (w 0x8401780270fd2 0x11fa010c0010012 0x9e2ad80010562 0x82007c465001d))))) (q (q (q (q (w 0xc439b4021804e 0x492013c0011796 0x1bc2b8402d8462 0x1fb46238b1d05c2) (w 0x845e587e90f66 0x401880dd0036 0xb4c01686ae8087 0x99417087f7060a)) (q (w 0x8c01080431796 0xc413d822d01ba 0x9c39a402d8002 0x2c740378aca804f) (w 0x1c39d80270ade 0xb8c17083050e5e 0x400d802104ca 0x422f804e804f))) (q (q (w 0x37401380228087 0x2fc3574027805a 0xb4c18587bf16d2 0x3104132809f060a) (w 0x9c01082e10036 0x1fea016c0010046 0xb9c0e64015802a 0xb4c14c804582ee)) (q (w 0x310400a8265060a 0x9ec00d82e1005a 0xc401080270046 0xcac00c40158002) (w 0x1cbc39d82d30052 0x310413282e3060a 0x84011801b05c2 0x2401380150002)))) (q (q (q (w 0x12e412d40098002 0x9ec17f88630212 0x2200ac0010562 0x2a4a004c001001e) (w 0x99c5cb88f9190e 0x3a4052400f8002 0x86039812e8033 0x14040f884c9026d)) (q (w 0x9e1ff83e70932 0xa5a016c0010525 0x421440498002 0x13e00082868097) (w 0xa6a029c0010531 0x421940578002 0xc6000803080b3 0x3e202dc00101e1))) (q (q (w 0x413d405f8002 0x18e000818a80c3 0x114a034c001089d 0x41af406b8002) (w 0x1be000846c80db 0xca2039c00108f1 0x424140758002 0x1f6000849e80f7)) (q (w 0x1a4a03fc001034d 0x451940818002 0x23e000821e810b 0x12e2048c0010955) (w 0x427740938002 0x26e00083668133 0x144204ec0010a0d 0x429340a58002))))))) (q (q (q (q (q (q (w 0x2d600080fa8163 0x153a05bc0010249 0x42b340b98002 0x2fe00081fe817b) (w 0x812061c0010ad9 0x411640c58002 0x6e000801a8193 0x29a065c0010a99)) (q (w 0x415840a78002 0x33e0008206819b 0x57206bc00101e5 0x40cd40d98002) (w 0x38e000819281bf 0x97a072c00101d9 0x40c640e78002 0x3be00082fa81db))) (q (q (w 0x452078c0010349 0x40f540f38002 0x6000809e81eb 0x2002005c00b0fc5) (w 0x143fb409f818e 0x1440df40f98fe6 0x1de462985c313a2 0x165c01182650a02)) (q (w 0x243ee800b00a3 0x3345a340fb8036 0x1f6207dc0fb01ff 0x2c740f2856f1596) (w 0x17cc2cb8c4705c2 0x1ebc21c80dd0016 0x3ec00d80090fba 0x100c01e40fb81fe)))) (q (q (q (w 0x5cc148865b092e 0x3841ae41058d76 0x14042b78085020a 0x8c536843901ba) (w 0x8743fd82ef01f6 0xbb455281a9039a 0x1443df8779060a 0x8c132801b00c2)) (q (w 0x6a421f86ae81c3 0x28d409f8aa50b36 0x2b406e80610a02 0x8c21c80f70036) (w 0x29b404f82ed0576 0x99407d8439060a 0x49a082c0e10046 0x31dc04641078272))) (q (q (w 0x41c07e81630192 0x3402a838b07ae 0x2a40af81c50b62 0x17458b824b16f6) (w 0x5c273807712c2 0x184004811305fe 0x20ac2ff80230036 0x5e082882901c2)) (q (w 0xa4420184a30079 0x292c28081730cb6 0x18c13282d703aa 0x1a6433f86890d72) (w 0xb4c3bc8a6d125a 0x10e406e850105c2 0x4da01ec02301f6 0x173427b81770366))))) (q (q (q (q (w 0xf4412b81cd077e 0x1abc15081ab0a8a 0xb84132830505a6 0x140401e80ad01ee) (w 0x10e406e80230036 0x36a01ec0fb002e 0x170c17084d10996 0xbbc3e5880115be)) (q (w 0x9942cb830505e2 0x3ec21c80dd0046 0x6c01e8817002e 0x1540c8882a80ab) (w 0x5e07f803d002e 0x33403680a50221 0x277c536831a807b 0x160417486bb0afe))) (q (q (w 0xb8416982f10ade 0x3e4182859700a2 0x1f5c06e87b30fda 0x5c00d80090a02) (w 0x14200bc02304ca 0x1ebc3ee800b0052 0x5c00d80090fbe 0x3a40138a628013)) (q (w 0x5c0048121103a 0x5c00481211002 0x42403a825a8013 0x26004803d021e) (w 0x5e061809b04b5 0x6e02d805f04b5 0x23c07380f300de 0x38c02440238012)))) (q (q (q (w 0x6dc00b402780be 0x18407781110556 0x8c021402981ce 0x6e403887dc8047) (w 0xa9c15482ed0352 0x1f6404780e70226 0x8e00480610046 0x39c01381e70051)) (q (w 0x8c3eb87e9011e 0x442011c00900c2 0x1f4153825b0096 0x3cc07380610226) (w 0xa9c07781108053 0x18404780e70226 0x1cc12d403d8012 0xb4400140438172))) (q (q (w 0x1fec0c381fd09f2 0x32c15381b905da 0x46408f8101008e 0x39c01487370aea) (w 0x243fc80dd00c2 0x5ec50280648007 0x11e030821504ba 0x107a024c1330109)) (q (w 0x46420180bb1462 0x7340338173121a 0xbbc47d404b83a2 0x12a024c7790092) (w 0x24b41328305003e 0x1242f982d30d32 0x3740308113008e 0x1de453687b70ff2)))))) (q (q (q (q (q (w 0x24011803d0006 0x12c31280ae803f 0xc1417682ad0352 0x24b4148848904ca) (w 0x3740308a870d32 0x50c16f877914da 0x11c2023c1190202 0x19cc30884a51946)) (q (w 0x4640a18803008e 0x7c39b857505c6 0x1fe43db800314da 0x2401180dd007a) (w 0x4440f380948007 0x39c07780730086 0x1fa4047826b0e6a 0x8c00187eb0fde))) (q (q (w 0x38c02b40038012 0x7e061825b00be 0x7a011c0d300dd 0xa9200fc0e7036e) (w 0x7e00f80ef0222 0x24d2011c02301d5 0x3034074803f06aa 0xb7c16881f6807b)) (q (w 0xfe40e84cf0bd6 0x267a021c0cd00dd 0x1ebc2be84f1091a 0x210417080cd0046) (w 0x17cc2f18003099e 0x2034068880e8047 0xadc03c40478012 0x184073801e8093)))) (q (q (q (w 0x1afc09d8010803f 0x2aac15e8653007a 0x11c3e78929153e 0x133c1328a850872) (w 0x2c401f87408023 0x192c00f8011005e 0x122008c0030c42 0x7e21c80e711ce)) (q (w 0x58407280f50039 0x2bc0ce82ed136a 0x7c1328965060a 0xaf427887130912) (w 0x6ec3ef87af120e 0x3a403080110fc6 0x4600184cf0872 0x76619821b03f5))) (q (q (w 0xb8c03080910e71 0x7200fc0090132 0x17cc30484cf14c2 0x7c00ec0090af2) (w 0x200fc0110006 0x7400487bb1012 0x7e0088003003e 0x2440681210fb5)) (q (w 0xc008801f003a 0x37a00ec2c30023 0x7e182805f05da 0x74132803d8086) (w 0x334473401d8022 0x133c21c80190afa 0x7400885e30006 0x46008801d0046))))) (q (q (q (q (w 0x200c17b8265003d 0x4400181171002 0xc08b88010086 0xb8c39b401d8022) (w 0x1840738091003f 0x1f1a011c011003a 0x60454f85d3080a 0x46201fc65b0102)) (q (w 0xfc08184070072 0x24a43db84f90076 0xb843bc892d0d32 0xb4c3fe87f90be6) (w 0xe600480030022 0x5dc0e689291789 0x99401c82e105a6 0xc4030802300a6))) (q (q (w 0xc13087370756 0x15e42f987fd0f6e 0x2400887f9003a 0x1ec1088232803b) (w 0x10e409586210c92 0x200401b87fb01d2 0xc00e87d90242 0xe00480110ff2)) (q (w 0x55c05a81b913c5 0x26c12d8411021a 0x18407380f301de 0x24c00b40118012) (w 0x13a00bc0cd00c2 0x7615481011086 0x4e21b83250025 0x8e00481610179)))) (q (q (q (w 0x6c12d807f12dd 0xe40db801c8073 0x18429584ff004e 0x1a00ec00901ce) (w 0x4441682e30052 0x2c00281210fee 0x1a2003c003003a 0x6dc152831301da)) (q (w 0x39c03080270072 0x7606780568023 0x44073809d01f1 0x1c29584ff1056) (w 0xaa013c0090006 0xc003882b01ce 0x7410487408053 0x39c014800d01c6))) (q (q (w 0x1c41580110016 0xc013852b09fe 0x4400240078012 0x2400184ff1036) (w 0x38c0698056801b 0x39c3fb85030232 0x14a00ec0030202 0x48408c804101a6)) (q (w 0x6e41548101003a 0x1c00680e700c2 0x3b4016401d8006 0x6e4152801d0626) (w 0x39c0308007001a 0x20ac06a8816801b 0x1c03080e7001a 0xc01980078006)))))))) (q (q (q (q (q (w 0x1ac05c80f0801b 0x83400ec007048a 0x3405f80110fca 0x24003803709fe) (w 0x2cc324807a801b 0xc00381230466 0x48c4b580188023 0x3420b8011003a)) (q (w 0x13ac0274027800e 0x9c014c3ff00c2 0x2fc00e808b048a 0x3420b80070022) (w 0x460018805001b 0x2fc401801d003d 0x1e00680070022 0x1f4c41280010141))) (q (q (w 0x240038003011e 0x34035882a801b 0x360018041100a 0x1c004808f018d) (w 0x31bc35740118006 0xc15d84f9030e 0x2ac41386ae803b 0xaec04b8a5105be)) (q (w 0x7454f8a611252 0x310401785e3008e 0x1c0018265060a 0x134391401f8012) (w 0x1e400f8133001e 0x178c0238117003a 0x31041328305006a 0xbc530800d1252)))) (q (q (q (w 0x3e00480070022 0x417081d70ff1 0x99418282bb1882 0x2400180070022) (w 0x440178a61001e 0x22440140018012 0x1c004808f0fd2 0x20a417f8016801f)) (q (w 0x96a008c00d0002 0xdec196832516a2 0x102c01080c106f2 0x13fc0f780c512de) (w 0x2400380bf0bfe 0x2ddc11581a2802f 0x240038025069a 0xcd40098430803b))) (q (q (w 0x7e15d86ae8027 0xfcc16f82570fa2 0x200429580170e42 0x17fc00e8741103a) (w 0x5e0018007017e 0x6c00984e90239 0xbfc00b881703b6 0x1a009c0bf00c2)) (q (w 0x2b9c390401791f6 0x1c018802300a6 0xb7c12b801e803b 0x2074400872107e6) (w 0x7e00180070e82 0xdd458f8adb06ad 0x7c01080c10c0e 0x3144b7840b084a))))) (q (q (q (q (w 0x10e429584ff03de 0x2fc00e82ff0bfe 0x7e004800700c2 0xaec16f804500a5) (w 0x6c001800704ca 0x1d0400f881703b6 0x4c17f8017003a 0x4403080bf103a)) (q (w 0x36006800f0002 0xb84357823f1641 0x207440683050576 0x1c006800104ca) (w 0x99401e80090006 0x2fc0054001800e 0x3600180010fce 0x33404980a7009d))) (q (q (w 0xb8c18282ed00c2 0x2c132800d0fca 0x600180070002 0x24001808f013d) (w 0x105c000400b800e 0x20ac090800a801b 0x129a007c0030002 0x88c0a480870766)) (q (w 0x8412d814101b2 0xc3c02c80cf0146 0x61411880b70106 0xf9450686f302c2) (w 0x2cac0ad84f50e42 0x3a424c87cb103a 0x3c00288010016 0x2012002c001001a)))) (q (q (w 0x240038439011e 0x334569400b8006 0x2e005800500c2 0x1e0038009011d) (w 0x126400380cd0051 0x4002800b0032 0x1cdc06b8014800f 0x1c40282e30086)) (w 0xc002800b0032 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h12 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h112 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4138 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨Z284,(R u121 (R u91 Z1274 91) 121),(R u101 Z2316 101),Z3493⟩,⟨Z512,(R u79 Z1599 79),Z2541,Z3871⟩,⟨Z899,(R u37 Z1879 37),(R u56 Z2768 56),Z4021⟩⟩,⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R u30 (R u21 Z1085 21) 30),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨Z381,(R u91 Z1375 91),Z2345,Z3559⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1734 u36 36),(R Z2588 u122 122),Z3915⟩,⟨Z930,(R u37 Z1907 37),Z2823,Z4042⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2188,(R Z3260 u123 123)⟩,⟨(R u65 Z434 65),(R u30 (R u21 Z1456 21) 30),Z2375,Z3645⟩,⟨(R Z718 u94 94),(R Z1788 u36 36),Z2636,Z3958⟩,⟨Z981,(R u37 Z1960 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4090⟩⟩,⟨⟨Z139,(R u56 Z1198 56),Z2252,Z3328⟩,⟨(R u12 Z472 12),(R u32 (R u30 Z1515 30) 32),(R u79 Z2424 79),Z3752⟩,⟨(R u79 Z805 79),(R u100 Z1852 100),(R u100 Z2693 100),(R Z4000 u112 112)⟩,⟨Z1023,(R u101 Z2000 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4142,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1064 85),(R u121 Z2093 121),Z3158⟩,⟨Z291,(R u30 Z1305 30),Z2329,Z3501⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 (R u1 Z1666 1) 37),Z2560,Z3899⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z2796,Z4026⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4165,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2152,Z3231⟩,⟨Z401,(R (R u91 Z1391 91) u123 123),Z2349,Z3603⟩,⟨Z650,(R u100 Z1751 100),(R Z2593 u122 122),Z3942⟩,⟨Z936,(R u37 Z1913 37),Z2850,Z4047⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),Z2383,Z3663⟩,⟨(R Z722 u94 94),(R u100 Z1799 100),(R Z2644 u123 123),Z3982⟩,⟨Z992,(R u37 Z1971 37),(R u57 Z2924 57),Z4094⟩⟩,⟨⟨(R u12 Z152 12),(R u56 (R u32 Z1202 32) 56),Z2276,Z3359⟩,⟨Z478,(R u30 Z1520 30),(R u79 Z2428 79),Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1859 100),(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨Z1032,Z2020,(R (R Z3100 u122 122) u123 123),(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1073 85),(R u121 Z2106 121),Z3186⟩,⟨(R u79 Z331 79),Z1328,Z2335,Z3517⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3905⟩,⟨Z922,(R u101 Z1892 101),(R Z2802 u120 120),Z4031⟩⟩,⟨⟨(R u65 Z63 65),Z1129,(R Z2166 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z405,(R u91 Z1424 91),Z2354,Z3612⟩,⟨(R Z669 u69 69),Z1755,Z2613,Z3948⟩,⟨(R Z962 u27 27),(R u101 Z1935 101),(R Z2855 u120 120),Z4082⟩⟩,⟨⟨(R u1 Z104 1),Z1180,Z2209,Z3318⟩,⟨Z455,(R u32 (R u30 Z1503 30) 32),Z2390,Z3670⟩,⟨(R u79 Z755 79),Z1809,(R u100 Z2676 100),Z3990⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1983 u167 167),(R u57 Z2928 57),Z4100⟩⟩,⟨⟨Z173,Z1235,(R u37 Z2287 37),Z3424⟩,⟨Z495,(R u32 Z1562 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1865 100),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨Z1039,(R u56 Z2027 56),Z3105,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u30 (R u21 Z1078 21) 30),Z2135,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u79 Z335 79),(R (R Z1339 u94 94) u122 122),Z2341,Z3524⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1712,Z2579,Z3910⟩,⟨Z926,(R u101 Z1901 101),(R u56 Z2812 56),Z4037⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),Z2170,Z3246⟩,⟨(R u1 Z417 1),Z1447,Z2365,Z3635⟩,⟨Z701,Z1765,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3953⟩,⟨(R u91 Z971 91),(R u101 Z1941 101),(R u56 Z2869 56),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u56 (R u32 Z1191 32) 56),(R Z2220 u123 123),Z3323⟩,⟨(R u12 Z463 12),(R u32 (R u30 Z1511 30) 32),(R Z2406 u15 15),Z3742⟩,⟨(R u79 Z773 79),(R u100 Z1845 100),(R u100 Z2683 100),Z3996⟩,⟨Z1018,(R u101 Z1995 101),(R u121 Z2941 121),(R Z4115 u112 112)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1256 u27 27),(R u101 Z2304 101),Z3445⟩,⟨Z505,(R u79 Z1595 79),(R u57 Z2490 57),Z3854⟩,⟨Z894,(R u100 Z1869 100),(R u56 Z2764 56),Z4015⟩,⟨(R u21 Z1046 21),(R u100 Z2050 100),(R u57 Z3118 57),(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4139 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨Z287,(R u121 (R u91 Z1277 91) 121),(R u101 Z2317 101),Z3495⟩,⟨(R u12 Z516 12),(R u32 (R u30 Z1608 30) 32),Z2547,Z3872⟩,⟨Z901,(R u37 Z1880 37),Z2770,Z4023⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4159,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),Z2144,Z3225⟩,⟨Z382,(R u91 Z1381 91),Z2346,Z3560⟩,⟨(R u79 Z645 79),(R Z1735 u36 36),(R Z2589 u122 122),Z3916⟩,⟨Z932,(R u37 Z1908 37),Z2824,Z4043⟩⟩,⟨⟨Z87,(R u85 Z1158 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3262 u123 123)⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),(R Z2377 u112 112),Z3649⟩,⟨Z719,(R u100 Z1796 100),Z2639,Z3959⟩,⟨(R u91 Z982 91),(R u37 Z1961 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4091⟩⟩,⟨⟨Z141,(R u32 Z1199 32),(R u100 Z2257 100),Z3351⟩,⟨(R u12 Z473 12),(R u32 (R u30 Z1516 30) 32),Z2425,Z3753⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u100 Z1853 100),(R Z2695 u120 120),Z4001⟩,⟨Z1024,Z2009,Z3052,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R u121 Z2096 121),(R u30 Z3167 30)⟩,⟨Z293,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3503⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3900⟩,⟨Z908,(R u101 Z1889 101),Z2797,Z4027⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2156,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z402,(R (R u91 Z1392 91) u123 123),Z2351,Z3604⟩,⟨Z651,(R u100 Z1752 100),Z2594,Z3943⟩,⟨Z943,(R u101 Z1932 101),Z2851,Z4048⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),Z2198,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),Z2385,Z3665⟩,⟨(R Z723 u94 94),(R u100 Z1800 100),(R Z2645 u123 123),Z3983⟩,⟨Z1001,(R u37 Z1972 37),(R u57 Z2925 57),Z4097⟩⟩,⟨⟨(R u12 Z155 12),Z1214,(R u37 Z2278 37),Z3384⟩,⟨Z484,(R u30 Z1525 30),(R Z2429 u112 112),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1862 100),(R u37 (R u21 Z2719 21) 37),Z4005⟩,⟨Z1033,(R u56 Z2021 56),(R (R Z3101 u122 122) u123 123),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),Z3187⟩,⟨Z332,(R (R Z1336 u94 94) u122 122),Z2336,Z3519⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 (R u65 Z1698 65) 101),Z2571,Z3907⟩,⟨Z923,(R u101 Z1894 101),(R Z2803 u120 120),Z4032⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1130 21),(R Z2167 u122 122),Z3239⟩,⟨Z406,(R u91 Z1429 91),Z2355,Z3613⟩,⟨Z671,Z1756,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3950⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),(R Z2856 u120 120),Z4083⟩⟩,⟨⟨(R u65 Z116 65),Z1182,Z2214,Z3319⟩,⟨Z459,(R u32 (R u30 Z1504 30) 32),Z2394,Z3690⟩,⟨(R u79 Z765 79),Z1810,Z2677,Z3991⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4101⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1242 57),(R u37 Z2290 37),Z3427⟩,⟨Z502,(R (R Z1579 u15 15) u27 27),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3820⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1866 100),(R u101 (R u85 Z2745 85) 101),Z4012⟩,⟨Z1040,(R u56 Z2031 56),(R u57 Z3106 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u79 Z346 79),(R (R Z1340 u94 94) u122 122),Z2342,Z3525⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1729,Z2580,Z3911⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u56 Z2813 56),Z4039⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),Z2181,Z3252⟩,⟨(R u1 Z420 1),(R u30 (R u21 Z1449 21) 30),Z2372,Z3639⟩,⟨Z704,Z1782,(R (R Z2620 u59 59) u179 179),Z3954⟩,⟨Z972,Z1957,(R u56 Z2875 56),Z4087⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1192 56),(R Z2221 u123 123),Z3325⟩,⟨Z469,(R u32 (R u30 Z1512 30) 32),(R Z2408 u15 15),Z3746⟩,⟨(R u79 Z774 79),(R u100 Z1846 100),(R u100 Z2687 100),Z3997⟩,⟨Z1019,(R u101 Z1996 101),(R u121 Z2942 121),Z4116⟩⟩,⟨⟨(R u100 Z183 100),(R u121 (R u91 Z1265 91) 121),(R u101 Z2310 101),Z3488⟩,⟨(R Z506 u76 76),(R u91 (R u79 Z1596 79) 91),Z2511,Z3866⟩,⟨Z896,(R u100 Z1870 100),(R u56 Z2765 56),Z4016⟩,⟨(R u21 Z1048 21),(R (R Z2061 u112 112) u120 120),(R u57 Z3124 57),(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4140 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1061 85),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨Z288,Z1288,(R u101 Z2320 101),Z3496⟩,⟨(R u12 Z521 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2548,Z3896⟩,⟨Z903,(R u37 Z1882 37),Z2771,Z4024⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),Z2145,Z3226⟩,⟨Z387,(R (R u91 Z1389 91) u123 123),Z2347,Z3598⟩,⟨(R u79 Z647 79),(R u100 Z1749 100),(R Z2591 u122 122),Z3917⟩,⟨Z933,(R u37 Z1910 37),Z2832,Z4044⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨(R u65 Z440 65),(R u21 Z1464 21),(R Z2379 u112 112),Z3651⟩,⟨(R Z720 u94 94),(R u100 Z1797 100),(R Z2641 u123 123),Z3960⟩,⟨Z985,(R u37 Z1969 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u12 Z146 12),(R u56 (R u32 Z1200 32) 56),(R u100 Z2263 100),Z3352⟩,⟨(R u12 Z474 12),(R u30 Z1517 30),(R u79 Z2426 79),Z3756⟩,⟨Z830,(R u100 Z1854 100),Z2700,Z4002⟩,⟨Z1027,Z2011,Z3096,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4145,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u121 Z2100 121),(R u30 Z3178 30)⟩,⟨(R Z298 u69 69),Z1316,Z2332,Z3505⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3901⟩,⟨Z920,(R u101 Z1890 101),Z2798,Z4028⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4167,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),Z2161,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z403,(R (R u91 Z1393 91) u123 123),Z2352,Z3608⟩,⟨Z654,(R u100 Z1753 100),Z2606,Z3944⟩,⟨Z946,(R u101 Z1933 101),Z2852,Z4049⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1170 85),Z2200,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z449 65),(R Z1496 u94 94),Z2387,Z3666⟩,⟨(R u79 Z751 79),(R u100 Z1801 100),(R Z2646 u123 123),Z3984⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1973 37),(R u57 Z2926 57),Z4098⟩⟩,⟨⟨(R u12 Z158 12),Z1220,(R u37 Z2281 37),Z3417⟩,⟨Z491,Z1553,Z2437,Z3814⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1863 100),(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨Z1037,(R u56 Z2025 56),(R (R Z3102 u122 122) u123 123),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2112,Z3198⟩,⟨Z333,(R (R Z1337 u94 94) u122 122),Z2339,Z3521⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1703 65) 101),Z2573,Z3908⟩,⟨Z924,(R u101 Z1895 101),Z2806,Z4033⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1131 21),(R Z2168 u122 122),Z3241⟩,⟨(R u1 Z408 1),Z1435,Z2361,Z3632⟩,⟨(R u30 Z690 30),Z1758,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3951⟩,⟨Z969,(R u101 Z1937 101),(R u56 Z2862 56),Z4084⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1187 32),(R Z2217 u123 123),Z3321⟩,⟨(R u12 Z460 12),(R u30 Z1507 30),Z2399,Z3691⟩,⟨(R u79 Z771 79),Z1811,(R u100 Z2681 100),Z3992⟩,⟨Z1016,(R u101 Z1986 101),(R u121 Z2939 121),Z4102⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1245 57),(R u37 Z2291 37),Z3428⟩,⟨Z503,(R u91 (R u79 Z1591 79) 91),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3823⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1867 100),(R u101 (R u85 Z2746 85) 101),Z4013⟩,⟨Z1041,(R Z2033 u36 36),(R u57 Z3111 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 (R u21 Z1081 21) 30),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z349 u69 69),(R u91 Z1369 91),Z2343,Z3555⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1732,Z2583,Z3912⟩,⟨Z928,Z1905,(R u56 Z2814 56),Z4040⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1143 21),Z2183,(R Z3258 u123 123)⟩,⟨(R u1 Z421 1),(R u30 (R u21 Z1452 21) 30),Z2373,Z3641⟩,⟨Z708,Z1785,Z2627,Z3955⟩,⟨(R u91 Z979 91),Z1958,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4088⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1193 32),(R Z2222 u123 123),Z3326⟩,⟨(R u12 Z470 12),(R u32 (R u30 Z1513 30) 32),Z2420,Z3747⟩,⟨(R u79 Z775 79),(R u100 Z1848 100),Z2688,Z3998⟩,⟨Z1020,(R u101 Z1997 101),(R u121 Z2943 121),Z4117⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1268 121),(R u101 Z2311 101),Z3489⟩,⟨(R Z507 u76 76),(R u91 Z1597 91),(R u121 Z2516 121),Z3868⟩,⟨Z897,(R u37 Z1873 37),(R u56 Z2766 56),Z4017⟩,⟨(R u21 Z1052 21),Z2064,Z3129,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4141,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1062 85),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨Z290,(R u30 Z1293 30),Z2325,Z3500⟩,⟨(R (R Z538 u15 15) u27 27),Z1659,Z2551,Z3898⟩,⟨Z904,(R u37 Z1885 37),Z2778,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2147,Z3227⟩,⟨Z400,(R (R u91 Z1390 91) u123 123),Z2348,Z3602⟩,⟨(R u79 Z648 79),(R u100 Z1750 100),(R Z2592 u122 122),Z3941⟩,⟨Z934,(R u37 Z1911 37),Z2849,Z4045⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3291⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2382,Z3661⟩,⟨(R Z721 u94 94),(R u100 Z1798 100),(R Z2642 u123 123),Z3981⟩,⟨Z989,(R u37 Z1970 37),(R u57 Z2923 57),Z4093⟩⟩,⟨⟨(R u12 Z149 12),(R u56 Z1201 56),(R (R Z2272 u76 76) u112 112),Z3357⟩,⟨(R u12 Z475 12),(R u30 Z1519 30),(R u79 Z2427 79),Z3757⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1858 100),(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨Z1029,(R u56 Z2019 56),(R (R Z3099 u122 122) u123 123),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z326 u5 5) u15 15),Z1322,Z2333,Z3506⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3904⟩,⟨Z921,(R u101 Z1891 101),Z2799,Z4029⟩⟩,⟨⟨(R Z61 u130 130),(R Z1128 u94 94),(R Z2164 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u91 Z1422 91),Z2353,Z3610⟩,⟨(R u79 Z656 79),(R u100 Z1754 100),Z2610,Z3947⟩,⟨(R Z957 u27 27),(R u101 Z1934 101),(R Z2854 u120 120),Z4081⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),Z2203,Z3317⟩,⟨(R u65 Z450 65),(R u32 (R u30 Z1501 30) 32),Z2388,Z3668⟩,⟨(R u79 Z754 79),Z1808,Z2675,Z3989⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R u57 Z2927 57),Z4099⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1230 u96 96) u120 120),(R u37 Z2284 37),Z3420⟩,⟨Z492,(R u32 Z1557 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1864 100),(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨Z1038,Z2026,(R Z3104 u122 122),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1077 21),Z2117,(R Z3205 u122 122)⟩,⟨(R u79 Z334 79),(R Z1338 u122 122),Z2340,Z3522⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1704 65) 101),Z2574,(R Z3909 u112 112)⟩,⟨Z925,(R u101 Z1898 101),(R u56 Z2811 56),Z4036⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1133 21),(R Z2169 u122 122),Z3245⟩,⟨(R u1 Z414 1),(R (R Z1446 u76 76) u96 96),Z2362,Z3633⟩,⟨Z698,Z1763,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3952 u112 112)⟩,⟨(R u91 Z970 91),(R u101 Z1939 101),(R u56 Z2863 56),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1189 56),(R Z2219 u123 123),Z3322⟩,⟨(R u12 Z462 12),(R u30 Z1510 30),(R Z2404 u15 15),Z3694⟩,⟨(R u79 Z772 79),Z1817,Z2682,Z3995⟩,⟨Z1017,(R u101 Z1987 101),(R u121 Z2940 121),Z4114⟩⟩,⟨⟨Z179,(R u57 Z1254 57),(R Z2299 u173 173),Z3430⟩,⟨Z504,(R u91 Z1592 91),Z2488,Z3824⟩,⟨Z883,(R u100 Z1868 100),Z2753,Z4014⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),(R u57 Z3117 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u30 (R u21 Z1084 21) 30),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z378 u16 16) u136 136),(R u91 Z1372 91),Z2344,Z3557⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z1733 u36 36),Z2586,Z3913⟩,⟨Z929,(R u37 Z1906 37),(R u56 Z2815 56),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1144 21),Z2185,(R Z3259 u123 123)⟩,⟨(R Z429 u137 137),(R u30 (R u21 Z1455 21) 30),Z2374,Z3644⟩,⟨Z715,(R Z1787 u36 36),Z2630,Z3956⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u65 Z130 65),(R u56 (R u32 Z1197 32) 56),(R u100 Z2251 100),Z3327⟩,⟨(R u12 Z471 12),(R u32 (R u30 Z1514 30) 32),(R u79 Z2421 79),Z3749⟩,⟨(R u79 Z776 79),(R u100 Z1849 100),(R u100 Z2689 100),(R Z3999 u112 112)⟩,⟨Z1022,(R u101 Z1998 101),(R u121 Z2944 121),Z4118⟩⟩,⟨⟨(R Z188 u76 76),(R u121 Z1271 121),(R u101 Z2313 101),Z3491⟩,⟨(R Z509 u76 76),(R u91 (R u79 Z1598 79) 91),Z2537,Z3870⟩,⟨Z898,(R u37 Z1875 37),(R u56 Z2767 56),Z4020⟩,⟨(R u21 Z1057 21),(R u57 Z2067 57),(R u121 Z3132 121),(R Z4136 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
