import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2741022 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819226791) (lf 5839151123) (lf 3211559)) (node (lf 7674638247921714299016) (lf 531458844581576726) (lf 1859683) (lf 92369446043676)) (node (lf 51681207468046) (lf 69823350956079) (lf 62129856897071) (lf 1597536)) (node (lf 26940786663433) (lf 1712327) (lf 8523800679) (lf 26940786663433))) (node (node (lf 4630585349) (lf 62126769446953) (lf 531472590289027094) (lf 3178821)) (node (lf 3557007381) (lf 105565532897448) (lf 8707908163813707907236) (lf 12885426211)) (node (lf 29139809902597) (lf 1144019871287689390) (lf 8855513644349823500462) (lf 17046683744)) (node (lf 128105521225897) (lf 1925325) (lf 8255283293) (lf 128105521225897))) (node (node (lf 2617434119) (lf 7084346957107568115856) (lf 6241869853) (lf 3211601)) (node (lf 450583) (lf 4362575931) (lf 1071983720075411622) (lf 17046683683)) (node (lf 125905692565637) (lf 141300197695665) (lf 8892402629997261095088) (lf 125905692565637)) (node (lf 1433763) (lf 15906611405) (lf 140204578824383) (lf 1433763))) (node (node (lf 2751602697) (lf 33538661720085) (lf 69825498701903) (lf 3309935)) (node (lf 6107144219) (lf 106115557138605) (lf 1941613) (lf 131953475846196)) (node (lf 100617059377319) (lf 15369609413) (lf 2007251) (lf 100617059377319)) (node (lf 15906250925) (lf 16040714439) (lf 3293443) (lf 15906250925)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 1810643) (lf 3195179)) (node (lf 3422724115) (lf 105015642742935) (lf 1876069) (lf 10469687324)) (node (lf 1335331) (lf 8523341883) (lf 69826438291535) (lf 16107724912)) (node (lf 26391030841352) (lf 1613961) (lf 7986798647) (lf 26391030841352))) (node (node (lf 10000343173) (lf 91882494582086001678942224) (lf 6241869907) (lf 3342661)) (node (lf 10537312403) (lf 4228341811) (lf 1892455) (lf 704547)) (node (lf 55528894275589) (lf 35738289143856) (lf 62129856946225) (lf 15772467302)) (node (lf 8560118005452542083208) (lf 1794243) (lf 8188166236) (lf 8560118005452542083208))) (node (node (lf 10134560903) (lf 3959857203) (lf 6241755165) (lf 3277139)) (node (lf 5838921751) (lf 35738221977629) (lf 16175145191) (lf 11274993704)) (node (lf 8412526040113556504708) (lf 9445602264933595545776) (lf 1007735) (lf 8412526040113556504708)) (node (lf 1053944579064430754) (lf 5436465223) (lf 1153061708313116862) (lf 1053944579064430754))) (node (node (lf 11342520453) (lf 32988905898004) (lf 6376087639) (lf 3219847)) (node (lf 51129237020685) (lf 864795044787683484) (lf 7315693645) (lf 12214517814)) (node (lf 127005875314855) (lf 15369543813) (lf 2056371) (lf 127005875314855)) (node (lf 15906349229) (lf 53331750412305) (lf 3227913) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 62125695688745) (lf 1810581) (lf 3211569)) (node (lf 10403111059) (lf 855785096552431766) (lf 55531914428452) (lf 131951865233436)) (node (lf 811043) (lf 106115691405495) (lf 13503584176538181550126) (lf 15435874390)) (node (lf 128104447402149) (lf 1044949476048404616) (lf 1007707) (lf 128104447402149))) (node (node (lf 13221798021) (lf 132504104607919) (lf 4501428942933745877018) (lf 3293511)) (node (lf 12147990677) (lf 16845873339) (lf 531485236082262054) (lf 15301640227)) (node (lf 99517413531813) (lf 141300197744829) (lf 62129789599792) (lf 17047576702)) (node (lf 483373) (lf 5436448837) (lf 2089087) (lf 483373))) (node (node (lf 11208417415) (lf 3959840787) (lf 121510666272924) (lf 3178861)) (node (lf 47832446984199) (lf 4362575901) (lf 132506789388457) (lf 100067638165556)) (node (lf 30239321546759) (lf 9445602263833815416992) (lf 1007699) (lf 30239321546759)) (node (lf 7315267629) (lf 6375989319) (lf 17249059008) (lf 7315267629))) (node (node (lf 95118293082253) (lf 9002857885867424759972) (lf 14967062734) (lf 98965710602256)) (node (lf 6936696433977169445004) (lf 1564735) (lf 132507057823949) (lf 139650191573046)) (node (lf 127005338427527) (lf 1468220762757849094) (lf 1126034062429536434) (lf 127005338427527)) (node (lf 4228259887) (lf 62128917192721) (lf 3277083) (lf 4228259887)))) (node (node (node (lf 873787397950718084) (lf 62125695672361) (lf 52232641372183) (lf 3178813)) (node (lf 1220629) (lf 106115288719529) (lf 128108474179749) (lf 12080021539)) (node (lf 1859747) (lf 140200686117039) (lf 140203907735759) (lf 15301640288)) (node (lf 101716705222821) (lf 181425459019852) (lf 17114816731) (lf 101716705222821))) (node (node (lf 1543577607) (lf 132504104607917) (lf 14967070875) (lf 3244363)) (node (lf 188435) (lf 9224227824150620029082) (lf 1071984270166999238) (lf 1925155)) (node (lf 125906229469349) (lf 141300197744801) (lf 132507057660081) (lf 125906229469349)) (node (lf 1433773) (lf 7315497029) (lf 572024230804963390) (lf 1433773))) (node (node (lf 1140924423) (lf 12148170899) (lf 6510338139) (lf 3162479)) (node (lf 1476558856) (lf 95507501207548606221221916) (lf 1941739) (lf 12080382004)) (node (lf 56628540137479) (lf 1859779) (lf 679987) (lf 56628540137479)) (node (lf 3984766962290204639244) (lf 14027448519) (lf 3195139) (lf 3984766962290204639244))) (node (node (lf 26939175854089) (lf 9002857885867424645268) (lf 53332622934096) (lf 15771762704)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 1067481769849749676) (lf 15772155968)) (node (lf 8486322024707295297670) (lf 15503777927) (lf 1040503) (lf 8486322024707295297670)) (node (lf 7449468967) (lf 16174948557) (lf 3195173) (lf 7449468967))))) (node (node (node (node (lf 286725) (lf 11745419407) (lf 1522266157846519826) (lf 3227943)) (node (lf 7674638256168252850312) (lf 531454995955236886) (lf 6913040483) (lf 98966515908636)) (node (lf 51681207435278) (lf 8523358271) (lf 69826572574799) (lf 15302418532)) (node (lf 26940786647049) (lf 1908935) (lf 8523800663) (lf 26940786647049))) (node (node (lf 2483200005) (lf 62125695639569) (lf 531476438915268630) (lf 3195205)) (node (lf 3556941829) (lf 105565532881064) (lf 9003056068993060733092) (lf 12886237248)) (node (lf 55528894308389) (lf 1581121) (lf 9372026984762365821102) (lf 15772450916)) (node (lf 6789194545579406164104) (lf 1695939) (lf 8255283261) (lf 6789194545579406164104))) (node (node (lf 4764917767) (lf 8855301943827497320616) (lf 6510321741) (lf 3244369)) (node (lf 712727) (lf 4094124085) (lf 132506789404901) (lf 17046986878)) (node (lf 125906229436549) (lf 141300197695649) (lf 9445818464107209818288) (lf 125906229436549)) (node (lf 1532079) (lf 15906480269) (lf 1153061709118554334) (lf 1532079))) (node (node (lf 9740061023700435124228) (lf 32988906012708) (lf 6510338127) (lf 3342703)) (node (lf 10404369013426366930962) (lf 106115557138589) (lf 7584194661) (lf 139650057355316)) (node (lf 96218610196615) (lf 1876165) (lf 2007219) (lf 96218610196615)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 3326211) (lf 12684992677)))) (node (node (node (lf 1204357) (lf 1450033) (lf 1728661) (lf 3244331)) (node (lf 10134659219) (lf 855785096552530086) (lf 59930162520101) (lf 10469769244)) (node (lf 303139) (lf 4228309039) (lf 69826438291503) (lf 17047249022)) (node (lf 26391030824968) (lf 1908945) (lf 7986667575) (lf 26391030824968))) (node (node (lf 11074084997) (lf 91882494649641645491191824) (lf 8255152219) (lf 3162439)) (node (lf 12147925139) (lf 8254906427) (lf 56631493189671) (lf 1335382)) (node (lf 88253503491431971867082756) (lf 4362584112) (lf 62129722499121) (lf 131956831289446)) (node (lf 8560118009301034123400) (lf 1925339) (lf 8188166204) (lf 8560118009301034123400))) (node (node (lf 11208302727) (lf 3557187603) (lf 12839366271999406604316) (lf 3178845)) (node (lf 5838659603) (lf 4362575925) (lf 132506789404841) (lf 11275075624)) (node (lf 1368103) (lf 9445602264933595545760) (lf 974931) (lf 1368103)) (node (lf 1417261) (lf 6376005711) (lf 1148555359906676926) (lf 1417261))) (node (node (lf 11342585993) (lf 99517816152213) (lf 69825364418639) (lf 85771570872336)) (node (lf 51131384569877) (lf 864795044787617948) (lf 7315693613) (lf 12214599734)) (node (lf 127004935774343) (lf 1630279) (lf 1859795) (lf 127004935774343)) (node (lf 15906218125) (lf 62128917192781) (lf 3293449) (lf 15906218125)))) (node (node (node (lf 1597575) (lf 62126769446959) (lf 2007189) (lf 3309873)) (node (lf 12013723795) (lf 855784546461073558) (lf 59380406452260) (lf 139648446742556)) (node (lf 1351843) (lf 140200686117051) (lf 140203907735783) (lf 1925206)) (node (lf 101716705222823) (lf 647245) (lf 1007675) (lf 101716705222823))) (node (node (lf 7231862348606289805445) (lf 106114751766697) (lf 14967087323) (lf 3342663)) (node (lf 12147925125) (lf 16845889723) (lf 531481387455791142) (lf 15302156388)) (node (lf 95119098552453) (lf 106115691389105) (lf 62129655382064) (lf 139654083887216)) (node (lf 385059) (lf 6241787981) (lf 69826438225983) (lf 385059))) (node (node (lf 13355901063) (lf 92484965266054652776169490) (lf 1826911) (lf 3195245)) (node (lf 10134634630) (lf 4094074925) (lf 15638241449) (lf 105565196386356)) (node (lf 56628540153895) (lf 1614019) (lf 1007667) (lf 56628540153895)) (node (lf 4094009381) (lf 7449731143) (lf 17248944320) (lf 4094009381))) (node (node (lf 96216999387271) (lf 9002857885867424759956) (lf 17047478490) (lf 13087408144)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 132507057823917) (lf 13087801408)) (node (lf 127005875298439) (lf 1468229558850871302) (lf 2007269) (lf 127005875298439)) (node (lf 3288719375) (lf 12396644407632502292496) (lf 3293467) (lf 3288719375)))) (node (node (node (lf 1089541) (lf 62126769446957) (lf 531476438915366982) (lf 3195197)) (node (lf 1946329107) (lf 106115288703145) (lf 130307497435301) (lf 12080930868)) (node (lf 1351717) (lf 140200551866551) (lf 140203907735727) (lf 15435874400)) (node (lf 97318121808009) (lf 1695949) (lf 17114816699) (lf 97318121808009))) (node (node (lf 2617319431) (lf 106114751733905) (lf 1810525) (lf 3260747)) (node (lf 3691175955) (lf 1548349) (lf 1071984270166999206) (lf 1925283)) (node (lf 125905424130181) (lf 106115557171377) (lf 141303419314353) (lf 125905424130181)) (node (lf 1417379) (lf 7315628109) (lf 572024230268092478) (lf 1417379))) (node (node (lf 2751537159) (lf 12550856883) (lf 53332690001999) (lf 3211631)) (node (lf 180232) (lf 106115557187765) (lf 1958123) (lf 125356405981236)) (node (lf 88858040197222780681601030) (lf 1613893) (lf 549504032302579762) (lf 88858040197222780681601030)) (node (lf 11879686309) (lf 14966989007) (lf 3227907) (lf 11879686309))) (node (node (lf 44531361898505) (lf 1499191) (lf 6510329948) (lf 139647641436176)) (node (lf 6375858199) (lf 4362592311) (lf 1957999) (lf 131954281152576)) (node (lf 1384489) (lf 1035941177349128326) (lf 974951) (lf 1384489)) (node (lf 7449600047) (lf 16174948497) (lf 3227941) (lf 7449600047))))) (node (node (node (node (lf 286727) (lf 16040452263) (lf 1794259) (lf 3309863)) (node (lf 1204243) (lf 531458844581478422) (lf 15504023779) (lf 105563585773596)) (node (lf 106113677893777) (lf 4228341815) (lf 69826572574767) (lf 15436636262)) (node (lf 26391030841380) (lf 15637995657) (lf 8523800631) (lf 26391030841380))) (node (node (lf 4630683653) (lf 62126769446929) (lf 1794139) (lf 3227973)) (node (lf 10182836931262867980292) (lf 4228358203) (lf 9003074083391570215076) (lf 1597475)) (node (lf 55528088969221) (lf 35738289143856) (lf 9372022478413690945710) (lf 131956697071716)) (node (lf 8560118009301034123428) (lf 1794255) (lf 8255152189) (lf 8560118009301034123428))) (node (node (lf 4765048839) (lf 1466419) (lf 53332555702301) (lf 3293521)) (node (lf 3691175943) (lf 4094124061) (lf 15638257893) (lf 98967321215016)) (node (lf 6641602578041397330052) (lf 141300197630113) (lf 9445818464106941382832) (lf 6641602578041397330052)) (node (lf 1925295) (lf 8707854109071898083468) (lf 1153061709118554302) (lf 1925295))) (node (node (lf 9731907719) (lf 32988906012692) (lf 8523620447) (lf 3252619)) (node (lf 119859250946194) (lf 106115557073053) (lf 7584194637) (lf 105565330604086)) (node (lf 127005338443943) (lf 1613957) (lf 2056419) (lf 127005338443943)) (node (lf 11611185293) (lf 1712209) (lf 3350935) (lf 11611185293)))) (node (node (node (lf 1335429) (lf 35737416622121) (lf 14161584277) (lf 3309867)) (node (lf 12013707411) (lf 855785096552530070) (lf 59380406698052) (lf 126454307012636)) (node (lf 319523) (lf 8523341879) (lf 13503521126143398363182) (lf 786518)) (node (lf 97318121824421) (lf 1712265) (lf 2056315) (lf 97318121824421))) (node (node (lf 11074117765) (lf 106114751783081) (lf 8255168603) (lf 3211591)) (node (lf 99516339626117) (lf 12819341499) (lf 61029808136231) (lf 786467)) (node (lf 88255274378863047984037892) (lf 4362567728) (lf 62129789829200) (lf 139653412798566)) (node (lf 8560118009301034107016) (lf 1053962173398220994) (lf 8188035132) (lf 8560118009301034107016))) (node (node (lf 10134610055) (lf 3959873587) (lf 14832853149) (lf 3277149)) (node (lf 47832446984211) (lf 35738221912093) (lf 15638257833) (lf 15771959336)) (node (lf 30239724216359) (lf 9445602264933595480224) (lf 974899) (lf 30239724216359)) (node (lf 3288703013) (lf 7449747535) (lf 141304358904001) (lf 3288703013))) (node (node (lf 9887797121270329483268) (lf 101716973625493) (lf 6376054863) (lf 9663963152)) (node (lf 414347110381682700) (lf 851282596235411612) (lf 7315497005) (lf 15772074038)) (node (lf 100617059360903) (lf 56630687948871) (lf 1859763) (lf 100617059360903)) (node (lf 1433647) (lf 53331750395921) (lf 3195149) (lf 1433647)))) (node (node (node (lf 1335443) (lf 62125695688721) (lf 1098999269451923604) (lf 3227955)) (node (lf 14161207443) (lf 106115288719541) (lf 128108474425509) (lf 11274616867)) (node (lf 1368227) (lf 106115691372719) (lf 132507192058063) (lf 16107044950)) (node (lf 128104984289447) (lf 745549) (lf 8523833435) (lf 128104984289447))) (node (node (lf 1105927) (lf 97318390276241) (lf 16846135515) (lf 3162443)) (node (lf 810733704834072708) (lf 12550824091) (lf 531485236082032678) (lf 15435874339)) (node (lf 125905692598437) (lf 141300197744825) (lf 132507192107217) (lf 125905692598437)) (node (lf 483375) (lf 7315529805) (lf 572024230805094494) (lf 483375))) (node (node (lf 13356032135) (lf 12282405043) (lf 53332690034775) (lf 3309933)) (node (lf 1543675913) (lf 4094074909) (lf 16175145129) (lf 13087703092)) (node (lf 56627600613383) (lf 1630403) (lf 811091) (lf 56627600613383)) (node (lf 7315234853) (lf 5302181903) (lf 3162371) (lf 7315234853))) (node (node (lf 113261375774854) (lf 9002839869819446395028) (lf 17047478478) (lf 9664380944)) (node (lf 8117414157133615939732) (lf 4362592315) (lf 132507057627309) (lf 12885606464)) (node (lf 6715398561535624495238) (lf 15503843527) (lf 16443547829) (lf 6715398561535624495238)) (node (lf 7449485359) (lf 12396716465226540220432) (lf 3326235) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 62125695672337) (lf 423386199232135190) (lf 3326269)) (node (lf 3556941843) (lf 105565532897460) (lf 9003074085041039229124) (lf 12214255651)) (node (lf 29140078370853) (lf 140200551833775) (lf 140203773452495) (lf 1925216)) (node (lf 128104984289445) (lf 1679555) (lf 16846119099) (lf 128104984289445))) (node (node (lf 4764803079) (lf 132504104607913) (lf 6510321755) (lf 3293515)) (node (lf 5838659603) (lf 35738222026805) (lf 1044962122311188646) (lf 16107044899)) (node (lf 99517413499013) (lf 106115557105825) (lf 9445818464107210014928) (lf 99517413499013)) (node (lf 1532077) (lf 15906513101) (lf 572022031244836926) (lf 1532077))) (node (node (lf 1140924421) (lf 12282388627) (lf 69825498701911) (lf 3244399)) (node (lf 163848) (lf 106115557187741) (lf 1925347) (lf 126455917625396)) (node (lf 88859811084653856798556166) (lf 178125984538628) (lf 2056437) (lf 88859811084653856798556166)) (node (lf 12685025453) (lf 16040730831) (lf 3252619) (lf 12685025453))) (node (node (lf 360314359609671688) (lf 279253416822489110) (lf 6510329936) (lf 10469269532)) (node (lf 34086605471758) (lf 69823350956087) (lf 69826572574823) (lf 139650862661696)) (node (lf 26940786663461) (lf 1630405) (lf 974935) (lf 26940786663461)) (node (lf 11879702695) (lf 1728595) (lf 3309861) (lf 11879702695))))) (node (node (node (node (lf 1161947396767268868) (lf 16040583343) (lf 1728659) (lf 3162411)) (node (lf 1543675923) (lf 101717107859607) (lf 8634112179769926238370) (lf 13087506460)) (node (lf 10805805200) (lf 69823216705591) (lf 62129856700463) (lf 1925315)) (node (lf 22542538801160) (lf 1712325) (lf 7986798679) (lf 22542538801160))) (node (node (lf 4630814725) (lf 91882494649641645491191848) (lf 6376104027) (lf 3293509)) (node (lf 99516339626131) (lf 8254890043) (lf 9003074085041038983332) (lf 1597603)) (node (lf 55528894341157) (lf 4362584124) (lf 1974385) (lf 139653278580836)) (node (lf 8560081976655523119240) (lf 1925327) (lf 7315628093) (lf 8560081976655523119240))) (node (node (lf 9597689991) (lf 3691421747) (lf 6510321693) (lf 3342673)) (node (lf 5838659591) (lf 35738221977645) (lf 128108608659625) (lf 13087604776)) (node (lf 8412490009117514285188) (lf 7121298999747529801888) (lf 9445818463007429755056) (lf 8412490009117514285188)) (node (lf 1925307) (lf 1695823) (lf 1153061709118423230) (lf 1925307))) (node (node (lf 11342520455) (lf 29140413874196) (lf 69825364451415) (lf 3187075)) (node (lf 1286173) (lf 103915996946589) (lf 7584194605) (lf 13087719478)) (node (lf 100616656707719) (lf 15369543813) (lf 2056403) (lf 100616656707719)) (node (lf 15906218149) (lf 62128917192783) (lf 3178761) (lf 15906218149)))) (node (node (node (lf 1597573) (lf 26941189333009) (lf 2007261) (lf 3326251)) (node (lf 14161191059) (lf 828762948696850582) (lf 59380406698020) (lf 15771861020)) (node (lf 417827) (lf 8523341871) (lf 13503584177088541343790) (lf 15301640278)) (node (lf 101716168335525) (lf 1908873) (lf 1040507) (lf 101716168335525))) (node (node (lf 11074183301) (lf 132503030849705) (lf 6376087579) (lf 3227975)) (node (lf 10537312389) (lf 12685107355) (lf 531485236082262086) (lf 1335392)) (node (lf 88255274414894044026257412) (lf 106115691421873) (lf 62129789829168) (lf 16108052592)) (node (lf 368675) (lf 1679437) (lf 7248511036) (lf 368675))) (node (node (lf 13355835527) (lf 3691405331) (lf 14832738461) (lf 3318163)) (node (lf 5838921751) (lf 4362575917) (lf 16175145189) (lf 139649252048936)) (node (lf 56628003282983) (lf 9445602264933327044768) (lf 1007715) (lf 56628003282983)) (node (lf 4094042157) (lf 5436465167) (lf 17249059056) (lf 4094042157))) (node (node (lf 86321394720901) (lf 6936804533563976614036) (lf 8523604055) (lf 10939924496)) (node (lf 88521223348365) (lf 864795044384964764) (lf 13429734148748914294828) (lf 131953610063926)) (node (lf 127005875364007) (lf 56630687883271) (lf 1728691) (lf 127005875364007)) (node (lf 3288719399) (lf 62127843418129) (lf 3277077) (lf 3288719399)))) (node (node (node (lf 1597587) (lf 35737416605737) (lf 52232641470535) (lf 3309875)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 130307497681061) (lf 11275624488)) (node (lf 1466531) (lf 140200686117047) (lf 132507192058031) (lf 17046683734)) (node (lf 101716168335497) (lf 745551) (lf 8523833403) (lf 101716168335497))) (node (node (lf 1006706695) (lf 132503030833321) (lf 14832853147) (lf 3195211)) (node (lf 1237015) (lf 16845856923) (lf 131407143297191) (lf 15436374118)) (node (lf 99517145063557) (lf 141300197744817) (lf 141303419347153) (lf 99517145063557)) (node (lf 1342104577880981538) (lf 6241755205) (lf 572024230805094462) (lf 1342104577880981538))) (node (node (lf 1122313) (lf 12550840499) (lf 69825498701915) (lf 3342701)) (node (lf 180244) (lf 4094009373) (lf 1080992019110461608) (lf 12080300084)) (node (lf 56628540203047) (lf 1728707) (lf 811059) (lf 56628540203047)) (node (lf 7315365933) (lf 7449862223) (lf 3187075) (lf 7315365933))) (node (node (lf 1187857) (lf 9002857884217955877012) (lf 53332690051153) (lf 9664462864)) (node (lf 8117414155484147122316) (lf 69823350956091) (lf 1080994218401956012) (lf 12885688384)) (node (lf 8486285992611741450374) (lf 13893165191) (lf 2007221) (lf 8486285992611741450374)) (node (lf 4228243495) (lf 16174948559) (lf 3178789) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 531476438915366934) (lf 3350935)) (node (lf 1946329093) (lf 101717040857256) (lf 9003074085041039229092) (lf 12215148598)) (node (lf 55528357437477) (lf 864796144299327662) (lf 140203773452463) (lf 16107044960)) (node (lf 101716168319113) (lf 1794253) (lf 1144052309766652090) (lf 101716168319113))) (node (node (lf 4764852231) (lf 132504104607889) (lf 53332555816989) (lf 3342667)) (node (lf 188423) (lf 35738222026781) (lf 1071984270166769830) (lf 16107462768)) (node (lf 125906229502117) (lf 141300197728433) (lf 9445818464107210014896) (lf 125906229502117)) (node (lf 1925293) (lf 15906480325) (lf 141304358887615) (lf 1925293))) (node (node (lf 2751537157) (lf 1482805) (lf 6510338135) (lf 3285391)) (node (lf 1269787) (lf 103916399665309) (lf 2056427) (lf 15772057652)) (node (lf 88859811120685952352403462) (lf 1679557) (lf 2007267) (lf 88859811120685952352403462)) (node (lf 11879686285) (lf 14966972615) (lf 3260675) (lf 11879686285))) (node (node (lf 6493974569610265067656) (lf 531458844581576742) (lf 6510313552) (lf 10940022812)) (node (lf 51678791516174) (lf 4362592303) (lf 62129856897103) (lf 1597526)) (node (lf 22542605918217) (lf 13356277897) (lf 974903) (lf 22542605918217)) (node (lf 12819243183) (lf 6107619411) (lf 3326245) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106a39ac2fb064d 0x9e239bc36d08b6 0xa32137c26f0ac6 0x163c2dc427984aa) (w 0xc362c2830d0e73 0x16160f181e501e1 0xc4e18983190391 0x1cee2a585510b71)) (q (w 0x107239ec4cd0721 0x117c20ec4230a96 0x12cc2ab82828847 0x1d06232830c8e7f) (w 0x129a3a1c44308f5 0x12ea250c4a10abe 0x32406b44a78ada 0x1d1e27e85b68e8b))) (q (q (w 0x3cc07c82af01c9 0x15342ac841e81e7 0x1d261238280855f 0x163c2d6474b819e) (w 0x162c06784208e9b 0x108e06184228e9f 0x18da3a8c483095d 0x5a425e47538cd2)) (q (w 0x1d5e2c785b48eab 0x16d23acc24704cd 0x1c8c0e4475b8aa2 0x1d7608981310272) (w 0x7223afc5790b6d 0x8cc0e447618262 0x7c00e87588ec7 0x1d9e178832a8ecb)))) (q (q (q (w 0xe64306864f0c79 0x146c0e44769836e 0x964139476b89b6 0x1794307476d8156) (w 0x155c248460f836e 0x1dc6229847c8edf 0x12fa3b9c25d0031 0x584148477582d2)) (q (w 0x1de618d81c88eef 0x16e23bdc4830921 0x18340db45958b2a 0x13340b581aa8c1b) (w 0x1dfe1f085248efb 0x5a41bc8773051d 0x1cee39d841e8ee7 0x45408b828f0d3d))) (q (q (w 0x135411e81aa8f03 0x1e1621d85ac8f07 0x128a3c3c2250659 0xb54131478986c6) (w 0xe643a9865a8f17 0x46c0c2450d8a1a 0x1e36181832a8ea7 0x182c3c7c6650bb5)) (q (w 0x79c27b4791800e 0x10523c9c49d0946 0x1e3c31c47958876 0x16aa3c7c399000e) (w 0x1d8413a479789c2 0x1e6609e82748ec3 0x18e23cdc24704c5 0x153c247479d8cca))))) (q (q (q (q (w 0x160c22e841a8f3f 0x1e8e123827e8f43 0x11f23d2c1230921 0x17942f147a788ca) (w 0x25e12c80968bc7 0x6122f2c25b0ae1 0x96c0e447a98246 0x1eb62c785a88f57)) (q (w 0x14fc1ec84f50759 0x1d2a1ecc3550a8a 0x166c0e444f58b16 0x1ebe165832c8e97) (w 0x11f23d8c0c301b5 0xf9423f47b387e2 0x1ede27085a88f6b 0x176e2ee85db000d))) (q (q (w 0x14fc2a283bd09f1 0x1ee603080da8bbb 0xcaa3ddc0b701ad 0x95413847bd8416) (w 0x1f060b281c88f7f 0x6da3c8c791036d 0xbc42e5460b8c16 0x1f162a7848c8f87)) (q (w 0x72231cc6390731 0xb7c0e447c785b6 0xac43b042df85ce 0x3723b0c4df0ad2) (w 0x78c13947c980ae 0x175c2ea80068f97 0x175e04a85708bab 0x10723e6c3170b89)))) (q (q (q (w 0x137c3a547cf816e 0x1f46229847a8e97 0x36a3e9c0610ce9 0x96c15c47d5818a) (w 0x1f6604c80d68faf 0xbec14247db816e 0x153413e47dd8b16 0x1564141427d850a)) (q (w 0xda425142858842 0x153627185a886d3 0x16b23efc0a301b9 0x26420a47e18aa6) (w 0x117436747e384ca 0x9742b847e58d92 0xad42b847e7880e 0xb4c2d542b5856e))) (q (q (w 0xc6c2e542b789ce 0x4540e1859b02ea 0x1fa610f832c8637 0x9cc3f5c2e10f8d) (w 0x78c17547ed82de 0xba40de82ee8fdf 0xbbe28285b485d3 0x1fc625183bf093d)) (q (w 0x16e23f9c2d10659 0x123a3fac46f0606 0x14fa3fbc2670aae 0x1f1a3fcc545077a) (w 0x16d23ccc2730f32 0x2406947c789fa 0x147c0e4400b8016 0xb7417281c88ff7)))))) (q (q (q (q (q (w 0x1ffe24184b08ffb 0x9ba311c6690c45 0xf8429148018236 0x142428587689007) (w 0x20162aa84b28a17 0x1ffa403c4850975 0x13f4258480989fa 0xc36237830c9017)) (q (w 0x1ff2406c231069d 0x203e1a78351062a 0x1302408c4e30b55 0x124a409c4fb06d6) (w 0xab43f7481589c6 0xa2a3f7c27504e6 0x13ec257481782de 0x201640284209033))) (q (q (w 0x11bc40dc5790e71 0x207e18b828a903b 0x9d2410c4fd0ead 0x1a411c55f0ada) (w 0xbc440e45e38bc6 0xc861568320904b 0x9d23bcc31d0ef1 0xa2a413c5750286)) (q (w 0x8041474829840a 0xc84415c25504f2 0x1f2c13a432184f2 0x200615d88008f97) (w 0x3e2416c77904f1 0x120c259482f805a 0x160c2c787f49063 0x95419082728feb)))) (q (q (q (w 0x20ce18b82788643 0xa2a41ac74b0b89 0xd8424e483780a2 0x70c176483989e2) (w 0x15a42e242ed8372 0x20f624284b89077 0x17242e3851b0e95 0xe643ce86248b8f)) (q (w 0xb8411c83508f3b 0xb40f28146907f 0x137c2cf48418226 0x149626d85248b3f) (w 0x14821bdc35506f5 0xd64243452189b6 0x5d608a8174890f 0x5da0bcc11502f1))) (q (q (w 0x136c2914177822a 0x13de26c84f68a47 0x51a27cc4d909f1 0x44c0a241478226) (w 0x5260898148828b 0x20ca3bfc4db0efd 0x136c4014833852a 0x56e086815a9007)) (q (w 0x5720afc10d02bd 0x43c129415d821a 0x4ae085812a84a7 0x4ba096c10b0259) (w 0x19c3be412f8216 0x1e262b987888efb 0x1cda1b4c57306d1 0x33c3ee47378b0e))))) (q (q (q (q (w 0xf660df83d88fbb 0x1dca3b0c55d0ec1 0x111c23d477386aa 0x1e6600687989087) (w 0x1a2f0c5e1000d 0x177c00345d98bb2 0x177e30381b6800f 0x94a0dbc609036d)) (q (w 0x185c12946078c2a 0x182631a839884a7 0xe6230ac6370731 0x18f41cc46178c76) (w 0xe6631f83988c6b 0x18aa201c6490805 0x199c32c462b8cce 0x177e33385de8c6f))) (q (q (w 0x17b2304c6670c11 0x19a42fc45ed8cd2 0x186e334861a8bf3 0x176231dc6690ca5) (w 0x19a40db45d98cd2 0x18563348614836f 0x17ea2f4c6650bd1 0x199430145fb8cca)) (q (w 0x189633286248c07 0x181a317c6650c5d 0x197c00346078cca 0x185e32f8616800f) (w 0x17ca2f5c64f0bd5 0x193c31345f38c9e 0x18c632786308c4f 0x178231ec64f0c89)))) (q (q (q (w 0x193c31a45e18c9e 0x17fe30f85fe8c6b 0x18722fac61f0be9 0x1c1c00c461d8c3e) (w 0xe8e1d180188c3f 0x621abc3570031 0x1a9400c435386a6 0xd561aa80188c7f)) (q (w 0x621acc3590031 0xea400c439d873a 0x191636380188753 0x62324c7030031) (w 0x1c2c00c464f8de6 0x196638480188ca7 0x6232fc6ff0031 0x1c1400c46658dce))) (q (q (w 0x19a638080188ccf 0x62352c6d50031 0x1a1c00c46738ce6 0x5e00b83ac8033) (w 0xeb2343c6a70759 0x4c1d6400f801e 0xeb635d86868027 0x121a30fc6bb0c3d)) (q (w 0x42431f44878232 0xd6608c83588c7f 0x1922322c6970c89 0x1a8c32746498d66) (w 0x194e36186528c9f 0x197a32cc6bf0cb1 0x1a7c332465f8d56 0x199e35b86668ccb))))))) (q (q (q (q (q (q (w 0x1a92334c6af0cd1 0x19bc33946878d36 0x6633f80188cdf 0x99a339c5811011) (w 0x48c3fb46a58aae 0x48c3b782628d4f 0x92c12487908d8f 0x1b5613482650242)) (q (w 0xbec373c0cf0501 0x6a40ed81488de7 0x1bfe0b584cd0efa 0x166c3e582eb04e5) (w 0x91c13242eb8ad2 0x1c0e3bc828c8e03 0x1da2382c303064d 0x123c24881d10772))) (q (q (w 0x11b423486348e0f 0x1c2e09b82748e13 0x1a0a175c55d05d5 0x1232341c2cb05a2) (w 0xb4439a476f86b6 0x1df60b484ba8e6b 0x1fde11180610315 0x154c404c12304c5)) (q (w 0xbc13848459022 0x2126310835c908f 0x212e247854f0b51 0x1e42426c3eb08fd) (w 0x14ba427c14f02aa 0x612428c4e109f6 0x176a429c11b0296 0x119423d48558176)))) (q (q (q (w 0x2166060828090af 0x165242dc0c101ad 0xfac1cc459588ae 0x60413e485d87ce) (w 0x218604f80dc90bf 0x11ea431c1530ffd 0x9343c8486588b2 0x21a6110832c90cf)) (q (w 0x21ae086810b0309 0xa02436c0c50bc5 0x21c605d886f849e 0xe62439c0b901ad) (w 0x1eec147487587ae 0x21e614a87be90ef 0x17ba43dc5590501 0x30406d45ef800e))) (q (q (w 0x123c092835c90fb 0x26c076487f891a 0x220617d832a81db 0x220e05d809b01ad) (w 0x193a442c09b0bc1 0x221e0078013002e 0x194a444c1510505 0x222e398800f0026)) (q (w 0x16e2446c2950519 0x165c232888f8612 0x44424786b09123 0x31442a48938216) (w 0x1e5604c879490ab 0x16d242fc85f01b5 0x27c436489588ca 0x21b606e888301b6))))) (q (q (q (q (w 0x204244bc4e30919 0x186416c48998b1e 0x217230cc2a70bbe 0x11fc2c882a70c1e) (w 0x11f244dc5af0b52 0xc5c2e5446388c6 0x14c41eb847c913b 0x21fa44fc85d0732)) (q (w 0x22862a785910f3a 0x18662d786190b51 0x226e44d852b08fd 0x124c451c05f06b9) (w 0xa9440d48a58316 0xb62453c5110c1e 0x229c0da81fb0656 0x21fc24188a5023e))) (q (q (w 0x185430e86210cb6 0x111c23b889f0c12 0x228440885a9087a 0x14cc29783e707d6) (w 0xcaa0dac86b09c6 0x164c2d6447785fe 0x20a43fc2c50c3b 0x197c1c3838900e6)) (q (w 0x95c12c84150392 0x1bc03882770ade 0xb8c08280f91082 0x111c34485770162) (w 0x19d437a889b0876 0x88c11082110432 0x1aac389817b0416 0x97c38781b50d52)))) (q (q (q (w 0x14040a784b080e7 0x7c40fa85b6836b 0x7c40fa85bc8447 0x1e3e05f878e870f) (w 0xa8244dc6150c81 0xa86137827704aa 0x16c06d8041030d 0x228644d83f4913f)) (q (w 0x18a2452c0250925 0x229e012835d0bc6 0x22a612a829504e5 0x22ae06d81810505) (w 0x171a456c02501b9 0xa5418b834905c2 0x155c25948af8b9a 0x7c40f7827c9163))) (q (q (w 0x22d60e785ae9167 0xb0430e48b789d6 0x1b407682d89173 0x19042f6861b0bb2) (w 0x1b602f805b07ea 0x13a41d887c50b51 0xf2c22c876881db 0xb6645c847f01da)) (q (w 0x12ca052c5ef0149 0x7bc3ff40438086 0x120c24741ef83ea 0xf441eb84ae8bb3) (w 0x17be314835c8bdb 0x10a30dc05f1159 0xec41ae40438082 0x22b628985448c83)))))) (q (q (q (q (q (w 0x229245dc4830919 0x184411548a5824a 0xe5c1ca83f48457 0xe5e18b8348872b) (w 0x22f61db83bb0925 0x155c12788a70921 0x22f444f88ab01ae 0x15ec2418042913f)) (q (w 0x20c62bd88309157 0x118423e83cd0b69 0x13ac0e785aa917f 0xbde17b83269183) (w 0x122e2d0848b0ab5 0x22322d0c7c50b55 0x5bc16f488d84aa 0x231604380a49187))) (q (q (w 0xc9a463c03106a5 0x3f2464c2c105ea 0x23020f9c1f103e6 0xa4a460c4eb0f3e) (w 0x16c3ea48cb82de 0x233601181868fab 0x3c00b80130c91 0x22d60e888b4919f)) (q (w 0x2346092805f0315 0x2312469c57b0ffd 0x62406d80dd0082 0x144c25f404190d6) (w 0x235e2e6834c91ab 0x35a463c113118d 0x1be444340fb81f6 0x176c22c8638910f)))) (q (q (q (w 0x11ec1e587d51106 0x1c4189488388fe 0x18445048d9869a 0x2376060828291b7) (w 0x13ba46fc44710ad 0x215a32ac6350caa 0x1dbc20a48e18876 0x177a3b7c56b0902)) (q (w 0x153c31085ab0582 0x60c249848f06ba 0x238e10b820d00be 0x31415088c30dd1) (w 0x61c45288c50236 0x52c47180db01ba 0x1504270876f0976 0x5ec12f84c90a26))) (q (q (w 0x15dc35486ab0e26 0xfec10586890162 0x31637a821f0cea 0x231445381250921) (w 0x36c06e8043010e 0xf4c3ce48a58906 0x124441888d306ba 0x229402f81830302)) (q (w 0x314388857b0906 0x12ea062c6a904be 0x52c26488a58a26 0x46c2ec81850e22) (w 0xaec2d382a10ede 0x1a2405880c5065a 0x5ec2238443087a 0xb62062c5770dea))))) (q (q (q (q (w 0x1dbe23d820d042e 0x2c40fb87530541 0xaec167868905b2 0x1dbc196832b0fe6) (w 0x5ec062847b05b3 0x15dc37a86a90e2a 0xbde16082f6818b 0x1d4e10682170c19)) (q (w 0xcac16783010ed1 0x18d417b8753065a 0x163c221843d117e 0xbde37a86a90af2) (w 0xc0628b816f0975 0x31438b82f710ad 0xb62062c70f00e6 0x1bd423d86a902f6))) (q (q (w 0x15fc43142d98aee 0x31421d82d885ef 0x60c44f40c58e1e 0xb6635480c101b6) (w 0x8fc08288d901f1 0x234402080610cea 0x22a4374857f05b2 0x111c34482e30162)) (q (w 0x1c4c12f843b0aee 0x36a020c5cd0d56 0x1ba422c80c111b6 0xf2c17180b11152) (w 0x10423f80ed08f6 0x16b216cc5770e2a 0x236c2c8842f00da 0x3b41e5832300c2)))) (q (q (q (w 0x182c107839480db 0x1f5443685db0c8e 0x27c419878f0dd2 0x36c06e80b7010e) (w 0xb64344887f00da 0x11ec1e586a904be 0x10445b847f01da 0x1a22036c70f0e2a)) (q (w 0x8e42e3420f85b2 0xb662e68317115e 0x3b43548883041d 0xb6437488d108fe) (w 0x1aac020847b08a6 0x106387806d0e2a 0x5c00780130cbd 0x1d04374406d8e26))) (q (q (w 0x15dc17180b11152 0x10438b84470d12 0x314020871710ae 0x15942e5404180e6) (w 0x16f42a485ba80e7 0x173418985c6818b 0x8c41898834841f 0x22a21cac5cd0472)) (q (w 0x15dc217c2e30162 0x16ee00988c688b3 0x115e23084570c71 0x16f639880171115) (w 0x7221f6c3ed08fd 0x1cc23b7c2390462 0x9c23c7c4df0b86 0x1e3a41ac1170226)))))))) (q (q (q (q (q (q (q (w 0xb8c33f478f89b6 0x2c4059801890c7 0x21b605583548033 0xcb2441c5910b51) (w 0x2ac00c488b859e 0x121e26e84868033 0x612423c84704e5 0x146c2e2489f82a6)) (q (w 0x22de2c685ac915f 0xb7e05882df04e5 0xd2417087d1041d 0x231e459832a9187) (w 0x43c14148d985f6 0xcaa46dc0c1021a 0x17b423e48e383de 0x239602283708bdb))) (q (q (w 0x162417c815704fd 0x239e0ac828284ff 0x183430585e110aa 0xf341e484ae91d3) (w 0x6aa2f6c5ed11d7 0xc7414548ed8416 0xbfc47148ef82c2 0x23c60b0828a91c7)) (q (w 0x23a2479c1d50255 0x13ec25848e98b12 0x16b42c6854f0b96 0xb2c2d548f58af6) (w 0x23e604880e491ef 0x51a47dc45f08f5 0x160441048fd86c6 0x23fe1ef837a9043)))) (q (q (q (w 0x106a480c4e30a5d 0x138c2d0490388a6 0x241e2898394920b 0x151a484c4e10941) (w 0x12dc0bb490b89e2 0x14ca25bc055040a 0xfc423f490d87e2 0x20fc189834a921f)) (q (w 0x244e2ba82729223 0xc60188499028d 0x128a24cc36511f9 0x15f420f48239046) (w 0x24561f2839091fb 0x245e13a87cb028d 0x11f248cc4050829 0x160c39c491b88be))) (q (q (w 0x20a61038828923b 0x16d248fc05102ed 0x16043e349218a06 0x248e0fe81768f8f) (w 0x249621e845508f5 0x22d616788b50659 0x219a3afc58f0ebd 0x9f4140887102ae)) (q (w 0x249e242857090cf 0x1722494c0a101ad 0x111c47d492b8a36 0x24be1ba84b8925b) (w 0x144c2e1451d8a3a 0x24ce0f381449263 0x8f414d84d50349 0x3041788280926b))))) (q (q (q (q (w 0x28416a8264926f 0x24ee1b184a09273 0x36a49ec24710b1 0x168c246493f80f6) (w 0x250e1b1849c9283 0x12f24a2c0c901b5 0x251e1bc848502d6 0x1bca4a4c2d1064d)) (q (w 0x18406e46f38afe 0x25360f584f69297 0x172217ec2fd0649 0x98a1edc3db07ba) (w 0xfdc2a243dd8596 0x25461788326929f 0x15ac25189330939 0x5a40d445618ac2))) (q (q (w 0x254e17883249267 0xc924aac169051d 0x9d24abc2f10416 0x57a4acc2550aea) (w 0x7940a2495b8c06 0x257e14b827292bb 0x256614b813912b1 0x258626680690351)) (q (w 0xa0a4b1c2cb064d 0x95c1384965855e 0x8b43b149678272 0x59411781aa8ec7) (w 0xeec213839882cb 0x12cc0fc815a92d3 0x12143aa496b895e 0x162c157828092db)))) (q (q (q (w 0x16b24b8c0c912df 0x30c20f497385a6 0x25b6263896c92eb 0xb4c13181d50b5d) (w 0x25e61e4837292ef 0x1a64085810f07b9 0x15dc3f6828a92f7 0x1ae4084829504aa)) (q (w 0x175e24385d68fdb 0x202478c31511e1 0x123a041c08301de 0x138c44940ef89c6) (w 0xff42ad497d8d62 0x1af440586b492ff 0x44408684cf098a 0xffc1b8480b8af2))) (q (q (w 0x12c425985090c12 0x1884264862b0d6a 0x13a4271835d0d7a 0x156c35888930922) (w 0xc087810d1016 0x15e4088810b000a 0x2cc38540058b1e 0x1de4145470b8aee)) (q (w 0x42413a87cb0322 0x64614b82550d72 0x2ac31f816710ed 0x95414b81910132) (w 0x202e2bb80050d82 0xa3435082f11291 0x19f443b80511066 0x21de12a80990162)))))) (q (q (q (q (q (w 0x1f2c4168779106d 0x95435c810910ee 0x22dc2b848778aee 0x51c20a84950876) (w 0x9d43e582bb0062 0x18fc055840704e6 0x14360825510ee 0x143a018c80b0aee)) (q (w 0xd741b686210c6e 0x1244274883111a6 0x132435888930d6a 0x21ac11086bd099e) (w 0x4440858003021a 0x1a8435484958366 0x202c34a8031052a 0x12543504031800a))) (q (q (w 0x2cc0c88695052a 0x1436085770062 0x202e2e688c28c6f 0x19f40fe84d7088e) (w 0x1a8421787990fda 0x1de414586ad092a 0x1aa431b87cb104e 0x1a5412a86b90212)) (q (w 0x15dc01880b30322 0x18fa018c0050d82 0x1e74320419182ce 0x1b0440e86a8885f) (w 0xbc44a486a11066 0xa5c13c80a70cfa 0x29c385863e814f 0xa5c12a828f02ce)))) (q (q (q (w 0x34a053c0990f76 0x1440b485770bae 0xc9c178828d0516 0x95408482bb0ec2) (w 0x12560538959052e 0xae40b3809101a5 0x20b43bc81c90516 0x9cc137855d0262)) (q (w 0x95435c8109092a 0x1fd436080a7052e 0x9543fa86c111de 0x64224ac6a9052e) (w 0xae413c828b0122 0x4dc09881c90622 0x1fac139826f0aba 0xa5c12a86b90212))) (q (q (w 0x23c424a86a1014e 0x95414b84950d42 0x10ec24c8414814f 0x21020c8c0a70e9a) (w 0x2042a083910936 0xdac35e866d07f6 0x12cc110821f00ae 0x42c086886b030e)) (q (w 0x642040c6950222 0x11bc39d41918576 0x15f4178831d0d82 0x172c229841e892b) (w 0x5bc40344d78afa 0x20a404086a08abb 0x15f4435820b0062 0x9d405386950d52))))) (q (q (q (q (w 0x14a435e408184aa 0x1ab422385af1016 0x175e10586b90212 0x1b042c7897f0321) (w 0x204171867d0bae 0x43c13982750576 0x12c443582550372 0x43405386950222)) (q (w 0x80c10086a90afa 0x125414540818aee 0x5bc04086b48323 0x20ac05b82550322) (w 0x20641587db0d52 0x150435884e1091d 0x19b428b83fb0aba 0x82c110821f0d7a))) (q (q (w 0x1ad4088810b10d6 0x17641b186b08323 0xfec2a0839109c2 0xdac27d86bd0cda) (w 0x82c110821f00ae 0x21ac0c384b30962 0x15f4088810b021a 0x29c34a80310403)) (q (w 0x20414a86a10d52 0x20414a86a10322 0x20605386950062 0x64624e843b0f6d) (w 0x163c2da845d0d59 0x80e27d85130d82 0x22a224ac45f0d59 0x1fac05b85770fb2)))) (q (q (q (w 0x175e08480810d72 0x1b0231bc75b083d 0xfec2a085130fea 0x88410086bd0d6a) (w 0x82c01885d70d42 0x61c030866d10d6 0x29c34a810b021a 0x144c2e885468c7f)) (q (w 0x18433683fb0a82 0x82c085810d030e 0x1ad443582210d7a 0x29c34a86a10402) (w 0xbc413c470b8062 0x20cc36082950b72 0x1ab422e858f0e77 0x18fc38588330d82))) (q (q (w 0x245423e463f8afa 0x1e8443c836b0936 0x1cec2a888930aee 0x20cc36086ad08ba) (w 0x1ae408487eb0bae 0x61c02b80810062 0x29c34a810b021a 0x126e31f84e10afa)) (q (w 0xff42b8874b0ba1 0xc6c36045d78212 0x156c20d858f08a6 0x12ec1b583790bae) (w 0x72410185450972 0x224c2ba84f3090a 0x80435e86b507f6 0x138424d86a10442))))))) (q (q (q (q (q (q (w 0x424087857d0c7e 0xc412a81110d72 0x19b4435820b0102 0x42c086818700c2) (w 0xc635480a70d2a 0x236a040c0cf0505 0xc6018869d0afe 0x1722053c6170805)) (q (w 0x16d2084c4fb08a6 0x259a100c58f08ba 0x80e14d857505b6 0x20fc3f583131019) (w 0x13a41ae431b9222 0x42c0018491091e 0xc44bd40038222 0x12c429485a88807))) (q (q (w 0x1a5435a843b10d6 0xd8c26984c5082a 0xff4086897d0ae6 0x99c04c81110ab6) (w 0x42c0188699021e 0xd24105886a8937 0x1af426a85cd0d2a 0x1436083170936)) (q (w 0x98c15d84030d42 0x43c08580310d32 0x1ad420b84b28a53 0x12741da848508f2) (w 0x1ab42d484e109de 0x15cc1b184150876 0x188c31d80030d62 0x156c1fe81af021a)))) (q (q (q (w 0x43c13380990222 0x175e01886990216 0x1ad4259841708f5 0x16a4270849d090a) (w 0xd8c20a843b0d5a 0xff4088810d0ae6 0x1ab422d847a882f 0xc2d386210c12)) (q (w 0x105c358889309d2 0x264088855b07fe 0x42c087826704c6 0xe29480310d32) (w 0x14a62b983630829 0x105c4be85d70455 0x18443581b3035e 0x156c1338099030e))) (q (q (w 0x43c08880310d32 0xa6434a810b021a 0x44620186a10006 0x1b0435e831711ad) (w 0x41408880050936 0x61c10580610cda 0x28415d867d10d6 0xa6413382630d2a)) (q (w 0x1a64085810d0006 0x100c350810f0062 0xc040869c8007 0x23ea001c10f021a) (w 0x14644a740058876 0x5ac1bc84bc8063 0x30c24a841e8217 0x1272001c0030aa2))))) (q (q (q (q (w 0x96c145410d877a 0x44622e847a821f 0x114c0d7c3e508f9 0x107440986368367) (w 0xa4414580b70ada 0x15f4001422b88ba 0x100e2bf82828007 0x2532001c0030d51)) (q (w 0x132c0b243c38786 0x105e00486fe82cb 0xc6a16fc57705bd 0x734460431b8b9a) (w 0x126e2c58964892b 0x8aa2ebc5830c6d 0xe9423a422b8afa 0x160c100447388e6))) (q (q (w 0x105e03384168403 0x1e92076c3b301d9 0x27c44244758906 0x5c2dd46238006) (w 0x21c02187908b77 0x99c13181f1054a 0x91c3d18283030a 0x18de00181530b12)) (q (w 0x18dc0c281cf04c5 0x99a31bc153048e 0x61c1238637003a 0x55402d81868c6f) (w 0x100405e84208c77 0x19b606480d88c7f 0x56a33ec723119d 0x21c453415b8076)))) (q (q (q (w 0x1a5600180dd01b6 0xffc34cc0bd083d 0x188430485d508aa 0x21b234ec00306ba) (w 0xdf420a46a18166 0x93c14146a18d42 0x32424d46a9819a 0x119422f87168d5b)) (q (w 0x15f42bf86e88d63 0x1ae627185d88d6b 0x11ea335c4470cd5 0x1e7c40846bd8d62) (w 0x210c34446c189c6 0x130426d87fa8dff 0x3c00b866e8e17 0x248239dc6790026))) (q (q (w 0x257a2a5c5510a96 0x11bc2eb475b84aa 0x11a420f47618186 0x18cc1b947918186) (w 0x119c23587688f33 0x15ac20a44678006 0xc285479d8abe 0x1b5600186d48a17)) (q (w 0x1c1a3cfc003109d 0xc2ea47078006 0x1e00180068bab 0x176a2f1c0030bc5) (w 0xc2f045db8006 0x1836001860c8bc3 0x182a307c0030c1d 0xc2ef460b8006)))))) (q (q (q (q (q (w 0x6de00181b68bbf 0x1da230cc0030c31 0xc3a947698006 0x1e8e00188a68ea7) (w 0x2312052c0030149 0xc42a47a58006 0x1fb600188e88fb7 0x11c2001c00310cd)) (q (w 0x18140ae47fb8866 0x178430648078bc2 0x19762ed865c9017 0x203638781230d91) (w 0x204e0f381db0a81 0x20a603185d50bcd 0x20ae09685e10bf9 0x19a2416c45d0189))) (q (q (w 0x1c7400b800f0026 0x21062f18398907f 0xc9c19682f30ea5 0x2156082834c909f) (w 0x219e14185570961 0x1cb2435c12304cd 0x1f02436c5790af6 0x192c22547c1822a)) (q (w 0x504250464b8c12 0x16d41e5852c90ef 0x30c06b45038a06 0x224e05f85da910b) (w 0x18e2453c2970f7d 0x1eaa45bc45b08aa 0x1eae148870302c2 0x1052460c7790b95)))) (q (q (q (w 0x25d2461c5770166 0x1302462c58308de 0x13144a148cf8296 0x235e26e84d90ae6) (w 0xc5c39886b11239 0x13d437648db85e2 0x1cba46dc2f111b6 0x1882474c679047e)) (q (w 0x19040fc88ef8bbe 0x124c299852f0042 0xb4c16187a90316 0x190609184e3108a) (w 0x236e38988db0e39 0x129a488c4c30975 0x46c0a582710992 0x15dc26d818b0312))) (q (q (w 0x91437386ec922b 0x2452373c2710f7e 0x8f439d86cd00c2 0xe9c1d0820b047e) (w 0x236c36f83330756 0x102c2b84915865e 0x137c12a88a9123b 0x3ba490c57709ba)) (q (w 0xa0408d867d0aae 0x1c4c06486e711ae 0xe9c1d5857f0aee 0x1bb417883330742) (w 0x1cbc46d86df1242 0x12e2077c32f122a 0x137426d84bb00aa 0xe0e1c184c08dcf))))) (q (q (q (q (w 0x245631c862f06e5 0x1b2490c1530311 0xeac1788943903a 0x9f24a6c3a1074e) (w 0x1bb44a7c1530182 0xbc44a68731062e 0x23a24a6c0ef0e52 0x2534366495f80c2)) (q (w 0x1d1e2c78746929b 0x1cc418b885b0dd9 0x1cbc13780990e8e 0x1b7c4a6823d033a) (w 0xcbc19982f111b6 0x67607787290af6 0x46c3ae84e7091d 0x15c02e81a90006))) (q (q (w 0x8f439d872f01b6 0x1b340a581590476 0x253c13e86df0aae 0x1bb4060893d10b2) (w 0xbc40e381c5062e 0xe841d383ab0666 0x67407787290af6 0xc4a187308007)) (q (w 0xe841d383ab05e2 0xd8c2b9849c8007 0x133c02ec4dd09b2 0x67644f86ec81df) (w 0x52c0a9828b0dd9 0xcce2b98722865f 0x1d1e08d83630949 0x1b3426e84d9030a)))) (q (q (q (w 0x51412a832e8ebb 0x1b340a986ed037e 0x226e44d83f2913f 0x3c4122878b0d1d) (w 0xb436f88f9065e 0x71c44f802f0286 0x54c37682910756 0xd8c252814b0d9a)) (q (w 0x1b3426e84d902fe 0xcbc3a3818a865f 0x136410583330eba 0x1b34391800309ba) (w 0xcbe1a28341067e 0x15ec27e858f1129 0x136c26f85c48667 0x1cc4199883e868b))) (q (q (w 0xeac1d383a1068a 0x1c8c077872f0006 0x139c3b440ef865e 0xcce0a986ac865f) (w 0xe9c1a2c4710b95 0x137c26d80030756 0x1d1e04e87a289fb 0xe841d383ab00d9)) (q (w 0xa2c48f828c8ebb 0x54c03081888f17 0x62c271895e912b 0x1b34077820b0bb2) (w 0x223448f828a913f 0xc0e288db84aa 0x16cc13e48f98952 0xccc06482f70b67))))))))) (q (q (q (q (q (q (q (q (w 0x1b3447c86ed02a6 0x3bc3ae84fd0e62 0x99c20087a285ef 0x2dc23782af083e) (w 0x6140a581550522 0x82c23a85d90772 0x13f439885810006 0x1b3407781230eba)) (q (w 0x48c0ce82f70dbe 0x3bc10582f70dbe 0x48c44f419d8d9a 0x23a217bc0ef0d9a) (w 0x1bb444a81530ce6 0x67417b86df052a 0x1b3407784fd0e62 0xc1427a40ef8416))) (q (q (w 0x82c486883e833b 0xeac1d3823b0e76 0x8f439784e30742 0x134c02e42f781de) (w 0xbdc077872309fb 0x1b7c3d4867c81df 0x107405b888d11ae 0x52c0b4836b0d9a)) (q (w 0xe8410584bb0972 0x1cc422e83ab074e 0x1c4c26f80030b8a 0x3bc39484db09ba) (w 0x19ce26e84b885ef 0x32420e845d0e39 0x1bb417b871c8e77 0x1cc41b587130e76)))) (q (q (q (w 0x137c26d80030b8a 0x3bc39484dd0972 0x10436f42f789b6 0x1d762f187988e77) (w 0x1714398830d0e25 0x1bb426f84db0006 0x1efc15d88988f33 0x1ea408d86df052a)) (q (w 0x190436f4895830a 0x22540a5822b052a 0x1ca42e287310416 0x137c26d800301de) (w 0xa4c1b587ce8457 0x15dc36f46418982 0x158c320814b0f52 0x1b34397867d0456))) (q (q (w 0x82c26684c9098a 0x13741d583a70742 0x1ca42e2873108ba 0x137c26d800301de) (w 0xeac1d383a100da 0xe3cc82f70e3a 0x8ae26e84db0705 0x1efa17bc0ef0e52)) (q (w 0x1ea41c1c6df0aee 0x61408d84c50cfa 0xbdc0a581950d9a 0x1ca41a0833f0416) (w 0xe9c1d5800301de 0x52c46e42f78742 0x2cc30f83790982 0x15dc1388245011a))))) (q (q (q (q (w 0x46c09186df04de 0x19f42bf84dd09b6 0x187e1d383a10756 0x187c0c2814b0455) (w 0xd0419f820b098a 0xbdc37680ef0e52 0x1ca426680030d9a 0x137425d822b81de)) (q (w 0xbde077872909b6 0x61408d81230705 0x1b9c0ba88d70cfa 0x82c36682f70296) (w 0xc1a0833f038a 0xeac07787290456 0xa12001c3a1074e 0xdac37682f78192))) (q (q (w 0x12ec25c814b02d2 0x136c26e87130afa 0x1ca41158003067f 0x33420f400381de) (w 0x1324266824281df 0x8ae00181c5037e 0x137c1fe85770ae1 0x136c339438389ba)) (q (w 0x1b7c12a83828743 0x1be4105878c8c3f 0x19ce39886418006 0x1c8c0c281230c3d) (w 0x15f422f841b11ae 0x137425d814b06d6 0x1b9c0ba871309b6 0x136c38e83a10976)))) (q (q (q (w 0x714366820b09ba 0x1ef437c43a18456 0x136c3be461f8006 0x21ec3a746e789ba) (w 0x172c398477d8192 0xe84115833e8f1b 0x9cc0cc82768457 0xaec06480d70132)) (q (w 0x1e6617d86ec8743 0xcb400182cb0df1 0x1ef600186f90416 0xe9c26d84df0689) (w 0x82c4a987bf8756 0x1be23e7c0030df2 0xa2a43dc00312ae 0xbf4376829704aa))) (q (q (w 0x82c3e7873110f6 0x1ef436f80030df2 0xc3fa86f885fb 0xc7c06784d68f9f) (w 0x71426d84df0dda 0xc7e3988003038e 0xc7c14b87670515 0x82c2b183830f9e)) (q (w 0xc7e36f80030df2 0x137c12a891d0eb5 0x914379438389ba 0xc7c1c186ed0742) (w 0x1be438982fd0576 0xbf63de86df0006 0xc7e0e981d7091d 0xe0e124824b0f3d)))))) (q (q (q (q (q (w 0x1d9a1d0c2cf0ed1 0x135e00186f90416 0x158e1b780d11009 0x17447584830e45) (w 0x11ec3a1843d1142 0x8ac394857b08fa 0x135c2e584530ecf 0x149c03b84db09be)) (q (w 0x90c32087310e3a 0x6fc00182fd0482 0x135c2e242fd838a 0x1b7a3cfc4db09be) (w 0x82c14582550f5e 0x68430f82f10df2 0x14ec0df81c50486 0x1e6400182fd0f3e))) (q (q (w 0x686001861f0df2 0x4ac17ec5fb0c15 0x6860d086728c3f 0x135c2e2853b0ecd) (w 0x149c26d84df08be 0x90c32087310e3a 0x6fc001824100ee 0x20203bc1c50e26)) (q (w 0x229c13886ed048a 0xaec16586df0aee 0x52c1058713065a 0x1be40c681930af6) (w 0x1ca40d080770006 0x63425040038456 0x14043b44077832a 0x64e2c785aa8103)))) (q (q (q (w 0x142a0cac0270d39 0x132429f41a1887a 0xc26c84db0b9a 0x136c26a853e8457) (w 0x9062e6800309b2 0x90e26d84df0f99 0x36c09180c90e75 0x1c8c33c8061030e)) (q (w 0x253a26bc4cf07f6 0x135c2a1453b85e2 0x136426d80030a7e 0x1bb412086cd02a6) (w 0x8ac39485cd0486 0x2743f6422b8e3a 0xbc0a242418146 0x135e1f287a68487))) (q (q (w 0x136426d80030a82 0x1be438e822b0e62 0xa5446d453f8e5e 0x19ce12482628c83) (w 0x118623085090b69 0x142613380a306b9 0x176c34ec05f0fbd 0x48c31285090496)) (q (w 0x1d9e21e847a8a13 0x13a428484570c72 0x48c23a85d90c76 0x1cc42bc858f08c2) (w 0x115e39786f90456 0x206c37682f10c81 0x1b7c020845d0666 0x1c8c366872908ae))))) (q (q (q (q (w 0x14fc26784d50992 0x1be411587310e3a 0x1e920e2c72f038a 0x1ec4020422b804a) (w 0x177c32844578dbe 0x14fe17889628a13 0x22ac20c80c912d5 0x23ca3ccc4830af6)) (q (w 0x178c248848d013a 0x35c00e805906ba 0x1894389879901b6 0xe6431c85fd0c0a) (w 0x1c8c24185ed0c6a 0x11f421e844300ba 0x1ca202ec57b08fe 0x1c7433c805d067e))) (q (q (w 0x13542a083e507f6 0xc26c84db02f6 0xcfe48d871280bb 0x36c455869508e9) (w 0x1cea22bc72308ae 0x11ec2d684550596 0x1844508591087a 0x120c07685ed08ae)) (q (w 0xf942a084cf0e46 0x136426d857b067e 0x246a19fc72f0006 0x13242a0871307ca) (w 0x136426d833f0e52 0x1cbc02e86cd0006 0x5541b7883080bb 0x71402e871c82ab)))) (q (q (q (w 0x7160a5828a80bb 0x5f6469817d0bb1 0x17427188d70e45 0x5442ed433f8e52) (w 0x1f1c19f41518c16 0xcfe232858f00ba 0x1fdc1a681050cf1 0x1da416781d30df2)) (q (w 0x206c17782f1054a 0x149c2d885cf0006 0x110c21e85790a06 0x111c34785ab0576) (w 0x163c02e833f0b52 0xe366871d08ca 0x1cc426d84df0f85 0x16a2177c4530006))) (q (q (w 0x217219fc591084e 0xd3623d847d087a 0xbc400187bf0e61 0x1bb42bf893c88af) (w 0x2f406385e289b3 0x1bb418b83448bfb 0xe9c26d84df12e2 0x1be400187310756)) (q (w 0xd1638984570656 0x244c02042ef85de 0x35c12286df0132 0x15fc42c893d0182) (w 0xc5c19a83310dda 0x1be422f85cb0f1e 0xd1422982ef0656 0xc39884db09be))))))) (q (q (q (q (q (q (w 0x16aa177c71d0d9a 0x14ac3b482ab054a 0x11f43a1843d07ce 0x864108871d08f6) (w 0xd1602e86cd05de 0x11642d582c30dbd 0x14ac3b4868f0b26 0x1d0c21e844707ce)) (q (w 0x25c4376847b08fa 0xd1410c82110e3a 0x1b3417782210df2 0xb0c2d5434580ba) (w 0xd1438943a78b26 0x1bb4060885e868b 0x114c2e582f1062e 0xbbc11086f9068a))) (q (q (w 0x137c36680030e62 0x292001c05d09b6 0x133437342ef803a 0x1ca426684be868b) (w 0xc02e84db0f8e 0xa1d5c5510296 0x1140ca4345868a 0x120c3ff848d095e)) (q (w 0x10ba0cac57b0bb2 0x11f43a185ed087a 0x176444b802708f6 0x13f439184e30906) (w 0x1c4c2be83450e52 0xd1602e871d0006 0x138c2d484430329 0x13f4256836d0e46)))) (q (q (q (w 0xeac398870b0e52 0x107c0a5836b0aa2 0x6fc064849b083a 0xc26e81c70d76) (w 0x1bb42bf805d0e3a 0x14b2001c713068a 0xa120cac3b30776 0x3240dfc03d0076)) (q (w 0xa160db8600838f 0x13942d483b30a59 0xa16142815c868b 0x1c741d5c4650005) (w 0x10be2bb82728767 0x216406b82450132 0xc5c376857f0182 0x174c19882f1066a))) (q (q (w 0xecc39885c30b96 0x114c29384db09be 0x1e3202ec05d0006 0x136c26f82f10756) (w 0xcc638e800308a6 0x136426d84df1139 0x258c37c83b30e62 0x114c02e86df0662)) (q (w 0xdfc25040038006 0xf343b4405d870a 0x33c15786f28663 0x110c1f6433588be) (w 0xe160ac856286ff 0xeae0fb81fb0961 0xece09184830c6d 0x3621f6c11b0eb1))))) (q (q (q (q (w 0x62222bc05b018e 0x6261b9803d008a 0xf5e1eb83cb0a61 0x108226cc0270315) (w 0x136e2fe85e306de 0x137641883d30a1d 0x156a26fc2a9064d 0xf4c3ab442b8856)) (q (w 0x62227ec46b0836 0x1ec2295c42107a2 0xf443ae456380b6 0x19e605e80d68c6f) (w 0x16c2108045030d 0x164c2d5468f818e 0x94e2f082528d77 0x1aea366c12f0309))) (q (q (w 0x256c30546df8582 0x136601084d88dcf 0x722376c1730979 0xa3c1888315022a) (w 0x2332379c003051a 0x8c0c546f9803a 0x132446a470b803a 0xf241e9852c8e27)) (q (w 0x165e2cb888e8e3b 0x1c8e26185131079 0xc18b86a30ef1 0x864108860a8e53) (w 0x19ce16186728e5f 0x1cc617a82ff0c15 0x1c8239dc5530b51 0xb44ae478d8d62)))) (q (q (q (w 0x45c08a828a805b 0x12d60a784b48f1f 0x1e6624285131221 0x21ba3cfc4c30939) (w 0x88429940cd819a 0x1ef60a983728f4b 0xc4a3cfc4850f3d 0xc0e443138006)) (q (w 0x177600185dc8393 0x1faa3c9c0030f25 0xc3fe47bf8006 0x1f36001880e8f8f) (w 0x1c0a3bcc0030ef1 0xc00747038006 0x4e0018012801f 0xe5200bc003002d))) (q (q (w 0xc10743958006 0xb7e00182de841f 0xc6a3b7c0030edd 0xc483431b8006) (w 0x1d8e00187628f9f 0x23022ddc0030b75 0xc3e047eb8006 0xe00187aa8f83)) (q (w 0x14b428882110a65 0x1a2c17188a88f57 0xbe430647fd8dd6 0x212c40085ae900b) (w 0x154c2d5480189c6 0x20c62e6871e901f 0x4e426885751045 0x4d4279849e9047)))))) (q (q (q (q (q (w 0x13cc250483d89a2 0x171a42fc4d1026a 0xc443b1486f8e52 0x16ba1a5c3510696) (w 0x154c13143518596 0xc9a447c5ad10f7 0x16406d48958582 0x8bc11b81c8913b)) (q (w 0x24a244fc4d5034e 0x4e445348a98186 0x1de400148a78aea 0x230628d85428007) (w 0x233636c89590e31 0x10c2194c1ef0651 0xc440e444318b22 0x235628085308623))) (q (q (w 0x13344aa856d0ea9 0x5760fb815c8eab 0x6b246bc1690515 0x4e410184d30ec6) (w 0xc4618a831091b7 0x16da474c1cd0659 0x233437548f38a0a 0x23e60ea8262919b)) (q (w 0x1d52282c5050a5d 0x22444247558ee6 0x1f3411687c68ee7 0xf0c019434b8696) (w 0x1bcc19049078942 0x1efa190c2550f96 0x209414546f391e2 0x24461888776904b)))) (q (q (q (w 0x12ea379c2550de5 0x4141a345178a2e 0x1f163e2854c9227 0x141248ec5db116d) (w 0x4c40e442238446 0x1416139826f04ae 0x12c248fc36d0839 0xcba494c50102ae)) (q (w 0xf34297432f89ca 0xec40349438a66 0x13c41b084a0929b 0xb9428d85dc92a7) (w 0x15c3d842e58f8e 0x247e235891e8bbb 0x134c09d83670941 0x7f60fe817892ab))) (q (q (w 0x24ca4abc14b0505 0x14242774933898e 0x1d8c19b810e8a13 0x1d8e2ed8730866f) (w 0x25761b7836d1081 0x4b24a3c4d3128d 0x89448642fd85fa 0x20161798804921b)) (q (w 0x12fa4afc01f04d1 0x50c25149658a2a 0x147c25d496786ce 0x25961ba896492eb) (w 0x1f060e487c112e9 0x16f628985150b79 0x157228ac515125d 0x256c398492f8a3e))))) (q (q (q (q (w 0x2024adc2fb05fe 0x474131408189fe 0x25d621c80e4823b 0x25924a9c4cf12a5) (w 0xedc3d149658992 0x1aa62c586a892f7 0x3324bec5790ead 0x15d44b340cd8b16)) (q (w 0x1456264851492cf 0x11823c8c3ff0f21 0xa6c37944618b02 0x1bce14d88da8b03) (w 0x24a21a5c2990695 0x20d428248db8b12 0x1a862bb86a08a0b 0xe123bec58b0ef9))) (q (q (w 0xd0419b43858b16 0x71e2c581c6866f 0xb9226dc58709b5 0xddc1c842e58b9a) (w 0x24a60258390906b 0x25fe06d80570721 0x3124c0c1c701b5 0x15b414649838606)) (q (w 0x46445286c2930b 0x3c1ac48a5822a 0x1f024c3c013002e 0xa2c4c4c56d04b6) (w 0x22824c5c1690ef2 0x92c133498d8792 0x57e01d815e931f 0x1d4a3e6c1050f99)))) (q (q (q (w 0x2bc07c4991857a 0x13143c4406f80de 0x7342994993890a 0x7fc0e4499583aa) (w 0x121409d836883ff 0xafc166860c932f 0xb360108490857f 0xa124ccc24904c9)) (q (w 0x7dc0e381d3054a 0x13d4141866d0e02 0x3242c582470eb2 0xb1c4748268850b) (w 0xa0c022841c854b 0x1bda474c58b01a2 0x158c31147f58fea 0x26363a1898c9337))) (q (q (w 0x11c24abc24712ad 0x107a4cec39b073e 0x1004077499f87fe 0x346068888881df) (w 0x2226134824b0f45 0x23724d0c0a10e89 0x268e123857d02a6 0xd224d2c56f0515)) (q (w 0x1ee24d3c23d0536 0x15643d049a98192 0x129412184149357 0x161c0a982f68487) (w 0xeb61d6835685ef 0xeca1cbc299072d 0xafc42743b382a6 0x1116222847e909f)))))))) (q (q (q (q (q (q (q (w 0x213c17c820d0655 0x62c0af8184909f 0x16ce2d986ac82bf 0xcb4193821b1009) (w 0x11161f58444900b 0x48c40488890d8d 0x222602f85fc8d8f 0x1d42430c05f10c1)) (q (w 0x1d724d6c4ff06da 0x36c04d805b09b6 0x21842fe842101ae 0xdac20c897e935f) (w 0x15c413585288833 0x11ec21f885c84d7 0xc3c062443f88fa 0xafe15f8804818b))) (q (q (w 0x2016051809d0bc5 0x26c626983630721 0xb363ef81290599 0x124a4d9c4d30f11) (w 0xa4a4dac01f0042 0x26de2b68985031e 0x9a412580c71055 0x28413280d7054a)) (q (w 0x257c06e482b8592 0xb2616480a11056 0x20ae1fb83f9001d 0xafa34cc4010d31) (w 0x42a15fc0d70c46 0x722085c56b099a 0x166c18084b907b2 0x1f3c2e285650b32)))) (q (q (q (w 0xc0618b85cd0a26 0x5421ecc0b3104d 0x138447b414d829a 0xf2c2aa841a82a3) (w 0x1540ba482791d6 0x1ba20bac4bb0972 0x2fc2f1495f90b6 0x1f7c4dcc3990172)) (q (w 0x26f602a82929377 0x232e18888cb0391 0x23ca4dfc5790e2d 0x91c20148f3861e) (w 0x36c00e80d68807 0x22d445c860a9383 0xd8c2678418916b 0x1c8c02a87989387))) (q (q (w 0x476169811c8f33 0x271615d84e10b5d 0x1e44211898d1235 0x12ca4c6c57d08be) (w 0x22ac06d803b007a 0x93401d880a9157 0xa0413e89c101b6 0x21c62bf8871118e)) (q (w 0x1282463c08b01a5 0x99408d855302a2 0x9da0a8c2cb04d2 0x88448049c78aee) (w 0x272e21d85ae9393 0x46408984cf0f11 0x30c22f896e939b 0xbc40dd87290cca))))) (q (q (q (q (w 0x273e00680150022 0xaec34d8019138d 0x273c19389631292 0xbc40898011022e) (w 0x46408987f09293 0x44c0dd849f09ee 0x6413b47f18232 0x1da41d389cf8d36)) (q (w 0x16a415d84470886 0x44c00881170b56 0x12c447284ae93a3 0x111c4318276895f) (w 0x44c08b85af0aee 0x183c2f748638132 0x942d786bb0886 0xcb42d081f10436))) (q (q (w 0x34431864f064e 0x17be2718011002a 0x1a6c2f782bb138d 0x17be04c8113022e) (w 0x17f4327c8b711f9 0xd7431486250d56 0x124c24784430aaa 0x31c32745fd9096)) (q (w 0x25ec1ae86ab0c4a 0x20442d785510886 0x2742fe82610b42 0x17be27185ef0146) (w 0xe642fec43d1105 0x14a41fe873709b6 0x138427b83af0782 0xd8c3558667094a)))) (q (q (q (w 0x28c04e89930ae6 0x4400680150376 0x193e04c81190226 0xb8c4a485d30b89) (w 0x163c290867f0d86 0x16ac1cd84470b1a 0x129427084f70b5e 0x4640dd83630d56)) (q (w 0xaec3f884c50382 0x44c08b857504ee 0x1acc327869b0383 0x148629380990bde) (w 0xf9c42e89af0d55 0x16a423f85510b22 0x129400c84e1088e 0x19142bd83630382))) (q (q (w 0x1fc426284d30cce 0x46408985270aea 0x7060088015001a 0x174e2a985a504c9) (w 0x14bc1f3821113a1 0x174c15b80810a5a 0xe9c35588fb087a 0x129427084f7075e)) (q (w 0x26cc1b186670c8a 0x6ec29389930ae6 0x1a1c29081190226 0x4400a800d0382) (w 0x221402040818d66 0x122432286a70d36 0x34290808109c6 0x1e020ddc011002a)))))) (q (q (q (q (q (w 0x3400a8665052e 0x14fc34341c18022 0x2ec33281c10526 0xe44da890d1052) (w 0x45c06b80dd016e 0x148404084e3022a 0x5ec0088015001a 0x236c30641c18376)) (q (w 0x1c0424181270586 0x1a1c33286670eb2 0x69c14d8299099a 0x18c11d85eb0346) (w 0x148408a81130cde 0x4400a800d0102 0x70435181bb02f6 0x148443941bb80ae))) (q (q (w 0x14b421e88748383 0xfc41bf890f08fa 0x35c01c85e30376 0x148404084e30382) (w 0x37201cc52101ba 0x2042718039136a 0xb444e740398a42 0x4408b82bb0596)) (q (w 0xe435740818226 0x86c06088708073 0x6ee27186a6822f 0x131430581b50ccd) (w 0x27434787930bb6 0x153c2a8867d0146 0x16a4425897704ce 0x149c21d840f0e76)))) (q (q (q (w 0x15f41d3835306b2 0xea41ce83a300da 0x1a3c3d141c18072 0x123c1db809d0aaa) (w 0x192440a81bb1096 0x15f41ab81c10a52 0xe741d183a900da 0x1429441c18072)) (q (w 0xd5c09180058cfa 0xe741d1806d107e 0x1210dc0390752 0xd5c10d81c109c6) (w 0xe8c1d4806d107e 0x20a002c039073a 0x6e40ed807580ea 0x1d2041c243094a))) (q (q (w 0x20c27b81e10372 0x19f43c9838b071e 0x2d44a581bb0cde 0x1404c84130822) (w 0xd4c1ac852702f6 0xe741d183a906ae 0x1e4a002c25f0072 0x1d61ac857309a6)) (q (w 0x20a2041c7c90721 0x37406b88ab017a 0x1da205ac4830afa 0x85410e81c188b6) (w 0xdfc299847d087a 0x70210ac3f1121e 0x11f40fa8443087a 0x706296853308fe))))) (q (q (q (q (w 0x1a54414809d0169 0x120c45d88ab059a 0xf941f5873d0cce 0x19bc035835506a6) (w 0x138c2be83a7042a 0xe741d183a900da 0x2d600286450072 0x2d429984950381)) (q (w 0xe8c03684e3074e 0x20fc01c83a9073a 0xe41ce83a30752 0xd4c29380750c92) (w 0x143228039073a 0x111c00c8414800b 0x20fa03ac5770876 0xe8c1d4806d11f6))) (q (q (w 0x15c205ac039073a 0x1d441f41c184aa 0xea41ab8353016a 0x1a1c01c839d0746) (w 0x88c3b44005800a 0x112422082c505ae 0xffc19f841a816b 0x15242a8842083eb)) (q (w 0x36c11580dc842b 0x8762bb89188437 0xe42086c10d0f25 0x79c1de81450056) (w 0x16aa111c793093a 0x8ae307832f05ae 0xa544198051103d 0x2d4408424384aa)))) (q (q (q (w 0x138c2c787ad0a06 0x120c1d58328816b 0x33427a80a4859b 0x60c0e6861e819b) (w 0xcb419382ab0e0e 0xaae2418001059a 0x5fc3d2850f0ffd 0x198c2fb80ed0256)) (q (w 0x177c3b485a30b1e 0x615380010c1e 0x238c00085a3091d 0x156c21682ab063e) (w 0x36c06b809d0112 0x1f8440440018906 0x4ae221847e8113 0x16ec2de83f71025))) (q (q (w 0xaae312835c854f 0xf72166c09d100d 0x1b043934329848e 0x7dc3f6438b8e66) (w 0x255a1c7c7490506 0x1dec396439d8afe 0xeae42186928753 0x1cca1d4c3a90e4d)) (q (w 0x74419643eb8d72 0x59c32941d183ae 0x1b0c2c0828b0eda 0x4dc18882550aee) (w 0x75e14a86c30262 0x2c4428099122d 0x75c14a82550aee 0x1af439041d78e2e))))))) (q (q (q (q (q (q (w 0xfc620385290876 0x2641f888370ca5 0x4fc0a18311110a 0xa5412a86c303ae) (w 0x23ec39041d78e2e 0x14a4207c43b07e3 0x24c3294413880e 0x25b4188805311ae)) (q (w 0x24e36181350532 0x3c6045809101e1 0x194c024804d00fd 0x79433d810501e2) (w 0x1b3c0a287b903b6 0x2dc45486930126 0xb54134404d8dc6 0x63419b407f8142))) (q (q (w 0xa64188834b068e 0xdfc4ae8422831b 0x63408287210cf6 0x5240a2804d0e5a) (w 0x46c03f86930d86 0x1362be86e30f22 0x176c23e83c90c71 0x164358837f0846)) (q (w 0x41406d87210cf6 0x63638b857d0f22 0x3c407c843701c9 0x6f40f2818d0b0a) (w 0x1fc34980b7009a 0x27404c811b0e2e 0x2c37187bb0146 0x223c1b7897a809b)))) (q (q (q (w 0xa6446b872d0752 0x92c12282690276 0x16aa072c11b04c6 0x178c0c6c88f12d2) (w 0xf4407286cf0d1e 0x156412582af0842 0x15f408d82630aa6 0xaec37180b70e2e)) (q (w 0x75c02681e30622 0x632072c01b0d86 0x28c21084db07a2 0x154c2ac824b055e) (w 0x6362be826304d2 0x5240a280930e5a 0x13415d81e301ca 0x46c05b81d70dc6))) (q (q (w 0x24fc081404d8e2e 0xbc433d80c308fa 0x1c5c1a487cd0d62 0xa643618721047a) (w 0x27044ae872c8127 0x108c34c874302d2 0x1ac414880c30f22 0x39614c87170672)) (q (w 0x40c1e4807b1141 0x108c06d847d0e86 0xbc4061879108be 0x1c8404980e5068e) (w 0xa6438b8527047a 0x1ac43d9867a80f7 0x1b0c2e7834b020a 0x1a4c03d87210e66))))) (q (q (q (q (w 0x1c5c371857d00fe 0x24443e3407b8236 0x1b0c14c807b03c6 0x46c371807f0d26) (w 0x61c06a818c80f7 0xa4c465814b0e5a 0x98c1348311048a 0x1b0c15d81e305ba)) (q (w 0x46c371807f0d26 0x30c3dc40938d9e 0x3e206ac1050cf6 0x1fc34980d5081e) (w 0x1e3415740d58236 0x35404c82670186 0x1ec367802d0126 0x1ee38b811b0dc6))) (q (q (w 0x30c06b80990641 0x1ec38b82950aee 0x1f64282404d809a 0x1a6203dc29b02c6) (w 0x1c5c2be80a50f1a 0x201c3c183ea8127 0x270402b80930136 0x9140f6828301b6)) (q (w 0x35c04c82730a0a 0x3242be811b00f6 0x5ec02686f10e2e 0xd409c872704be) (w 0xa6c2bb876d0ca6 0xee43d1407b826e 0x59439683a90bb2 0x36c04d8057038e)))) (q (q (q (w 0x1c9c064811b01ae 0xaec14d838b0e2e 0x1b0c3df82e30d26 0x134378813900f6) (w 0x2604403407b8236 0x28c16982c30fda 0x1d643cd81f7013a 0x1b8c12384f50506)) (q (w 0x15f408d817b00f6 0x13437887170192 0x28c161814c80f7 0x1d643cd811d013a) (w 0x1b8c049c2470506 0x1b3c064857d0236 0xde4032839081ab 0x1c5c055841280cb))) (q (q (w 0x17c32e850e81cb 0x6140c388671166 0xbdc0a9836d0d52 0x1920b1c0c90afa) (w 0x1ee433d41d787f6 0x58c39681d783ae 0xd8c0728653006a 0x32408d8143099e)) (q (w 0x75a072c5270e2e 0xf4448a41d78992 0x109416ec41f0842 0x124c153855509d2) (w 0x75c1ad835f0922 0x46c0048035028e 0x132425487270d9e 0x109406882dc806b)))))) (q (q (q (q (q (w 0xa9c2ab855509d2 0x12641af84910926 0x1324254811b06b6 0x2ac207841481a3) (w 0x15dc09e8653080e 0xdac3c6841c827b 0x1c5c33d83fb0722 0x4f40a3802b0f72)) (q (w 0x15f4264803501a2 0x35407287270192 0x58a01ac6cf0e2e 0x1c9c01a872d02aa) (w 0x354367811b01ca 0x16ba01ac5270e2e 0xfca068c2d709ce 0x14bc29884e5116e))) (q (q (w 0x18bc33086430a22 0x6041e881890c62 0x1aa40fb842102a6 0x29406686990802) (w 0x39602f805b0192 0x35c072892d0e41 0xd439987f7128a 0x1ec36780d504be)) (q (w 0x46c02686f10192 0x1bf201ac7170afa 0x1c8438b8035066a 0x14a415d89ca809b) (w 0xb7c168869280f7 0x1b0c105822f065a 0x396358847c81ab 0x174406a854707ca)))) (q (q (q (w 0xa5c37e84d50e42 0x4f612280d58dc6 0x1844063889d0451 0x7c430681b70bc2) (w 0x28c0aac32d064e 0xb2c125824904d2 0x1c5c08d86cf027a 0x1b1a09ec7330dfa)) (q (w 0xaa447741638596 0xc94468835d03ee 0x9442ea4189830a 0x75e1ae86210bbe) (w 0x1c5c2be868f0c36 0x62410685590236 0xd437e85570922 0x189c45141898236))) (q (q (w 0x14aa10dc7530436 0x53c05e86990c56 0xd740eb82530c42 0xb4410d818511a2) (w 0x1a3c0b181890582 0x13ac274813d0922 0x1c5c2be811b09c6 0x13437880350dfa)) (q (w 0x4f627085590aae 0x7dc30687730bc1 0x61402f832b0552 0x156408d868f0316) (w 0x177c16084de82c7 0xd437e84ef0ca2 0x10642104189827a 0xfec26780bd0d32))))) (q (w 0x182c165860706c6 0x6241dd88b90b5a 0x884106867b0e66 0x1c5c2be8163043e) (w 0x154c02680350dfa 0x74409e87270ab2 0xc4c0350dfa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2393579379407872094343851107598355),(1,77075810226505036154028182),(2,80273342496881),(3,220453289377796),(5,1237125),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,99515802632220),(22,98967322140813),(24,9445881516150992003248),(26,139650930090110),(28,1335409),(32,1026920227353051177),(33,531481387455406087),(38,139649050722359),(46,1062975419496824969),(50,8560329696077518348423),(54,119860593524822),(55,8117414157133615865989),(57,1148548762098712766),(58,7748515315999771992157),(59,8707894634869595381927),(61,1031439776073547884),(63,3557064733),(64,134151357866045),(65,1044949476048404500),(68,454914143926263849),(73,4353679328514769453078),(75,7748447747163028619411),(82,1918587496001439842308),(83,3320801288470640820242),(90,572022031446220829),(98,69826371108911),(102,26296424220596698611761156),(104,62128581353501),(106,5152328797760167572219128666112052),(114,17046446160),(118,6778658893),(119,531476438915145747),(120,6936696433976968110220),(121,66498963579883003948712076),(125,6375858196),(132,1153061705090981983),(133,127007754363015),(134,73753330478608783041503428),(135,855786745887121574),(136,69825498677335),(139,508942496181968945),(142,29140413947945),(149,6510215245),(150,10773348923201055662084),(151,10773348927599370608644),(158,9371689152659516596275),(162,810742502202318980),(163,1026915284316102788),(164,1026919682631049348),(166,17531453724441157293981700),(168,8560320682272401825812),(170,2271845296823081182909464154619908),(173,10846928735012546469897),(174,10847144917140509089798),(175,88859811120687052333850660),(177,408555879485880353119373983785),(178,8892371076208741654664),(186,71939646596776408078729384),(187,1035923583082487942),(188,1035927981531652230),(190,4058770141607484596265),(196,9371689152659516186665),(198,3800421125340654764054),(200,73753035317191155203473530),(201,8523710524),(202,62129789706317),(206,47832715681845),(208,314470321470447075264389660716),(215,14026547294),(217,14966988897),(218,4353940564784772931625),(219,216057927548972),(221,508962286787174420),(223,4353823444801081647111),(224,9224471039422762508469),(226,855785096552529959),(227,47832446869511),(228,102266259734690),(232,7315398701),(247,531481387656945711),(249,26941189210134),(250,531484135765237830),(254,1035927981732978822),(255,860289795288826018),(256,69826371133527),(257,1031430430090764457),(263,9408924967160811716770),(266,67625804152854),(270,990912327699570836),(273,40546322224218208094877389559461904549),(277,1012671828542308838566980337693),(288,255033179546553315131432206357),(289,1148524020133961863),(309,619043772567313350064352960677),(311,846777897163456660),(316,855785096552554646),(318,34088551759894),(319,463906499438460975),(322,3763527634444456624148),(336,73751559392992931148497044),(338,35737685041172),(341,218258158952452),(343,51682885394454),(346,1099002567986733211),(347,67077793030189),(351,34154552728566126646312966),(356,3689740663647176556573),(358,252555787978608090124245843972),(364,77077913330981370322133154),(367,6789217068525882196125),(370,5172611206156221633643797888123037),(372,105565801316508),(373,77078282130749907755303060),(374,103915929854108),(375,1918587496001439866886),(379,463918595073040425),(382,30225285519868054475153412),(384,77077913376038257987870882),(390,8523538487),(392,869299743725289634),(393,1148524020670759074),(397,77077913200372033191690400),(399,55531914371117),(400,76775792385399871753076884),(404,35737819324452),(407,4169455102501000265774),(408,33551012273072582468943916),(409,463922444504588329),(410,53332152950839),(415,7248535643),(418,67077793497165),(422,224307956162654),(424,59379802447925),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(436,1044961022799282309),(445,126457663250566),(447,6510190609),(449,31131795439656287464644612),(450,56630687752199),(451,572022030170726447),(453,9372026978707802914852),(455,19608202169634354490088709730781511684),(458,9408924975956904779938),(459,77380661164111953510400169),(460,224306412503116),(462,91812912341014),(464,27203708975713965023117358),(465,932334193106534532),(467,7248240693),(469,1144000075715584094),(470,65894242622850078675615876),(473,463926290647785513),(481,16108069005),(491,62128782958640),(492,1031425481885761669),(493,1153061706366836926),(494,35737685082148),(502,90713400713236),(504,139646433198167),(513,30240126844950),(523,8523422683936004055175),(526,51682885550102),(529,6510272582),(533,4353873005292334759986),(535,846777897163571348),(536,423388948615282714),(543,1837530776884461597),(546,62128917159965),(555,47831507435527),(556,106115154485405),(560,572024229798355023),(561,6510215247),(563,38386900045993434027507756),(569,2080991),(570,463926291520200745),(571,4362469423),(579,15436906723),(581,35667333523754324494532645),(586,6778396717),(588,108313439436965),(589,423386197419933718),(592,1062977070777794724),(595,1071984270166614182),(599,98531808225646263629693006),(602,4353927053984011771945),(603,131404995559591),(619,14026793057),(620,37936372719621),(622,906210194052786850746367066150),(634,47832917008437),(635,131957301805228),(636,130307430383788),(638,572022029701234767),(644,33853944789819433645621292),(645,38387490413869084560539692),(646,33854018585810625662386222),(650,132506655146191),(651,8892375605650314879142),(654,1148545463832297679),(657,1144046262788145326),(658,1144045712428351662),(660,125908847050900),(669,105010273116201),(677,572019281391935567),(678,67077793423452),(686,8781695141208258961583),(688,70126147096801536703266948),(689,5838807047),(704,7121294493398921978018),(714,572022030372397118),(715,69826907979835),(719,139654822838458),(720,59380406452284),(729,4685972942113311342614),(739,77380661380303427791585442),(747,572017632124526614),(748,59380540940324),(749,218254266122244),(750,1122391),(751,213858904293420),(752,222652312633348),(753,224851335888900),(754,9224471039422762541239),(756,3252489),(758,531481387456012367),(761,3318043),(762,3350811),(764,3219749),(765,3252517),(766,7248552027),(767,3350821),(769,3252519),(771,14646976032994075500562),(772,213861052039244),(773,217707194990636),(774,222105241501740),(775,224854020571180),(778,216060075294796),(779,220458121805900),(780,32644391618763516815966236),(782,6174507067),(785,222653050953734),(786,3252549),(791,3252551),(792,3318087),(794,222657145061452),(795,3763563672035219521540),(796,217709342736460),(797,56627600588807),(798,3318097),(799,64877025083411),(800,69520355926838176094994600),(805,3542193746400837730332),(809,1143994578694602878),(810,33853944789827131569438764),(812,1080944183911415920),(815,80273342496854),(820,80273342496864),(821,702640713217318928),(822,47832446959624),(825,3959857188),(828,5838635027),(833,98966516015165),(835,810728206269186100),(839,4353823459645763911687),(842,41786072432646),(844,64877494984723),(846,3557105669),(848,8117513257767505510534),(850,54429382639636),(852,47832447107091),(854,51682885427238),(856,17046446175),(858,1491063),(861,7248248891),(862,17046446172),(864,62129185456164),(867,3726584609449915523078),(870,722987208006830026910370938884),(874,18135842856281025699545094),(879,7248289851),(883,30829748465705265861550086),(886,8560329705973257527431),(889,8449478080004202184840),(892,22542538678277),(895,85768417296470),(896,32989040254996),(897,77075810226508334890238102),(898,8523358268),(900,222657480679500),(901,26391030702085),(905,1148550411634393254),(910,62129655373895),(913,1148550411634647238),(916,1148522920622260288),(919,1783487578738401321),(920,217707664891948),(922,4362526749),(924,69826907979838),(925,7248511027),(926,8523332619641111781512),(927,4353895510643671613462),(928,8523620407),(929,6510329933),(930,5838921748),(931,342311508388257798),(932,531458844581601302),(933,1148555905367113890),(934,8523579452),(935,47834259308599),(936,531485236082286662),(937,1819489987478298665),(938,69822255308815611368489092),(939,69826908110942),(940,30240126828564),(941,9002857885317668872340),(942,3763487110841554223108),(943,8523726910),(944,8523726935),(945,2398360480549229871108),(946,30240126607365),(947,6510329947),(948,3320765255823988736044),(949,9408924976506190790818),(950,1098981675520925843),(951,1085473625552068770),(952,14966071376),(953,5838888979),(954,8781695141206178586793),(955,7010591510958125162646),(956,1148522920622260386),(957,56631627382820),(958,47833453936695),(959,1144045712428294318),(960,101166009729078),(961,8892199939422498898056),(962,14832058428),(963,62126769537041),(964,127558718603428),(965,69520245219352135872135336),(967,104465954168995),(968,7919591511),(969,73753330478608783041462468),(970,1098993770953416725),(971,15905800252),(972,1148550411634647175),(973,32989040255012),(974,124809335308436),(975,9003096605238333579460),(976,572010484829143110),(977,342311506240749574),(978,508966136890007593),(979,8523620432),(980,454892702644117542),(981,906210194089666827543739220009),(982,8523710556),(983,4362510384),(984,712712),(986,14026547292),(987,15905800284),(988,2751643665),(989,1237012),(990,98530332310453589293457414),(991,869298644079460514),(992,631419546256495266526410383522),(993,1148555359906676799),(994,508966138299514948),(995,869298643609600157),(997,9002839869819446468756),(998,633883637574137181230851137681),(999,9408924972108614082722),(1000,14966071388),(1001,79170608898057),(1002,3691323399),(1003,9224227824150620070042),(1004,1220630),(1005,218256749289476),(1006,47833118335014),(1007,3556835333),(1008,6174507059),(1009,73752592509748489774080050),(1010,1144006670839177256),(1011,1126034062429315219),(1012,35738154770449),(1013,77078245444448234050519202),(1014,255033179546539802133392408580),(1015,604172774658092074357392375956),(1017,4362469405),(1018,105561639878743),(1019,62125158727697),(1020,9445818464106941358256),(1021,14967087310),(1022,73751596254937734401409052),(1023,531485236082286630),(1024,6789217052029113639004),(1025,1144046262788087982),(1026,224853684822022),(1027,30829305680793252013326340),(1029,2140029502323630850052),(1030,1026913079789002789),(1031,7248248883),(1032,67077793423420),(1033,8892402627796626940069),(1034,62129185521700),(1035,8523251547150365376687),(1036,1076425189040603206),(1037,8523595838),(1038,8523538494),(1039,9408708773487305965734),(1040,69826572509278),(1041,72846230123373860933148820),(1042,6789226075724599779415),(1043,4353895519991265615942),(1044,1475820599486753849348),(1045,132505782591621),(1046,572017632325853246),(1047,66497856797758229383905413),(1048,1157565304919687264),(1049,1148524020133961878),(1050,8560226112736332939399),(1052,9003096603039176081613),(1053,1153061708312854707),(1054,9003096601389706879145),(1055,119860593524832),(1056,3320765255821304053764),(1057,6510329885),(1058,508962287257034793),(1059,9002857885867424759941),(1060,213310356627460),(1061,59380406648868),(1062,62128917282893),(1063,1819489987276906525),(1064,131407545245744),(1065,91820294275113),(1066,77378373754336014173970577),(1067,8523620444),(1068,64875347238962),(1069,450580),(1070,1837530776884428881),(1071,1085493417432424617),(1072,2751700997),(1074,6510313563),(1075,4353927053983005065238),(1076,62126769537065),(1077,454892702778335252),(1078,17047535735),(1079,633902378027445676620377243712),(1080,292768064330891286),(1083,8707908163811694452869),(1084,9002880406064719110308),(1085,67623992074276),(1086,450568),(1087,6174498845),(1088,4362526768),(1090,712724),(1091,981897982156210240),(1092,1842020079101992969),(1093,4362469421),(1094,869299193969549462),(1095,50581561843748),(1096,69826908004411),(1097,218254601764868),(1098,4362584123),(1099,62129185767492),(1100,69826572492860),(1101,3542180230654153293840),(1102,1476534279),(1103,72844643581776435227148424),(1104,4132476041012858945552),(1106,1085495069048594558),(1107,1031427681043259561),(1108,5838905373),(1109,531481387657347079),(1110,77380661380308928101482672),(1111,9445881521099398168751),(1112,531481385576587302),(1114,217709476847662),(1115,1783478785128718412),(1117,59380540940356),(1118,55531578957860),(1119,572024230804987983),(1120,77380661380311125580972207),(1121,990907379897245829),(1122,8523538514),(1123,10134659206),(1124,532539),(1126,6235666084640703561780),(1127,1071983720075411495),(1128,55528558764037),(1129,60480052568102),(1130,508963388110798895),(1131,8523251547150365376681),(1132,35737819275286),(1134,64874877435942),(1135,8523620381),(1136,14832099425),(1137,531481387657076783),(1139,4353895502396998729735),(1140,423386197420032007),(1141,531481387455881295),(1142,8560118005452541853745),(1144,7121271975400583848105),(1145,572024230805119023),(1146,77077212210541897152167974),(1147,67077457584181),(1148,490925348289396781),(1149,6510313559),(1151,126458804101254),(1152,62129789771824),(1153,1004367593928802374),(1154,62129185521724),(1155,594281345004011761899538546821),(1156,1044961020786016365),(1157,77380144830940816776732848),(1161,58337681405931764137042065),(1162,3763541157889266212870),(1164,1098999270055903380),(1165,6510272592),(1166,29319956398883712532529156),(1167,572013783364001814),(1168,463901001410486280),(1169,1035925232349929606),(1170,6510305367),(1171,9224471042172816867506),(1172,8560226107788530868359),(1173,9445881516150320775343),(1175,9408884439714383716527),(1176,9445881521099398504670),(1177,69823915520293541906776200),(1178,8892199937773231456420),(1179,105011279749170),(1180,3557179421),(1181,129757943210148),(1182,64875347238965),(1184,553998286080999485),(1185,62129655373872),(1187,127008962322567),(1189,2751627281),(1190,30829305680793252013350916),(1191,56629010030633),(1192,12818325564),(1193,132506520756388),(1194,129757741392005),(1196,1031424932129874068),(1197,3763428559650096996358),(1198,31133160660864922755940356),(1199,12214517780),(1200,8523224517305122979973),(1201,4362584117),(1202,132506654990502),(1203,1044961022799421573),(1205,727944410211952903635519995910),(1206,1040457421293019305),(1207,423386197889835030),(1208,51682885484599),(1209,67076383744045),(1210,122608030015634),(1211,50581092057133),(1212,1468229559052197894),(1213,418872699906048006),(1214,8523726942),(1215,1044949476048404502),(1216,47832446976007),(1217,69826371108929),(1218,1022421581367271574),(1219,124809201172684),(1220,631419546256301607894142754978),(1221,631419546256306113692793381026),(1222,61579161427984),(1223,29139474219027),(1224,14905261979071758606377),(1225,15504023716),(1226,62127776047141),(1227,1044962122512277637),(1228,32989308690452),(1229,1824005680592560149),(1230,1827021),(1231,531476439183843350),(1232,47832447229981),(1233,463918594066391081),(1234,950363987329343654),(1235,77380144655278989490167977),(1236,47832447131665),(1237,572010484829044787),(1238,4353940564784974585935),(1240,1031438677166071944),(1241,125909249368228),(1243,8375677594009993519254),(1244,405366852517289988),(1245,3320765255823653003272),(1246,7342659925882862485639),(1247,17046626390),(1248,180229),(1249,8892362082198257066055),(1250,15906349148),(1252,508967237810921513),(1254,16175112355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741022,get4 s2741022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17840638709055d 0xcb419381f10c1a 0x223c05183bb03a2 0xb2c125824904d2) (w 0x62436781390dc6 0x1c5c08d813d0e4e 0x181a063c0350dfa 0x58c106860b0ee6)) (q (w 0x15dc058875b0d9e 0xb0416886e30d26 0x16ac47b82bb059e 0x1c5c2be8553018e) (w 0x13437880350dfa 0x256c2558422818f 0x14a439083fd0ab6 0x62c0c2805b0656))) (q (q (w 0x2c43ad86cf059e 0x1bc415d82d10d26 0x46c1ee86e30aee 0x7dc2ef413d8afa) (w 0x124c1ae832b0c42 0x1c9c46888bd030a 0xb3c2d4843b027a 0x2c43ad86cf0582)) (q (w 0x1bc415d82d10d26 0xf743718577009a 0xd437e811b018e 0x16941f8413d8e2e) (w 0x1bf41968717027a 0x169c47d413d806a 0x4f438b832d0e42 0xfd209ec0350dfa)))) (q (q (q (w 0xed423f847b0796 0x1d4c31e872108fe 0x1d6c367821f0442 0x1bc415d82c10b4e) (w 0x1b8c0588577009a 0x1bf408d80c707ba 0x24520b1c13d006a 0x1c9c00084e90f22)) (q (w 0x100421089c307a2 0x30c06b80a50d32 0xfec3d8805b00be 0x87c110867b0e66) (w 0x4f408d80c707ba 0xd437e87170afa 0x3541c5400181ce 0x95400086cf0272))) (q (q (w 0x46c06383dd0dc6 0x13437880350dfa 0x1c82000c16309c2 0x1b3c10f8221131a) (w 0x4f438b80350dfa 0x1cb402b816481ab 0xaec2ec838b0f62 0xa5c3ad872705be)) (q (w 0x2c400080d50272 0x1b8c12a85770d86 0x1bf408d80c707ba 0x1343788717006a) (w 0x149c24a81548003 0x5ec09c87270716 0x188c3a9404d8236 0x26c02686cf00b6))))) (q (q (q (q (w 0x1ec446488851382 0x434982d10186 0x31c1ee86e3027a 0x1c5c08d80350dfa) (w 0xd616887e88003 0x13614d823d0349 0xd52063c54f1281 0x1142046c02f011a)) (q (w 0x19c206ac39b074a 0x112c2d4413d80d6 0xc3c184822b065e 0x58e1cc86170c9a) (w 0x242a0a6c24d0299 0x13c43cf416587f2 0x75e09d89b28313 0x24c210dc43b0f69))) (q (q (w 0x86c36c422b8b9a 0x92e279879e8437 0x239a128c483112d 0x11944c140438086) (w 0xa9e3a086d084a7 0x1492154c23f10a9 0xb762a085470b9a 0xc9603383771361)) (q (w 0xd8c20380a90829 0xbbc06d43378ae6 0x21c219cc0d705df 0x304193832b039e) (w 0xbfc1d0434785f6 0xd2e464832b065a 0x148a1afc76b0fd5 0x22ac405438b840e)))) (q (q (q (w 0x7be2bd848303de 0x7fa1d0c3c9104d 0x1f7a0eec2ad03ba 0x15f44df41ff8eca) (w 0xe960508688855b 0x841ae43a98dae 0x2e405f87628043 0xfae05c889287a3)) (q (w 0xfc617f82f50bbd 0x25a1fac3790dd9 0x25e12a8273050e 0x5bc2ae82070525) (w 0x13dc28a8016840f 0xa1e251849f077e 0xf844018839002d 0x1d2c2ce84bd0976))) (q (q (w 0x121412a84070ae2 0x6f40e180150aea 0x9e413682868387 0xacc0e180970116) (w 0x15c415a82b10b3a 0x95424281bd080e 0x2ac13b40978aea 0x4fc24f81e90387)) (q (w 0x954242816f0392 0x5be04b80150aea 0x170424f84f30715 0xa3c2b881c904da) (w 0x22c04782070526 0x25c00a857504aa 0x5bc25d84bd07c2 0x7a413b408f890a)))))) (q (q (q (q (q (w 0x7a62ba813f093e 0x167c1cf837d0f25 0x145c10380950ae2 0x23c0f481c9125e) (w 0x5404b816f097a 0x23e2ba8255090a 0x1afa04bc2010cd1 0xd4a0b7c039139a)) (q (w 0x50c143c4a306d2 0x12ec25c817306aa 0x5bc0478575090a 0xace00286588563) (w 0xa1e2ba82870286 0x4fc0f4840d0945 0x200c2e087790ae2 0x12f402982070526))) (q (q (w 0x954242828702e6 0xac40b7808f0aea 0x404b865e82e7 0x144c1fa89671326) (w 0x121415884fb02e6 0xe435f408f811e 0x23e262808e812f 0xc443df813f10f1)) (q (w 0xb41e241738aea 0x15cc1b1824a83d3 0x6fe2c581be840f 0x92e36d88970dc1) (w 0xac62b2859b0f81 0x50c13982590009 0x1a5a002c26f0aea 0x1d244a7869b126a)))) (q (q (q (w 0xe435f81150226 0x1df20a1c0c10afe 0x1adc28984c106d6 0x1afc08c81150286) (w 0x1a7c17886ab0072 0x1a6a01cc3170626 0x254435141198aee 0x20416581188287)) (q (w 0x332040c6a30286 0x1d1413e89c1008a 0x249a066c0c90efa 0xa6447841198ae6) (w 0x153c40c85ca8287 0x229404b42b58b1a 0xd4e26389968627 0x2321c5c5770ed9))) (q (q (w 0x162c077408d8226 0x44e267816481df 0x26b20b2c31502e5 0x161c1d041738b0e) (w 0xefe04e898e8743 0x10a1e2c58910cd 0x15d413540438b12 0x13c40f4895284d7)) (q (w 0x6261b0818883d3 0x43a206c7790b8d 0x2043bc410f8ef2 0x13ec3b040818072) (w 0x104e00782b2881f 0xb4c0c981d50f35 0x164421385ac8833 0xa54188828a8843))))) (q (q (q (q (w 0xf341e5897c884b 0x1ddc41e81c8884f 0x10b6146825b130a 0x35c077c0ef0149) (w 0x117c06d81bf1382 0x159446741bf888e 0x15ec0a9873e8897 0x124e22f86ac88a3)) (q (w 0x5da24ac13b0359 0x22b224fc4b71252 0x113429444b78b9a 0x264c1b18222897b) (w 0x10fa111c573090a 0x2942ed85e3116e 0x35c44480dc887f 0x136e10b888a8983))) (q (q (w 0xe6426fc85d0255 0xd361a6845b08aa 0x12144c988530975 0x182442444e9898a) (w 0x13f62c184fc8a07 0x177c39785071201 0x31c1ae86210c4a 0x16bc08f81250b26)) (q (w 0xe4c271884b0a9a 0x1a540c183d6818f 0x1544125848f0836 0xe4c29384890a9e) (w 0x158c2be84e30e3a 0x37407580a4823f 0x821aec1250306 0x1e8c34a84c10c52)))) (q (q (q (w 0xf5c20d45058ac6 0x123440a855506ba 0x18fc08f88110a0a 0x31c36b857d0ac6) (w 0x31e27183930e3a 0x1eac3d6835d1131 0x198c1cc80ed0a66 0x138c31f81f50bc6)) (q (w 0x14ca08fc563024a 0xcfc0c1861501da 0x18b405e869901b6 0x158c08f83730eba) (w 0x47e09280c709c6 0x18fc34c833f1229 0x212c40a88bd0a0a 0x138c0638563023e))) (q (q (w 0x2052063c6d70afa 0x5f4480411f86b6 0xec4095417d89c6 0x138c2fe85028257) (w 0x49427f86d90256 0x138c45d85d902fa 0x30c20e40c7818e 0x158401587888257)) (q (w 0x4cc4b0417d8ad6 0x3fc01f89788307 0x18e42fa862f01c6 0x108c45f87a70732) (w 0xc24061845d0d32 0x10f42c785790952 0x15e42dc84470886 0x117423d845d0b1e))))))) (q (q (q (q (q (q (w 0x129c149403f8dc6 0x1b4c341832681ff 0x1b5c01f86d883eb 0x5a40c18754807f) (w 0xe01f869b0006 0x69449981e100b9 0x25b4263898b026a 0x15c476405d82d2)) (q (w 0x1b4c17880db0656 0x1a1c12e881f11ae 0x133420b898b0306 0x1a6c00180b700ba) (w 0x1b62001c169007e 0x1b5c07b843b11f6 0x176c01e821480bb 0x1a0c39881551022))) (q (q (w 0x78c36d805d03ea 0x5ec0d3813503ca 0x36c02b81cb099a 0x1b5c36989c11192) (w 0x1cc402c85da81ef 0x82c11a832b0ce2 0x24406d89c101ee 0x1b4c0b480b70116)) (q (w 0x2140e580030532 0x1e401b88288123 0x26402e80df01fa 0x270406b81e503c6) (w 0x15c10581a703ea 0x1b5c06180db0656 0x1b4c17884cd02f6 0x21412e80910526)))) (q (q (q (w 0xde001829902d2 0xd6c20a821b0e79 0x1b5c442824b0132 0x42c389855f0902) (w 0x251c1bc83f500ce 0x1762668169007e 0x35c04c83650065 0xbc427d80fe80f3)) (q (w 0x1e405b832b0a5e 0x1b844aa86db09c6 0x227c10581df03c2 0x1a1c0998069034e) (w 0x1a6c0de803700ba 0xa6436984cd02d2 0x107436b40378006 0x1fac3ba836b08a6))) (q (q (w 0x262414980b70562 0xdc3bc8169099a 0xa4a02ec03f0d36 0x5a426689890016) (w 0xfc34d80370ef2 0xfc289805c80f3 0x1a1c04a81188123 0xa4c158894706a6)) (q (w 0x1de40b484cd1312 0x37e01f869b006e 0x82c112813d034d 0x138c03c852f0292) (w 0x17427d80df0db6 0xa6436984cd02d2 0x24437080370006 0x210c2b183388007))))) (q (q (q (q (w 0x30c22986d90d32 0x144c25c85650b96 0xfc36b857d0992 0xc36280c70dc2) (w 0x1b5c0528884806f 0x150427086de80bb 0x19c4105875307f6 0x178402e80350fe6)) (q (w 0x1b8401f84c90a26 0x17600186c5018e 0x1a1c0c3825d0389 0x17400d805f024a) (w 0xdac1bc863f0ac6 0x1b1419182a3006e 0xde00186d70afa 0x159c1fe89030b95))) (q (q (w 0x1e6264830080bb 0x31c37080370da6 0xc362803f0d36 0x2462618300806f) (w 0x88c1b584230db1 0xfc04880df8dae 0xc01b86db0d36 0x24601b86db098a)) (q (w 0x179207bc44708fd 0x81c07ec1c90e96 0x1c8c2ae836b00ba 0xfc34d85130986) (w 0x15cc36b857d090a 0x127207fc0370db6 0x13141b184e910a2 0x15cc07f86e10442)))) (q (q (q (w 0xc36280910da6 0xde01b86db090a 0x40c08080cb01c5 0x10f42f988a1079e) (w 0x246c42187430c1a 0x87c10688c908f6 0x1b6422f832b0442 0x1b4c36281cb0dae)) (q (w 0xdc1788081062e 0xbba001c03f0006 0x22141b786991086 0x1b5c211845f0186) (w 0x1b6400186dd0af6 0xde4e0895c8007 0x110c23c83b50b51 0x30c34c8036807f))) (q (q (w 0x10f401bc45f0846 0x2462bd88fb0886 0xa9a065c0690929 0xe0425b40ff8006) (w 0x133c34d87230f9e 0x14ec08483c48203 0x54c06481038d5a 0x1b442e681010dba)) (q (w 0x124a080c0030d8a 0x1314111410982a6 0x4041b581090dba 0x1b4437186d70db6) (w 0x37a084c0030d8a 0x42417b86dd098a 0x1b8c36b86db0202 0x37e00186c50da2)))))) (q (q (q (q (q (w 0xdac36e814b0e25 0x117c20e83330936 0x1b5c00186d1019e 0x1b6406f80c70dc2) (w 0x1b5a063c6e30d8a 0x1b4c00186d1066a 0x1b6407f86d9018e 0xf240df8478818f)) (q (w 0x1b4422d80c9083a 0x57206fc6d90006 0xfc31a8605006e 0x107c022855107fe) (w 0x15fc24d8971083a 0x32406f80c702f6 0x117c00186d10db2 0x5e2001c6d70db2))) (q (q (w 0x4d40d281ad0096 0x1d7a022c23709a2 0x3242d940c789f6 0x3fe358873881bf) (w 0x1d0c23e81cf0661 0x94c1c385950b2e 0x406181832b0e0a 0x5d2084c94f0e21)) (q (w 0x42e28984850986 0x82c11f87d31241 0x4963df80028233 0x1ba4364810b0211) (w 0x42e10180028213 0x1f1c00183a90e01 0x4f615d86ab0f7e 0x29205dc0bb0fd9)))) (q (q (q (w 0x9428140a58df2 0x5760a983c4804b 0xa0bac30b1299 0x93c0a6417985d6) (w 0xffc01f8036829b 0x15fc064841f0aa2 0x61e161861c8307 0x1c5438f845f0305)) (q (w 0x117c47441838e56 0xa1404e80a3100e 0x91c064828303ee 0x1c920dec57f09ea) (w 0x24c08d81231326 0x15fc25480c9037a 0x24e38f81830e2a 0x60e123857f071d))) (q (q (w 0x24c06481bf11f5 0xae2049c71f0e2a 0x6f60e480390e96 0x117c22c88430d21) (w 0x111c3f041bf8e2a 0x1d720e2c93905aa 0x1d0c1e4803d006e 0x107434c803788fa)) (q (w 0x30c49280db1382 0x108a0e5c57d08be 0x15f422f8925006e 0x1c5401bc9c101b6) (w 0x1c520e7c0d7013a 0x73e38f81cf0186 0x73c00181bf0e3d 0xa049c0930dde))))) (q (q (q (q (w 0xb540c941bf852a 0x15f42bd8710839f 0x12c024829083bf 0x7d614c878283c3) (w 0x9a2101c4590005 0x756169819303aa 0x15dc20380d30641 0x12640b087828437)) (q (w 0x1efc10d80750712 0x643e5827304ea 0x111c2bb8255052a 0x14a43c181468033) (w 0x5b414889a50092 0x9cc13a83110f7e 0x15dc12a82950f96 0x19e401b416d8012))) (q (q (w 0x640b680990186 0x111c22c867f0d12 0xc04988570876 0x1e1429440198b62) (w 0x9d415d8581028e 0x19a404a808b0716 0x1abc2128051052a 0x140c248403784aa)) (q (w 0x11242208483123e 0x205c3a6811b0e36 0xaec3df82750e32 0x6c42380b307b2) (w 0x15dc22c868b006e 0xc4405b858f052a 0x6e38682550d5e 0x95414a808b085d)))) (q (q (q (w 0x144412870c806f 0x14612a82950cd2 0xdc0288577108d 0x95414a801b05c2) (w 0xde21d85288037 0x1c3200dc01b0005 0x2234178881b08de 0x6600180190036)) (q (w 0xd244d387cf1245 0x133c4ce84f88037 0x41c1fd85450a86 0x1efc19e851b00a3) (w 0x207c00d82e305c2 0x20c418d82d90486 0xa543578721062e 0x14416c408b84aa))) (q (q (w 0xb8c14a85cd0636 0x81416d876f05c2 0x6da028c1150f7e 0x143c32d861509da) (w 0x164425884b307a6 0x16bc2d6887f0a9e 0x1a4c396886d088e 0xc440f6881700a2)) (q (w 0xa540a581150f7e 0xb8c15d808b04aa 0x23ec38b405185c2 0x207c36184248117) (w 0x95414a82e100a2 0x15dc000887880a3 0x6a04ac09300a2 0x1734121881f0f1e)))))))) (q (q (q (q (q (q (q (w 0x640288095062e 0xc12a82950126 0x6e35e870c8033 0x1d1a028c3fb020d) (w 0x17644a580958772 0x203433a84750c76 0x82083c6c90e1e 0x862ec877b0772)) (q (w 0x3f208ac4430341 0x154c47b40fd925e 0x686167860e82db 0xd32102c16d04c9) (w 0x104001421b8982 0x70e12c81c2843f 0x1f12111c455133d 0xbcc44a422589c6))) (q (q (w 0xa040a6827c846b 0x8fe00783ac829b 0x104a020c0410d91 0x104386424b8026) (w 0x92e00b824a84a7 0x107a11fc013047d 0xb2c38042818c6e 0xb4c47c85aa8523)) (q (w 0xa9e1718002852b 0xac609f82e104e1 0xa15cc58d0f6d 0x72c364407580ea) (w 0xb6e423800285b3 0xb72171c6230c19 0xb6436542eb89e6 0x1be227806e85b3)))) (q (q (q (w 0x4062bc84650201 0x16ba058c0b10005 0x96400142ef89ca 0x23dc0e6887a84b3) (w 0x74616381d1065a 0xc060d3826d0355 0xa173c2e70005 0x9c400141318262)) (q (w 0x9d613a800284e3 0xa13cc2790005 0xb84001427384e6 0x9de13b800285c3) (w 0xa137c26f0005 0x2b400143038aee 0x2ae0558002815b 0xa059c0b30005))) (q (q (w 0x15d4001426d84da 0xa6e14d80028643 0xa09bc1370005 0x9540014297852e) (w 0x95e12b800284ab 0xa09cc1390005 0x97c151413f827e 0xa7e12f829e8547)) (q (w 0x51214ec25f0539 0x97c0a4414584be 0xba612f82e88293 0xa198c8330005) (w 0x97c17643338fde 0xcd643c800285db 0xa150c2a10005 0xc6c00142df85be))))) (q (q (q (q (w 0xce612f85608637 0xa19ec9590005 0x1904001433f8d42 0xd6e461800286a7) (w 0xa1aec8010005 0x1bcc00143658b02 0xe06411800286df 0xa1c3c8a70005)) (q (w 0x259c00143898ffa 0xe4e4d38002871f 0xa135c26b0005 0x13400141c18382) (w 0xe2e1c58002809b 0xa016c25f0059 0x87400142438486 0x5960b28002843b))) (q (q (w 0xa0f4c25f03d1 0x140014287850e 0xea61ec8002800b 0xa047c08f0005) (w 0x97c0be43ad884a 0x70e0e1800282fb 0xa020c0410005 0xac4001425384a6)) (q (w 0xe180800284bf 0x4663e781190e21 0xac63e3833b1181 0x92e226844f0495) (w 0x1b02180c2bb04ed 0x3b43b4433b8576 0x27243d281fb079a 0xb040d043b189c6)))) (q (q (q (w 0xbbe22182ee8343 0x99c0ab801f05f9 0xbf62c482470506 0xf12049c0930df5) (w 0x18e206fc15301be 0xed605185db0e86 0x12721dcc57911e5 0xd861b084f1099e)) (q (w 0x1bd21e4c1bb0d91 0xf2438a82cb00f2 0x7e40fb85b70e2e 0xec1c187110dce) (w 0x1aac0c587a909b2 0x9a418f82490aa6 0x155c24887590dd2 0xee364812310d6))) (q (q (w 0x62e11e85cd072d 0x13ba18fc1e70289 0x4e425043838776 0x48c1c1439789a6) (w 0xe0e0d88673074e 0x1341a481310071 0x8f42e6829b024a 0x1d6404a877a809b)) (q (w 0x1f204ac483091e 0x89c25788eb07aa 0x17842f186130c66 0x19c33a865f010a) (w 0x69c02b806900d6 0x25408d81270252 0x55c0ac84d5009a 0x120c46987510296)))))) (q (q (q (q (q (w 0x5ec37486b50d56 0x146c27d86f5047a 0x13638a85130e22 0x1b422684050a51) (w 0x30406b81130132 0x1c542e689390d12 0x72203ec6e9048e 0x1f414d810b008a)) (q (w 0x144c28d804d0e1e 0x1bd411e86ab0a32 0xa9c37f40458e2a 0xe42e4839308a6) (w 0x2644af404d8b9a 0x13409882e104de 0x13638a829b0e1a 0x114c26a81af0a89))) (q (q (w 0x13412389370b92 0x173411e80450e1a 0x1ba435a87150dea 0x414176813c808b) (w 0x1ba414f834f0692 0x1f62678252809b 0xfa404e843d0769 0x1b2402686751296)) (q (w 0x114c23e847b00fa 0x1b243ea85cd0b92 0x91c020404d8dd2 0x13401c893709e6) (w 0x151437485430d6a 0x1c32020c70d0b9a 0x94a026c5c90366 0xbc418c893d0212)))) (q (q (q (w 0x1ba435a85cd009a 0x1ba43558118809b 0x134020407d8d92 0x3041e2404180fa) (w 0x13ec289871102a6 0x1ba402286c90082 0x2462020c7150dea 0xd8c089806d089a)) (q (w 0x252c04c83a50ae6 0x71434440458b9a 0x1b62e682a9009b 0x1f635587c70099) (w 0x1f4022806d0ce9 0x3740c0803a808b 0x1ffc08382a9074a 0xd4c03e80450e1e))) (q (q (w 0x1464289871103be 0x1b2418b85cd09f6 0x1844dd87b88077 0x11ec33a83e9087a) (w 0x1a24154803f08fa 0x17341a9807d038a 0x163403c86c9062e 0xec2e485c508a6)) (q (w 0xee18b85cd0d56 0x1f40de843908e1 0x96c1a9840d0a32 0x1dbc3e78239072a) (w 0xc5c2e686ab0076 0xdc083403b8e1a 0x19d44a5847b0132 0x1e5c15840458d92))))) (q (q (q (q (w 0xaa40d987cd0576 0x1a2418b85cd0d56 0x62036c4531086 0x8c4386806d008a) (w 0x16342b3892b08a6 0x173401d851b0b8a 0x1c4201dc3170e2a 0x1c54355803b00f2)) (q (w 0x50a01dc0410dea 0xd9403e851b1076 0xc5c386803b0316 0x1bd42e686ab0082) (w 0x1d04386403b8e2a 0x12940f580328083 0x203c13240338282 0x1b610888d4808b))) (q (q (w 0x1e61cd818906f5 0xce41ab83f70649 0xd8c0b78407047e 0x2c425e407d899e) (w 0x256442803a810b 0x252c33a845d0cf5 0x54423e80950fca 0xd8c20285290132)) (q (w 0x11fc21d84cf0a4e 0x127204ac3e507f6 0x20ac4c38789063e 0x133c1b18573012a) (w 0x1d204ac3f707f2 0x20ac009801706ae 0x1a0203ac3f707f2 0x2c433584471296)))) (q (q (q (w 0x25403a821d0132 0xd8c0b7847f0876 0xea03ac3fb07ca 0xda04ac5270396) (w 0x54401bc88f0132 0x133c04a81078596 0x1d409c811b06c6 0x41a03ac4d70002)) (q (w 0xdc134409586c6 0x3943b885c2806f 0x12842b285350a6e 0xf9426780750f12) (w 0x101411f407586c6 0x59c37540e5880e 0x32c08d86690eb2 0x1bdc11e8783035a))) (q (q (w 0x1a2a065c4cf02a2 0x2640508529089a 0x74c16182fc820f 0xa1438087590cda) (w 0x1bdc14c86eb0192 0x122408381510196 0x20fc1c684cf06c6 0x39403a870d02f6)) (q (w 0x1baa084c3f907ee 0x69c14b814b0fba 0xe5c37b8539035a 0x5bc084813906de) (w 0x1c341c684cf06c6 0xfe41fb80e500ea 0x32400c86ea8213 0x18401a80db0dee))))))) (q (q (q (q (q (q (w 0x216042868a806b 0x20fc3868527006a 0x1d436583fb0cee 0xd61fc83f701ca) (w 0x18401a810701b9 0xfec33b883f0d96 0xfe41fb80e500ea 0x11340548528806b)) (q (w 0x1bac14c81ac8217 0x8f403f89a10236 0xd8c08381510dee 0x1ea08cc70d099e) (w 0xe5c05581c309c2 0xd8c2b981190272 0x424085868b071a 0x39403a883f006a))) (q (q (w 0x1baa01ac3f907ee 0x15414c81a707da 0x19a403383910196 0x11340858529015e) (w 0x54437b823d006a 0x1d61b184cf020e 0x154c08d89090b55 0x1a2c16a893900fe)) (q (w 0x1d6267836300ea 0x1bdc001820b0fe5 0x19c1c8836f00aa 0x14a41ad80ab0cd2) (w 0xe267836302de 0x10ec20883010b5d 0x138401a85730006 0x1e242b68363072e)))) (q (q (q (w 0x21426780750272 0xd1c37b400380ea 0x2c41c088cd0536 0x20d203ac3630912) (w 0x2161d1807b80ce 0x354294835b0156 0x4e44a9883f00ea 0xd4267836302de)) (q (w 0x64c39040758006 0x32c2e680308197 0xb5416486f7047a 0x1c3426784890d16) (w 0x2a41d1403182f6 0x1ec0b78031015e 0xc61b184cf006a 0x1bdc11e85cd0a89))) (q (q (w 0x1c8428c83510197 0xc4294843b0f5a 0x254c250883f09c2 0xc01a84cf06c6) (w 0x254065403180ea 0x1d401a84cf0a32 0x1502065c0310236 0x10ec3d684e1081e)) (q (w 0x1a2c11e80a90a52 0x1c8404a807f0dee 0xe8c08d80750e1a 0xd8c267803500f6) (w 0x32c018813b02de 0x8f42e6811280f7 0xde16580368197 0x32420c84670bad))))) (q (q (q (q (w 0x50c3af86eb060e 0xb7439084fb03da 0x1bdc11e80cb0a82 0x624278856d006e) (w 0x1ec41f83af06c2 0xc03a80310236 0x1c3401a84cf0ae6 0x75c03e81388007)) (q (w 0x15ac202878906c2 0xe26785730006 0x1fac20d846f0e41 0xf8438d89a30dd6) (w 0xe4428a836b07be 0x5f41b0823f0066 0x101c202840b0672 0x5bc2b383fd0ad6))) (q (q (w 0xd426783630ae6 0xc365870d0afa 0x173443786ea8063 0x1eb438d87211346) (w 0xe4421d83df06ea 0x514017802b0a52 0xd8c0b784e109e6 0x1bdc3658035099e)) (q (w 0xc4001811b006e 0xd0414540338e1a 0x12cc2a0853d0296 0xc441c8836b07c2) (w 0x15b40b788770056 0x133c1b1849d0902 0x1d8439040758ae6 0x51440984fb0a32)))) (q (q (q (w 0x1c6c4d186eb00ea 0xd8c2b980330f3e 0x1bdc3658035099e 0xc4001811b006e) (w 0x1a2a019c70d0afa 0xd8c0f4844f00fe 0xbaa03ac003006a 0x2bc0a281b90472)) (q (w 0x1fc345844d0a52 0xdc37b8035099e 0x1d441f80310006 0x1c8203dc0330236) (w 0x10cc21a87ad0456 0x51401785290876 0x1ec3cf820709c2 0x1bdc0198075107e))) (q (q (w 0xd8c2b9811b006e 0x1c32019c0310006 0x1d60188107110a 0xe4402580490525) (w 0x2a433483770097 0x1bdc2948311015e 0x1eb447b868b0876 0xd40b7858f039e)) (q (w 0x13843c4856d0062 0x133c1b184a109e6 0x1c6c38689a30dd6 0x20fc00186cb1326) (w 0xc6019895300ea 0x172c1ef85dd0721 0xc439085190ef2 0x268c3758075107e)))))) (q (q (q (q (q (w 0x128438d856509e6 0xcc4c989530f12 0xd4267836302de 0xc600186cb0e1a) (w 0x15942cc8361107d 0x1d62ee870c8067 0x642029c0531379 0x1742e5833f0aca)) (q (w 0xdec47f8519056a 0x1d41c8836b00a6 0x23c12a87790e36 0x133c1b1857302de) (w 0xc4386857d006a 0xdd4228871a80bb 0x133c1b1897f06d6 0x32400186cb006a))) (q (q (w 0x1d6386805d0dd6 0x13ec22987c304f9 0x1c6c0a983c50d5a 0x15c203dc0c90d96) (w 0xe3c072835504b2 0x12140c487990e46 0x1bac03a803300f6 0x133c2b9816f00ba)) (q (w 0xce01880030e1a 0x176279813f0941 0xd8c26780310066 0x149c00c87f48067) (w 0xcc39080310e1a 0x1b2c06f871a80eb 0x5c428b407b8192 0x167405581c90cd2)))) (q (q (q (w 0x1eb421d826b0a52 0xe3c270883f01ca 0x264c0c4879f0a2a 0x1d4375807b090a) (w 0xc402e80330e42 0x15cc0b7870d0006 0x1d04001c4cf06c6 0xce0e580028063)) (q (w 0xcc38b83470075 0x1f2018c0310a4e 0xba43eb4033880a 0x10cc21b820f06be) (w 0x1d63bc8599089a 0xea03dc6bd0005 0x149c03d807d91f6 0x1ee191843b0006))) (q (q (w 0x66c117877f0721 0x1fe2e885470a7a 0xa2a065c0370dc9 0x247203bc0770332) (w 0x11ec1e588a100b2 0xefc23f80db1382 0xebc227804d0446 0x150405b8519130e)) (q (w 0x1de403a8077136e 0x77c08d807f0196 0x12743cf84a10ada 0x133c293857302de) (w 0x102421d8031006a 0x1ec001836310be 0x10ec2c685a880ef 0xde01b888680ff))))) (q (q (q (q (w 0xdc22682cb0d09 0x98c13380a1010a 0x5bc3f38571048a 0x32c03f84970ae6) (w 0x4ec01884090236 0x1ec03b84e109e2 0xde1b184cf006a 0x261c28c87d10fd5)) (q (w 0x1af42b2843b00ea 0xd44372407f8876 0x13c401b878900fe 0x217c03d807709c2) (w 0xc267836302de 0x1f201bc43b0062 0xd44045843b0a4e 0x1284270843b0f5a))) (q (q (w 0x1de00184cf06c6 0xc03b88e10001 0x15a4005828c80f7 0xf7c10785cb0546) (w 0x1de403a800f07c2 0xac1c8807900f6 0x15cc0b781450012 0x1dc01a84cf06c6)) (q (w 0xa8c3c5400b806e 0x6a03ac5cd0b7e 0xd6200dc2f1105a 0xa4c1a1804901e2) (w 0xe4406a801b0f16 0x43bf85250ba2 0x151c27d856d00ea 0x204c0f1849f093a)))) (q (q (q (w 0x81c279887703b6 0xd8c2b9800b0372 0x10ec0018035099e 0x2e01b8077005a) (w 0x2c00dc1cb0dd1 0x1bc2005c0310006 0xc400186e90222 0x1ac43ab402d8876)) (q (w 0x1eb4270853d09f6 0xa8201bc2ad0876 0xdc00084a1138a 0x6419e85d10876) (w 0xd42938573005a 0x133c00584110006 0x18bc45a402d86c6 0x13ec25884af029e))) (q (q (w 0x70201bc48100e6 0x114c01b849d0572 0x1c4423f847b0796 0x23c0ef86c90076) (w 0x5bc02e877911f6 0x2c0168411067a 0x133c001843b0812 0x6c2b983630a4e)) (q (w 0x6a005c0030062 0x1ca00dc0030062 0x151a016c8ff0a32 0x15b40ed881300ea) (w 0x81c279849d0942 0xd8c2b981b910be 0xc600d8035099e 0xe4201bc0530095))))))))) (q (q (q (q (q (q (q (q (w 0x5840338209009e 0x7240a2851b045e 0xdc2b6825b0f12 0x1de401a84cf06c6) (w 0x12e00d816f0062 0x63c1c8808d0525 0x15cc0a2842d033e 0x1de401a84cf06c6)) (q (w 0x231c00d816f0062 0xb41bd404f8096 0x5dc2e688ae805b 0xb41c881970546) (w 0x15942b689850526 0x12c463804f0f12 0x1de401a84cf06c6 0x12e00d816f0062))) (q (q (w 0xa43c4802d0721 0xd8c0258009005e 0xc43bc8035099e 0x3f2014c01b02de) (w 0x5bc0188029090a 0x102c00d84cf0ae6 0xb64d582668053 0x2a4041804d06d6)) (q (w 0x408d8099006a 0x1e241b180030052 0xd540414031899e 0x26401a816f0062) (w 0x133c3c4802f06c6 0x2540fa86f48063 0x19c1c8836b005a 0x13cc0a2803102ce)))) (q (q (q (w 0x127408d802f0002 0x133c1b185730f12 0x26400d8003006a 0x3fa016c0290816) (w 0x2a432f803705e2 0x6c01a84cf009a 0xc000802f0ada 0xb41b18029055a)) (q (w 0x204c4db81448063 0xabc27d82f1016e 0xc422e85b50b72 0xd426782670aa6) (w 0xb415680990036 0xa4000802f0236 0x454100402f8006 0x1a4c34687ad03aa))) (q (q (w 0xc602681c5074e 0x1bf2025c099015e 0x136178831101fe 0xdc1ac80a90061) (w 0x13cc0258151009a 0x121401784a109c2 0xa4156802d0ada 0x133c1b1816f0132)) (q (w 0xa600d8003006a 0xe6408a84b50c1d 0x64c21e844305a6 0x1c4436483a70f5a) (w 0xf843f580010f42 0x77c1c8836b11fe 0xf1c28a80090056 0xcc09d84e109e6))))) (q (q (q (q (w 0xd842b383fd01ca 0x1e742948789093a 0xd8c2b9816f0052 0x2c0018035099e) (w 0x31c1f140098036 0xe440008473008e 0xdc1bb82f10ef2 0xe3c20380e506ae)) (q (w 0x1e74294878906c2 0x2c01a857302de 0x9541b184cf00ba 0x2005c01b0012) (w 0xa6178877901fe 0x9b401487bb04f1 0xd8c267805d02de 0x2c04c808f03be))) (q (q (w 0xa600d80090006 0x1de435887390755 0x1e241ac803705e2 0x2c405580b30052) (w 0x23c12a81df0016 0xc00d800900ba 0x133c1b1816f006a 0x13042b188048007)) (q (w 0x2e09f82768013 0x2d200dc55312ed 0xe1c16c40298af2 0xb60e881548057) (w 0x9ba017c1ad05b1 0x4e416c4031854e 0x10ec08f84148067 0x11e236841e806b)))) (q (q (q (w 0x9f2025c1a905b1 0x114c1b5822b0896 0xbc4289896f0efa 0xc5c375870d019e) (w 0x12dc1ed883e809b 0x166435787cf0ff2 0x1734289804d0b8a 0x10843b3404d8992)) (q (w 0x19a40e5865e809f 0x17626a82d880a7 0xeb2039c32104bd 0x25c143407584aa) (w 0x1e6165820480ef 0x1c0a03dc4831155 0xb6203ec27b0f02 0x8dc16c407f8466))) (q (q (w 0x21609982d88107 0xb62045c13105b1 0x8ec16c408d845a 0x25e11e82d8812b) (w 0xb62050c4c705b1 0x132c16c40b589a6 0x32e26682d8818f 0xb62067c29905b1)) (q (w 0x1ac16c40df8536 0x19e03382d880d7 0xb62072c13705b1 0x58416c40f1852e) (w 0x3fe0b582d881fb 0xb62083c16905b1 0x4ec16c4109826a 0x1a603482d88217)))))) (q (q (q (q (q (w 0xb62088c16705b1 0x68c16c4113834a 0x4660d582d8822b 0x51208fc17b028d) (w 0x10f4432412982f6 0x12740f381288263 0x5b41ee41298946 0x223c3ca82688267)) (q (w 0x10ec2a987e2826b 0x129427085af0b56 0x4d62b981350236 0x144c18983550971) (w 0x4de32983590566 0x4da09cc0fd0f8d 0x1292063c2b3018e 0x156434741378ae6))) (q (q (w 0x22d209dc2630d8e 0x17842ed87530706 0x1a7432b86d5013a 0x4f616580090ac6) (w 0x28c06c801f04cd 0xa2c042831081b3 0x9da042c0cf0096 0x37c1a4413f8606)) (q (w 0x42c1b389068283 0x41c067881e8287 0xc60588030828b 0x3243a784ab0805) (w 0x1e7409b41478aaa 0x994011812c829f 0x6dc16182490ce6 0x2a402941518bf2)))) (q (q (q (w 0x13437b40a9815e 0x1c64482871e809b 0x55608d833a815f 0x3fe1bc80ff097d) (w 0x284242810b06d1 0x42e16888688143 0x5240e4825b0109 0x464025807f011a)) (q (w 0x12a03fc0cb020e 0xba042c02f03fa 0x7e43d4402f8106 0x2662041c2111202) (w 0x22c413141498586 0xa2c0ee811282b3 0x13ac093848e82c3 0x49407e807482cf))) (q (q (w 0xc5c154407585c2 0x17428980fe82d3 0x5ae06f807281ff 0x5c009800f00a5) (w 0x4e0f08114801f 0x5e44082fb022d 0x10aa05dc2a50175 0xd1c37541178852)) (q (w 0x5be082867682db 0x4520b8c3e708c5 0x2fc03141778296 0x37413480d7003e) (w 0x56c01e815882f7 0xfac0f780db025a 0x5ec04e80a30bc2 0x18342f485fb0c06))))) (q (q (q (q (w 0x7c42bd82f50e62 0x22742ed41598f0e 0x524284807882b7 0x17ec096813282f7) (w 0x74446487310a12 0x8a41bf817b0146 0xc9c0f881510c22 0x4b616581d1065a)) (q (w 0x25aa099c0b50285 0x1ee241807b06e2 0x452017c08b005d 0xafa0a1c28903ba) (w 0x546064838511b2 0x12e02580550109 0x46202ac0951225 0x25403580550272))) (q (q (w 0xfac0ad4055819e 0x28c04e81710c72 0x45c0ca864a80d7 0x256221884c810b) (w 0x49428d80510a89 0x14615385cd0636 0x31e0338069018d 0x270406d809d02e9)) (q (w 0x216c49e80c111ba 0xe7208bc2470afe 0x82c30581130fb6 0xcb40e882f905e6) (w 0x46c011829d12c6 0xc9a011c3290522 0xa94398832b1322 0x2fc02f85db0bc2)))) (q (q (q (w 0x2e606b80dd0172 0x2b6056882f04ed 0x534182830b0c15 0x95c12c89748227) (w 0xcac16787308233 0xc84173800a8273 0x4e609c832c8017 0x18e20a6c05b0bb5)) (q (w 0x2742ed85e309be 0x1a7406d80d700b6 0x4c44dc813102e2 0x16e04a869d02e2) (w 0x7ec0fb89c90d99 0xb3c2ff81a10e16 0xcac196834d0436 0xcbc297415b8442))) (q (q (w 0x6140af846d095a 0x176c09786990c7e 0x27041d885fb0c06 0x30c3c8813905fe) (w 0xb3c110832b0ac6 0x4be2be88690582 0x21e12780870505 0xf44398814d01b5)) (q (w 0x4f209cc69d013a 0x4f619684db041a 0x35a09dc1230275 0xaf4123827f0176) (w 0x14a05dc1ff0e02 0x3600a800d0022 0x1c62008c4ad0109 0xaec08d80330d82))))))) (q (q (q (q (q (q (w 0x2ac12c838b04ea 0x15c08a40158606 0x19541d340858416 0x85c09c41158362) (w 0xb2c19683270172 0x2540b8834a8173 0xed209cc1310442 0x37406d809d017e)) (q (w 0x142c0628768829b 0x113c226800e818b 0xb0c169860a801f 0x4ce034813282bf) (w 0x4920bac00d0391 0x3416f4125801a 0x5f600682e482f7 0x1520b2c00d02c9))) (q (q (w 0x340284055801a 0x50e006814280a3 0x1d203fc00d00fd 0x340b04075801a) (w 0x36006810e82c3 0x1b52087c51f02e9 0x9c281418188ae 0x33c063807e804f)) (q (w 0x1fe2d8814504ba 0x1e72063c4430049 0x41c38984bb06fa 0x172a0a2c05d0a26) (w 0x384218410f821e 0x19c02940e188d2 0x9842d7406980d2 0x3f414541859096)))) (q (q (q (w 0xee01d871681fb 0x10f421381fb0a19 0x1e9c01f897d0e72 0x163c2bc846510ae) (w 0x29e053848a807f 0x62602681cb0e35 0x4520c5c2470481 0xe9c0c3843d014e)) (q (w 0x35a053c2490ce6 0xcdc02940bf817e 0x28624283f50142 0x1214050851d0495) (w 0x512050c0cb0006 0x259407f800f0152 0x24bc0ba400f820e 0x32c067807f001a))) (q (q (w 0x17b403d400d820e 0xaf40c540a98906 0x3fe123827f058e 0x1e6c0e682f30315) (w 0x2ec07f832d064e 0x1da205dc24704fe 0xee415b80950262 0x15e401f889102e2)) (q (w 0x28403f403f8b1e 0x1bd408b86e90e2e 0x71401f86890e22 0xc8c13d802281ff) (w 0x5c401240238596 0x138c2d08079009e 0x28438a870f05de 0x8c3748717001e))))) (q (q (q (q (w 0x32c34480ff0596 0x3e01f81c50e22 0x3403f81091325 0x3e0e5800e801b) (w 0x153c42e80430bc5 0x8e1238295132a 0x24a01fc0b51275 0x8c38780438006)) (q (w 0x274169879b024e 0x7fc06b81570316 0x237442c83050262 0x8e123857b0182) (w 0x22840ea80591009 0x2084062814d0732 0x1e9c44881310886 0x15ec230885708ca))) (q (q (w 0x25aa027c00f0b1e 0xfac1b8801f0d4a 0x15ec06b80dd017e 0x19d418b8054803f) (w 0x2d400f806b0e2e 0x1814316807b0e1e 0x25431a86150c72 0x1ba40e2868902e2)) (q (w 0x1bd401d857b0262 0x7e0078023009e 0x120c27185ed014d 0x46c270803f0e1e) (w 0x19cc1d3809d0886 0x8e2bd8149030e 0x18040ac80a90259 0x8c30681b70c62)))) (q (q (q (w 0xcb40e880bb03e2 0x15ec00f82cb12c6 0xabc06c400f801e 0x6e00d8972803f) (w 0x1baa007c1cb001d 0x1c6c37b8721001a 0x8e007870c801b 0x18342f0803d01b5)) (q (w 0xc3c095801f052a 0x11bc2ac84010612 0x30c2c788c5103a 0x14c0868036803f) (w 0x105419b879d0ade 0x14c201bc57306c6 0xe640f9850107de 0x6c1e380e30c1a))) (q (q (w 0xdc21d824b030e 0x201400385e10be2 0x15433b80db00b2 0x1a2c29380b50266) (w 0x1e04e80a30132 0x9440c283b70049 0x1c38c817309c6 0x30c2be87911152)) (q (w 0x1c84375831701ae 0x7c061800d0dee 0x360618980800f 0x4200dc2cd0509) (w 0x139c4bb82150e3a 0x1d1404e8183056e 0xc2c006801b028e 0x13d40ce88dd01b2)))))) (q (q (q (q (q (w 0x22a40618007048e 0xc0be40078afa 0xc5c41880cf0692 0x1c8434586eb012e) (w 0x46049805d0dee 0x62c00181670e31 0x3400d8745028e 0x67446e80d90616)) (q (w 0x24c008824709ea 0x30c454801f000e 0x1e00780230afa 0x854236832f11ed) (w 0x179c031803d083a 0x744193821307e2 0x30c3c8801d0f5e 0x1e1c3d888c9110a))) (q (q (w 0xb2006c2cb0afa 0x27405182cb1192 0x8c4428007001a 0x46c270814e800f) (w 0x61c33983a70876 0x2284030814c801b 0x215c221843d08ca 0x1c3402d87a7084e)) (q (w 0x152c27e400f800e 0x7c007401188d6 0x6e05c803a801f 0x61405183b70555) (w 0x138c0dd881502be 0x7642281230106 0x7e08e8553056d 0x1c386805b0035)))) (q (q (q (w 0x138409b401b801e 0x8e13480450236 0x6c00382cb0279 0x22445e813a804b) (w 0x5a2016c1230afa 0xecc01686eb0576 0x20c400181890e32 0x1c8433b868b0dee)) (q (w 0x3c01281cb0126 0x6c06187b91152 0x2e4003400f800e 0x101c04c80f2804b) (w 0x8c1e183c1073e 0x121424e8793026a 0x8e2b98363098a 0x9940c085570369))) (q (q (w 0xd141f9402d8afa 0x1b4280854f0742 0x191c3058037836a 0x7c2b180090bb6) (w 0x26404e800d0afa 0x1c6c0c68121005a 0xd8c00f85270046 0x19dc082801d0e32)) (q (w 0x22a434580c30f72 0x1bc09440098396 0xd8c26284850f26 0xdc0af400d8ae6) (w 0x15f42f185db0c8e 0x28c04e82610c76 0xaec006871b110a 0x1c6433b81050012))))) (q (q (q (q (w 0x72c3dc868b0dee 0x7401280c31152 0x1c00785270036 0xcc05a8160800f) (w 0x1c01580f104aa 0xffc22080e08013 0x3e0018714801b 0x1bd404c80df04e9)) (q (w 0x15b4003801710b6 0xc8400780b50f12 0x9d2007c0070066 0xc200dc2590156) (w 0x3a00ec00701be 0xc38f401f8396 0x113c27b4023803e 0x15b4058800b0f3a))) (q (q (w 0x71c21f400b800e 0x1d1404f80db0136 0x9600380c9088a 0x1a41de804b0721) (w 0x37c0b5801509ee 0x2c34581510dee 0x264c3c4871b0ada 0x9ec1b180b5007e)) (q (w 0x7c00385270066 0x332005c00f0046 0x5639a800f85f6 0x914046817711b9) (w 0x2641378275024a 0x15fc43e885b00ae 0x6a00fc00701be 0x3a40ec401b800e)))) (q (q (q (w 0x18fc02387bc8047 0x18bc2ed84010d52 0x21c420402b8192 0x35c09881711382) (w 0x1f5404a857f0182 0x10c388870d02a6 0x101c0558528805b 0xf0433a806500ee)) (q (w 0x1e4c24e810d0fee 0xd8c4c984c50236 0x149c190802d090a 0x1c00583470086) (w 0x139422487ac805b 0xde0a981028063 0x3ba01ec3470085 0x117c06b87d51382))) (q (q (w 0x3e201fc0070192 0x12743c983c30782 0x12141908363098a 0x2a021c0070162) (w 0xf40168025007e 0x12e00380a4808b 0x1ab4354827d01f6 0x324027c153070a)) (q (w 0x10c3fb816e80ab 0x1a2c4c982a70236 0x1c6c00385270dee 0x112439d404380aa) (w 0x1e44430832f12ba 0xa0c280824d06da 0x54c17b815d0d52 0x8a02bc0c90afe)))))))) (q (q (q (q (q (q (w 0x34410c84e705ae 0x1c6c4c981130236 0x216c3ea88610056 0x10c02b80c90afe) (w 0xf40168347008a 0x72c374800b8016 0x22011c00b0dd6 0xcc00d80530222)) (q (w 0x3c412a83a90642 0x21406e4009800e 0xb600380f10fe6 0x1c5437a81390e19) (w 0x1c10180090006 0x42c34440338046 0xaec47a403d8e2a 0x207c069814b0716))) (q (q (w 0x1cc38b807d0486 0x1c4437a8165037e 0x111c12a808f11be 0x1a24003884308a6) (w 0x1c340018009007a 0x72c019c0230066 0xc097871e807b 0x2c0118009007a)) (q (w 0x1bda01ec0070066 0x80c01e80438396 0xf600380330046 0x83444288c905c5) (w 0x158c34880458fe6 0x24097800309b6 0x340b14009800e 0x1a2c018858f103a)))) (q (q (q (w 0xc04980110396 0x2c011803d0012 0x1fec47a400d8066 0x14a415d843b01aa) (w 0x231c002814b080e 0xcc4121881f01a6 0x1bdc3908165037e 0x1c12a808f0e36)) (q (w 0xc04981cb001a 0x2c011803d0012 0x17c06e40038066 0x260038270800b) (w 0x9ca005c00704e9 0x1c0df400d800e 0x8e003826e8023 0x2aa018c0070161))) (q (q (w 0x1c0594033800e 0x15e0038302807b 0x95a02cc00704a9 0x1c092405b800e) (w 0x186003833280bf 0xcd2031c00702f1 0x1c10f4065800e 0x1ae003817a80d3)) (q (w 0xd72036c00705b5 0x1c1c4406f800e 0x1de003861880e7 0x90a03cc0070715) (w 0x1c00c407b800e 0x1f600382028033 0x37a03fc007054d 0x1c0724083800e))))) (q (q (q (q (w 0x21e00380f0810b 0x502044c0070115 0x1c028408b800e 0xbe003802e80a3) (w 0x1d2047c007027d 0x1c0564075800e 0x276003812e812b 0x46204fc00702b5)) (q (w 0x1fc0064007800e 0x1e40368052801b 0xf4029406d80ae 0x21400540338066) (w 0x1c32050c057007a 0x8a051c6f50202 0x8e029803d010a 0x3602b80310019))) (q (q (w 0x1a22011c0790045 0x104374807d11be 0xc3401ec0a30e1a 0x1e60e5803c8083) (w 0xdca01ec03d0fea 0x2f4200863f008e 0x12c00240478ac6 0x1f544e0802a800b)) (q (w 0x64375402b8192 0x12e01e80790082 0xc402080730079 0x12c02b80290d16) (w 0xa600180790e32 0x18cc02380050bb5 0x158c307860b0dce 0x23c0f2811e800b)))) (q (q (q (w 0xc402b80f9012a 0xd1c374403d8006 0x11e03a80228083 0x12e01484dd11a5) (w 0x10400a80910dd5 0x14c03187e6802b 0x16418e80fc80c7 0xcc0314073810e)) (q (w 0x1a4c088802c80c7 0x2c04c80310066 0x15c04380590002 0x18a03ac029005b) (w 0x1f64030406380ae 0x444147828b016e 0x1cc030c06b00c6 0xc8c02b80a100ea))) (q (q (w 0x21c02c84a9090e 0x18200ac003002a 0x21c02c80570142 0xa043a7406180e6) (w 0x71c40382830ab2 0x36c46c89c10136 0x3e064800f01ae 0x3c031c1cb0dd5)) (q (w 0x3e02086b5002a 0xa424380610e59 0xb400740418006 0x124019402d8052) (w 0x224004800b0286 0xa2c016808100ae 0xc8c0208107051e 0x3c0438059002a)))))) (q (q (q (q (q (w 0x14c0248142801f 0x16402b801b0012 0x15c00f4009810e 0x3c37e86f10002) (w 0xc5400940158052 0x14c02f8111011a 0x15c05080650036 0x3c37e80830002)) (q (w 0x6014801500b2 0x22c033802f0071 0x20c02e80510046 0xea009c0970b9a) (w 0x56014800f0396 0x6e00781cb0de9 0x216c0b880c71029 0x74018811b00de))) (q (q (w 0x1c3c27185fd0106 0xf9c013401f8006 0x111c07b82251096 0x17f400f8689088a) (w 0x5438786e909c6 0x1ba00ac0030036 0xc42b7811b006a 0x20c02b800d003a)) (q (w 0x560e58014801b 0x4c00dc00f0ded 0x3c00080150126 0x6e00a801a8027) (w 0x36001800d0e31 0x1bc4bd80eb015d 0x35c0e380990136 0x1c64064852701b6)))) (q (q (q (w 0x1bac34580030e1a 0x4c00d800d0106 0x16442a6400d802a 0x5616286ba8027) (w 0x22009c4410025 0xa2c14787290112 0x164050800f020e 0x1ec0234009810e)) (q (w 0x21c004848700c2 0x60018001001a 0x236401584db0c15 0x1a42c580c9046a) (w 0x1a2004c0030002 0x3600180010396 0x1c6a007c0290e42 0x39c0b6804d009e))) (q (q (w 0x4375870d0192 0x213c4cd80d68037 0xda00ec0010192 0x13437b871b1062) (w 0x32400d868b003a 0x3c00686eb0e1a 0x24377401b8002 0x2600d871f0126)) (q (w 0x8200dc8e30095 0x18a4000801b02fe 0x238c0db860f0cb6 0x1410684768037) (w 0x136c3d888c90036 0x9ec07380010afa 0x2400c86f70e32 0x16001800d0e1a))))) (q (q (w 0x158c00280450d15 0x3438686f709b6 0x1600080090032 0x5c375809f0dd1) (w 0x1a438640098002 0x272006c0010006 0x24000800d04f6 0x340218009800a)) (w 0x2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,40),(1,229),(2,112),(3,14966743195),(4,65),(5,1098979476094877844),(6,86),(7,254),(8,12953526455),(9,62129185710109),(10,7248240669),(11,192),(18,508960090045734941),(20,127),(21,1787993929091047465),(24,1286293),(25,1220742),(28,140200686117036),(30,8117414167029421940777),(31,436896996302069788),(42,463918594066292764),(43,245),(44,1499315),(45,1532083),(49,12214526006),(54,103366442500230),(59,3984911086274440691740),(61,140200686051463),(63,12953559197),(118,6778658893),(135,77078245412923037128802476),(170,103914922713189),(229,794711),(858,1491063),(919,1783487578738401321),(968,7919591511),(988,2751643665),(1101,3542180230654153293840),(1185,62129655373872),(1236,47832447131665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0xc00681cb0e31 0x6e01f80008033 0x226a00ec9a90001 0x138c4a1853301da) (w 0x1c01c810e803f 0xf4038856900b6 0x1dc21d80f501f2 0x1e4400f82190422)) (q (w 0x1c6c00e8677020a 0x1a2c02a803100fe 0x3435a80090036 0x3c00b801909c6) (w 0x2003c001000a 0x1cbc00f400f8f72 0x138c00a80130056 0x9400080c9001e))) (q (q (w 0x1ad40028019000e 0x60068063001a 0xcc03681550015 0x1c6437b807b0022) (w 0x2400281cb0e42 0x34000805900ae 0x290006 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h100 h106 h108 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2741022 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R u57 Z2080 57),Z3500⟩,⟨Z402,(R (R Z1364 u28 28) u155 155),Z2488,Z3943⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1562,Z2813,(R Z4086 u112 112)⟩,⟨Z995,(R u108 (R u100 Z1849 100) 108),(R u57 Z3010 57),Z995⟩⟩,⟨⟨(R u1 Z39 1),Z1200,(R (R Z2194 u44 44) u171 171),Z3632⟩,⟨(R u12 Z471 12),(R (R Z1445 u76 76) u124 124),Z2590,Z3987⟩,⟨Z897,(R Z1603 u79 79),Z2855,(R Z4140 u112 112)⟩,⟨Z1033,(R u101 Z1892 101),(R u62 Z3166 62),Z1033⟩⟩,⟨⟨(R u1 Z102 1),Z1229,(R u62 Z2339 62),Z3690⟩,⟨(R u15 (R u12 Z518 12) 15),(R u62 Z1504 62),(R Z2646 u123 123),Z4015⟩,⟨Z928,Z1650,Z2908,Z928⟩,⟨(R u85 Z1065 85),(R u101 Z1939 101),Z3252,(R u85 Z1065 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1305,Z2390,Z3824⟩,⟨(R u15 Z622 15),Z1537,Z2753,Z4046⟩,⟨Z967,(R u100 Z1750 100),(R u121 Z2933 121),Z967⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z3325,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,(R u108 (R u106 Z2144 106) 108),Z3519⟩,⟨(R u1 Z414 1),Z1384,Z2541,(R Z3951 u107 107)⟩,⟨Z830,(R u15 Z1569 15),Z2823,Z4096⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u108 (R u100 Z1859 100) 108),(R u57 Z3014 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),Z1205,(R u37 Z2281 37),Z3641⟩,⟨(R u106 Z492 106),(R u21 Z1458 21),Z2594,(R Z3997 u107 107)⟩,⟨Z903,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2863,Z4149⟩,⟨Z1039,(R u101 Z1898 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1039⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),(R u62 Z2349 62),Z3703⟩,⟨(R u12 Z522 12),Z1512,(R u100 Z2679 100),(R Z4024 u107 107)⟩,⟨Z934,Z1654,(R u57 Z2919 57),Z934⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R Z3262 u123 123),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u15 Z2395 15),Z3868⟩,⟨Z689,(R Z1549 u126 126),(R u62 Z2770 62),(R Z4055 u107 107)⟩,⟨Z971,(R u106 Z1758 106),(R u121 Z2941 121),Z971⟩,⟨(R u85 Z1111 85),Z2020,Z3353,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1189,(R u108 (R u106 Z2156 106) 108),Z3546⟩,⟨(R u65 Z443 65),(R Z1392 u123 123),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3957⟩,⟨(R u21 (R u1 Z849 1) 21),Z1580,(R Z2832 u53 53),(R Z4126 u107 107)⟩,⟨Z1019,(R u100 Z1867 100),(R u62 (R u57 Z3111 57) 62),Z1019⟩⟩,⟨⟨(R u65 Z71 65),Z1217,(R Z2299 u173 173),Z3649⟩,⟨(R u106 Z504 106),(R u85 Z1482 85),(R (R Z2616 u52 52) u179 179),Z4001⟩,⟨Z920,Z1636,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4161⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),Z3211,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1254 57),(R (R Z2379 u112 112) u126 126),Z3810⟩,⟨Z532,(R u62 Z1516 62),Z2686,Z4034⟩,⟨Z944,Z1658,(R u57 Z2924 57),Z944⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R (R (R Z3313 u112 112) u124 124) u126 126),(R u21 Z1080 21)⟩⟩,⟨⟨Z287,Z1336,(R (R (R Z2430 u79 79) u107 107) u112 112),Z3901⟩,⟨Z718,Z1553,Z2791,Z4064⟩,⟨Z981,(R (R Z1787 u33 33) u36 36),(R (R u121 Z2945 121) u123 123),Z981⟩,⟨(R u21 Z1131 21),Z2031,Z3446,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1195,Z2188,Z3598⟩,⟨Z459,Z1425,Z2583,Z3983⟩,⟨(R u85 (R u65 Z875 65) 85),Z1588,Z2840,(R Z4133 u112 112)⟩,⟨Z1026,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3143 121),Z1026⟩⟩,⟨⟨(R u1 Z90 1),Z1223,(R u101 Z2317 101),Z3665⟩,⟨(R u15 (R u12 Z513 12) 15),Z1496,(R Z2641 u123 123),Z4006⟩,⟨Z924,Z1642,Z2901,Z924⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R (R Z3234 u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1271 121),(R u15 Z2386 15),Z3818⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1521,(R u101 (R u85 Z2736 85) 101),(R Z4041 u112 112)⟩,⟨Z956,(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),Z956⟩,⟨(R Z1102 u150 150),(R u101 Z1985 101),Z3319,(R Z1102 u150 150)⟩⟩,⟨⟨Z359,Z1340,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3913⟩,⟨Z723,Z1558,(R Z2804 u126 126),Z4074⟩,⟨Z988,(R u100 Z1801 100),(R u60 (R u57 Z3000 57) 60),Z988⟩,⟨(R u21 Z1142 21),(R u100 Z2049 100),Z3489,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1167 85),(R (R Z2086 u33 33) u42 42),Z3501⟩,⟨Z404,(R (R Z1365 u28 28) u155 155),(R u57 Z2490 57),Z3944⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u15 Z1563 15),Z2814,Z4088⟩,⟨Z1001,(R u108 (R u100 Z1852 100) 108),(R u57 Z3011 57),Z1001⟩⟩,⟨⟨(R u1 Z43 1),Z1201,(R (R Z2195 u44 44) u171 171),Z3633⟩,⟨(R u12 Z473 12),(R (R Z1446 u76 76) u124 124),Z2591,Z3988⟩,⟨Z898,Z1606,Z2856,Z4143⟩,⟨Z1036,(R u101 Z1894 101),(R u62 Z3167 62),Z1036⟩⟩,⟨⟨(R u1 Z103 1),Z1230,(R u62 Z2343 62),Z3691⟩,⟨(R u15 (R u12 Z519 12) 15),(R u62 Z1507 62),Z2674,Z4016⟩,⟨Z929,Z1651,Z2909,Z929⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),(R Z3258 u123 123),(R u85 Z1066 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2391 15),Z3825⟩,⟨(R Z643 u5 5),Z1538,(R u62 Z2764 62),Z4049⟩,⟨Z968,(R u106 (R u100 Z1752 100) 106),(R u121 Z2934 121),Z968⟩,⟨(R u85 Z1107 85),Z2009,Z3327,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,(R u108 (R u106 Z2147 106) 108),Z3521⟩,⟨(R u65 Z434 65),(R Z1389 u123 123),Z2548,(R Z3952 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u15 Z1570 15),Z2824,Z4102⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u108 (R u100 Z1861 100) 108),(R u57 Z3015 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),Z1206,(R u37 Z2284 37),Z3642⟩,⟨(R u106 Z495 106),(R u21 Z1462 21),Z2610,(R Z3998 u107 107)⟩,⟨Z904,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2875,Z4150⟩,⟨Z1040,(R u101 Z1901 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1040⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R Z2351 u42 42),Z3742⟩,⟨(R u15 Z525 15),(R u62 Z1513 62),Z2680,(R Z4025 u112 112)⟩,⟨Z936,Z1655,(R u57 Z2921 57),Z936⟩,⟨Z1076,(R u37 Z1960 37),(R Z3263 u123 123),Z1076⟩⟩,⟨⟨(R u100 Z186 100),Z1322,Z2399,Z3896⟩,⟨Z690,(R Z1550 u126 126),(R u62 Z2771 62),(R Z4056 u112 112)⟩,⟨Z972,Z1765,(R u121 Z2942 121),Z972⟩,⟨(R u85 Z1112 85),Z2025,Z3357,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1191,(R u108 (R u106 Z2159 106) 108),Z3550⟩,⟨(R u65 Z446 65),(R Z1393 u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3960⟩,⟨(R u85 (R u65 Z862 65) 85),Z1583,Z2837,(R Z4128 u107 107)⟩,⟨Z1020,(R u37 Z1873 37),(R u62 (R u57 Z3112 57) 62),Z1020⟩⟩,⟨⟨Z87,Z1219,(R u101 Z2304 101),Z3651⟩,⟨(R u106 Z505 106),(R u85 Z1488 85),(R (R Z2618 u52 52) u179 179),Z4002⟩,⟨Z921,Z1637,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4164⟩,⟨(R u21 Z1049 21),(R u37 Z1907 37),Z3231,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1256,Z2382,Z3811⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u62 Z1518 62),(R u100 Z2689 100),Z4035⟩,⟨Z945,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z945⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R (R (R Z3316 u112 112) u124 124) u126 126),(R u21 Z1081 21)⟩⟩,⟨⟨Z332,Z1337,(R (R (R Z2431 u79 79) u107 107) u112 112),Z3905⟩,⟨Z719,Z1554,Z2792,Z4066⟩,⟨Z982,(R (R Z1788 u33 33) u36 36),(R u121 (R u106 Z2980 106) 121),Z982⟩,⟨(R u21 Z1132 21),(R Z2033 u36 36),Z3447,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨Z35,Z1197,(R (R Z2191 u44 44) u171 171),Z3599⟩,⟨(R u12 Z460 12),Z1431,Z2586,Z3984⟩,⟨Z883,Z1592,Z2841,(R Z4134 u112 112)⟩,⟨Z1027,(R u101 Z1889 101),(R u121 Z3144 121),Z1027⟩⟩,⟨⟨(R u1 Z91 1),Z1225,Z2329,Z3666⟩,⟨(R u12 Z515 12),Z1500,(R Z2642 u123 123),Z4008⟩,⟨Z925,Z1643,Z2903,Z925⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),(R (R Z3235 u64 64) u191 191),(R u85 Z1061 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1274 121),Z2387,Z3820⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1527,(R u101 (R u85 Z2742 85) 101),Z4042⟩,⟨Z957,Z1712,(R (R (R u57 Z2929 57) u58 58) u185 185),Z957⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),Z3321,(R u85 Z1103 85)⟩⟩,⟨⟨Z360,Z1341,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3917⟩,⟨(R u15 Z743 15),(R u15 Z1559 15),Z2806,Z4075⟩,⟨Z989,(R Z1817 u107 107),(R u60 (R u57 Z3001 57) 60),Z989⟩,⟨(R u21 Z1144 21),(R u100 Z2056 100),Z3491,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1168 85),(R u121 (R u106 Z2096 106) 121),Z3505⟩,⟨Z406,(R (R Z1366 u28 28) u155 155),(R u121 Z2516 121),Z3946⟩,⟨Z817,(R u15 Z1565 15),Z2815,Z4090⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1854 100),(R u57 Z3012 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),Z1202,Z2276,Z3635⟩,⟨(R Z484 u42 42),(R u21 Z1449 21),Z2592,Z3990⟩,⟨Z899,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2858,Z4144⟩,⟨Z1037,(R u101 Z1895 101),(R u62 Z3168 62),Z1037⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2344,Z3694⟩,⟨(R u12 Z520 12),(R u62 Z1510 62),(R u100 Z2676 100),Z4017⟩,⟨Z930,Z1652,Z2910,Z930⟩,⟨(R u85 Z1068 85),Z1957,(R Z3259 u123 123),(R u85 Z1068 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2392 15),Z3854⟩,⟨(R (R Z670 u69 69) u79 79),Z1540,(R u62 Z2767 62),Z4050⟩,⟨Z969,(R u106 (R u100 Z1753 100) 106),(R u121 Z2939 121),Z969⟩,⟨(R u85 Z1108 85),Z2011,Z3328,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1187,(R u106 Z2152 106),Z3524⟩,⟨(R u65 Z440 65),(R Z1390 u123 123),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3954⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z1572 15),(R Z2829 u53 53),(R (R Z4124 u107 107) u112 112)⟩,⟨Z1016,(R u108 (R u100 Z1862 100) 108),Z3105,Z1016⟩⟩,⟨⟨(R u65 Z67 65),Z1213,(R u37 Z2290 37),Z3644⟩,⟨Z502,(R u85 Z1475 85),Z2613,(R Z3999 u112 112)⟩,⟨Z906,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4153⟩,⟨Z1041,(R u101 (R Z1904 u69 69) 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1041⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1248 57),(R u106 Z2362 106),Z3746⟩,⟨Z528,Z1514,(R u100 Z2683 100),Z4029⟩,⟨Z941,Z1656,(R u57 Z2922 57),Z941⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z3299,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1328,(R u15 Z2400 15),Z3898⟩,⟨(R (R Z693 u16 16) u142 142),(R Z1551 u126 126),(R u62 Z2773 62),Z4060⟩,⟨Z979,Z1782,(R u121 Z2943 121),Z979⟩,⟨Z1129,Z2026,Z3373,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1192,(R u106 Z2168 106),Z3557⟩,⟨(R u65 Z447 65),Z1421,Z2571,Z3981⟩,⟨(R u85 (R u65 Z868 65) 85),Z1584,Z2838,(R Z4129 u107 107)⟩,⟨Z1022,(R u37 Z1875 37),(R u57 Z3117 57),Z1022⟩⟩,⟨⟨Z88,Z1220,(R u101 Z2310 101),Z3661⟩,⟨(R Z506 u76 76),(R u85 Z1490 85),(R (R Z2619 u52 52) u179 179),Z4003⟩,⟨Z922,Z1639,Z2888,Z922⟩,⟨(R u21 Z1050 21),(R u37 Z1908 37),(R (R Z3232 u64 64) u191 191),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1265 121),Z2383,Z3816⟩,⟨(R u12 Z567 12),(R u62 Z1519 62),(R u100 Z2692 100),Z4037⟩,⟨Z946,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z946⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),Z3317,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1338,(R (R (R Z2433 u79 79) u107 107) u112 112),(R Z3908 u107 107)⟩,⟨Z720,(R u15 Z1556 15),Z2795,(R Z4069 u107 107)⟩,⟨Z983,(R u100 Z1797 100),(R u121 Z2981 121),Z983⟩,⟨(R u21 Z1133 21),(R Z2034 u36 36),Z3449,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1198,(R (R Z2192 u44 44) u171 171),Z3604⟩,⟨(R u12 Z462 12),(R (R Z1443 u76 76) u124 124),Z2588,Z3985⟩,⟨Z894,Z1597,Z2849,(R Z4136 u112 112)⟩,⟨Z1028,(R u101 Z1890 101),(R u121 Z3150 121),Z1028⟩⟩,⟨⟨(R u1 Z92 1),Z1226,(R u62 Z2332 62),Z3668⟩,⟨(R u12 Z516 12),Z1501,(R Z2644 u123 123),Z4009⟩,⟨Z926,Z1646,Z2906,Z926⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),(R (R Z3236 u64 64) u191 191),(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1277 121),Z2388,Z3821⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1529,(R u101 (R u85 Z2745 85) 101),Z4043⟩,⟨Z959,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u121 Z2931 121),Z959⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),Z3322,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R (R Z1362 u28 28) u155 155),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3941⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1560,Z2811,Z4078⟩,⟨Z990,(R u108 (R u100 Z1846 100) 108),(R u60 (R u57 Z3002 57) 60),Z990⟩,⟨(R u85 Z1156 85),Z2064,Z3495,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),Z3517⟩,⟨(R u1 Z408 1),Z1375,Z2537,Z3948⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1566,Z2816,Z4094⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 (R u100 Z1855 100) 108),(R u57 Z3013 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),Z1204,(R u37 Z2278 37),Z3639⟩,⟨Z491,(R u21 Z1456 21),Z2593,Z3992⟩,⟨Z901,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2859,Z4147⟩,⟨Z1038,(R u101 Z1896 101),(R u62 Z3178 62),Z1038⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1239 57),(R u62 Z2345 62),Z3696⟩,⟨(R u12 Z521 12),Z1511,Z2677,Z4021⟩,⟨Z932,Z1653,Z2911,Z932⟩,⟨(R u85 Z1073 85),Z1958,(R Z3260 u123 123),(R u85 Z1073 85)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3866⟩,⟨Z671,Z1543,(R u62 Z2768 62),Z4052⟩,⟨Z970,(R u100 Z1754 100),(R u121 Z2940 121),Z970⟩,⟨(R u85 Z1109 85),Z2019,Z3351,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1188,(R u108 (R u106 Z2155 106) 108),Z3525⟩,⟨(R u65 Z441 65),(R Z1391 u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),(R u15 Z1573 15),(R Z2830 u53 53),(R Z4125 u107 107)⟩,⟨Z1017,(R u108 (R u100 Z1864 100) 108),(R u62 (R u57 Z3106 57) 62),Z1017⟩⟩,⟨⟨(R u65 Z69 65),Z1215,(R u37 Z2291 37),Z3645⟩,⟨(R u106 Z503 106),(R u85 Z1481 85),(R (R Z2615 u52 52) u179 179),(R Z4000 u112 112)⟩,⟨Z908,Z1634,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4155⟩,⟨(R u21 Z1045 21),Z1905,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1251 57),(R u106 Z2373 106),Z3756⟩,⟨(R u15 Z531 15),(R u62 Z1515 62),(R u100 Z2685 100),Z4033⟩,⟨Z943,Z1657,(R u57 Z2923 57),Z943⟩,⟨(R u21 Z1078 21),(R u37 Z1962 37),(R (R (R Z3311 u112 112) u124 124) u126 126),(R u21 Z1078 21)⟩⟩,⟨⟨Z284,Z1335,(R u15 Z2401 15),Z3899⟩,⟨Z708,(R Z1552 u126 126),(R Z2776 u53 53),Z4061⟩,⟨Z980,Z1785,(R u121 Z2944 121),Z980⟩,⟨(R u21 Z1130 21),Z2027,Z3417,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,Z2181,Z3560⟩,⟨Z455,Z1422,Z2574,Z3982⟩,⟨(R u85 (R u65 Z873 65) 85),Z1586,Z2839,(R Z4132 u107 107)⟩,⟨Z1023,(R u37 Z1879 37),(R u57 Z3118 57),Z1023⟩⟩,⟨⟨(R u1 Z89 1),Z1221,(R u101 Z2311 101),Z3663⟩,⟨Z512,(R u85 Z1493 85),Z2639,Z4004⟩,⟨Z923,Z1641,Z2899,Z923⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u37 Z1910 37),(R (R Z3233 u64 64) u191 191),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2385,Z3817⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u62 Z1520 62),(R Z2695 u124 124),(R Z4040 u107 107)⟩,⟨Z954,(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),Z954⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),Z3318,(R u21 Z1085 21)⟩⟩,⟨⟨Z353,Z1339,Z2437,(R Z3909 u112 112)⟩,⟨Z722,Z1557,(R Z2803 u126 126),(R Z4070 u112 112)⟩,⟨Z985,(R u100 Z1798 100),(R u121 (R u106 Z2982 106) 121),Z985⟩,⟨(R u21 Z1140 21),(R u100 Z2043 100),Z3488,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,(R (R Z2193 u44 44) u171 171),Z3613⟩,⟨(R u12 Z470 12),(R (R Z1444 u76 76) u124 124),Z2589,Z3986⟩,⟨Z896,(R Z1600 u79 79),Z2850,(R Z4137 u112 112)⟩,⟨Z1029,(R u101 Z1891 101),(R Z3155 u126 126),Z1029⟩⟩,⟨⟨(R u1 Z101 1),Z1228,Z2333,Z3670⟩,⟨(R u15 (R u12 Z517 12) 15),Z1503,(R Z2645 u123 123),Z4010⟩,⟨Z927,Z1647,Z2907,Z927⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),Z3246,(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R u15 Z2389 15),Z3823⟩,⟨Z618,Z1532,(R u101 (R u85 Z2746 85) 101),Z4045⟩,⟨Z962,(R u106 (R u100 Z1749 100) 106),(R u121 Z2932 121),Z962⟩,⟨(R u85 Z1105 85),(R u101 Z1995 101),Z3323,(R u85 Z1105 85)⟩⟩,⟨⟨Z400,(R (R Z1363 u28 28) u155 155),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3942⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u15 Z1561 15),Z2812,(R Z4084 u107 107)⟩,⟨Z992,(R u100 Z1848 100),(R u60 (R u57 Z3003 57) 60),Z992⟩,⟨(R u85 Z1157 85),(R u57 Z2076 57),Z3496,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
