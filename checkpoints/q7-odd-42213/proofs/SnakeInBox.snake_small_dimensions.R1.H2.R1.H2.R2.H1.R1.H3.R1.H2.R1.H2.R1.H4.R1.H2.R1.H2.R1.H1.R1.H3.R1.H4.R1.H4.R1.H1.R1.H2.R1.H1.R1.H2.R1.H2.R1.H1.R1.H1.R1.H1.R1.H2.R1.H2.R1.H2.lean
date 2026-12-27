import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913399920) (lf 57349) (lf 57349)) (lf 7449485359) (lf 62127843418185) (lf 958517)) (node (lf 9887797121270329483268) (lf 531454995955236886) (lf 122609976533143) (lf 3195157)) (node (lf 10404369013426366930962) (lf 4161241136) (lf 9445746397715736690848) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 43985364631560) (lf 132507057823949) (lf 16912810024))) (node (node (lf 4630585349) (lf 3288719401) (lf 132505178579145) (lf 207815952777274)) (node (lf 7674638247921714299016) (lf 12416630952) (lf 6241869907) (lf 3260715)) (node (lf 6375858199) (lf 55531042021381) (lf 130307766132901) (lf 98966515908636)) (node (lf 26940786663433) (lf 8560262142083443753096) (lf 1648378493358686254) (lf 125356540198966))) (node (node (lf 4764917767) (lf 132503030800529) (lf 5839151123) (lf 17248936159)) (node (lf 5704687635) (lf 16845856923) (lf 12839366271999406669852) (lf 3227975)) (node (lf 1368227) (lf 8412670172895966150788) (lf 131407277777063) (lf 12215148598)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 62129722499121) (lf 125357748158536))) (node (node (lf 2751537157) (lf 1482805) (lf 118761551708356) (lf 141304157569248)) (node (lf 712727) (lf 851282596235411612) (lf 15101321423) (lf 3293533)) (node (lf 125905424130181) (lf 118210990497927) (lf 128108474212521) (lf 1925283)) (node (lf 4094009381) (lf 7449731143) (lf 811059) (lf 131955757547606)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 53331750363153) (lf 974951)) (node (lf 1171471) (lf 101717107859607) (lf 9076770979996205891734) (lf 3195173)) (node (lf 119859250954395) (lf 491568) (lf 1594330349893869602) (lf 92368640737296)) (node (lf 96218610196615) (lf 110514274869385) (lf 132507057627309) (lf 116560312827956))) (node (node (lf 11074084997) (lf 3288702993) (lf 132505178579089) (lf 2056411)) (node (lf 188435) (lf 4094124083) (lf 6376087579) (lf 3178813)) (node (lf 51681207468046) (lf 117111747322053) (lf 1062977070778040484) (lf 116558702215196)) (node (lf 26391030841352) (lf 1695949) (lf 16175194319) (lf 16912924726))) (node (node (lf 13355786375) (lf 3959857203) (lf 14698602707) (lf 16846282943)) (node (lf 434181) (lf 4094124061) (lf 1826911) (lf 3195211)) (node (lf 55528357437477) (lf 56630687899719) (lf 9076870068535266394278) (lf 13423108168)) (node (lf 1342104577880981538) (lf 14027432133) (lf 62129655382064) (lf 16913072200))) (node (node (lf 4899282953) (lf 522450545680990244) (lf 52232641372183) (lf 3227907)) (node (lf 3691175955) (lf 1135011022027194524) (lf 1843297) (lf 3195245)) (node (lf 125906229436549) (lf 127008023044231) (lf 1080992019110232232) (lf 2064547)) (node (lf 12685025453) (lf 16040730831) (lf 2023651) (lf 15772418144)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 101553901283135817486237712) (lf 7986798647)) (node (lf 113811198713999) (lf 7010591510958326464662) (lf 119311441764553) (lf 3162407)) (node (lf 414364153013288972) (lf 1859779) (lf 59930162274341) (lf 116557896908816)) (node (lf 127004935774343) (lf 119311039013061) (lf 139104127393965) (lf 126455917625396))) (node (node (lf 13221798021) (lf 62125695639569) (lf 132506252353681) (lf 141304224653501)) (node (lf 12013723795) (lf 8254906427) (lf 16846119067) (lf 3350935)) (node (lf 15033704604) (lf 117111478853765) (lf 1892455) (lf 126454307012636)) (node (lf 101716705222823) (lf 1794255) (lf 16040911023) (lf 15033983072))) (node (node (lf 13355901063) (lf 92484965266054652776169490) (lf 1744981) (lf 1153058960070918334)) (node (lf 5704687621) (lf 11658617006051033448476) (lf 6510338135) (lf 3342667)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 132506789404901) (lf 14362632278)) (node (lf 1532079) (lf 15906480269) (lf 8892402629997261095088) (lf 126458065109076))) (node (node (lf 92918464454789) (lf 101167217918116) (lf 531472590289027094) (lf 3326211)) (node (lf 47832446984199) (lf 4228309039) (lf 6510313552) (lf 3342701)) (node (lf 1368103) (lf 8486466157489704943750) (lf 1925347) (lf 109962437656616)) (node (lf 15906218149) (lf 16040845519) (lf 2056403) (lf 15772450916)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 114912858284177) (lf 2023607)) (node (lf 88520417992841) (lf 9076653869361651826838) (lf 123159866687688) (lf 3326247)) (node (lf 846764701413228684) (lf 55531042054213) (lf 522476937181429796) (lf 131951059927056)) (node (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 1957999) (lf 109963377180726))) (node (node (lf 1543577607) (lf 132503030849681) (lf 5839167571) (lf 139105000063164)) (node (lf 945853788618670227) (lf 16845873339) (lf 53332555767885) (lf 3293509)) (node (lf 319523) (lf 125907840311429) (lf 531485236082262054) (lf 11275624488)) (node (lf 6789194545579406164104) (lf 1679437) (lf 1974385) (lf 2064579))) (node (node (lf 1140924423) (lf 12550856883) (lf 6241820741) (lf 17249050865)) (node (lf 3691175955) (lf 103915996946589) (lf 123710025195735) (lf 3293521)) (node (lf 95119098552453) (lf 118211393167559) (lf 132506789404841) (lf 15302156388)) (node (lf 3288703013) (lf 6376005711) (lf 958547) (lf 123159664394326))) (node (node (lf 900799099506311300) (lf 34638307581975) (lf 122610110881991) (lf 3326217)) (node (lf 117657878806662) (lf 12819292335) (lf 1153045214564909264) (lf 3285391)) (node (lf 56628540153895) (lf 44535120453641) (lf 62129722662957) (lf 125355600674856)) (node (lf 8707709976289488437388) (lf 53331750412361) (lf 1728691) (lf 131956831289446))))) (node (node (node (node (lf 155653) (lf 4228243495) (lf 62128917192781) (lf 7852564565)) (node (lf 86321394720901) (lf 531458844581478422) (lf 9076798002144061571270) (lf 3277077)) (node (lf 120407060603027) (lf 507964) (lf 1153045214162190496) (lf 3277179)) (node (lf 88859811084653856798556166) (lf 43985364615176) (lf 132507057823917) (lf 100067638165556))) (node (node (lf 303109) (lf 3288719377) (lf 114912724066449) (lf 2072827)) (node (lf 7674638256168252850312) (lf 12416614568) (lf 8255152219) (lf 3309867)) (node (lf 34086605471758) (lf 11953868503918762827780) (lf 128108474179749) (lf 100066027552796)) (node (lf 26940786647049) (lf 745549) (lf 16175194343) (lf 126456051843126))) (node (node (lf 4765048839) (lf 1080961229026328744) (lf 14430150867) (lf 17248936127)) (node (lf 237573) (lf 9224227824150620029082) (lf 12839366271999406604316) (lf 3293511)) (node (lf 1466531) (lf 1630279) (lf 128108608413863) (lf 1597475)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 62129789829200) (lf 126457259802696))) (node (node (lf 4899020805) (lf 4094074931) (lf 14295908548) (lf 3162371)) (node (lf 3691175943) (lf 1135011022429913260) (lf 14967070935) (lf 3318163)) (node (lf 99517413499013) (lf 127007083520135) (lf 132506789159081) (lf 16107044899)) (node (lf 7315234853) (lf 7449862223) (lf 679987) (lf 16913186902)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 62127843385361) (lf 974935)) (node (lf 9961593105863934074886) (lf 105015642841239) (lf 9076798002144061472918) (lf 3227941)) (node (lf 119859250946194) (lf 1614019) (lf 15504023779) (lf 98965710602256)) (node (lf 127005338443943) (lf 119311039013063) (lf 139104127590605) (lf 117659824472116))) (node (node (lf 13221568645) (lf 7583703085) (lf 132506252353737) (lf 2056379)) (node (lf 221203) (lf 4094124059) (lf 14967070931) (lf 3244349)) (node (lf 51681207435278) (lf 125907840344261) (lf 1044961022799544484) (lf 117658213859356)) (node (lf 26391030824968) (lf 1679555) (lf 16175194287) (lf 13423370312))) (node (node (lf 11208351879) (lf 3557187603) (lf 14430134419) (lf 16040845503)) (node (lf 696325) (lf 4094074925) (lf 53332690034775) (lf 3244363)) (node (lf 55528894308389) (lf 47833655336967) (lf 9076843046387410583718) (lf 14227767331)) (node (lf 1433773) (lf 15906513101) (lf 132507192107185) (lf 117661971955796))) (node (node (lf 79791760605864921497911300) (lf 103916265447589) (lf 531476438915366982) (lf 3252619)) (node (lf 47832446984211) (lf 1564735) (lf 53332690051153) (lf 3244397)) (node (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 1080992018976014504) (lf 98967321215016)) (node (lf 15906250925) (lf 14966972615) (lf 2023635) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 101553901350691461298487312) (lf 7986667575)) (node (lf 113261375783055) (lf 9076653869361651925158) (lf 123709622509769) (lf 3211559)) (node (lf 88521223397517) (lf 1613893) (lf 522476937181675588) (lf 117657408552976)) (node (lf 100617059360903) (lf 128107668906181) (lf 8855504637150434525356) (lf 131953475846196))) (node (node (lf 882795696314450053) (lf 7583703057) (lf 8855446076609906966728) (lf 140754468946156)) (node (lf 14161207443) (lf 12819341499) (lf 1126021967331868826) (lf 3178821)) (node (lf 15033704592) (lf 125907571875973) (lf 56631493189671) (lf 131951865233436)) (node (lf 101716168335497) (lf 1925327) (lf 131407143362735) (lf 15302418532))) (node (node (lf 13356032135) (lf 12282405043) (lf 51132995625029) (lf 1153058959534047422)) (node (lf 10182981059645553131524) (lf 103916399665309) (lf 6510338127) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 12027664488512367419398) (lf 128108608659657) (lf 15033172003)) (node (lf 1532067) (lf 1062963875027648652) (lf 9445818464107209818288) (lf 15772319828))) (node (node (lf 110510650499205) (lf 103366241173668) (lf 531476438915268630) (lf 3350935)) (node (lf 118209782145171) (lf 516151) (lf 141302345490649) (lf 3162479)) (node (lf 30239724216359) (lf 1646665) (lf 2056427) (lf 116559507521576)) (node (lf 12684992653) (lf 16040714383) (lf 2056371) (lf 131956697071716)))) (node (node (node (lf 873787397950718084) (lf 16040452239) (lf 132506252353743) (lf 16577781975)) (node (lf 97317584773257) (lf 9076653868811560468630) (lf 123159866671304) (lf 3162411)) (node (lf 103364630364300) (lf 46734143692805) (lf 130307497681093) (lf 16912613392)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 62129856897103) (lf 116560447045686))) (node (node (lf 2617319431) (lf 97318390276241) (lf 6107603027) (lf 140754468831420)) (node (lf 237587) (lf 12819325083) (lf 53332555767837) (lf 3342661)) (node (lf 417827) (lf 125908377182341) (lf 531481387455791142) (lf 12080021539)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 62129856946257) (lf 116561655005256))) (node (node (lf 2751537159) (lf 12282388627) (lf 522468140014780484) (lf 17249050849)) (node (lf 5838659603) (lf 139100905971885) (lf 15101321435) (lf 3342673)) (node (lf 125905692598437) (lf 127007486189767) (lf 128108608430249) (lf 15435874339)) (node (lf 4094042157) (lf 7449747535) (lf 974931) (lf 125358687682646))) (node (node (lf 900812293645844612) (lf 279253416822489110) (lf 122610110881943) (lf 3244301)) (node (lf 188425) (lf 105015844192430) (lf 1013431976446263456) (lf 3342703)) (node (lf 56627600613383) (lf 44535120437257) (lf 1639371844329504812) (lf 126455112319016)) (node (lf 1433647) (lf 62127843434569) (lf 1126035161941164210) (lf 16913317990))))) (node (node (node (node (lf 155655) (lf 7449468967) (lf 53331750395921) (lf 7852564533)) (node (lf 95118293082253) (lf 105015777091751) (lf 8191327264458147414166) (lf 3293467)) (node (lf 120409073885339) (lf 4161241136) (lf 1859683) (lf 3342715)) (node (lf 88859811120685952352403462) (lf 114912455614661) (lf 139104396091597) (lf 13087703092))) (node (node (lf 565253) (lf 7583703087) (lf 132506252353741) (lf 16980599003)) (node (lf 7674638256168252833928) (lf 1531963) (lf 6241869851) (lf 3326251)) (node (lf 51678791516174) (lf 11953940561512800755716) (lf 130307497435301) (lf 13087506460)) (node (lf 26391030841380) (lf 745551) (lf 132507192058063) (lf 15772074038))) (node (node (lf 10134560903) (lf 1466419) (lf 14698586323) (lf 17248805055)) (node (lf 434205) (lf 1548349) (lf 12839352759550854397980) (lf 3342663)) (node (lf 1859747) (lf 47834058006599) (lf 131407143297191) (lf 1597603)) (node (lf 385069) (lf 7315628109) (lf 62129789829168) (lf 15772221512))) (node (node (lf 2751602697) (lf 3557187621) (lf 14497259716) (lf 3187075)) (node (lf 5838659591) (lf 1135011022429913244) (lf 14967038159) (lf 3309923)) (node (lf 125906229502117) (lf 127008023109831) (lf 1080992019110461608) (lf 16107462768)) (node (lf 7315365933) (lf 14027448519) (lf 4501537042519412064306) (lf 125359358771296)))) (node (node (node (lf 1335429) (lf 11879702671) (lf 62128917192721) (lf 974903)) (node (lf 96216999387271) (lf 100617327796375) (lf 9076798001593970114710) (lf 3309861)) (node (lf 1286173) (lf 1630403) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 100616656707719) (lf 128107668906183) (lf 139104127590573) (lf 123157382692916))) (node (node (lf 11074117765) (lf 3288670225) (lf 123709085524113) (lf 16846119099)) (node (lf 417811) (lf 8254890043) (lf 16846151899) (lf 3277117)) (node (lf 123705863938193) (lf 112713432342661) (lf 1062975421309026468) (lf 123155772080156)) (node (lf 101716168335525) (lf 1794253) (lf 132507191861423) (lf 14228676692))) (node (node (lf 13355835527) (lf 3959873587) (lf 14698569875) (lf 1153058960071049438)) (node (lf 696373) (lf 4094074909) (lf 6510338139) (lf 3260747)) (node (lf 55528088969221) (lf 56629748359175) (lf 9076870068535266164902) (lf 14228414548)) (node (lf 1532077) (lf 15906480325) (lf 9445818464107210014928) (lf 123159530176596))) (node (node (lf 92918464454791) (lf 846777897163571364) (lf 423386199232135190) (lf 3260675)) (node (lf 5838659591) (lf 4228341815) (lf 6510329948) (lf 3260781)) (node (lf 8412490009117514285188) (lf 8486430125394151096454) (lf 1941739) (lf 100066832859176)) (node (lf 12684992677) (lf 16040714439) (lf 2023603) (lf 16913268832)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 123709085573321) (lf 2023655)) (node (lf 113261375774854) (lf 9076653869361651925142) (lf 123709622493385) (lf 3227943)) (node (lf 103914654638235) (lf 46734412161093) (lf 522476937181675556) (lf 123154966773776)) (node (lf 127005875364007) (lf 119310502109321) (lf 9298240007368015970476) (lf 16912908340))) (node (node (lf 1105927) (lf 97318524493969) (lf 8855378520966094717072) (lf 1153060609606910140)) (node (lf 12013756563) (lf 12685107379) (lf 53332555817045) (lf 3195205)) (node (lf 1335331) (lf 125908377247941) (lf 61029808136231) (lf 16912711708)) (node (lf 101716705222821) (lf 1794243) (lf 16040714415) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 6241820755) (lf 1153056760510791870)) (node (lf 1237015) (lf 139100906021045) (lf 6376087639) (lf 3211601)) (node (lf 88255274414894044026257412) (lf 12027736546106405347334) (lf 128108608659625) (lf 15033720928)) (node (lf 1053944579064430754) (lf 1695823) (lf 9445818464106941382832) (lf 131955623329876))) (node (node (lf 110512261111941) (lf 103366442524836) (lf 119311441748167) (lf 3178761)) (node (lf 118209782145159) (lf 516143) (lf 123710025179297) (lf 3211631)) (node (lf 56628003282983) (lf 44535120453701) (lf 1941613) (lf 117659019165736)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 1859795) (lf 16913301604)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 123709085573265) (lf 16577781943)) (node (lf 6493974569610265067656) (lf 101717107974313) (lf 1794139) (lf 3195179)) (node (lf 103364831715468) (lf 55530236715013) (lf 130307497681061) (lf 10940022812)) (node (lf 1384489) (lf 8560262138234951729288) (lf 62129856897071) (lf 117659958689846))) (node (node (lf 4764803079) (lf 132503030833321) (lf 5704933395) (lf 17249034479)) (node (lf 434195) (lf 16845889723) (lf 53332555702301) (lf 3162439)) (node (lf 811043) (lf 7822338331541218279556) (lf 531485236082032678) (lf 12080930868)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 62129856946225) (lf 117661166649416))) (node (node (lf 4899020807) (lf 12550824083) (lf 118761551708356) (lf 17248952545)) (node (lf 188423) (lf 139100905971869) (lf 123710025162959) (lf 3244381)) (node (lf 99517145063557) (lf 113812943986823) (lf 132506789388489) (lf 15436374118)) (node (lf 3288702989) (lf 5436465167) (lf 974899) (lf 126458199326806))) (node (node (lf 900812294115631238) (lf 531458844581576742) (lf 122609976631447) (lf 3162383)) (node (lf 180232) (lf 4228358193) (lf 1153045214564909216) (lf 3252619)) (node (lf 56628540203047) (lf 43985364631620) (lf 1639370194458083372) (lf 15771959336)) (node (lf 3288719399) (lf 62128917192783) (lf 958565) (lf 16108052592))))) (node (node (node (node (lf 1161947396767268868) (lf 7449600047) (lf 62128917192777) (lf 2023543)) (node (lf 112710479126669) (lf 105015777091735) (lf 9076798002144061571222) (lf 3178789)) (node (lf 102265051635858) (lf 507952) (lf 6913040483) (lf 9663963152)) (node (lf 100617059377319) (lf 119310502125765) (lf 139104396091565) (lf 109963242962996))) (node (node (lf 4630814725) (lf 3288703017) (lf 123709085556881) (lf 16980598971)) (node (lf 1204243) (lf 4228358203) (lf 8255168603) (lf 3309875)) (node (lf 51681207468054) (lf 11953940565911115702276) (lf 1062977070778040516) (lf 109961632350236)) (node (lf 22542538801160) (lf 181425459019852) (lf 132507192058031) (lf 131953610063926))) (node (node (lf 11208302727) (lf 3691421747) (lf 14295916691) (lf 16846282975)) (node (lf 696349) (lf 4094124085) (lf 12839366271999003951132) (lf 3162443)) (node (lf 1351717) (lf 56630151028807) (lf 9076870068535266394310) (lf 13422362659)) (node (lf 483375) (lf 3984911095072614285324) (lf 62129789599792) (lf 131954818023496))) (node (node (lf 4899086345) (lf 4094074917) (lf 1761367) (lf 3195139)) (node (lf 5838921751) (lf 1135011022429847708) (lf 1008928926708973774) (lf 3178861)) (node (lf 125905692565637) (lf 118211393151111) (lf 1049465172316979368) (lf 2064419)) (node (lf 11879686309) (lf 14966989007) (lf 2056439) (lf 126458870415456)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 101553310987325458780586000) (lf 7986798679)) (node (lf 113809185431687) (lf 105015642742935) (lf 123709622509781) (lf 3326245)) (node (lf 6241624093) (lf 1728707) (lf 1876069) (lf 109960827043856)) (node (lf 127005875314855) (lf 128106595147913) (lf 130307497500845) (lf 125356405981236))) (node (node (lf 13221601413) (lf 7583703081) (lf 132505178546321) (lf 139105067180221)) (node (lf 10403111059) (lf 4228341811) (lf 14698569883) (lf 3326269)) (node (lf 10805805200) (lf 125908377215173) (lf 1062977070777794724) (lf 125354795368476)) (node (lf 128104447402149) (lf 1695939) (lf 16040911055) (lf 14362894422))) (node (node (lf 11208417415) (lf 3691405331) (lf 8043744303020015894674) (lf 1153058960071049406)) (node (lf 5704687645) (lf 4094009373) (lf 53332690001999) (lf 3293515)) (node (lf 55528894341157) (lf 56630687948871) (lf 9076870067985174806694) (lf 14362001443)) (node (lf 1433763) (lf 13758931085) (lf 9445818464107210014896) (lf 125358553464916))) (node (node (lf 110512261111943) (lf 103366442524850) (lf 531476438915366934) (lf 3293443)) (node (lf 5838921751) (lf 516155) (lf 6510329936) (lf 3309933)) (node (lf 8412526040113556504708) (lf 8486466154191170060422) (lf 1958123) (lf 13087604776)) (node (lf 11611185293) (lf 13893165199) (lf 2056419) (lf 126459138850916)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 132505178595529) (lf 2023639)) (node (lf 360314359609671688) (lf 9076626847213796245654) (lf 119311374647496) (lf 3309863)) (node (lf 87971467575436) (lf 55530505183301) (lf 522473088689405988) (lf 125353990062096)) (node (lf 127005875298439) (lf 8560262142083443769540) (lf 9298226494919463764140) (lf 13087719478))) (node (node (lf 1006706695) (lf 132503030849705) (lf 1728595) (lf 140754468946108)) (node (lf 14161240211) (lf 12685107355) (lf 53332555816989) (lf 3227973)) (node (lf 303139) (lf 117111747289221) (lf 531485236082262086) (lf 11274616867)) (node (lf 128105521160357) (lf 1053962173398220994) (lf 8855513644349823500462) (lf 16107724912))) (node (node (lf 1122313) (lf 12148170899) (lf 5704933445) (lf 1126035162746568894)) (node (lf 188435) (lf 139100906021021) (lf 6376054863) (lf 3244369)) (node (lf 99517413531813) (lf 12027736550504854511622) (lf 132506789404873) (lf 15301640227)) (node (lf 1417261) (lf 5436465223) (lf 9445818463007429755056) (lf 16913170516))) (node (node (lf 110512261177481) (lf 1499191) (lf 119311441748119) (lf 3211529)) (node (lf 100065692762246) (lf 12819325111) (lf 123709622460577) (lf 3244399)) (node (lf 30239321546759) (lf 40136939708425) (lf 62129722662989) (lf 123156577386536)) (node (lf 15906218125) (lf 1712209) (lf 1859763) (lf 15772467302)))) (node (node (node (lf 73733) (lf 1450033) (lf 123709085556937) (lf 16577650871)) (node (lf 7674566190327676371080) (lf 12416630964) (lf 6376104027) (lf 3244331)) (node (lf 4228046863) (lf 55531042086981) (lf 130307766132933) (lf 92369446043676)) (node (lf 26940786663461) (lf 8560262142083443769480) (lf 1648379043718479918) (lf 123157516910646))) (node (node (lf 2617434119) (lf 132503030833297) (lf 6107619411) (lf 17249001711)) (node (lf 696339) (lf 12550824091) (lf 51132995575837) (lf 3211591)) (node (lf 1351843) (lf 8412634141899923931268) (lf 131407277777095) (lf 12214255651)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 62129856716849) (lf 123158724870216))) (node (node (lf 40134925950983) (lf 6863008549520194945170) (lf 14497259730) (lf 141304224686305)) (node (lf 450583) (lf 139100905906333) (lf 15101321431) (lf 3277149)) (node (lf 125906229469349) (lf 127008023060679) (lf 132506789388457) (lf 1925155)) (node (lf 7315267629) (lf 6375989319) (lf 811091) (lf 15772336214))) (node (node (lf 900812294115631236) (lf 531458844581576726) (lf 118211661586583) (lf 3244303)) (node (lf 1269787) (lf 4161241136) (lf 1153045214564843680) (lf 3187075)) (node (lf 56628540137479) (lf 40136872591368) (lf 139104396091621) (lf 131952670539816)) (node (lf 4228259887) (lf 53331750395977) (lf 958549) (lf 2064619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa401c2f30605 0x17b414c48058692 0x11f427342918522 0xa662fc84ab0536) (w 0x12ae0b182d904e9 0x11ba403c2530529 0x156c1cd48098872 0x11cc2ed846c9017)) (q (w 0x120a239c4d108db 0x46a406c61709ca 0x184003480f879e 0x17dc2a4481180b6) (w 0x55c2c948138bda 0x17e41e6827302be 0x194c30c82fa902b 0x17c432648178c9a))) (q (q (w 0x111422f48198bd6 0x47415b810a9037 0x178c237481d822e 0x17c422f481f8bba) (w 0x91c13f48218c66 0x18ca412c0ef1047 0x185c24348278c46 0x184c07784709053)) (q (w 0x122a416c4391057 0xd64242c4850bd6 0xcc4230448b89ba 0x11ce0708472905f) (w 0x1e4c3ca857f0f1d 0x20ce28385369063 0x1bb241ac57f104d 0x188c31b46ed8df2)))) (q (q (q (w 0x188c16d8636906f 0xd7c2a548398cb6 0x20f61af84889077 0x18d241fc32908b9) (w 0x196c41b48418c46 0x21160ab81d49087 0xc1a423c32908c9 0x15d431c484985d6)) (q (w 0x1a8c37186ce9097 0x752426c1c9074e 0xa5a427c56f0b56 0x95c1374851831a) (w 0x21561b0801a90a7 0x1a9242bc2c50c6d 0x117a352c1c90ce6 0x186414a48598886))) (q (q (w 0x21762f0851690b7 0x75242fc2dd0c6d 0x218617b82f90b0e 0x752431c4c909dd) (w 0x161431d486583ce 0x21a6311885e90cf 0x1532435c25b0035 0x9ba436c18f0c3a)) (q (w 0xbdc0ea486f85ba 0x9cc2fc846290e3 0x2156186885490e7 0x6fa43ac5070a2d) (w 0x18ea43bc13f0282 0x17e414b48798aea 0x1894259487b8bd6 0x1a8e35181c890fb))))) (q (q (q (q (w 0x21fe2ad81910381 0x18741b1886b052d 0x40c259486b831e 0x187c14b4103889a) (w 0x21be129886e9103 0x14aa441c2330611 0x18b42fd4885865e 0x221e311864c8c5b)) (q (w 0x1a7c444c6fd0cd1 0x7c42ca488b800e 0x70a446c5270a56 0x223e2ca81eb03e2) (w 0x224616a82db03a9 0xe9c00388890d95 0x211642282709113 0x1b2a449c24704d1))) (q (q (w 0x162c29348958dfa 0x97431385fa912f 0x226e123827c9133 0x227616b82df03a9) (w 0x19c244fc14b0a2d 0x95c05c46718ce6 0x116c2ef85128ce7 0x228e12c85fa9143)) (q (w 0x752452c14b0349 0x18942fd48a784b2 0x22ae20384f09153 0x22b62ea81eb0b99) (w 0xc1a412c6131049 0x22b42cb48af845e 0x18ac0ea45978b9a 0x22ce07080fc9163)))) (q (q (q (w 0x3f245ac21f0611 0x103427748b781aa 0x22ee18c845a9173 0x13c245ec0c70e41) (w 0x19a400348bf87ee 0x19407e48c18cd6 0x2316224862c9187 0x1e3a463c06906fd)) (q (w 0x1742464c7870632 0x229c14a48cb87ee 0x9b2466c141032a 0x62c0ea48cf84a6) (w 0x1a4203838091a3 0x222e44581c891a7 0x14aa46ac165119d 0x17ea46bc1470626))) (q (q (w 0x72212ec62b04ba 0x1b2c1d3469f8d3e 0xb6416981d48d97 0x17cc15c884491b3) (w 0x31c39948458ae6 0x23760f6826e91b7 0x97a45ec0cd1179 0x2140fc425f816a)) (q (w 0x1a4033870891bf 0x19ac334881091c3 0x19ae2c685288cd3 0x198e3328663000d) (w 0x13b2332c0b30bf5 0x15cc45848118976 0x238e26484ec9163 0xa0a472c0e301f9)))))) (q (q (q (q (q (w 0x193a473c61305e6 0x177413d48e98c46 0x15c07e427b8506 0x11c42f182808507) (w 0x23ae19d852a8bbb 0x23b60fa82b905cd 0x23be034814b034d 0x23c6223825b0bf5)) (q (w 0x121a479c2f31135 0xafc2fd48f58886 0xadc17142c18582 0x66417b865685c7) (w 0x23de0a081d10c56 0xba247cc22d0611 0x14a2172c2e5039a 0x1192174c52b079a))) (q (q (w 0xf9427d48fb8626 0x23fe221846091fb 0x173a480c5e10a29 0x252481c5d50796) (w 0x1a40d442138426 0x5c00980f8920b 0x24262ef8536920f 0x31c391490b88e2)) (q (w 0x243e2058380921b 0x2446005800901f1 0xb9a489c5b103a9 0x123c47f49158566) (w 0x112426c848291ff 0x3cc2258488922f 0x19438749198c3e 0x141c29c491b80d2)))) (q (q (q (w 0x1ad638086b4923b 0x14c14b491f8daa 0x177c29d492180a2 0x249628585489247) (w 0x21ec14a82110335 0xd0c2a749278bf2 0xdee1bd85189253 0x11c2495c40b0705)) (q (w 0xd2429d492d886e 0x11c2498c507125f 0x123c47a49239246 0x24ce189851691eb) (w 0x844147804f0331 0x24de2bf8634926b 0x219249cc34908e1 0x1242a548658416))) (q (q (w 0x19c633880069277 0x121249ec6150a91 0x186c2a5493f89be 0x21c24a0c50b0aa2) (w 0x5a4138487185f2 0x25162cc864e9287 0x193c4a3c2150525 0x252630c862305f2)) (q (w 0x94c4038211052d 0x253630e88069297 0x20a246ec8dd04e1 0x166432b494f89be) (w 0x1c624a9c2eb12a3 0x17ea4aac22f045a 0xb408e49578572 0x256e283853a92b3))))) (q (q (q (q (w 0x2242498c60f1261 0x12224a4c2531292 0x16ac458495d8686 0x1ada4afc6550ca2) (w 0x225619283a7112a 0x194e32985e70ca9 0x19563e483190fe9 0x258601681ef02d9)) (q (w 0x24d2025c04b0425 0x4fc4b042138282 0xdc61868370926b 0xdb22dbc56f0b6d) (w 0xc44286436d861a 0xdae186836a8a1b 0xd02227c30f089d 0xc2c19e43418616))) (q (q (w 0xcfe185833e867b 0x662245c4930915 0x5040cd41998282 0xdbe186836e8337) (w 0x16522c9c56d0b25 0x4fc0b645958ada 0x5ae09f816a82db 0x97a0b7c13f02dd)) (q (w 0x18bc476425f857e 0x219609f8864857f 0x6120c0c1390301 0x4e40c141858272) (w 0x94609d82508307 0x54a0a8c13702a1 0x4dc0aa4153826e 0x21fe037887e82ab)))) (q (q (q (w 0x227a402c60f1009 0x3bc47348ed8c0a 0xa662f5829891cf 0x223a466c61d1199) (w 0x17ac493488f8ada 0x20562b68814924f 0x24e2435c30d10d5 0x19bc00349398c1e)) (q (w 0x199e33380068cdf 0x722003c66d000d 0x1a740e4466d8d36 0x72635081c88d37) (w 0xe9a128c6a704a1 0x1b241d3469d8d8e 0x1a9e36683a68d43 0xe9a363c6cf074d))) (q (q (w 0x1b9428443a78da2 0x1b2638186208a13 0x19f2310c7050c41 0x1bfc348467d8dfe) (w 0x1af637f86bc8d23 0x19b2366c6ff0de5 0x1bfc34e466d8dfe 0x1a0638086808d3b)) (q (w 0x1ba2344c7010d11 0x1c0433346cf8e02 0x1a6e380869a8ccf 0x1a2a350c7010d41) (w 0x1bf434a468b8dfa 0x1ade37e86b68d2b 0x1a360c6fd0d81 0x1be40e440078df2))))))) (q (q (q (q (q (q (w 0x1a9e37c86a68393 0x1ae2342c6e30d09 0x1b8c36146b98dc6 0x1b4637186d88d87) (w 0x19ba36cc6e30dc1 0x1b8c363466f8dc6 0x1a3e358868e8d8f 0x19e234cc6b10d31)) (q (w 0x1ac435746798d62 0xebe1d7801a8d5f 0x6a187c30f0035 0x1d0c00d430b8616) (w 0xc36186801a8d63 0x6a188c3110035 0xed400d43ab8756 0x1b863b7801a876b))) (q (q (w 0x6a371c7b30035 0x1eb400d46e58f56 0x1bce3dc801a8dd3 0x6a37cc7b70035) (w 0x1e5c00d46fd8f5e 0x1c063da801a8dff 0x6a381c7b10035 0x1c9400d47058f0a)) (q (w 0x6600c83b68037 0xeda392c745076d 0x541db400f801e 0xede3b08724802b) (w 0x97a286c1450a19 0x4d4358425f8286 0xc460a283108d63 0x1b82284c13d0a11)))) (q (q (q (w 0x1d6437146e18e72 0x1b963a486e48dc7 0x1bca374c74d0dd1 0x1d9437c46f38ed2) (w 0x1bf63a886fc8df3 0x1c0237fc7410dfd 0x1d5438147018eba 0x1c1639e87048e07)) (q (w 0xa4200dc71d0035 0x3c1874725919a 0x20642d48743802a 0xbcc4124745888e) (w 0x1dbe0a585188ec3 0x1e160a5885d04d1 0x16143a284e10e85 0x208422384450ada))) (q (q (w 0xcc4187474388be 0x1d1622f8465088e 0xc223c2c6050f09 0x3bc13f4797859a) (w 0x18742a547ab85e6 0x18da3d7c18f0f5b 0x1ece2c987b183ea 0x117c23283cd0be2)) (q (w 0x79c0b747b59042 0x6442ad887f037e 0x2374173826e82df 0x216a173c5f30c56) (w 0x17f43e7462b90e2 0xf0c42647b78bfe 0x1ee628a851703be 0x21763c383490f21))))) (q (q (q (q (w 0x221c328821905f5 0xd2c460487f8c46 0x2336237846d0882 0x9c24b0c233060d) (w 0x2596129896382ba 0x1fd23d9c7b30c65 0x106c27c49678bfa 0xbcc3cc496989c2)) (q (w 0x17f4300878e92d7 0x11741e687b292db 0x21924b7c8270c46 0x7040df829305ee) (w 0x18642d185591026 0x15644094865831e 0x63c2a449718b46 0x1940d549738b46))) (q (q (w 0x181413442318462 0xc4c23149758296 0x25e6162830892ef 0x25ee21e843b1111) (w 0x13c24bec4070705 0x51c28b497f8806 0x180c22d85df04ea 0x5d40bd888a9303)) (q (w 0x261631186509307 0xa4c0a381710349 0x1e6a4c3c253119e 0x185c162898705e6) (w 0x8bc183830905d6 0x262606c88c0930f 0x262e1fe8403074d 0x24724c6c5770b85)))) (q (q (q (w 0x212c2e4498f82f2 0x264e26684ec9323 0x262c35482d1096e 0x265615386a50cda) (w 0x195c14d847d0bf5 0x14542cc81710a0a 0x15e40a485c5034a 0xbd44ca49978c3e)) (q (w 0xc2417589971333 0x188c11783071322 0x67413082a104a6 0x261c3db874b0f9e) (w 0x9e40d449878f96 0x1324326499781fa 0x934445499b8b32 0x267e1178308933b))) (q (q (w 0x6924c3c987058a 0x15f24d0c139026e 0x9fa4d1c6c70dde 0x269e06c89a5849e) (w 0x32c05f80dd0ce1 0x2fc33849a981fa 0x26ae4d4806100b6 0x262c4c9c4b51325)) (q (w 0x26be25a845a935b 0x26b24d8c6171309 0x178c13f49ab9356 0x26ce0a38272935b) (w 0x268431189ab1321 0x15e42e24987930e 0x189c31b49b58b32 0xb440e486ac936f)))))) (q (q (q (q (q (w 0x25fe25c897e9373 0x117a4ddc0070d05 0x37c07e49bd8922 0x14540a68322937f) (w 0xc1a4e0c5fd0a26 0xb3c18449c385e6 0x271e018833e938b 0x17cc24883cd04e6)) (q (w 0x18dc31d845f08c6 0x19a434f49c98886 0xc1c17682f1132e 0x2ec4d08309059e) (w 0x268413089988cd3 0x7944dc49999322 0x27361e689c69397 0x26641e681d70b25))) (q (q (w 0xc1c184863908c6 0x261c31184430b72 0x81c42585c49333 0x3e41b1854e939f) (w 0x5c447887dd0536 0x6942cc85050a0e 0x7940f085c50a2a 0x101c3de89cf132a)) (q (w 0xbac31186191322 0x1e7412983070612 0x26643ed85fd1386 0x261e4c382611342) (w 0x261a4cac0bb0cdd 0xc641c1498792f2 0x5dc4ce499980d2 0x269c13d827f0196)))) (q (q (q (w 0x16c06e80fc939f 0x4f428a875693a3 0x134c1d349d3826e 0x37c0d180fc93ab) (w 0x2766063872a93af 0x26224c3c22f130d 0x1a407e498981c6 0x101c4bb838293b7)) (q (w 0x26f43e049dd80d2 0x2786248885893bf 0x1cd24f1c1a101f9 0x134c27749e5818e) (w 0x13ba4f4c98b13cf 0x262c1d385c707c6 0x13c44d089aa93d7 0x145428381849357))) (q (q (w 0x7142bc8149034a 0x1abc4d482d100b6 0x26ac25a89eb0d32 0x2684063897f04c2) (w 0xc2418382a705e6 0x8bc3eb89670fea 0x182441946af930e 0x27744f087c89353)) (q (w 0x1abe35789870886 0x6ac28c80610645 0x277617a83069357 0x1f8a4f5c6170cad) (w 0x198a357c9870d5e 0x3f40d38139007e 0x19406580bf0a22 0x1b4421d841108b6))))) (q (q (q (q (w 0x15ec37386ef0d3a 0x13c427683bf07b2 0x1b4c4c9869c8da3 0x37444446d38822) (w 0x27b635086d4930f 0x9d413982530541 0x3f401f81a693df 0x27b420849f180b6)) (q (w 0x1b4e11686d293db 0x27ce34e86e70af5 0x22ea4fac1df077e 0x77c4fa86d10876) (w 0x1b4627884ed07b2 0x13b41ec831f0da5 0x1b44450831909e2 0x69a368c6af0bfa))) (q (q (w 0x77c4f946d380c2 0x27de012851893eb 0x14642f0819f04f9 0xd7c24149f98a26) (w 0x77c2bd49fb8c36 0xf6426689ec8af7 0x19c435d49fd86e6 0x121a4ffc0250646)) (q (w 0x221a500c4430922 0x186c2d18a038cb2 0xc0a502c7a70f46 0x94c13982c50242) (w 0x51c0d18a0501fa 0xefc28985190a0e 0x13242fe89fd0776 0x3f40d0828093fb)))) (q (q (q (w 0x27de0a689f6940b 0x281406c80e30cce 0x15ec4e989c10bc2 0x104436a86b50d9e) (w 0x28124e0c60d0bfa 0x144c2f08a0781be 0x18344e083bb077e 0xdcc1ec85fd13fa)) (q (w 0x13c436886af045a 0x1a44df49fd89da 0x17ec2d1850c937f 0x185c32c888704a6) (w 0x1f143cc84430c46 0x27ca504c7c70f76 0x26c2505c1df099a 0xc744444a0d8cb2))) (q (q (w 0xb144f781470a32 0x283e09080dd0606 0x5042b782151121 0x274c2668a0e9423) (w 0xffc07e80a91416 0x1abc0ce8a0900d2 0x28261ec84c90bfa 0xefc32882eb13f1)) (q (w 0x196431186170776 0x18342fe87c71382 0x27f41168a09137e 0xf6426486d10d5e) (w 0x14ea4fcc4f109da 0x1fec0d089fd8bc2 0xd0c1af80fd140a 0x1244500848301aa)))))))) (q (q (q (q (q (q (q (w 0x26fc3e44a098886 0x1bca504c60d1412 0x20bc505c0f501e6 0x283e22184911402) (w 0x231c18e84cd130d 0x2a406a848d0686 0x1f2403483ff01fa 0x1d9c1ec87a9141e)) (q (w 0x282426486170886 0x13244fc87d70c2e 0x1b4636884f109da 0x27e60ff81fd04f5) (w 0x1042504c14d034d 0x26ec069491f923e 0x283e020853a9377 0x284e10081fd1239))) (q (q (w 0x17f450ac5070a29 0x28661f18536942f 0x2a43384a1b87be 0x28760d1814d01fa) (w 0xc8a507c03f141d 0xefc2bd4a1f8776 0x288e2d185d49443 0x69a512c5070a25)) (q (w 0x28743694a2780d2 0x1b4e37386f10cc6 0x146250ec9d11439 0x1312514c3c1078a) (w 0x1b7c515c0bf0176 0x28b636586a71182 0x28be13985f30c6d 0x1bc24fac3c513e9)))) (q (q (q (w 0x34a518c57b0d4a 0x26ea069c4b5096e 0x2a425c84bd01ba 0x27d44fb89869467) (w 0x27fa4c3c0a9093e 0x127c51649f788b2 0x28de1e28512946b 0x2ec35b86dd0989)) (q (w 0x1ade22c89f70646 0x151a4c3c98701f9 0x168c2ab89f786be 0x18242838a0e9473) (w 0x1abc26989869477 0x261e0d186d10bfa 0x1b5434080d30d41 0x110c23146818822))) (q (q (w 0x1a0c06983a6947b 0x9844e88a1d000e 0x68c07e80a9029a 0xc0c1558128800f) (w 0x2744460869f05de 0x13bc00383dd01a7 0x89c11086d1130e 0x68c07e80a9029a)) (q (w 0x68c0a680fd1466 0x28d2003c6d104c2 0x15ec28c46839452 0x1b5435a86cf0646) (w 0x13bc3408411017e 0x17f451489f10d06 0x1a0607e806100d2 0x1bbc36986d91455))))) (q (q (q (q (w 0xe9435b85190af6 0x1a403081a10d02 0x17f451489f101fa 0x287c25a86a08d03) (w 0x1ad4367857b0a32 0x1ade51484110daa 0x1a4c2bd8a170309 0x2a433886670de2)) (q (w 0x1adc27746cf834e 0x18244ad46838d06 0x1b4e16283028d6f 0x35c06946d585d6) (w 0x1a0c26984ef07ba 0x27c411386cf00d2 0x88434085fd1452 0x612341c261045a))) (q (q (w 0x15ec28386e70d22 0x940d385190a2e 0x27c4514868300c2 0x1b442fe86af000e) (w 0x11644dd40078442 0x1a8c17683030592 0x19bc378857b0a32 0x28a411382210ce2)) (q (w 0x13bc46389c08d07 0x13141d2849f06ae 0x1b9c37786bd0db2 0x14640bc80c30af6) (w 0x1840658025034e 0x28a434080d90d06 0x98400389d713e2 0x8b436885fd0d5e)))) (q (q (q (w 0x188c2ba8632800f 0x1d9c3b189d30cb2 0x1e2fe86af000e 0x26ea1d2c0690701) (w 0xf7427746818152 0xe9c26980d307bb 0xc418546838ce2 0x1af606b86828d23)) (q (w 0xe0a367c2ef0605 0x19644e446d18812 0x30c34146d985ba 0x277a341c7570152) (w 0x1bbe22180fd00d2 0xe0434383f90d39 0x1044f887c102aa 0x1a0c4f0800100b6))) (q (q (w 0x1cbc25b84bd0dde 0x98411082270db2 0x1a0e4d989f08003 0x1af606587570d79) (w 0x28404484d301a5 0x1f04139842f126a 0x15c0348a2d017e 0x32c34186bd01fa)) (q (w 0x8b411082270e2e 0x12e43ab821f033a 0x12ec39782dd096a 0x2263d082530fea) (w 0x5e428484550bc9 0x934181827d055a 0x89c11086a305da 0x115602d88e481a7)))))) (q (q (q (q (q (w 0x1154337860d01a5 0x1f3c04480cb017e 0x1fd43ab80010f6e 0x635780070fe6) (w 0xffc1bf8025064d 0x12343e0834300d2 0x2263e784431402 0x1a43e08491105d)) (q (w 0x3d407980fd0dc6 0x19c2069c44301aa 0x94054815513e2 0x1a41bf868f01fa) (w 0x2243e083430d76 0x187c0698a01091a 0x1f3c221875704c2 0x5e401181a681a7))) (q (q (w 0x19bc30d80610fde 0x1d5c06a80d90112 0x184337408988aa 0x22450280fd049e) (w 0x1d5c35286a30d76 0x934503408988aa 0x34c3d0860d0112 0x27c2044c2270442)) (q (w 0x1a7c337868b02aa 0x218431a40d38d46 0x188c32c82c51362 0x1fc43ac81210606) (w 0x4863d087f50992 0xd7c1cd80310681 0x177c29d87ef0aae 0xb7422d82730bb6)))) (q (q (q (w 0xd4c3fa83b90776 0x1cbc36b86c50822 0x31c3e088c10ce2 0x1a402d81a1017e) (w 0x94c09080fd00ae 0x8b43f987570f42 0x32c22883d907ee 0xbb406f89ce8243)) (q (w 0x48430680bf01a6 0x132404485ff0196 0x88411384ed09e2 0x1b8a044c75704c2) (w 0x34e0078019002a 0x1c35780010111 0x61434c86ba8003 0x1840d540079356))) (q (q (w 0x2ec1684061829a 0x19b435186a90cde 0x285c03480068113 0x7940d281ab1452) (w 0x17f44e880890292 0xc2418382a71342 0x124441e400780c2 0x182448e40898886)) (q (w 0x9844ee80068243 0x1462003c30705e6 0x26e40a481e508b2 0x12ec15389a10bfa) (w 0xc2418382f504c2 0x1a02003c001000e 0x26840d480fd007e 0x176e1988a3c8a13))))) (q (q (q (q (w 0x18d64f781470355 0x1a0e30b85a30a99 0x18d2348c13f0d21 0x2040884635833a) (w 0x19c41d3867b0952 0xffc1fc84091182 0x13b401f80a90292 0x1840d581a909e2)) (q (w 0x1462040c06901fa 0x13343654111828e 0x2fc46086d68953 0x104602d80650822) (w 0x19ee1dd83bf1141 0x32c20889790c69 0x13c427683d90cf6 0x10462fe86af1342))) (q (q (w 0x6a422d803f12f5 0xe0c33d83f901fa 0x6ac09b80cb0bfa 0x247a34cc0690632) (w 0x272a354ca1f0776 0x26840d285190406 0x19a40c246bd854e 0x80c34f85070d2a)) (q (w 0xc1c4d081a50a2e 0x51c28c86bd03ca 0x18d403286a913de 0xc2418382ef058a) (w 0x1842fe819d04c2 0x435789d107b2 0x19a600384ed09e2 0x18d428482c50101)))) (q (q (q (w 0x1c130866900d2 0x20600080611342 0x1042284c5a9110d 0x161c42044118d32) (w 0x1042334c2db0c6b 0x1e04080070002 0x1fd4040c659106d 0xc32208c309058a)) (q (w 0x10443f946998032 0x600380010d5e 0x264c4e880bf1111 0x161c0fc40078196) (w 0x84c2464411810a 0x15d42eb46a98cae 0x5c450486668d7b 0x168c1ab854f0d7e))) (q (q (w 0xc2236cc3430a62 0x19c416286f10af6 0x145c0a3814d13de 0x1b643ee85070a26) (w 0xe0c02083d707fe 0xc4c2f585f506fe 0x1f840ce846508be 0x10605485fd0e9e)) (q (w 0x26641fc83ff000d 0x1c02087ca800f 0x1ef424c806901fa 0x1f6c3a786af09d2) (w 0xbac47440078002 0x224416285ab0606 0x1f7c3f180810cb2 0x81c18340418ea2))))))) (q (q (q (q (q (q (w 0x1b0437b859f0442 0x263c35b83e106a6 0x1f743ce845502f2 0x10430386150c32) (w 0x1a8a020c3730fc2 0x27ba303c221044e 0x1b8e0a386d985ba 0x1bbe2d381950a91)) (q (w 0x43ed86af0081 0x18344c74001800e 0x10632c8668800f 0x6400780150df9) (w 0x25405046af8fbe 0x12342fa8546905f 0x20f62ab835f0b46 0x84c430c5ef0cad))) (q (q (w 0x168c341883d0a8e 0x1222341c35f0c36 0x20f630f836101ea 0x196433488710ca1) (w 0x110c24648898c46 0xc7618e837e9143 0x14ea341c5570d05 0x1844283898f07c2)) (q (w 0x168c481491f82f2 0x110c4fd49358aae 0x32c460495b8922 0x1a424c3c9d1017e) (w 0x3c19f498f802a 0x26be21d89ae9357 0x9b2204c40909dd 0x9c24e0c143027e)))) (q (q (q (w 0xd0c24649c98be6 0x17d42a549cb81aa 0xd8434c49cf891a 0x5437c469986b2) (w 0xeda4e8c7fd0032 0xc4418681431152 0x151c10a819893af 0x15c428649df8a96)) (q (w 0xe7c01583968a1b 0x27ee10c85b693e3 0x1212502c9b1110e 0xc3a503c36101ea) (w 0x16a42cb4a098896 0x28762c288268b2f 0x1b4250fc8d904dd 0xf7c27746d180ce))) (q (q (w 0x3f2514c3f906fa 0x88c4ee4a2b80ba 0x28ce16282728447 0xbcc51ac9f9060d) (w 0x4e409d8280947f 0xc1a521c0df1483 0xd1c50c4a459426 0x8c34581509433)) (q (w 0x37c179827e948f 0x292e1e6833e9493 0xd5a526c3f913cd 0x293e1c1837d00ba) (w 0xd4a50dca1b09dd 0x5f413e4a518086 0xa02529c61105e2 0x19bc4c48a5582fe))))) (q (q (q (q (w 0x14da52bc6a30d3e 0x286c52cc3db07ae 0x296e10f81c09437 0xa4a52ec6f50b3d) (w 0x291252fc18705f2 0x8a41844a4585ea 0x298e0c3829294c3 0x542532c4e30905)) (q (w 0x185c51c4a6783c6 0x25ce2ac89729473 0x29a606f82f304f5 0xdaa52bc61114ad) (w 0x120602883eb0902 0x13b2535c0af0215 0x2cc2274a6d89a2 0x29c6197816c94df))) (q (q (w 0x23a21b8c3eb06e1 0x197c3194a738c32 0x29de2bf863294eb 0x24ea53cc31906fd) (w 0x15140cd493b808e 0x13ba53dc053042a 0x10342e44a7d880e 0x166c1a3853694ff)) (q (w 0x29c61988a709503 0xc92541c60b08dd 0x18e2192c6630d66 0x11142314a858b1a) (w 0x2a262648650950f 0x2a2e2c181650a51 0x13ba546ca7d0efd 0x180c45d4a8f89a2)))) (q (q (q (w 0x2a4628585289177 0x251a549c43708dd 0x110c24449478432 0x29c65388464952b) (w 0x171254bc3f70ba5 0x78c4f94a99843e 0x36c072867093e7 0x2a6e36583a7119a)) (q (w 0x194c32889471161 0xcbc22e4a9d90e2 0x29c2550c495153f 0x123c42c4a71892a) (w 0x24ae033892a9547 0x243a552ca7104e1 0xb6446a490f80ce 0x2a9e26584ec91ab))) (q (q (w 0x9fc4d3817d1339 0x183413f499d84f6 0x95c3484aa9848e 0x2aae231827504de) (w 0x13e2556c5ab0ca5 0x1192557c42b0926 0x10c427f4ab18662 0x151a55ac65f1567)) (q (w 0x18542d78ab786b6 0x18542d1864c9573 0x23f626e88fc9577 0x122255ec61b13ed) (w 0x7c40b54abf8c36 0x2b0e29284629583 0x2212562c2471491 0x16143194ac78a16)))))) (q (q (q (q (q (w 0x121c1f584889593 0x2b3611683069597 0x2b3e2418051090d 0x14aa568c3cd0b25) (w 0x13c2444ad3867a 0x2b5e03380fc95ab 0x3f256cc32f0a4d 0x124441f4adb81ce)) (q (w 0x123256ec443107f 0x107c27d436786ce 0x2b86162880295bf 0x11923d5c60d0f55) (w 0x137c27c4ae3865e 0x2b9e223845e95cb 0x1652574c20b0ba5 0x142c2954aeb83ee))) (q (q (w 0x2bbe26c887c95db 0x2bc626d86290965 0x2bce30d835f0a99 0x2b3a57ac1f50b29) (w 0x8bc2e34af78892 0x188c16e893695f3 0x2bf62d685ce95f7 0x175257fc19d0acd)) (q (w 0xdb42414b018b52 0x2c1617583029607 0x149a583c449090d 0x2b062fa852b1582) (w 0x1722584c18f037d 0x187c14d4b0b8aea 0x15fc32c8632961b 0x8142cf4b0f8c46)))) (q (q (q (w 0x2c4e32d88269623 0x11aa58ac18f052d 0x94c1384b178c16 0x142627085089633) (w 0x5aa58dc6950309 0xa741374b1d83de 0xa740af8b18963f 0x2c8e16e82729643)) (q (w 0x2c962ad8075037d 0x19741d4841b0b2d 0x2c9e40f82808b2f 0x5400780190dd1) (w 0xda45044b298fa6 0x282630d8485090e 0x11c2595c61d0525 0x18542a34b2d8872))) (q (q (w 0xf1424f83a6965f 0x22630d80889663 0x1532451c61d1145 0x2cce2d1854d8c2a) (w 0x60259ac03102d5 0x2cde29b853b040a 0x19ca59cc50b0f5d 0x11245774673888e)) (q (w 0x105420f801495df 0x29ce4388a729677 0x39c309881f04fd 0x7d415981d4967b) (w 0x274259fc6370c66 0x29924e8c7fd001e 0x11ba532c6170892 0x10e43058b4181c2))))) (q (q (q (q (w 0x2d162c7852c9687 0x16da59cc5551671 0xd525a3c21b07e6 0x14343324b4987ae) (w 0x2d2e03488b28ccb 0x4f409c860f125d 0x2d3621b85e4925f 0x2d3e09b8139144d)) (q (w 0xa4a428c0f510a1 0x9c446e81af10e2 0x1864129875f026a 0x8bc4d041af853a) (w 0x1664305853896a3 0x19a453980010eb6 0x1d8c32c855d0aae 0x2d3c4d08747045e))) (q (q (w 0x4f43af81350272 0x2d4e0d787370ece 0x14e4334859914e5 0x155c32f875b0c12) (w 0x2d3c11787470ec6 0x1d7c09a81391342 0x2d4c3a98767027a 0x2d4c0d7873696a7)) (q (w 0x63c33280f8835f 0xbac42d8293009e 0x4d416288450606 0x119c590829d04a6) (w 0xa74129826f0c32 0xa74129861914be 0x1ac40ae81ba8ccb 0x252c14980f30416)))) (q (q (q (w 0xa7442881af030e 0x1ac2422c2530c3e 0xa7442880f312c6 0x19943a782530c3e) (w 0x258e14e89649297 0x2e415d88dd03a9 0x201c4b186b10896 0x187c42888451296)) (q (w 0x1d7c09a86650e9e 0x11ba332c29d04a6 0x65449246b18992 0x21462bf8766908b) (w 0x15d450b89258eae 0x1d8c383842f0ba2 0x87c117822d0b32 0x4dc09c89a10a72))) (q (q (w 0x17424a5c60b027a 0x1d8c3ad842f0b46 0x87c0d7822f1296 0x1c1c5a787471342) (w 0x4dc09c81a700ca 0x274a4a5c6650e6e 0x17f4492485190a2 0x15d4117876310a2)) (q (w 0x1cdc4d0894b10a3 0x142c51c49258cca 0x1cdc42889a09297 0x182429c48518cca) (w 0x17442cc894b0eb6 0x4e41178763085e 0x1cdc0d7821f027a 0x124c1d049658cca))))))))) (q (q (q (q (q (q (q (q (w 0x145c3a98313085a 0x25943ab80010bfa 0x1c1c492874f10a2 0x15c5a780650e8e) (w 0x4dc09c89a1034e 0x199439b81af027a 0x1cfc3068a42835f 0x59433541af835e)) (q (w 0x1d5e0738a408ccb 0x21462218491153d 0x24962d1861511d1 0x15d44b2c2c50c71) (w 0x8cc20685c90612 0x27de28589f69343 0x1232520c009067d 0xdaa521c6570be2))) (q (q (w 0x118a52fc54907da 0x297c3d74b53865e 0x6441b1854a96ab 0x6bc066873a96af) (w 0x21e6162887896b3 0x2d6e1e881f70b25 0x140a5aec2c504d1 0xef42624b5f87ce)) (q (w 0x211630e884496c3 0x4dc09d8b5d1085 0x6bc39d86010ece 0x1cec30089d296c7) (w 0xd0c23949d3835e 0x13ba5b3cb3916cb 0x2dae2648b6987ee 0x158403b86570736)))) (q (q (q (w 0x1d1c2cc8343065e 0x1d6c49785390a76 0x21c44d0870716ce 0x1cfc30c89d30b1a) (w 0x1d8c5a887570e6e 0x18e42ba86370cb2 0x2d8c3a98269058a 0x4d409d81390c46)) (q (w 0x1d2c09e81370ebe 0x1cec300876716b2 0xa0209ac60b035e 0x183444d41398c1a) (w 0x1c1e066874a827b 0x4ec3118b5d0c6d 0x6bc39d8601026e 0x1d6e2d588e88eaf))) (q (q (w 0x232a3abc7570ecd 0x19643b3475f8b32 0xa1c39f47578eae 0x123455481c30cae) (w 0x3ec28f85250b32 0x87c17e834300ae 0xe0c4e985c30992 0x15d4277899106fa)) (q (w 0x188c51e86390626 0x9a416286170ece 0x1d3c066874b0886 0x18045a78737026a) (w 0x6bc39d81370276 0x1d5c3a98763080e 0x1d3c066874b091e 0x4de0d7873b026a))))) (q (q (q (q (w 0x4dc3a384910e0d 0x6bc39d81350e9e 0x2d6442c874a826f 0x4d609b81350e9e) (w 0x2baa09bc4c914f9 0x1704510413b87a2 0x1c1e32c8924835f 0x25ca39bc65d12d1)) (q (w 0x196457d473b8c2a 0x1d1624a87448e7f 0xb9a3a3c6050edd 0xecc2cb42e78c46) (w 0x165e32e87428767 0x25ba0b7c00902dd 0x186444447438cb6 0x19ee301867a8e97))) (q (q (w 0x242a3a7c6171409 0x182c59647538c1e 0x1aa630b86a88eaf 0x2c9a3b1c6191539) (w 0x237455247678c26 0x1f4004807e8edf 0x1fe037816e80fb 0xe9a0b7c3bd0cf5)) (q (w 0x23b233dc4b50972 0x30c4ca48898a0e 0x17c456148cb826a 0xb7431b863b145e) (w 0x16b400c898e91db 0x6dc0da83910baa 0xf340b68593067e 0x118c13781d50062)))) (q (q (q (w 0x189409f81f108be 0x15cc2f885f30c4e 0xb7442f8a2f0c76 0x1e1443c87468063) (w 0x18ec5ad811c836b 0x2a4507888a836f 0x69413481ff054e 0x1844123889b0502)) (q (w 0x9a22d6c13502f2 0x91c2d681a503b6 0x16b60d3801f02f2 0x1bdc34f85790b3d) (w 0x16c0d34879826a 0x4d4192488b82f6 0x242e32d8886864b 0x175a492c65d1565))) (q (q (w 0xa02497c587047e 0xf3431d496982f2 0x110406d847092df 0x263e307834912e7) (w 0x13f427f842b092d 0xa9c154827c932b 0x141c1a4853693a7 0x34e3f880d2940b)) (q (w 0x188c510c6190bf5 0x7d459f895e945f 0x34c26d88870b56 0x142442186330b0a) (w 0x2a7631187590fe2 0x2a96215849509f1 0x11ba559c03b0301 0x132c21f8ac381b6)))))) (q (q (q (q (q (w 0xc8c359869d0cc6 0x15dc2894aeb826a 0x17662ef85d9062e 0x118c57dc38708bd) (w 0x185c224848c964f 0x3ac1278280965b 0x2d4610285a0969f 0x1d9a5acc1d902a9)) (q (w 0xcfc2314b5d81ce 0x2d9e2d8854c96c7 0x18f631f863d0bf5 0x18fe305860d0f39) (w 0x153c489c56f1225 0x2d7c27e4b6d8c2a 0x185c26f848c96bf 0x7f410285c696df))) (q (q (w 0x2c7e1298b1e96e3 0x2dce02280490909 0x14541e185791099 0x245a5bac1350a2e) (w 0x11ba48bc61b06be 0xd525bbc0e109aa 0x32c3388b798d8a 0x4d405f80fd007a)) (q (w 0x2dee07084391056 0x1076213841d001d 0x13b25bec5f508c5 0x260a5bfc4ef077a) (w 0x4d43dc4983826a 0x198e09a86628f73 0x25ea333c1350ccd 0x4d4338497b826a)))) (q (q (q (w 0x230609a88c08ce3 0x1a8a337c1350cdd 0x4d435246a3826a 0x1a7e09a869e8d4b) (w 0x1a6a336c1350cd9 0x4d40e4469b826a 0x233609a88cc8393 0x181a426c1351099)) (q (w 0x4d44dc4607826a 0x261e09a89869373 0x26ea516c1351459 0x4d434049bb826a) (w 0x27fe09a89fe8d03 0x2622518c1351461 0x4d452b4989826a 0x267609a899c94af))) (q (q (w 0x60a09ac1351535 0x1b7a54dc66f0d2e 0x2d865b08b818d4e 0x1ef43ed8ac70fb9) (w 0x27de2a989f6958f 0x6025c1c66f0d45 0x49a5c2c66f0d2e 0xa5a093c0a90156)) (q (w 0x15542a448139026 0x17425c3c50b031e 0x19d25c4c1f103ce 0x60233ac06b0cc6) (w 0x171a5c5c69f0d2a 0x543814b8d880e 0x2e3e3f48019001e 0x17362c284210b99))))) (q (q (q (q (w 0x181a5c8c671074d 0x2e4e181830905da 0x2e561fc834506f9 0x2e5e14085e10a71) (w 0x112c30f80f3090d 0x2e6e2f986329733 0x4725cec0c50e51 0x23420fbc1f703ea)) (q (w 0x59c29748d18282 0x72c0e882e082cf 0x2e8606e88c0973f 0x2e8e300814f04d1) (w 0x152a5d2c29d119d 0x2e9e30d819106d2 0x2ea626784cb0d95 0xa443158187114d))) (q (q (w 0x2eae4388656914f 0x2c525d6c3151721 0x18745c34b158c3a 0x2ebe2a88548970f) (w 0x2ec62a480530a8d 0x2ece36586c106a9 0x9f25dac1791261 0x5e40d44bb782f2)) (q (w 0x18241238bb69773 0x15c42b68ad8976f 0x2eee1a186b695b3 0x27fa5dec17916b9) (w 0x158456c4bbf817a 0x2f0630a864e95b3 0x24125bcc67116f1 0x18e43ff4bc382e2)))) (q (q (q (w 0x1e9407385dc978b 0x151c0b8818f0686 0x2af43ef860b0a92 0x149a2b8c56f0ae2) (w 0x20aa59ac529166a 0x2e8a5e3c0e7135a 0x24cc2314ba38596 0x2f2617987a49267)) (q (w 0x15b42b982c51789 0x1adc234827a978b 0x7840f2851488d3 0xb1c16586a49797) (w 0x9241258982979b 0x2f4618c8888979f 0x248a5e9c21f1091 0xc22078c35101e2))) (q (q (w 0x1a2c34f492383c2 0x11a45de4bd582a2 0x1a40d5446982f2 0x2f5e4c181a4977b) (w 0x1bea56ac05315a9 0x16744264bd98d4a 0x2f76133830897b7 0x2baa5efc14b1429)) (q (w 0x8ac4264aeb804e 0x2cdc337869697c3 0x15e42bb884c97c7 0x2f9e033838097cb) (w 0x295a5f4c2eb1049 0x2fb60648beb817a 0x144a5f7c9890d3d 0x9f2533c51714ce))))))) (q (q (q (q (q (q (w 0x5c45344bf1849a 0x52411381aa97e7 0x534190851697eb 0x5ec1a886b6829b) (w 0xe0c1e084f097ef 0x19643ff4bf987fe 0x15b42b986330ffa 0x28dc27847fd8ffe)) (q (w 0x1a7a5fdc3ff062e 0x261c3654bfd930e 0x3006034838297ff 0x2252601c42d09f5) (w 0x5dc4604c058196 0x15b45894c078d3e 0x302e4b283089813 0x30363ff856d0ae6))) (q (q (w 0x303e06d80e50ce1 0x1ff43be822f1819 0x1ffc60487e88efb 0x3026162863a8fd3) (w 0x170a2b8c55b0ae1 0x2302606c5c703be 0x1b2c06d80e50196 0x1f7c3f484b51012)) (q (w 0x14dc0218aea81b7 0x285c283891d0a26 0x2b643f885fd0c12 0xb1418485bf0b82) (w 0x1f7c06d87d30c72 0x13b45bf856d0ae6 0x101c3e2877d07fa 0x18243f487fd09de)))) (q (q (q (w 0x15cc1158c0a81b7 0x27843e947f18ada 0xbbc3f8884d1326 0x15c43fb80db05ea) (w 0x2dfc20383fd0f8a 0x1ff43be861909de 0x36e5e487ff0fd2 0x15cc2b8c9650605)) (q (w 0x36e06d87ff0ada 0x13c23bec3c50b85 0x89442647c58972 0x17723e9c2cb058e) (w 0x1fc6073803d0076 0x15b42b982f30ae1 0x13443ef456d8f4a 0xbac32b457181b6))) (q (q (w 0x15bc2b98bc50606 0x15b430f80db0992 0x36e3ff87e90ae2 0x13fc27e842d092d) (w 0x15be02186708adb 0x17222b8c69b0d25 0xf7c1be4573877a 0x1f7e18987a587b2)) (q (w 0x14ba2b8c5710305 0x239a1c4c38f0712 0x207c3d5438f82f2 0x1fde26887e981de) (w 0x3c23fec2070b8d 0x81c29c40f182fe 0x67c13447ff8406 0x259612383011136))))) (q (q (q (q (w 0x16b256cc1e50b91 0x6a22d6c14b0a0e 0xd54575c03d0086 0xf8c1ec85c6978b) (w 0x2f2632d898487c7 0x80c15381e10d45 0xc240d481ab0cde 0x302e07d80e5060e)) (q (w 0x248e0d2892302a9 0xefc598832508b5 0x248c29a85c70b8a 0xd4433786710d1a) (w 0x302c404847107c6 0x32c21c860b0bfe 0x11c2608c22f017e 0x303c3388c1386a2))) (q (q (w 0x6a401c8756982b 0xc0260bc17b06a2 0x94612882af0552 0xc7c22d8b310a25) (w 0x11c41ef84a70d96 0x182c2ff8c0b1012 0x179405f80cb0872 0x305433788c104a2)) (q (w 0x32c21c860b0bfe 0xabe2838c17017e 0x21a639888690ff5 0x28de18f8a3708b5) (w 0x247435b83e10b3d 0x1bec2bd8a17033e 0x182c60a8a130de2 0x305e25185e48af7)))) (q (q (q (w 0x130e35386df0985 0x28dc157822f0af5 0xabe21c85ff0a0e 0x15ee05f80cb04c2) (w 0x303c3388aeb08e1 0x80c16882fe8d4f 0x2fd40d48185038e 0xf7c1aa41c781f6)) (q (w 0xf7c5e24aeb88e2 0x302c21c880908e2 0x10e430586a70d8a 0x20225e2c0bf0196) (w 0x1aac349849f038e 0xd144608667074e 0x22ec0b788c70696 0x1a9c5e289990632))) (q (q (w 0x31c13084390c16 0x2baa0e3c0bf0196 0x19c43628b4301c2 0x2fc06584390c16) (w 0x2bae02d88b28d57 0x1b6c20946ab8d56 0x231c1a583450ce2 0x1aac4cc831902de)) (q (w 0x8b42dc80bf0196 0x127c51641c7838e 0x22ec1a5816f0827 0xf7c06584391332) (w 0x200437181a68d57 0x8bc02d80430e66 0xf7c3558bc516f2 0x10e430580e108e2)))))) (q (q (q (q (q (w 0x31c5a180bf0196 0x23020e3c57b038e 0x32c157457b95d6 0x12d436542af817e) (w 0x11ac5bf84ed07ae 0x1b6e21c860b09de 0x5be33d816f09e1 0x230436d84cf1752)) (q (w 0x2de236dc0e5181e 0x3f4267805b00d2 0x182c36d880908e2 0x9840e382af0872) (w 0x210a0e3c0bf0196 0xabe3bb878105ba 0x71c371c0c70e3e 0xe9c18f845a838f))) (q (q (w 0x133c26586710cf6 0x3f44048471007a 0x32c05f81c70db6 0x71e21c860b0bfe) (w 0x21e434f8149142d 0x1c46082ed05e2 0x2de20a4cbf708d2 0x2fc06583df0d56)) (q (w 0x2fc0a4845508d3 0x10e441583df0196 0x52630580e71012 0x28dc4608ba9055d) (w 0x20ac2ff850706a2 0x182c07388090872 0x31c38f80bf0196 0xaba355c1c70292)))) (q (q (q (w 0x19c45bc88bb0cf6 0x202421c882b07be 0x2fc065860b01ce 0x71c0a480c70e3e) (w 0xd2c5bd41498d56 0x20241ef86ab0292 0x182c0e380e71056 0x7f40c241498872)) (q (w 0x69a0e3c1a70356 0x39402d84710086 0x116c1dd84f0855f 0x2d6415746ab8cf6) (w 0x1a9e34786a70ce2 0xbbc18182ab0245 0x1b6e11086070116 0xa9c29986210bc9))) (q (q (w 0xc24183892304a2 0x19fc0328b770db6 0x19bc34686a7130e 0x182c238805b16f2) (w 0x17fc05f80cb0872 0xe3c459806904c2 0x22cc034805b16f2 0xf7c05f80cb0292)) (q (w 0x10e430580e108e2 0x7840d541499686 0x841bb832484a3 0x5260a486e28043) (w 0xf433886ab074d 0x17fc0a484cb01fa 0x11c41ef80bf0196 0x182c07088090872))))) (q (q (q (q (w 0xe3e30c82968293 0x2ddc1d38aeb0ce1 0x16c07e46218c16 0x188451b850708d2) (w 0x17fc070847107be 0x11a605f84390c16 0xd543198c111061 0x1a402d865b0c46)) (q (w 0x38423883df1166 0x10e405f86a70d8a 0x11a43ca878d0c16 0x32c0a48b43019a) (w 0x11a42688b4288d3 0x11a4066876a88d3 0x19744ca41498292 0x188632d883488d3))) (q (q (w 0x19fe3ca878f0f26 0x1a9e18d83451721 0x1cba355cb1b0d3d 0x188c32c883510be) (w 0x1b8e0cb854a8db7 0x8e00f80230355 0x1e7c391865b10bd 0x155c59948098c46)) (q (w 0x71e34981c6906b 0xf861eb83e10b85 0x2cba0dac3190369 0x21e62a885a30a16) (w 0x15f2491c6190535 0xb1c5eb4995878a 0xbd434f49998596 0x89c4e24bc585de)))) (q (q (q (w 0x9f415885e4938b 0x1864438898497af 0x18cc3b287a70b1a 0x302e06d862314ee) (w 0x304632d86590fd5 0x1a9a60cc2490c0d 0x15ca353c3150696 0x2c722b9c4c3078a)) (q (w 0x2c76296802d805a 0x15ce1f1849f0ae5 0xa4a076c0ed08e1 0x2eba60dc1430282) (w 0x2ebe30a850b0b46 0x30763c6865f0f25 0x149a076c34b01d9 0xfdc5854c1f8bde))) (q (q (w 0x18542d8890a9617 0x3ae07589a49843 0x1e3c3c88baf0f25 0x308e11785c8934b) (w 0x752612c10f0605 0x36c39241d581b6 0x227606d889c8e4b 0x223246cc0db11b1)) (q (w 0x36c438488d81b6 0x224606d889090e3 0x18aa4a4c0db1291 0x36c432462b81b6) (w 0x3e06d800e90cb 0x6200ac0db0029 0x36c3a5401981b6 0x26ae06d89aa8e97)))))))) (q (q (q (q (q (q (q (w 0x1a6250fc0db143d 0x36c3b1469981b6 0x2cfe06d8b3e8ec7 0x2cea539c0db14e5) (w 0x36c20e4b3b81b6 0x2eae06d8baa883b 0x229a468c0db11a1 0x9345eb40db81b6)) (q (w 0x172410085a0914f 0x6740a44bd78b86 0x30a60078704984f 0x1a8a615c1750349) (w 0x251c5d54c2d85e2 0x1c3455a87a6985f 0x30c600c86f2956b 0x3c00c80150e01))) (q (q (w 0xc7c60a83a69867 0x10e4065845b017e 0x175260ac60b0bfe 0x30545bd4c358b32) (w 0x30a245dc4391176 0x1e525bdc019002a 0x160c2944c15819a 0x135445d4c2982b6)) (q (w 0x3c00c86e09177 0x17b412a887e986f 0x30ee06687829873 0xca61eca0f166d) (w 0xf42384c3f8106 0x2fc60780fd0ce2 0x522620c60b0872 0xeec1d34c43853a)))) (q (q (q (w 0x116c01284f11882 0xe9a622c5ff0872 0x9426b8c479882 0x135421c85ff08b6) (w 0x3ac2b784709893 0xe9c17980ef11ce 0x9cc2fb852a8adf 0x2bb62aa8aec9897)) (q (w 0x14ac2fb8ae104e5 0x1fd43e4815f0ac2 0x1ea4624831f062a 0x10e422d83130f02) (w 0x30c218acc270bfe 0x1a8a618c00f002a 0x1e52624c2c70596 0xc5618a87a90ec2))) (q (q (w 0x311a626c0cd0f19 0x32c18f84d709aa 0x313e2ff843908b6 0xc546278b210fe9) (w 0xc5660a8c270f02 0x305626784cb1889 0x202441583df1175 0x305421c80c7062a)) (q (w 0xb742b08c4a9177 0x1f9439687bf02be 0x16642f4890a988b 0x15840af85c30a56) (w 0x217c393872f0e66 0xeec1e18c450cb6 0x1324305856f0d4e 0x10e422d8313004a))))) (q (q (q (q (w 0x1b6c18a86230bfe 0xc54404882b09aa 0x10e405f80c7182a 0x13541ef882a89ab) (w 0x22ec60a80c71012 0x13560a483150872 0x1cb409f865b0ec5 0x31c437827111ba)) (q (w 0x13541298c43182a 0x9c226ac3150992 0x30ba2b7c143027e 0x1e4a353c6230c32) (w 0x3343c746db819a 0x30be57088429177 0x135460a8c4d1876 0x16643294c15862a))) (q (q (w 0x311644e863a9877 0x1cf4625c89d106d 0xbe40668c4f8cb6 0x22f4626865b130a) (w 0x227431a4c4d8c32 0x1d543f5872d10e2 0x3132628c2f91822 0x135418a84c909a2)) (q (w 0x1fc45164315982a 0x224226ac0cb01fa 0x2c7c2b788dd0d4e 0x32c62346a784a6) (w 0x305626b8315093e 0x2fc06587f10ce1 0x311e077860b01fa 0x1fd417f815f1465)))) (q (q (q (w 0x17844ce8a370452 0xbcc3d58b79048a 0x3f438d87f100ce 0x182c2ff8439025a) (w 0x2d4217fc0e7105a 0x31042e186fb0a6a 0xbfc234880111ce 0xf141de80cb017e)) (q (w 0x1cd441683df0986 0x119c22887a90fda 0x52418a849f0992 0x12fc60a42ff818e) (w 0x202618a82ff1012 0x80429a86fb0b41 0x170c2b988e71882 0xef41e2882d1822))) (q (q (w 0x127c26b84c30196 0x2b8431b46fb862a 0x1bee31184d10df6 0x1bec25f8c47074d) (w 0x127c17f84d71012 0x2bb217fc4d1062a 0x1a9c3f644bf82be 0x1ddc17f8c430992)) (q (w 0x298a353c4d1184e 0xb6446c86fb90e2 0x202630c8253163e 0x20240a08907052d) (w 0x202630c825308ce 0x1c7432d89491085 0x310c40480c70e6a 0x52617f86a70292)))))) (q (q (q (q (q (w 0x127c30584b909a9 0xbfe41683df01ce 0x25842f08a370cfd 0x4b438582f31492) (w 0x10e406388bd0986 0xf7c24f860b0bfe 0xc5417f878d105a 0x8cc06385728873)) (q (w 0x125c216870b05fe 0x11a427e84ff0f26 0xbfc3c6865b0872 0x132423384510f2a) (w 0x312a17fc149062a 0x313c45e43158cb6 0x196c311865105f2 0x13443ca86190f1a))) (q (q (w 0x13240a482ff0f06 0xbfe177884c8293 0x10e611b823d03a9 0x620a4c0cd0291) (w 0x57c5d2446995e2 0x13565a484ee8987 0x261447483f109cd 0x36e43880da8ae7)) (q (w 0x19fe32c8587104d 0x3c00c80150035 0x1a9e0a385148037 0xc12404c5b111d1) (w 0x197440043059426 0x158c2ea482d8cb6 0xb7c31c48e78856 0x304453b499d8b1a)))) (q (q (q (w 0x2d0a51bc6230fd6 0x308418a41498292 0x168c11e85ce94c7 0x5461b4ae18ab2) (w 0x2d261298b149687 0x2e961788225060d 0x156c58a85f70f5d 0x60e1018182962b)) (q (w 0x14525a7cb4f01d6 0x156c3d74c158aea 0x63c59547018e02 0x30de16181d4984f) (w 0x2eb2620c891119d 0x32c3384bad8636 0x1c043724c43817e 0x76418447018622))) (q (q (w 0xe41bf4c4783c2 0x6fa01cc34b08e2 0x307a1a5c1910aaa 0x307e53b855f0afe) (w 0x1b2a435c86b1629 0xef41be4b158d2a 0x297e52f854a9897 0x21c2626c2f9167d)) (q (w 0x56c3354c4f82ae 0x169e2d385488cd7 0x62611b81890381 0x14a2629c65f14ed) (w 0x75262ac57f0abe 0x24ec1a54c578b1a 0x9d416a887e8697 0x172243fc2710bda))))) (q (q (q (q (w 0xd3c2364c598456 0x5f429c4c5b899e 0x2dc454d417d8b3a 0x17241ed85c496e3) (w 0x317e16c827298bb 0x242a630c2191139 0x3152631c5af0c2a 0x132455d4c658a16)) (q (w 0xfdc5f3870a98cf 0x1c2a5f3c4ff124a 0x4b4634c0fd00ce 0x31b602b88b298d7) (w 0x14aa637c22b1705 0x24841864c718bd2 0x2c262aa8b0898e7 0x2e4263ac8c11789))) (q (q (w 0x7525c8c351069e 0x19da63bc23b046a 0x8cc53f46898d12 0x30b61768c2c94ff) (w 0x39607283510ea5 0x1d9263cc89d0c6d 0x1d1a62ac13f18aa 0x261263dc63b0aea)) (q (w 0xfc6311864f07e2 0x28b263ec4190735 0x161c4384c7f87fa 0x7b40b54c818e0e) (w 0xccc0b4852a9907 0x321e027854a990b 0x3192644c5b10a91 0x5845764c6582be)))) (q (q (q (w 0xd6c2a64c8b8666 0x2b862c38ae086b7 0x18540ea88d11911 0x225e19588969913) (w 0x2ada409c61d1025 0x8242e74ab78b4a 0x323e2d58a72991b 0x3232648c89d05be)) (q (w 0x7b42944c8d842a 0x79c29441ed966a 0x154454841e7966a 0x2cd62d88a729523) (w 0x3122649c5b711d1 0x189c62b4c958cde 0x325e2c5863298af 0x18ea64cc3cb0f65))) (q (q (w 0x315e44e863718ae 0xb82649c3f11925 0x32643194c9b8566 0x7542c8863a8c67) (w 0x8946244c99913a 0x327e2d88844993b 0xbcc17a8b1b1789 0x2f6e2cd8bda9637)) (q (w 0xcac211808707a5 0x99c4cc4ca18b16 0x2dc257844e9333 0x96445182c3016f) (w 0x17e02f81a88587 0x2cb2257c493122d 0x186c4fb491789c6 0x2cb614e8b4893ef))))))) (q (q (q (q (q (q (w 0x3aa284c65b0a11 0x51462a40eb8c26 0x1bbe30e86ee9693 0x28c255bc557156d) (w 0x10fc5bb4a3183be 0x28163078a0496ef 0x273a5d5c6191755 0x180c0a649cf8c36)) (q (w 0x21be14e886e829b 0x32420bec61102f9 0x196454e4c558cb2 0x2f1e3098bc6953b) (w 0x30e2078c61301e1 0x180c28b4c3984a6 0x1fc630987f09923 0x26625a7c005169d))) (q (q (w 0xb7442949998046 0xe4c0c485929947 0x117c1e6833f072a 0x5b44e0825503aa) (w 0x1494555800903e2 0x17cc31c85f908c6 0x62616e827504de 0x82018c8ed0061)) (q (w 0x184c5a74021807a 0x27063028bde91db 0xa6a555c35d0735 0x17125a7c5e70be6) (w 0x10540074bdf83ca 0x2cd44484ca5883e 0x1682653c8431072 0xa2c5174bd997b2)))) (q (q (q (w 0x1c76063871c9953 0x1752655c0c70e3d 0xbea656cb3f0416 0x32be5cf8c930566) (w 0x1a92658c7f101f9 0x1c1a659c22b044a 0x1c5a65ac04110e2 0x179c2d3492f925e)) (q (w 0x1c1c57088708bcf 0x51439d4ae18cb2 0x1fdc3d0473b95c2 0x2d062688b4095c3) (w 0x75265bc7610f41 0x24f24dbc891136e 0x24f60a081450b46 0x32e62fb82591911))) (q (q (w 0x32ee0c788711656 0x2742361c6c306a9 0xf5c4f64cbd89b6 0x61601d8184997f) (w 0x3306197849508c9 0x1ec631187b1104d 0x21c2661c2c70c0d 0x752662c7070f62)) (q (w 0x32741834cc7832a 0x154c4424c9d8606 0xcd42964cc98a16 0x82c0ea4ccb8b16) (w 0x63c30e8b548417 0x3336518851496ab 0x333e0f881eb0379 0x3346285816111d5))))) (q (q (q (q (w 0x196c18a87b11669 0xb2416786a299a7 0xc5c20083c699ab 0x176436543178aee) (w 0xf1e23788cd087e 0x233643882590535 0xf9421a841d067d 0xfa42a7433f8792)) (q (w 0xf2419f88d11356 0x118c0db84ff05be 0xb5c2f785f10c4a 0x6de27f81b70c66) (w 0x6aa16bc49508bd 0x1076034833f97ba 0xedc00a80190615 0x118a468c33b066a))) (q (q (w 0x26ac00c8bdd861e 0x26ae1db8015001e 0x2de266bc03d08d9 0x33043da4cd9807a) (w 0x199c0e34cdb892a 0x23ee24c88fa838f 0x175266ec3bb06fd 0x1745c14cdf8472)) (q (w 0x3f4152822b044a 0x7d416282e10612 0x188c589865b0c6e 0xf4440e4ce18e5a) (w 0x334c26d87b3002e 0xdcc0db86231626 0x338e2aa81b78c3a 0x13d44c286d51085)))) (q (q (q (w 0x15543da8ce309eb 0x4c6694ce38c3a 0x6da5aac50b16aa 0x338c5aa87b509ea) (w 0x6de30e837308ce 0x1a40db873919a5 0x111446841b781fa 0xfc422f84650f6a)) (q (w 0x1d5424c87b110e2 0x18741b98467036e 0x170c44e884a836f 0x63c2a785990b62) (w 0xd0c1bc80690eee 0x10dc2fa847101fa 0x1264311860b08be 0x33840db865b0eaa))) (q (q (w 0x32406284670c3a 0x2f020dbc373017a 0x196c16285b1160a 0x1e7c3118843062a) (w 0x3140db87410e46 0x1fac66987a6836f 0x6da27ac7650e66 0x6de06284f501c2)) (q (w 0x3f4034805d1535 0x324412828105e2 0x91c0738613017a 0x2ca20dbc1b70a62) (w 0x2d7c28184db084e 0x19c388812d14c6 0x1f3424b865b1166 0xdcc0db874d0e52)))))) (q (q (q (q (q (w 0x6de062814908ce 0x1cb4393865b19b5 0x1e643a48cd289eb 0x31e2309c65b19b6) (w 0x212e31187b1166a 0x8cc1118c490611 0x62531c66f0cea 0x1c042d78b358206)) (q (w 0xe1c19883290a9a 0x10dc264846308be 0xd401e847108da 0x6740c7855b14c6) (w 0x2d5630586230a62 0x23045e0c2cb1789 0x8bc02d8309060e 0x32407e8b550eee))) (q (q (w 0x184c3df879f017a 0x38406281b709ea 0x304466d44f58ec2 0x6dc27a87eb0f8e) (w 0x1324096856c89eb 0xf402c846d0e22 0x2f04183405988ce 0x2304531822f0612)) (q (w 0x196c07088b300b2 0x13d439487cd0faa 0x3240628149036e 0x136c00d4059817a) (w 0x2c4c55d85090b0a 0x196439686230c2a 0x13d626d89aa836f 0x182c4258ac50f3d)))) (q (q (q (w 0xedc3a2456d8eaa 0x161426d80151356 0x2c4c55d8509161e 0x6dc2b686230c2a) (w 0x6de02c8659018a 0x1e6c2b6cc5510cd 0x132426d8b3d1652 0x1c1c55d850905d6)) (q (w 0x1ca43e686230c2a 0x16432c81b70e9a 0x2f5a02cc0c50292 0x11bc45586f51662) (w 0xe407d86670ce2 0x10dc189897d172a 0x101c24c845f08ca 0x298a01cc46706e6))) (q (q (w 0x22cc23981b7807a 0x2de25aac19d0c27 0x13a401c4b9587fa 0x80c64a40398c16) (w 0x99c0d581a500b6 0x1c7c11783070612 0x31439980bd0192 0x324298803916aa)) (q (w 0xe60628733017a 0x117c21b860b1681 0x13a423383730932 0x16bc4684b4180b2) (w 0x24b61a1892c96ab 0x11bc23884cf19b1 0x18e466785929783 0xe1c1948b67113a))))) (q (q (q (q (w 0x188c231845f16a6 0xf45ca4bd78ab6 0x11cc07e84ef172b 0x33662988ccf89a2) (w 0x118c22f839517ad 0x2f5e2688a92872b 0x38466c87c7072a 0x1d9266cc18f0c16)) (q (w 0x184e0ce8cd90c26 0x119c24c8bd708bd 0x2e542394bd789d2 0x3246674b95951e) (w 0x32fa667c0e1017a 0x2ddc23988c316fe 0x1dfc07084d1151e 0x3242988613199e))) (q (q (w 0x16401c8b41017a 0x1fc433a46138c16 0x262c4c84cbf8eda 0x16c1848671058a) (w 0x32fe4d08cbf045e 0x32fc3bf889f0fe5 0x117c189849916a6 0x10dc2ef843f08c6)) (q (w 0x13a423380fd1782 0x1e9a44fc60b0c02 0xe540b88281172a 0x2f0443b85e3086e) (w 0x156c29880fd00ae 0x2f5c44f80e10c16 0x182c309829f01c2 0x188c05e80c90a62)))) (q (q (q (w 0xe65a080590072 0x31fa309cb951165 0x3f42778b7f007a 0x13442398b7714da) (w 0x1f54305887781c2 0x16406481490072 0x16636986368073 0x188c32c870705d6)) (q (w 0x232a01cc039113f 0x1a8c39084c919ae 0xbd41158cd30ca2 0x22cc3c182eb05de) (w 0x188c40183030612 0xb1432d80e10c2a 0x13d25a0c73d1086 0x14246298585092a))) (q (q (w 0x2d043c985971576 0x1cf43c48b130cb6 0xe430a86230292 0x190c07c829a89eb) (w 0x111c3d7854906c6 0x156c1ca85f90bea 0xe564258615031e 0x1dac117802310ed)) (q (w 0x184a5a0c7930c16 0xe5439080bb0186 0x1e1c5a087e90f06 0x1e24298846714fa) (w 0x1e3426881490e7a 0xe5601c879309ea 0x16632c862300b1 0x11ba1cac89f0729)))))))))) (q (q (q (q (q (w 0x8cc38444f5887e 0xfa400a4613845e 0xb143c247e98792 0x2e564bb87849683) (w 0x27fa5e0c24712e9 0x111422e4bd78496 0x32fe21b845e98ff 0xdaa4b4c24712d1)) (q (w 0x24f42a7855707d6 0x333e0098141028a 0x1d1a4b4c0e712d1 0x177c499474792ee) (w 0xe442ea4977886e 0x2cf61758b3c99af 0x117c24c856319ad 0x11142fd4cd788c6))) (q (q (w 0x50c0a283b719b3 0xb8415a85fa99b7 0x111458787b10a1a 0xad631187070ae6) (w 0x33862c381e90ba5 0x16ac31b8c790569 0x338215ac62311d2 0x73417d43e787ce)) (q (w 0x18944684c798396 0x1f9a53bca77183e 0x1e343bb87e51382 0x17c42ba87469383) (w 0x1d1e16286370c76 0x17c42f08c1514e9 0x1d1c0a58b9512ea 0x29d6449879e8e8f)))) (q (q (q (w 0xad25cac7470eb1 0x1d5460ac61910e2 0x119c3d88a75183f 0x221a53ac78d0296) (w 0x16a430c8a7307ce 0x31543b0876c87cf 0x111457882b705c2 0x1e844b487ee99c3)) (q (w 0x2a7430c861519c7 0x25b43058ce10e8e 0x338626d8aba953b 0x2d0a54ec5871539) (w 0x32b2672c0d30e8e 0x125430a86530ace 0x1cdc28484e10b52 0x2a746728cad8836))) (q (q (w 0x2a764b6862f0b0a 0x209c54e8b950e71 0x18143a34a9d92da 0x339618988c6972b) (w 0x1941c98cdf0e29 0x118c07e84990722 0x1e7c23380e708be 0x1d5402085ab14e6)) (q (w 0x23a42648b3c8723 0x1e7c1c885eb1032 0x10444885ab14e6 0xe463bb80810eaa) (w 0x21fa59ecc8f136d 0x111426d8463139a 0x32b42cb84951356 0x2c4c50e86230ade))))) (q (q (w 0x336c59e487f8542 0x188c33486190a12 0x21fe43f89cd943a 0x16143b789c704e1) (w 0x117c41084650bf2 0x1e7c562878c8edf 0x2062410c7b1183e 0x119c66b84370d62)) (w 0x29cc3cf80e70c16 0x20844db82370b56 0x182c3aa84670f62 0x1043))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(3,495452590638030889),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(16,3689691127350883926025),(17,3221561349),(22,98967322140813),(24,1153060607123431581),(28,1139537711398051893),(32,139104395632813),(37,13825794191),(44,16980516926),(47,328789163828887559),(48,55528558764037),(62,109962438246537),(63,69823878703367138647023751),(64,16980517052),(68,1040449725718405270),(91,117661972979867),(105,1026940575633997924),(109,6789226072426266509462),(114,60480052453383),(117,47832917008403),(118,531472590289051655),(120,56630687752199),(129,1126021967331434643),(136,743157717439127620),(144,60480052568102),(147,6308741139),(154,292182262348916477983153790980),(155,122603130593353),(156,30239925518358),(157,138554573168781),(158,34088551882790),(164,712789),(166,454917444138770437),(168,10773132750418941878276),(169,10773348923201055662084),(170,10773348927599370608644),(179,8707908163811694452869),(181,810742502202318980),(182,1026915284316102788),(183,15052998081041377378381),(190,508963389318815791),(192,10846928735012546469894),(193,10847144917140509089798),(194,10847144912193109417993),(196,1139527816062607517),(204,819750800968704134),(205,1035923583082487942),(215,200118431785009),(218,77380586962747860722294825),(219,279796212162925376690794340356),(227,252556090025577527100190015492),(228,220455974060076),(234,102266259734690),(243,71335183677961894102442152),(246,71335183677961894706446504),(251,130303739035805),(261,860289795288826018),(265,105014636109975),(273,385041),(280,62125158727697),(296,274745968568901640),(302,1108009767241474195),(303,100067639189659),(317,34088551759894),(321,1122326),(328,855785096552431766),(332,67708074096648892068585638),(343,4353823459645763911687),(346,42540427923886377179683193694568480930),(351,138004615635100),(352,1108009767241474203),(353,5071174397523272421231499501068471),(363,123709354033353),(369,1135011022027194523),(370,138551150149788),(371,138001058799772),(372,1044961022799618212),(383,3320765255824324280364),(386,4353895527686571786287),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(394,1139534412461129885),(395,4169419074803425943564),(398,454903699236519941),(402,30225949719762040749342724),(414,954875284611965060),(415,29140279697416),(416,1026937276964839556),(421,4990047236500455050183853022150791),(429,8781695141206782714022),(435,74357129229057803783684231),(437,963883583378350214),(438,1035941177416278150),(439,1035945575462789254),(440,1035950524204638342),(445,35062833720452264814215177),(452,8707894637619850805385),(455,828762948696850582),(456,5192923329040751763442262648553559),(458,139103724535895),(466,43985364631593),(467,224306412503116),(469,923326993851793540),(471,932334193106534532),(473,9298244508218461790415),(474,986377388634980484),(475,119860593524899),(483,2393604138208620930979200344702980),(494,53332622827535),(496,62129655373895),(497,62128782958640),(499,77380587593318886549151906),(504,1153060609338237118),(516,53332622778385),(520,626470504595802700874704461969),(521,3505300251656214069252),(526,40135731576873),(540,1085469776657326242),(551,981902380739747986),(554,3691323399),(564,8301980702354435162259),(566,51682885550102),(569,6510272582),(576,122608969900183),(578,999917878962077846),(581,1013428127551529110),(596,1783478785128644684),(597,828761848849604741),(599,1040455223679312073),(607,1040457421158785193),(609,1031427681043259561),(618,98531217871284160220946438),(634,531476439183843350),(644,1139545961830031567),(646,15436906723),(678,1071984270166769830),(694,77380587593317786634698909),(695,12349513891),(696,30829748429675369062522886),(697,77380587615846232481251518),(701,1787976883573506052),(713,1080994217999302828),(714,1135039063399170220),(715,9335137992516784791714),(723,74357830281905344559308966),(726,35062649252997232725401638),(731,1080995317645164718),(742,77380587593335931865243849),(748,508962288800735305),(749,118211795820677),(750,4353823453049633685526),(755,75868987556423631027691686),(771,222105241526313),(777,92368641335345),(784,139104396026081),(789,6789226075725002719382),(790,9076816018191502762162),(793,9445872513900076630225),(794,1153060609002537133),(798,1157556511042060466),(799,14362787959),(809,140753462083774),(810,1135032463845400645),(817,213856219611140),(818,9335097462319832539309),(819,216055242866692),(820,1153060609002479789),(821,9335097462319832473769),(822,213858904293420),(823,222652312633348),(824,224851335888900),(825,959366236768223379),(826,21762140573662811898560516),(828,3350793),(829,1837521980522930254),(830,3186959),(831,16980517037),(832,3099287206958534279172),(833,8892371097102147199144),(834,3318043),(836,2400521),(837,3252517),(839,3350821),(840,108312969494662),(842,3252519),(844,65894390187793823386845316),(845,216057927548972),(846,213861052039244),(847,217707194990636),(848,216060075294796),(849,222105241501740),(850,224854020571180),(851,743157717439127650),(852,619041958920279965994392551591),(853,30829748465705265861550086),(855,981902380337037398),(856,1004367593928802326),(858,3219781),(859,56631627399206),(860,3318085),(862,9445818460806795624557),(864,3252551),(865,14942322109752514502662),(867,222657145061452),(868,219910580682810),(869,217709342736460),(870,3187055),(871,491579),(872,53331213451281),(873,1548350),(874,1564861),(876,1139510222802682013),(877,131953475846229),(880,756685010740740136),(881,74357498236005667501957255),(882,900800198816596040),(884,954843394345042004),(886,3285357),(887,8892375605650314944687),(889,138548264091780),(892,1080944183911415920),(893,609122116668419436122584981666),(894,963850593599782998),(895,819735405523927094),(896,490279570148915054280358805576),(897,1008886589873487968),(898,810728206269186100),(899,139104396042430),(910,10940022869),(914,8523251547150365327510),(923,132506252411087),(925,1139543212379529385),(927,1139543212245295261),(929,76473413554725100480798930),(930,1013427027636928646),(931,5192923329040788656894671443107881),(933,9335137990865302495394),(935,77380587588827933520355534),(937,495452589698629654),(939,47834460635158),(941,9445872511701120172207),(943,8892393620595224207441),(944,5838921781),(945,77379443638467942919012514),(947,423386197419933718),(951,42540427911503047814818138747030642856),(958,508967237274173517),(962,454900949786730537),(971,3557163037),(978,52232104517700),(981,5838921778),(982,8560329705973257527462),(983,8560329705973257527465),(984,17181941933),(985,9445872513900076630220),(986,9445872508401713086677),(987,15302557813),(988,2353009607533532761797753332678692),(994,53332018856013),(1001,34155475169369098375569457),(1007,108308271325257),(1012,1076480171736342663),(1016,47832446869511),(1019,6510272567),(1022,508950742586228783),(1023,531481387455733807),(1025,491575),(1026,463922444504809545),(1027,9076653869361651949718),(1028,9445872511700449083567),(1029,69823140833611887920095368),(1030,972895731106570438),(1031,923346238124040346),(1032,53332622876701),(1033,71939646596753318401589398),(1034,72544293883936524698296489),(1035,9445858996502916448430),(1036,140753462083795),(1037,14698610901),(1038,981872690234278028),(1039,51682885394454),(1040,633901773564544892997517181015),(1041,531458844581601302),(1042,47832917008437),(1043,17181941996),(1044,999917878962176150),(1045,47834259308599),(1046,17248821360),(1047,515045322516465967765447049350),(1048,1067452075250319412),(1049,531485236082286662),(1050,1085494517279801510),(1051,17181941948),(1052,139103321890989),(1053,74357498236005668642955430),(1054,7969961829224622252167),(1055,968391031967555785),(1056,140754468831420),(1057,16980385980),(1058,8781695141208258961583),(1059,118761551667401),(1060,1564720),(1061,9445872503450890420381),(1062,3320765255823988736044),(1063,1085498914319466658),(1064,125908511531209),(1065,103366442524819),(1066,7933005284632488460420),(1067,140754468945981),(1068,14497276117),(1069,855785096552530070),(1070,8486403092793753395252),(1071,1153060609606459549),(1072,1108016365452378302),(1073,14966071376),(1074,8892371076209278525576),(1075,1153060609002676412),(1076,1153047960591581212),(1077,571989053461507392895953584260),(1078,8781695141206178586793),(1079,1139511323186765981),(1080,105015642783906),(1081,959374485387387044),(1082,522474188402360356),(1083,531486884946960388),(1084,132506655170758),(1085,950360688727212182),(1086,1139532766213980314),(1087,633901773564562913996049916072),(1088,7932928714643804045462),(1089,7583793169),(1090,8560320698775009566884),(1091,1153060609338491102),(1092,463926291520200745),(1093,56627600588807),(1094,76171182117838041390874820),(1095,623994324093810174514053849224),(1096,1139514621721690274),(1097,522450545815232548),(1098,30226466255621554296102916),(1099,9335097462319832735945),(1100,9335160511064274591891),(1101,531458844581601318),(1102,1139514621251829917),(1103,16980517095),(1104,9076798001594171441302),(1105,9224412492627606724791),(1106,454892702644117542),(1107,35667591764654508688728102),(1108,9335160511064878760114),(1109,62128917282889),(1110,9445818464106941382829),(1111,7583809577),(1112,138000387637410),(1113,712712),(1114,1450044),(1115,1237000),(1116,62128917299217),(1117,125356405981269),(1118,12080873557),(1119,14026547292),(1120,218254266122244),(1121,2751643665),(1122,9076816018191838306482),(1123,40136872591401),(1124,8412616116498780954676),(1125,27179327494),(1126,74355837812836562566922390),(1127,846777897297813668),(1128,1031444175731146949),(1129,508960089106333737),(1130,8449437548707872874653),(1131,1044961022798503973),(1132,851279847053607069),(1133,131951865233493),(1134,101167217918125),(1135,71333560125763489279221905),(1136,92368641007625),(1137,14966071388),(1138,3691053063),(1139,77380144857960215047700649),(1140,1153060609338491070),(1141,8560320698775009263749),(1142,10847144930335655264275),(1143,454903698095939622),(1144,9224480046622218576019),(1145,64874877460518),(1146,9076811516241478590614),(1147,74357719556380712880103558),(1148,4026867729),(1149,1008923978570989637),(1150,8302007728900203405472),(1151,123709488275652),(1152,522476937181290532),(1153,9445818464106941358256),(1154,40135395975206),(1155,14362632343),(1156,531485236082139206),(1157,1139545961628704990),(1158,100066027806774),(1159,62127306489873),(1160,14362534021),(1161,1076487317018214562),(1162,1135012122142802076),(1163,120410953269398),(1164,972895730301067411),(1165,109960826789897),(1166,531485236082286630),(1167,463926292258414633),(1168,9076694401758298259591),(1169,855784546461073558),(1170,1085491220153893009),(1171,569516195697485668369336287366),(1172,9076870067985174544455),(1173,62127306473489),(1174,950368930701697046),(1175,5192923329041046978916280154488848),(1176,463926292795432998),(1177,7859258795100470001700),(1178,9445818460256838688944),(1179,9445872513900143747260),(1180,463918595878494230),(1181,9076843046387410083975),(1182,132506722295971),(1183,1013428677844189334),(1184,8892371100950437871782),(1185,1031425481885761669),(1186,1153058960070656111),(1187,9076874545743393079471),(1188,77380587359119061139497122),(1189,1085494519158989001),(1190,8523251547150365401238),(1191,1013428677844287638),(1192,1126035161672564847),(1193,1126035161671917631),(1194,131951059410985),(1195,9076816013242291151026),(1196,846767450393649285),(1197,1040453574143418569),(1198,9076770979996205498439),(1199,77380329338910101019656354),(1200,7583809553),(1201,100617462030469),(1202,35667591602512827207032873),(1203,16913301621),(1204,4353895519989520572457),(1205,109963377180735),(1206,15302295669),(1207,1153060606586691772),(1208,1085494515803168934),(1209,64877025083411),(1210,454896551270432809),(1211,959330499083001892),(1212,1548336),(1213,3136320334185749331972),(1214,508960089106317320),(1215,62128917225549),(1216,56826302738913760392159300),(1217,31131979875570177766735876),(1218,1153060609338359998),(1219,26642915369),(1220,218256749289476),(1221,1837530776884428881),(1222,508967237811044429),(1223,56630687899667),(1224,9335178504565552709680),(1225,6510305365),(1226,1639370194458222636),(1227,283757016315666440),(1228,3800304027901716930578),(1229,1153058960070008927),(1230,1139548160047554717),(1231,7583793193),(1232,1139548152262303761),(1233,4021840617514677665836),(1234,6641575525653079162932),(1235,64875347238931),(1236,60480052568134),(1237,8412697199442136760520),(1238,531470389923471382),(1239,522470889196527684),(1240,1153060607727689918),(1241,103366241173541),(1242,1076422440126906413),(1243,9445872475962495828130),(1244,2250764014361342476316),(1245,3099287206958198734852),(1246,118211795894473),(1247,4899397673),(1248,69521647352044072953806944),(1249,450608),(1250,3020234781),(1252,138001058799780),(1253,9076798001593969074199),(1254,77380587593328783764414645),(1255,70126220933327874010955926),(1256,1080983771162443888),(1257,531458295094239270),(1258,1837521980657188940),(1259,5132058759699407531524040141357188),(1260,117658213859413),(1261,4899282966),(1262,393263),(1263,609136625549358428175966994566),(1264,14430150857),(1265,26940786663446),(1266,16912711765),(1267,6510215247),(1268,1837530776884428879),(1269,1126030763626258622),(1270,33853243727977340482420752),(1271,103366241091748),(1272,8560262142083443769477),(1273,4132561614353581309989),(1274,4132561616003654074417),(1275,1071983720276877513),(1276,30239858483222),(1277,1080995317645164735),(1278,531481385576587302),(1279,3099395317541934088198),(1280,9076798001594171465878),(1281,1139545961830138078),(1282,495452590638293065),(1283,8191327264457543311495),(1284,69823657410009289765077124),(1285,1135025315879510148),(1286,1139543211775811774),(1287,531481387455406087),(1288,1139542110049312935),(1289,531481387656945711),(1290,522476937315917860),(1291,59380540940324),(1292,4353895526039519092809),(1293,531481387456012367),(1294,140754468872397),(1295,6789217068525882196125),(1296,1126024165750923442),(1297,9445818460808339390640),(1298,522476937315917892),(1299,40134926188580),(1300,53331616145476),(1301,4899127303),(1302,3431499764562493751300),(1303,1139534964633034930),(1304,4132561606655657517102),(1305,99517749035069),(1306,34088551833622),(1307,1139536614839418976),(1308,1085494518957662409),(1309,56631627014151),(1310,14430150852),(1311,3691372566),(1312,1026932878649892999),(1313,74357719556396108056346774),(1314,64878099079215),(1315,1787957642321526821),(1316,7919296562),(1317,1067478469435760772),(1318,6510207049),(1319,98531217821736868141146180),(1320,12027664488512367419431),(1321,56628540227631),(1322,4353895502396998729735),(1323,255033179546539802133392408580),(1324,531481387455881295),(1325,8560118005452541853745),(1326,1765472634030112814),(1327,609136625549358436973267959942),(1328,4026900497),(1329,279796211498784031146862755844),(1330,120411020517574),(1331,722992045518114597826852093956),(1332,450598),(1333,119859250946199),(1334,6510313559),(1335,981902380739747991),(1336,8301994210402390835365),(1337,9445872507299181199522),(1338,2854839791214780912030268196958059962695122985),(1339,77380587593330982787858601),(1340,454910296508121096),(1341,131404995559591),(1342,62128917299273),(1343,62129655521297),(1344,4353940564784773193801),(1345,51682885648406),(1346,1139548160047677613),(1347,14698586308),(1348,1153058960070656095),(1349,8892375604550803300525),(1350,8855193813450605797416),(1351,6510272592),(1352,1085497268072390820),(1353,950324398870159382),(1354,9076770979996407218326),(1355,9445818464107209556049),(1356,97314363261036),(1357,30829305680793252013326340),(1358,348491185451032967698879404062641815740469),(1359,1031443076219551945),(1360,1031448024021876937),(1361,15101255893),(1362,9445818456959444754633),(1363,53332488708183),(1364,34088551882774),(1365,70125372315538792245166215),(1366,1153054010657718447),(1367,9445818456959444771017),(1368,118761551634565),(1369,10846928735012546469897),(1370,626465670146929853817703284752),(1371,9076883578784056991945),(1372,1044962122311262409),(1373,1153058959735447774),(1374,8781695141208057897161),(1375,8523368657784919343254),(1376,70126147096801536703266948),(1377,531476438915366931),(1378,7919296565),(1379,574468863618817452035002777672),(1380,1153060609606951117),(1381,9076770979996205965462),(1382,4161085457),(1383,9076798002144061571207),(1384,1080994217999245484),(1385,574473397570472581674774593668),(1386,9076770979996205637767),(1387,4899127313),(1388,508950742452011053),(1389,5838921736),(1390,118211795853513),(1391,8302034751047589240992),(1392,1026920777310281815),(1393,125908578640073),(1394,1153045214162247888),(1395,14497259667),(1396,77380144857966262831538351),(1397,5838807047),(1398,1040457421158686884),(1399,1139534415481462938),(1400,123709756686490),(1401,8781695141207319584934),(1402,1135039063399170237),(1403,9076798003793396162695),(1404,62129789599785),(1405,959382182841344197),(1406,77380144848956864486310063),(1407,1049465172316979241),(1408,9445818460806795878576),(1409,4990042282019735149658621567631494),(1410,1564732),(1411,9076798003793396162710),(1412,69823915520293541906776200),(1413,130306154569776),(1414,7932955736241568268438),(1415,16980517093),(1416,1648379043718479911),(1417,16980476129),(1418,162184005533772),(1419,51682885648454),(1420,101167352160420),(1421,459401799561175046),(1422,71335072983970160288530573),(1423,103366375415977),(1424,125906363785385),(1425,1139510223473770653),(1426,69822882502617717389164677),(1427,117112082866375),(1428,981901280825409620),(1429,8523251547150365376678),(1430,1040432131384615062),(1431,1071984270166999238),(1432,1837528577726980174),(1433,1085495069048881318),(1434,9224371949235441213587),(1435,727944410211952903635519995910),(1436,1040457421293019305),(1437,1013429776953188487),(1439,9445872513896787853474),(1440,851235859474063401),(1441,981897982156013608),(1442,8449626711987856973988),(1443,131957436235919),(1444,1139536611148849264),(1445,5839069225),(1446,7785075503138941452338),(1447,1130507972356915350),(1448,1648378493358686247),(1449,125908377288905),(1450,8818584124655801114821),(1451,74357498236005667703169159),(1452,10773348927599706152964),(1453,131957302001805),(1454,51682885427238),(1455,1153045214162182304),(1456,28110846098320300186370076),(1457,8412674679794598215812),(1458,13355458647),(1459,1044962120431952038),(1460,14026547294),(1461,14966988897),(1462,69823804902881143901438114),(1463,1013428127752831126),(1464,279805279438555332391464910852),(1465,999917878961578119),(1466,2353039319001465177594693394219044),(1467,7919591511),(1468,30830486416546749686530052),(1469,981897982156111924),(1470,15235457220),(1471,6510329933),(1472,191870819483724),(1473,2140029502323630850052),(1474,16322195845417701916852228),(1475,1071983720276615337),(1476,8892402627796626940069),(1477,17531416839961858464342022),(1478,508967237542551600),(1479,1008926177124515936),(1480,31133160660864922755940356),(1481,222105375793193),(1482,633901773564549396592580796457),(1483,4353927053983005065238),(1484,999917878961954963),(1485,140754468831411),(1486,116558702215221),(1487,103915929854108),(1488,218254601764868),(1489,55528894382125),(1490,7583752239),(1491,8560329705974398263431),(1492,1783478785128718412),(1493,9224444015624163000482),(1494,27203967239142594794635270),(1495,132506655170726),(1496,9076870068535266394247),(1497,30830929165428868883472390),(1498,3800484190580187258921),(1499,463904850171043881),(1500,463901001410486280),(1501,109408320004134),(1502,40135395975204),(1503,3099395317541934374918),(1504,454896551404675113),(1505,91814120259625),(1506,26575626284),(1507,47833453936695),(1508,1139545960756265150),(1509,522473088689348653),(1510,224854221955118),(1511,31131795439656287464644612),(1512,3800484189480675614761),(1513,1564849),(1514,17531343052985563626119172),(1515,25390246441303526399696902),(1516,4095636594410358423596),(1517,34156250045217882449068076),(1518,7859195769997474447492),(1519,508967235126427693),(1520,34155475169369098174210094),(1521,2393579378500255266307510307438596),(1522,34156176249234388490338350),(1523,5192893613644031700250514581667892),(1524,105009199374389),(1525,255033179546553315131432206340),(1526,31131979925116371476004908),(1527,2140070035821533782020),(1528,531458844850053158),(1529,1368119),(1530,55528357437448),(1531,463926292795170823),(1532,53331481927688),(1533,4280099542545560346697),(1534,382837857251065897),(1535,405370700942639145),(1536,43985364615209),(1537,8302034751047320469649),(1538,30226466287147851467784261),(1539,143617668984422448746939432964),(1540,140754468831293),(1541,9445872502353995628598),(1542,62129789599789),(1543,224855966539780),(1544,141304223629408),(1545,4353895519991332257799),(1546,42540427911501838483156627204420763810),(1547,35667591764660558150385714),(1548,1819483389938769961),(1549,1107989974287311011),(1550,9482765963555997745204),(1552,1139537714419056815),(1553,62129655382057),(1554,6241632285),(1555,8523251547150365376681),(1556,8892375604550803234985),(1557,463897153052680228),(1558,222105577119788),(1559,16980385847),(1560,138553096519884),(1561,1035947774888738918),(1562,9445818460806795624559),(1563,619027450555899340452879679642),(1564,1153060607727411379),(1565,140752388079727),(1566,727944410211952903635519995927),(1567,7231862353554427674757),(1568,76471347316702669704560802),(1569,27448221702),(1570,9445872506199065510045),(1571,368677),(1572,222105442885678),(1573,418877101442646084),(1574,9445872513896787927202),(1575,7047480494406002581666),(1576,76472823092258458837975068),(1577,1139548160853319905),(1578,9335137972723360481437),(1579,9445872502350774812829),(1580,62129655382061),(1581,463924093772226582),(1582,62129655373872),(1583,815249400700108957),(1584,9335128966624020021405),(1585,1139537714419056847),(1586,9335137995816191828137),(1587,1153058959735447647),(1588,810727102663262230),(1589,68008718906355283084607510),(1590,1122391),(1591,34154294447127496210038788),(1592,1112516666678870180),(1593,609126650177158998776142250116),(1594,283750966988161028),(1595,837766848812695697),(1596,12819284141),(1597,77380587354569824061005865),(1598,70125335395027397794472072),(1599,120411020501188),(1600,9335137999114860945570),(1601,851279296895164548),(1602,8560320698774204096645),(1603,74357498236005667501695111),(1604,70126220951326327857029282),(1605,1040457421494231173),(1606,9445818463007429484711),(1608,454917444138991652),(1609,77380587615855029379383470),(1610,2250741493062791380996),(1611,1153060609606852813),(1612,77380587431177754084917405),(1613,860291444757594268),(1614,222108932620341),(1615,1044962122512392367),(1616,9335083938325132976273),(1617,1139511872942481555),(1618,1013429776953188485),(1619,77380587548292785477427362),(1620,9335070430274359058583),(1621,92369446412328),(1623,5192923330552499410336500474609820),(1624,47832446976007),(1625,224857711657009),(1626,9335137995813104820386),(1627,1026920777310199861),(1628,70126220757667695589400738),(1629,70126220762173494240026786),(1630,8855450587906115731568),(1631,14497259603),(1632,125909182619849),(1633,1819487788119498793),(1634,9445872508951669956770),(1635,8523233532201361793186),(1636,1040457422299799716),(1637,9335083949870810767524),(1638,2353036843121386543772753092526116),(1639,74357830308926942122524835),(1640,8560329707623531487365),(1641,9335092956518296076445),(1642,222105442828317),(1644,9224480046622621474994),(1645,9224480039474923405475),(1646,364833905914200072),(1648,9445858998152788189403),(1649,569521333558139282884282196009),(1650,108306794856489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ac21c8afd03a9 0x157c2bf85ef0c4e 0x16ac5f486528873 0x136c57882b703aa) (w 0x2bf64d589c7888a 0x2174170811517cd 0x136c5788abb056e 0x2bf43c38b7b088a)) (q (w 0x188c50e88430f62 0x3243f8866e95fb 0x19c4594b3d817a 0x315408a8799156a) (w 0x136c57882b705c2 0x1ec442185b9088a 0x2d8a170ca1d1356 0x111457881070016))) (q (q (w 0x7440188a1d1356 0x239a4d5c669136e 0x26dc11b89ab0b56 0x290423148e78cd2) (w 0x2cfc10b83f506de 0x13842f586150ca6 0xea431185090b52 0x2cf4351436f8836)) (q (w 0x2e8c07e82f105da 0x26ae12380e7104a 0x205a1b7c46706dd 0x74c31185a909c2) (w 0x1cda0e7c36f039e 0x29da0e7c1cf092a 0x16643a941d38872 0x10dc358898486df)))) (q (q (q (w 0x209417584630bd6 0x252221cc0e70c16 0xbac61d46b1853a 0x205e0738bc70ea6) (w 0x29d2520c41509f1 0x18dc162878d0c0a 0xedc18746058c46 0x29de30c879a94eb)) (q (w 0x24e255ac4e118c5 0x1eae07787ab0bc6 0x11b2334c669136d 0x205e07388170992) (w 0xc8a2d6c1790b59 0xe443c64af18786 0xfdc4568a72967b 0x1db45028a8f0b32))) (q (q (w 0x167a5b1c7770ee2 0x201437a81751432 0x27fc3338931140a 0x25d42f180ad004a) (w 0xf0c2ba8841058a 0x52c5fb8889142e 0x5d6283860b0292 0x16e40ba873916c5)) (q (w 0x21c41fb892e82eb 0xad42688a8f0812 0x18643ac87e508ce 0x159c0ba87c10f42) (w 0x5d613085310ec2 0x10263bd885712e9 0x15d461983e71081 0x17845178515088a))))) (q (q (q (q (w 0x10243d1814b048a 0x188c286877b0eba 0x1db21f3c601143a 0x168c30a8ccf198a) (w 0x102623386231576 0x19ba42bc62310ad 0x92c0128607055e 0x25d43c285e30492)) (q (w 0x1024125c60b0296 0x1c1c17588570602 0xf9e0ba876107ce 0x1d643f78cc50f41) (w 0x5d60ba876107ce 0x67c10f8c351239 0x15d41628a150612 0x2a3c1fb88270c6e))) (q (q (w 0x67e30585fd0c46 0x2d8a1f3c59914e5 0x67c39c4409833e 0x1fdc29885670812) (w 0x26da0cfc175167a 0x1d743c885d50b56 0xbac10f87070ace 0x18dc16283030612)) (q (w 0x188c54783f70f62 0x67e0ba8b3d033e 0x21c440d83f101a5 0x1e3c30c80410932) (w 0x1fdc0cf87590f42 0x119c50e8175167a 0x67e0348ada82eb 0x13c2204ccd51725)))) (q (q (q (w 0x17561ff8567897a 0x10241788221060d 0x2dfc4ff8c7a8813 0x27fc5a048578292) (w 0x2a0c15780a910ae 0x17f40a48b7f12ee 0xad2157c14b0c16 0x188c39c8467189a)) (q (w 0xaba42bc76d0c32 0x9843fb885709a2 0x15ca157c17506e6 0x21c4286892f99b2) (w 0x10430c8253196a 0x1ce43b688570c46 0x30543c1485788ce 0x141c50d49778e7a))) (q (q (w 0x28663d189ed13ff 0x188c30c8253125d 0x1c8c25b8a18925f 0x8b4383850d125e) (w 0xc242768b7f05d6 0x119c2688a8f0606 0x25dc018860b0b72 0x119c3d88637058a)) (q (w 0x1fdc42b83730c46 0x1e820bac2af02ea 0x119c15a87f70c32 0xb3418182eb0eb2) (w 0x32da157c26102ea 0xabc397863718aa 0xabe31181750eb2 0x19a42d58a7315c1)))))) (q (q (q (q (q (w 0xabc3c780410eb2 0xe44302417582ea 0x5d60ba87e50eee 0x5d2157c8cb19a9) (w 0x8e40ea4175961e 0x141c5df85128473 0xe543bd883306a2 0x1dac53e85c10b7e)) (q (w 0x182c0a487790efe 0x13bc5bf896d0612 0x1fcc12587928723 0x30b43b6424b845e) (w 0x19441dc86190d8e 0x132426784cb0f66 0x1dfc1c8822b0c46 0xc0c17583090496))) (q (q (w 0xff425b82fe8497 0x7fc3bf871f0456 0x31b405243918062 0x209c3d983d10262) (w 0xfdc1c889550c46 0xc0c27684ef16fe 0x92c0188309043e 0x20dc2688175058a)) (q (w 0xe460f482428497 0x3141e8cb7716c1 0x182c06188768b83 0x11cc1eb8b608c0b) (w 0xbac30c8573093a 0x31427684ef16fe 0x1fe44b483030f4e 0x5242338793072a)))) (q (q (q (w 0xc22334c77f0c16 0x1d9e073876713c6 0x24bc222851b08c5 0x1e9c30c88710ae6) (w 0x1ec441386690ece 0xb143bf876508ce 0x15ce26881750496 0x2e7c24e810d16c1)) (q (w 0x18641f88c931686 0x209c21c858b0eda 0x13bc5bf82eb07fa 0x1dac1ca830309da) (w 0x1dc419782c50292 0x181438f466994fa 0x5d426886690062 0xb144cf85730496))) (q (q (w 0x1dda125c8370ae6 0x5d43f582c5133e 0x30b20bac8370496 0x92e18483030456) (w 0x159a09ac0c30269 0x19640ba45738806 0x1d9e5c084c48cd3 0x215e4ba8bd70f09)) (q (w 0x20ca43bc19516cd 0x1d9a497c59b069e 0x25442e2496996fe 0x19c4220847092a3) (w 0xf5c2394977981e 0x108c20c8b4293c7 0x2a0e0a38a909433 0xd242ef8c3d08d9))))) (q (q (q (q (w 0x30641344adb900a 0xc1c1108cd495c3 0x12dc2764b3d8606 0xfe409a4b418996) (w 0x13bc5a086590f8e 0x2de209ac60b16fe 0x2ec1eb803d1722 0x30c5a084731166)) (q (w 0x4d41b98b7f09de 0x181426884e902ea 0x5244f183d0826b 0x13b43058b7f026a) (w 0x262a09ac4d109de 0xf4627784ed096e 0x1b1c1258ba519a9 0xf1e1a283c68c0b))) (q (q (w 0x29724f1cb210f31 0x281449886a1040a 0x281666a824a9263 0x92e3638c490495) (w 0x205a52ec5730c09 0xf143b34b638692 0x2f43384b678b86 0xde42364b798192)) (q (w 0x2e062ea8ba909de 0x11b41eb84b71459 0x2e4e27784ed16fe 0x2e4c5d484050acd) (w 0x199c33b8b8100d6 0x101600f80bb1182 0x159e22f881508c9 0xe6a5b3cb6709e1)))) (q (q (q (w 0x22425c0c561065e 0x94c14e82db0df6 0xa740c446fb8c32 0x11cc1a78b609727) (w 0x2dfc30580c516ee 0x2ea60a484ef09da 0xad22e0c60b0b81 0xc0c17583f119b6)) (q (w 0x196450e8081058a 0x186431184e908ce 0x101422089ba856b 0x11bc236801f007a) (w 0x182c0ce80e101fa 0x4d45d483f18292 0x1fe41fe85c0880b 0x13bc5bf8149056a))) (q (q (w 0x1e443fb87a309da 0xad62688395080a 0x4d415a826107e1 0x51c1898872826b) (w 0x18e42ba8a170a26 0x221215ac5070bfa 0xbac60d43f18ac2 0x186416286fb0606)) (q (w 0x4d2202cb1f053a 0xf24293413589a2 0x20542fd43cb8796 0x185464482d504aa) (w 0x3c18745138c46 0x33240af83948b83 0x1f942d6878c902b 0x16b63f387770f3e))))))) (q (q (q (q (q (q (w 0x1e443c78bb50f0d 0x1f02439c76b0f06 0x2c7e32f87710e8e 0x2ea63bd8b630ed9) (w 0x2c7c5d4874719c5 0x25b42d6865f10e6 0x21fa3a3c1350c16 0x1d1e3a386690cbe)) (q (w 0x2a942648a9305ad 0x21ce07082d78c16 0x1db43d08b950f05 0x39c16b487f8cbe) (w 0x16b443f82d78cbe 0x1dba2d6c13512da 0x19a424a865f0542 0x118a2d6c7470b5a))) (q (q (w 0x2c3c2d6474791a2 0x1dbe1a488c68b5b 0xad40a385f11265 0x21fe28385fd13de) (w 0x1dac499c65f1539 0x1e1a549c6691086 0x19a454989331696 0x24ce58786691086)) (q (w 0x24cc4e6c65f1399 0x197c43986690b5a 0x23ec3b745ad8cd2 0x119c3f387770f7e) (w 0x2f44cc4669826a 0x3841b78a7290e7 0x1ce43d888170eda 0x303c35d436f8692)))) (q (q (q (w 0xdbe5a5836e91f7 0x8bc18482c51085 0xdbc3b887c71267 0x19a432d86690b5a) (w 0x1dec49987f886df 0x16b4334836f1333 0x125432d87b486df 0xdbc09a87770cd3)) (q (w 0x4d43bb8cc10b5a 0xb1442b47b586de 0x27042ba85770c72 0x21fa42bc7e50f1a) (w 0xdcc0a4885712f2 0x188c1178bf706de 0x4d43da87eb0fca 0x21cc18448578b5a))) (q (q (w 0x222c4654873845e 0x335434f868b02aa 0x18e42ba85c50b3a 0xc2416282c9059e) (w 0x188c117850f0186 0x15c1fb8aaa8593 0xc3c0d58c23171e 0x15d42c58447088a)) (q (w 0x2d4c0a381690a42 0x1cb416e86d90c72 0x188c439878d0592 0x4d43f58755045e) (w 0x16b41b78857065e 0x1241cb42c98f6a 0x19a41b743978742 0xb2466082c90b5a))))) (q (q (q (q (w 0x16b44cc42c986de 0xb2609a82c90fce 0x24e21b7c85d102d 0xb3418145ad935a) (w 0x197c0e788e68cd3 0x287430c8cda8db3 0x20823dac7410c46 0x2bf240bc1350cb2)) (q (w 0x295a410c65f0e92 0x2e8c410898f0192 0x197c0e78261048e 0x2086164881705ae) (w 0xdbc36c8b630e91 0x197c16b82ed1042 0x141c3ff82c9102e 0x241c49148218c16))) (q (q (w 0x1d060a181410e82 0xb8617084950b2d 0x165e32f81cf04c2 0x1d04170c6d905c1) (w 0x73c23382eb1042 0x208616488170cbe 0x16b41b787490db1 0x182c07382d7104a)) (q (w 0x208416488170cbe 0xb5c3da82e085af 0xb2440b865f039e 0x34c4e3859685af) (w 0x287442187b10f1e 0x73c16b87590db2 0x34e16488170cbe 0xdfa0e7c0630639)))) (q (q (q (w 0x2f40db42d7804a 0x38445980c908da 0x20cc1a88b84836f 0x110456142e1923a) (w 0x2f406482e0863b 0x2c52170c5070ffe 0x201456d843f0bb2 0x166432b84c9036e)) (q (w 0x26ac3cf861905c2 0xbac311860b125e 0xdbe4658a04836f 0xdba15ac2dd0569) (w 0x63438145d981e2 0x94c4b188f10526 0x17643cf8619053a 0x6dc3c682b50e5a))) (q (q (w 0x67430582eb0ffe 0x6de09a86230a0e 0x17643c682b50e59 0x4d4283817d104a) (w 0xd244c78be282fb 0x2f433a88b2856b 0x2584283819d056a 0x1b6606487eb0c16)) (q (w 0xd4435b803b1165 0x1fac311817d0db2 0x1bec13746d9826a 0x1b643c6829d04a6) (w 0x188c0db817d0f3e 0x5f609a87550fd6 0xb8430c8c111289 0x118a0dbc2eb0f4e)))))) (q (q (q (q (q (w 0x72418986c9169a 0x2f940a78265144a 0x182c5bb82ef16ea 0x1ffc49785070bfa) (w 0x6da0e4c60b0a0e 0x4d430581c90c46 0xbcc06982c9033a 0x1e9c37d8792836f)) (q (w 0xbbc5f083088393 0x24bc170c60b16ee 0x1ecc16283b90392 0x1ffc311865b1086) (w 0xbac3a0860b0a0e 0x5f417981b708ce 0x6de06982c90a1a 0x5f40e4c6d31085))) (q (q (w 0x6dc06982c90a1a 0x6de0968c0282fb 0x3242cc8b910ea5 0x3845bb8a73017a) (w 0x1d6430584390f42 0x210c58981f50cb6 0x1e8221cc1350fca 0x1ac439781fb0bb2)) (q (w 0x10e43c78031136e 0x7d42c983b9079a 0x1fcc589865b1086 0x4d40be87e50eb2) (w 0x314a069c0d30592 0x5f62dc8b4903a6 0x74e3a982790a79 0x24e20bec65f02f9)))) (q (q (q (w 0xdcc24c80e1197e 0x10dc609427988ce 0x2f4064846314c6 0xcbc30580e11166) (w 0x67451b82790f7e 0x32fc4154279826a 0x119c1b984990692 0x176637d84c28873)) (q (w 0x1efc1978b7d07e1 0x1d542ec879f0872 0x4d413c878d02be 0x162c2708cbc84f3) (w 0xfc6589865b1816 0x17421cc5df0569 0x38445989390192 0x17660ce87610c16))) (q (q (w 0x9dc4128cc112d5 0x25ac1f380e48d93 0xbac66086750e82 0xc0c05e80c90466) (w 0x1ec423388b30612 0x67442182c50cb6 0x5f42ec86c907e2 0x39606982c904f2)) (q (w 0xf9e07382f30b59 0x24e402e80630871 0x182c1f380e11166 0x30bc13c43e7833a) (w 0x33044f1878687e3 0x39413c83e707e2 0x1f9a069c2c901a6 0x39609a80d3185e))))) (q (q (q (q (w 0x38417083d708d9 0xee417a85c30992 0x164c0e48599130a 0x29cc30c88710ff2) (w 0x1d7407287a30b2e 0x2c4c2ba865b0f62 0x34c3f38843058a 0x200c3d140e5826a)) (q (w 0xb1407287910d62 0x1d74164865b1086 0x39606981350fce 0x18c05e82ef18dd) (w 0x22cc181830900ba 0x72466087c28393 0x3143988c5703f6 0xb240be87f90eba))) (q (q (w 0x210c16280e50cb6 0x72609a80d30fce 0x7ec0738cb106dd 0x21a435888910f46) (w 0x196c42181c90f22 0x3940be87f90eba 0x34c16481350fce 0x17b42fb89de81a7)) (q (w 0x1524029836a81cb 0x2f2c4dc41c98a8e 0x102422a88ca83f7 0x9dc15081890e5a) (w 0x34c1ca81350eee 0x75c488816c84f3 0x6940b88b1b0536 0x16c17589ef028e)))) (q (q (q (w 0x94c23388b3060e 0xe544bc82790f3e 0x14c430a8c11045e 0x4d43bb817501a6) (w 0x9e61e3846c82eb 0xdba164c39501a5 0x1fac07e8ba50fe2 0x4d40ba881701ce)) (q (w 0x9b46278b2a85c3 0xa740c782530df6 0x1d5406982e10f3e 0x9b61648175026a) (w 0x20ac34b83e10d85 0xdcc4dd844111da 0x3f424c87f1003e 0x304431c85750ace))) (q (q (w 0x52423386590c46 0x9840ce80d30a62 0x1e7c073803105ba 0xb24136872d1726) (w 0x2d5a018c13502ea 0x5d62fa85eb0ab6 0x329a136cc2f0061 0xb8639c876d0cb6)) (q (w 0x18e21e3c99f0f8d 0x196c40443e1879a 0x2c143a088910c2a 0x9b44218467058a) (w 0xc6164803101a6 0x9ca0f6c63103d9 0x2d2c3bb426d8a4a 0x14a21f3c1350f7e)))))))) (q (q (q (q (q (q (q (w 0x57c25f83f18a26 0x155433582c918ca 0x142c09a875507ce 0x14b21f3c0d30062) (w 0x32342f344398676 0x142c62985510afe 0x159e61783e68a27 0x10e2289c65f0a25)) (q (w 0xb84069443982d2 0xf9c16485671696 0x224428983c685c3 0x210c3a48771058a) (w 0xc406982c905c2 0x5f41f842e187ce 0xb240af84bf07ce 0x142c17085550cd6))) (q (q (w 0x336a0bec0d30062 0x5f43118615156a 0xb24285815f1996 0x34c01883e705c2) (w 0x2e3c1b18c7c82fb 0x111c222830f1276 0x8c438a8b530bd6 0x4fc09a87770fd6)) (q (w 0x15fc44b8815028e 0x142c2a9832f0a4e 0x5f466482c902d2 0x1634538803101a6) (w 0xcbc2a98527102a 0xc4285817d1992 0x14440d5403181a6 0x101c117897d1846)))) (q (q (q (w 0x15141f685b681a7 0x17c45a7848d042a 0x4d630c86510ca6 0x5f626f84930905) (w 0x1532164c29d0375 0x3242170c9cf0c96 0x123c24143c78632 0x5cc60343e78886)) (q (w 0x151c029819887e3 0x196c3a741998a92 0xadc08a8106897f 0x144e31b8511815e) (w 0x45457788830fc1 0x5243128637058a 0x13e4216812f0856 0x45431b456789fa))) (q (q (w 0x1c4c257874e8b2f 0xec4215842d0ace 0xdb22b3c14909f2 0x144408384850022) (w 0x1e2a083c637056e 0x165c57742b7819a 0xada288c62509fa 0x4bc42f85110292)) (q (w 0x13e4218862509fa 0xade0a489d8825f 0x41c30d8513160d 0x10d409682b715de) (w 0xeb41d88567025e 0x41e27e84f90c4a 0xbac1798a771309 0x18dc162881b0606))))) (q (q (q (q (w 0xe02083c1070c4a 0x17ea097c0fd1396 0xa6a21ac143028a 0x5243c5451180a6) (w 0x31439545138f12 0xc40a486e88acf 0x3400987510b2f 0xd6424145ad802e)) (q (w 0x179e26e8a408bb3 0x1762318c3191449 0xc3a2ecc4dd0926 0x17645038b9913e2) (w 0x187c249841506b2 0x50466345d989ba 0x2ca2358c50b0a9e 0x153a361c6af0292))) (q (q (w 0x1b2630d84830bea 0x4e236cc6171215 0x13640834139848e 0x5f630b817c89b3) (w 0x1cc62ff86010f11 0x1d062d78365165d 0x1d3e07a80f30615 0x2f223acc01f01f9)) (q (w 0x18e23aec61709be 0xac0de47b58c46 0x2eba402c1610a56 0x14ea029c87900a6) (w 0x3f4404c03b007a 0x3cc05c48159476 0x2e0a05cc44b04b6 0x1d6407e824d0076)))) (q (q (q (w 0x269c51a827f04f6 0x17e424148178c1a 0x5243cd45ed8bda 0x1bc42be481b8f3a) (w 0x100c4c646f18d4a 0x215e0ac81b89043 0x21763a9899b08d9 0x1f32434c02b111d)) (q (w 0x152a439c1490062 0xd7c43fc141028a 0x2dea447c7510c36 0x144a473c4e509c6) (w 0x1a6a476c78b0062 0x15fc548469b914e 0x241e2218434914f 0x5140a0801314bd))) (q (q (w 0x10fc24f8b169217 0x24761e08c4a9223 0x1b62483c623120d 0x4fc29446d989be) (w 0xd1c1be492f828a 0x945e7434794b2 0x241e30b89069277 0x24da4a2c58b0a59)) (q (w 0x290a49bc6230cb2 0x25e630b83ef07e6 0x51409f855d1109 0x26361b6848c930b) (w 0xba60a2813f05d1 0x28b24ccc5750a59 0x2c8c39e499b80c6 0x4fc0a180cd0e3a)))))) (q (q (q (q (q (w 0x14e452885368e3b 0x26b626f88f49357 0x1bfa4dbc71d0ed1 0x50c13982c51006) (w 0x4c0068017027e 0xa744cf86e09383 0x9cc162856f1382 0x3400b813f0286)) (q (w 0x165c3b449c18026 0x4c00b800d138f 0x1c14066874c9397 0x4c00b800d1382) (w 0x241e48387689383 0x4c4e586fd1382 0x1bca4e0c017001a 0x1bca4e5c2eb0eba))) (q (q (w 0x272c18182c51086 0x120c5b583989397 0x1c1420286fe939f 0x1c12202c0cd102e) (w 0x213437f82c710de 0xff425a801b01be 0x132427784ed1022 0x25fc20280d5091a)) (q (w 0xc0c30b830f061a 0x8bc37082250456 0xebc4e58b8f060e 0x6e4e083b50756) (w 0x10164e0830b1479 0xbcc379801b0dd2 0x21be1298a2e8037 0xc4400d86ff0de6)))) (q (q (q (w 0x1ba200dc9c1061e 0x1c1420289cb819a 0x37c40b401b8036 0x32c33744058456) (w 0x35414149e3817e 0x1b2c36089aa940b 0x3f402b89ce946b 0x1bca4e7c48901aa)) (q (w 0xebc00d86af0b2e 0x165e4e083b50756 0x2a22510c2531441 0x63c2b54a3785d6) (w 0x6251dc54f0a8e 0x142c1b285fb0962 0x14ac2a88af49483 0xcec0b4843913de))) (q (q (w 0x14b2521c50b1642 0xb0215fc26b057e 0x3362160c673088e 0x196c0834a518c52) (w 0x295e2f783e0820f 0xc1252cc0bd0ccd 0x26ea182c5070ffe 0x2f52075c0eb104a)) (q (w 0xac43dc81a303b2 0xc18283090606 0x26e20d1c5fd0a0e 0x68c1568bcb148a) (w 0x2f405685e5094e 0x2b62fe850701fa 0xc0a8868900d5 0x183c15a4003800a))))) (q (q (q (q (w 0x149a002c06300ba 0x8bc0d241a38b02 0xad6267846c8563 0xc1602e803f01f9) (w 0x276a253c069025d 0x321c4ef468981aa 0x277e2f08a488fff 0xddc1ba8863025d)) (q (w 0x7940ef830890c7 0x29c602e88e494c7 0x118253bc50b0f59 0x32c454d4461888e) (w 0x102646584089513 0x45e08b82e30239 0x2222171c3bb064d 0xcec61f4a918626))) (q (q (w 0x288e32e8a229527 0x3a54ecbc5060d 0x25234cc69906b2 0x286c51a4aa58436) (w 0x2a6c4e94a3592fe 0x3d407987049557 0x14ac1e688689587 0x17ea434c1610a52)) (q (w 0x97464444ad895a 0x234c431897c84bb 0x186c221876b00d2 0x123c3c684910f0e) (w 0x1e4a431c79310b2 0x97c2594137826e 0x234431485fb11e2 0x142c12e815b0a56)))) (q (q (q (w 0x186c22187410aaa 0x1cf409b85550a16 0x12443c3848f0f1a 0x21645d38cd10e0a) (w 0x4de43185550a16 0x1c14221861b04b9 0x15446148ba719a2 0x97639e850b026e)) (q (w 0x1a40d388d706fd 0x21e40b887870686 0x14c428789a51472 0x1dac2a885b90a16) (w 0x20a209bc13704ba 0x2bdc1b6425d91ce 0xfcc552482994ca 0x218e177812287e7))) (q (q (w 0x134c43e884d01fe 0x11244bf84ef0992 0x10b45bd878d093a 0x2841fb84190846) (w 0xdc45e80830f2a 0x8ac10f867501ba 0x8cc3858077044a 0x2fc3c3822f0ed6)) (q (w 0x13ba46bc01d0f12 0x1e3424e897f13aa 0x1064211842d16f6 0x20c33880a107ee) (w 0x235c07e88bd01ba 0x87c004801d07e6 0x1dac119870b00ee 0x1e2405f8787045e))))))) (q (q (q (q (q (q (w 0x18c02e88c0885b 0x21e4029836a91af 0x9fc349818280a7 0x206440649a58502) (w 0x1daa406c3e907ca 0xe1453249d5930e 0x12fc219849118fe 0x14c43ca88ed11ce)) (q (w 0x16e41d683b10f12 0x256c32d8432870b 0x23b409b88e70f66 0x18a41d683b10f12) (w 0xe143c885b90f2a 0x1ece47f878c870b 0x23b247fca0f14a9 0x28142424a0f90a2))) (q (q (w 0x165a51cc8ed073e 0x2c414680e51916 0x112448b85fb009e 0x152c2d7889716f6) (w 0xd7c4fb850b0aa6 0x23b430b8b0f0f26 0xa3412f40b18c46 0x112448b84b30bf6)) (q (w 0x239c311861716f6 0xa3424640e591da 0xbc187425f8bf2 0x6cc0c680a10a56) (w 0x216c15181b1035a 0x66a0d6cb470c86 0xfd40e5866b011e 0x324a0cdc6231756)))) (q (q (q (w 0x66c10a81ad167e 0x97c2fd844b08ee 0x1e0a0cdc6230c2e 0x39420c819b14d2) (w 0x1cf40b8853d0686 0x1e3431189a10e16 0x182458787930926 0x225c47380b10f22)) (q (w 0x38c14040e591da 0x17842998c4301c7 0x182425a867b146a 0x8447283248337) (w 0x66c22d8025017e 0x277c29b402192fe 0x2dec21b83d50042 0xdcc2338917091a))) (q (q (w 0x12443c487310a1e 0x1e4c249878d0c2e 0x2c43c88609161e 0x23b43c1889711ce) (w 0x5fc05f86748043 0x2e5c3ac80fd02f2 0xdcc3c1802101aa 0x188c4d084910f12)) (q (w 0x1e4c47684930f1a 0x2c43c88609161e 0x149c2168b0a8043 0xa2c19986570736) (w 0x3f42fd859700ae 0x35423b80f301ea 0x2c3c3c9849106e6 0x225c47386230c2e))))) (q (q (q (q (w 0x19ac438417f91da 0x17e443d8b0d0546 0x1cf4010817f091a 0x23b444b88e70c2e) (w 0x20143b5402181ca 0x2d410f822f13ae 0x17ec2ba84b30b8a 0xe1c23a86990a4e)) (q (w 0x394010835906c2 0x1e4c39e889711ce 0x188c4768617161e 0x14144c98a348043) (w 0x12443c4837308ce 0x1e4c47684930f1a 0x2c43c88609161e 0x1bc40a38c2a816b))) (q (q (w 0xa9c2ba8a630a5a 0x8bc4cf85c5060e 0x842b083930ed6 0x143c0588791016a) (w 0x1e24587879312fe 0x23b4249878d0922 0x16345d587828043 0x26e415486391492)) (q (w 0xc0c18382c50456 0x3284473865705d6 0x268445e870b021a 0x185c31186090b3a) (w 0x842cc89f70f22 0x124c248878d0f12 0x2c3c3c988ed0e7a 0x21341548a488043)))) (q (q (q (w 0x1e24278897f096a 0xc1c428822b0b7e 0x195c3c182eb0606 0x162c2c688e71756) (w 0x16742cd86170e7a 0x182431186d90f1a 0x23b42cc89f70f22 0x18e205acb0f0f26)) (q (w 0x13bc26486570daa 0xb143da40e58c46 0x3942df830902ff 0x1b643c68617016a) (w 0x2c3c3c988ed0b32 0x132464d8656816b 0x1c841e9881103e6 0xcac65084230c72))) (q (q (w 0x188c47686170b16 0x1e0a072ca0f0f12 0x141413f85fb0516 0xbac1a185370bc2) (w 0x97432b848301aa 0x2d401080e511ce 0x268438588ed0c2e 0x182458787930c46)) (q (w 0x1daa072c0b10f22 0x28e41758561115e 0x2dec34c86570832 0x185c010873d11ce) (w 0x1e4c31189a10e16 0x23b40728449161e 0x39465088bc81cb 0x188c4d0870b0f12)))))) (q (q (q (q (q (w 0x3965878793141e 0x2e6418389970f05 0x2dcc3b58597045e 0x23b402b807700e6) (w 0x188c4d0870b0042 0x268a0cdcb0f0f26 0x171420183fd14c6 0x12743b5822f15f2)) (q (w 0xe641d086990ac2 0x2d4010850f0e7a 0x239c0cd8b0f0f26 0xc4c45f819b91da) (w 0x283c398878908b6 0x120c1a18536835b 0x171a0d9c4370bbe 0xccc0cd83f7085a))) (q (q (w 0xd8434c81030e0a 0x39431183730e7a 0x6cc0d684bb0e42 0x1824587879311ce) (w 0x2d430b80b10f22 0x283c3c488ed0042 0x227428f87b484bf 0x10642da819b1472)) (q (w 0x1c8412f8a6516f6 0x239c0d981ad0976 0x185c05a80210e7a 0x2684385878911da) (w 0x2c3c3c98a0f0c46 0x39405887910c12 0x16dc5cf8638816b 0x2d41d4858b1942)))) (q (q (q (w 0x188c4d0870b01ca 0x2d60588b0f0f26 0x1d7432d85e713f5 0x8405a878d0db2) (w 0x860588b0f11da 0x6f4216869116f9 0x63c3d787010a9a 0x14c41b980f301ea)) (q (w 0x156c10f88ed06be 0x1c2c117876b00ee 0x2fcc0e040b18466 0x87c0588783053e) (w 0x8bc3b580770ab6 0x26e2058c2330e16 0xbbc17a8657136a 0x31c183830905d6))) (q (q (w 0x843c7895b0f12 0x2d631188ed0c2e 0x1d3c18382f30f05 0x11f43c689cf065a) (w 0x2d426f88e708f6 0xd7c30b873d0162 0x15dc19140b191da 0x19dc50a85170d6a)) (q (w 0x19d40358003017e 0x182407e8759102a 0x1e3c06a83730a0e 0x84058879112da) (w 0xe11782330456 0x2f2c35188cb1371 0xc245228815054e 0x18242838003060e))))) (q (q (q (q (w 0x25b43c780b10f22 0x27543c440038042 0x1684044855b0dee 0x16641ed8791157a) (w 0x17142e485050a0e 0x2c60e285791796 0x2d64dc810d1179 0xa9c044878905ea)) (q (w 0xc18483070162 0x23b4010878f12da 0x1e242648a0081cb 0x1a944dc80b507a2) (w 0x3943c88609148a 0xa9c3ae878d0162 0x1e3c183830905d6 0xc476861712da))) (q (q (w 0x2b7412e40b18042 0x2d647684430922 0x5c42de86a70379 0x1824283853b1066) (w 0xe341a1835f0f22 0x1e3c473825d091a 0x23b430b802112da 0x1dac03b821f0006)) (q (w 0x396119870b045e 0x28d419085bd1449 0xaa42f2843b12f6 0x22f408689b9055a) (w 0x18242838a1b102a 0x1e3c1b988ed08ce 0xc05a878912da 0x2c4112822b0042)))) (q (q (q (w 0x25bc3208abc8337 0x156c405848d14ae 0x12fa0d6c61706be 0x66c3c681b389be) (w 0x108c0d687910383 0x23b407283a90772 0x1dac03b85b90006 0x2c4119870b045e)) (q (w 0x14c40e041ad858a 0xee41d485b911da 0x202c196830e8383 0x7043c8835f02ea) (w 0x1dac03b873d0846 0x2c4119870b045e 0x70647681ad0896 0x1e442ad85af1579))) (q (q (w 0x122c3c6897f0336 0x17d422481c116f6 0x2d43c488ed035a 0x2c4117876b0006) (w 0x2140898c368337 0x22f405080a3113a 0x2dec20c89790b6a 0x39432b85f90892)) (q (w 0x188c30b873d11ce 0x87c00180b50f12 0x1c2c117876b00ee 0x252072c8ed0466) (w 0x2845a3821b02ea 0x108c1d48077010e 0xbcc14c878282eb 0x5d405086570096))))))))) (q (q (q (q (q (q (q (q (w 0xbac03b88bd010e 0xbfa0bac4230752 0x13bc27683fd096a 0x1e420d6c97f0992) (w 0xd0c1af85991352 0x5d40d6848d0cae 0xbac3ae878d01ca 0x1c2c3b5819b0606)) (q (w 0x8ac1128233045e 0x843c780b1043e 0x188c47686170b72 0xe00180b50f12) (w 0x2aba058c6171405 0x1e4c476878d183a 0x23b43c684df0006 0x86439e8b3e816b))) (q (q (w 0x188c47680b1141a 0x39600187930cb2 0x83c4088c450e41 0x196439e85d70b9a) (w 0xc3c985850842 0x2d44768add0f12 0x27b460488f882eb 0x18244ff899309de)) (q (w 0x158c2ab876b0f22 0x161456e878902ea 0x39426488e70772 0x1e3c1b988ed0cb2) (w 0x2d400187930042 0x8601a8c428007 0x2d62d484e50161 0x3965318c470a31)))) (q (q (q (w 0xa5a0bac369157d 0x66e30f825b01e6 0x1be037835d1701 0x6b6197844708c5) (w 0x1e1c0e0c0030f29 0x9760f085188437 0x37c47a861f0f05 0x76c183425f81aa)) (q (w 0xbfe06f8782853f 0x205a190c33b1479 0xc8e181830703b6 0x2872192c2f301be) (w 0x29f43c9832d8cb2 0x239c3c6821b0f2a 0x221a19dc4c909be 0x188c3288b3f0432))) (q (q (w 0x1742698412871b 0x101c53e812f00c6 0xee419d86170886 0xc3c3832d0f26) (w 0xe3432d878d0f2a 0xcec30b873d0f2a 0xc8e17983228727 0xf4606a80f50f06)) (q (w 0x2eaa1edc6590719 0xf6c3ca4413909e 0x1cf430b833b085b 0x97c63584fa8877) (w 0x7041c28787091e 0xcec228843b0f26 0x28410b809484bf 0x28f42cc802f0cae))))) (q (q (q (q (w 0xec4086801b16ce 0x40c2288385093a 0x31dc02b8a7d09a6 0x19c38580690ed6) (w 0x97c3c68407025e 0x185c39e843b0f26 0x12cc08281c10f0e 0x28a10bc4430676)) (q (w 0x134051c0a10226 0x31dc10b83d1091a 0x19c034870b0ed6 0x1e34203812f00ae) (w 0x12cc1c2810504be 0x1e1c30b844308a2 0xcec21d87930382 0xf441b341138e7a))) (q (q (w 0x85e19d86170886 0x3dc32b85051951 0x2d9c3b3859917f6 0xc843c7896d0f2a) (w 0x11444dd80a70036 0x29f424f83d5021a 0x101c097805d00c6 0x185c221843b0f26)) (q (w 0x44c5bd878d042e 0xcec0e087870726 0x97e48e8766842f 0x85c24683678686) (w 0x11443c68a7d093e 0x1e1c08686170886 0xcec21d87930382 0xe4c0898b7b07aa)))) (q (q (q (w 0x23f406a8c6a842f 0x85c247894f07ce 0x185c221811316f6 0xcec0e087870726) (w 0x44c31187948227 0x4bc02e899a8227 0x1e4c2038a7d09a6 0x1e5400183db0f0e)) (q (w 0x110c3c684b7097a 0x1c8439e833b0c2e 0x41c3ca41138226 0x85e19d8113091e) (w 0x2dec1f686d90f29 0xcec1f38393042e 0x222089c1130c2e 0x2e0a044c3310e9e))) (q (q (w 0x18242838a13102a 0x142c2aa866a842f 0xe160648a588677 0x186432b85f30525) (w 0xacc0f4820a8727 0x24fc22580f68417 0xf4630b84df0906 0x15342a7850b0ad5)) (q (w 0x16fc1a181a902e2 0x6741b98c0106fe 0x2c741e941a980d2 0x314634878687cf) (w 0x35c06e8c748877 0xc2407e822708eb 0x35c5d044778606 0xbd4177866c88fb)))))) (q (q (q (q (q (w 0x1f5c0a487e28917 0x131c1d184c0897f 0x18741b186e28747 0x32140d686f28983) (w 0x9ca263c50b0982 0x13ee0b2852903ea 0x154c299c2530a16 0x754226862c8ad7)) (q (w 0x165455b86ef1862 0xb0a2cec61d0ed2 0xacc39245a990e2 0x112c05985a904d6) (w 0x22c4129861d0bf6 0xcac2958c9f03aa 0x131c12987690b3a 0x142c2608c850de6))) (q (q (w 0xa6a263c56b0aa6 0x654422856b8432 0xacc2d4459d8c3a 0x94c285861d0536) (w 0x111c2f881cd002e 0x9ba2d4c0b30896 0xa1612982b3050a 0xcf42ca8ab70031)) (q (w 0x9ac2958529079a 0x1874161894d05aa 0x17c40e6800b0a16 0x1134059844b088e) (w 0xacc14285a88567 0xa1445885fa850b 0x5c30e850b04a6 0x752142c1cd03a2)))) (q (q (q (w 0x94c285819509f6 0x62159c285002e 0x1f8a161c8970c4a 0xb0c59387d70eae) (w 0x3cc059836b0bf6 0x13ec0ea859d01aa 0x1eb42a4834307da 0x4400b82850566)) (q (w 0x2ce129850b0c3a 0x255a142c9d90f95 0xec413981d5089e 0x3214294836b0b06) (w 0x9ca159c00902d2 0x229c3b242c39122 0x11363b4813f1382 0x9cc2ca82d503a9))) (q (q (w 0x14ac294833909f6 0x65c18681690566 0x15242a388450282 0x2cc129850b0c3a) (w 0x2dc4488c368567 0x28bc31185b110e2 0xacc129850b0cca 0x1a44260833c816f)) (q (w 0x1654446852902d2 0x22c42fd844f075a 0x2cc129850b0c3a 0x14cc15985a3016e) (w 0xc34642836a816f 0x16cc2ce87ad00a2 0x94c28580b7032a 0x2de22682b30166))))) (q (q (q (q (w 0x27043b289851215 0x23440d180148567 0xa6c15e85fb088a 0x94c2a2836b00a2) (w 0x142c3778a8b03aa 0x169430e80b70566 0x1b9451386e08347 0x65c0b8814702d2)) (q (w 0x14ac475830a889b 0x151459c844c8a8b 0x2cc0d1854b032e 0x187405b82b30a16) (w 0xc340b485448347 0x142c2a48547032e 0x187405b82b30166 0x16762cb86f8889b))) (q (q (w 0x21c22d4c54502d2 0x1eb4028829b09f6 0x94c28585a9032e 0x187405b82b30166) (w 0x149c2bf84c68567 0x113415981a3065e 0x16a205bc50b016e 0x13041af888f10f2)) (q (w 0x2dc23380b30a16 0x25040b88a268347 0x5a4370830d0dca 0x15142d4814702be) (w 0x68c28580b70166 0x231c16486e08567 0x15242e583430626 0x24bc43f87490a56)))) (q (q (q (w 0x4fc0a089c10eca 0x142c05982b3001a 0x1b8a0a0c1a30c3a 0x16520d1c61d06d2) (w 0x14a400782d50b4a 0xc2c348833904e6 0x15fc37942b38a16 0x149c0b4801b0df2)) (q (w 0x75446282b30a56 0x151c43f81950a66 0x2cc129861d0a96 0xace28580b70346) (w 0x6542d3862f0b29 0x231422481d50bf6 0x14a419c8273001e 0x14cc18681690a56))) (q (q (w 0x68c05982530c3a 0x2dc15983650a16 0x4fc1748ad28167 0xacc1af80b3001a) (w 0x142c05b81a30282 0x2de4e087648167 0xd944e886251001 0xda4186844b0bf6)) (q (w 0x94c0598551016e 0x21c209fc61d0a16 0xeb409f41418b1e 0x22c40b2852c827f) (w 0x4fc00c814105f2 0x2c342fd88c70626 0x187418680f30896 0xd0c05b82530a16))))))) (q (q (q (q (q (q (w 0x1dfc1b283690a86 0x154c2a887c70aaa 0x1544400413f8166 0x112445441a38166) (w 0x3c19c89448567 0x5a40d182b30593 0x94c285861d027e 0x5a4164413f86ca)) (q (w 0xba62258a2e8593 0x187415982c90036 0xd941b482530a16 0x28cc441444d827e) (w 0x94c3b88231028e 0x102c4708380898f 0x50458644c7898e 0x4ec019801b01e6))) (q (q (w 0xc4c0d581470a5a 0x1c2448d822f118e 0x142c03e84c70e1e 0xd0c2aa855304a6) (w 0x154405b854306d2 0x59462f41418166 0x94c0798b0d10e2 0x131e0598551016e)) (q (w 0x207404c809b0439 0x9cc16288d9160a 0xc340b483390066 0x94c0a08087098e) (w 0x150c29f8551016e 0x2661d683690166 0x5a419c82bf04e5 0x3cc23f830d0bf6)))) (q (q (q (w 0x142c30e82930536 0x150c2a880b704a6 0x113404c83690166 0x2454139409b827e) (w 0x2cc12985210b1e 0x26c09f844d0132 0x5a419c852c8283 0xaf408480b88673)) (q (w 0xce400d844b0bf6 0x94c285861d0282 0x113404c83ad06d2 0x14b204cc09b027e) (w 0x267c3b8409b95ea 0xaf607e88e10283 0x112419cc6290bf5 0x94c285861d001e))) (q (q (w 0x2e2226c09906ca 0x113400d844b1482 0x4fc1b482530c3a 0x10fc23840998132) (w 0x1acc35d869d181e 0x9c171840107f6 0x8bc4638bbd074a 0x1eec3e583430c16)) (q (w 0x15542a9850f0ee6 0x21c205cc0990166 0x2cac05b825311ba 0x2cc2a8854304a6) (w 0x3e602880f8827f 0x26e13582dd0135 0x5243ba8bbd0f79 0x154c0a48775045e))))) (q (q (q (q (w 0x26c15f426b8aaa 0xcf4135814704e6 0x29bc2fd80f90016 0x1441b583a90762) (w 0x15442a982530a16 0x4fc04c861d0166 0x231c3de409b8172 0xb6443840f98eea)) (q (w 0x154405b82b704e6 0x26c14d80b90132 0x94c30e80b30a86 0x26c0a3826a8137) (w 0x26e04c80b30172 0x1f5405cc1490fc1 0x2cc2a880990136 0x15545a5877e8133))) (q (q (w 0x2cc2a985510f8e 0x26e05985510fc2 0x4fe180822f0f01 0x87221fc2eb0062) (w 0x1441b583ef116a 0x154c129843f0536 0x187404c853f0aaa 0xb1404d80b30a86)) (q (w 0x184c0f980a0887f 0x23c415c830903aa 0xf94521830d00f6 0x1441b583a907de) (w 0x154c129850b0536 0x2641c882c50136 0x22442aa85430c3a 0x2cc2a880b7087e)))) (q (q (q (w 0xdac175813e86d7 0x1554162843f1122 0x26c0598551016e 0xdae0188780827f) (w 0x2640598555045e 0x148c23143e58136 0x11c421b83ef84e6 0x182c1a1825301aa)) (q (w 0x4fe0598099027e 0x94c09f88490535 0xf9430e80b30a86 0x1b345a885c4827f) (w 0xb8c29686b30aea 0xe940a3802707f6 0x8bc1898905177a 0x4fc3ba87bd01f2))) (q (q (w 0x154c28585310a1e 0x26422883430aaa 0x118a013c09b0166 0x19cc520809b866a) (w 0x110c190830d01e6 0x187404c802706d2 0x2cc2a880b704a6 0x266221809a804f)) (q (w 0x12c404c84e50031 0x9c0798673091a 0x142c12984430bf6 0x6c37c40998c3a) (w 0x1234323854e8137 0x3e630e80f5032e 0x3e419080990135 0x142c30e84430bf6)))))) (q (q (q (q (q (w 0x9c059855104a6 0x59416d82728133 0x1ac40ca856a8137 0x2dc129861d03aa) (w 0x3e601380b30aa2 0x4fe3bf88f90e31 0x59413982d90211 0x19cc16084b101f2)) (q (w 0x142c30e88f104a6 0x4fe15e813e8213 0xae40ea89470d61 0x94c42988dd057b) (w 0x9c0598551016e 0xb06285861d11e2 0x9c14480b716d9 0xae405985510212))) (q (q (w 0xb04285861d11e2 0xfa42348130874b 0xafc050809d066a 0xe9416c81e903e6) (w 0x1ec05788f1088e 0xa242a783f30016 0x9c285861d0582 0x42406a813f0022)) (q (w 0x2cc2a985510aaa 0x2cc223825307de 0x1ec16283ee80f7 0x1ee059844704a6) (w 0x65c2a7862916a9 0x7d415f84390616 0x18740b2827305b2 0x154405b82530a16)))) (q (q (q (w 0x27603d80270166 0x3f43e480690f01 0x15542a980f901aa 0xae41f740af8166) (w 0x94c2fd80b3015e 0x17ec04e861d0a16 0x27630e850b04a6 0x1ac40ea85b30e8d)) (q (w 0x27431286270136 0x9c0598551016e 0x187428582530bf6 0x237415e826e813b) (w 0x142c30e85fb013a 0x2cc2a880b704a6 0x244c358409d804e 0x2cc2a880b70c3a))) (q (q (w 0x232c35140af804e 0x5043ba871f01da 0x1f1a076c309045e 0x4263f0877f1696) (w 0x8bc076860b0ee9 0xc2417a81d90212 0x9cc16282d30606 0x1f22076c2a5028e)) (q (w 0x8bc5de87bd0062 0x4c41b587748263 0x154c12980ed0212 0x26405985510aaa) (w 0x266057809d086e 0x26404ec1651689 0x5204cc50b066a 0x65c2a785af14a2))))) (q (q (q (q (w 0x142c1298099004e 0xb5405740ed8c3a 0x10e452182730b1a 0x264076859d02d2) (w 0x2cc2a882530a16 0x2f0c586407b80f6 0x9cc162830105d6 0xa6a04cc22f04a6)) (q (w 0x5940d2817110e2 0x2dc129861d028e 0x3e2057c0b30aa2 0x26415b82d305b2) (w 0x94c34480af04e6 0x154c3e481a3045e 0x237431540998166 0x15543c040af84a6))) (q (q (w 0x1ec3eb80990166 0x6541448c408133 0x153c2d982c281db 0x16740b482c901da) (w 0x142c30e82b301ea 0x2cc2a880b704a6 0x26ca076c099004e 0x1cac1178bbd05ba)) (q (w 0x52406387e10f7a 0x1eec5a587ca8213 0x1dd2084c2530212 0x4fe3b981318292) (w 0x154c07681098212 0x1ec05985550aa2 0x3cc08440ed8132 0x15542a8855301da)))) (q (q (q (w 0x3b604c807b0166 0x6416d896f0139 0x189c27984dd01f2 0x24642fd848d0936) (w 0x3b408482b30896 0x15442aa802700f6 0x94c04c80b30aa6 0xa6a04ec61d0a16)) (q (w 0x16740cb854f0c96 0x42415984e50592 0x1554013807b01da 0x26405985530aa2) (w 0x27430e850b04a6 0x1d7404d8870813b 0x42404e84850936 0x9c03d809901da))) (q (q (w 0x154c2a88555016e 0x1c9a013c2530166 0x46421d80fd11c2 0x73421384f714d6) (w 0x320c016816b07a6 0x125c24c88d10a5a 0x5401380d501ea 0x18742a585531672)) (q (w 0x15203dc1970a16 0xf4c213807d0126 0x15451e849880ab 0x153c2d8854b0aa6) (w 0x14b401681970c3a 0xb659c80270a16 0x1562fd86490535 0x1ec00a88d10059)))))))) (q (q (q (q (q (q (w 0x21ec5b7402d8b3a 0xb424b849b0546 0x154c59c802700f6 0x65c285861d0a96) (w 0xa8c149402d8b3a 0x163c0ea887104b2 0x2ce42a785b1005a 0x65c013850b0c3a)) (q (w 0xb605b859d002a 0x327c0ad88cd03a9 0x1ee30e855515da 0x1ec151887b08c5) (w 0x144013849711a2 0x1f60cb836906c6 0x22f43b9891b1165 0xb405b807c8127))) (q (q (w 0x9ac3f0402d8b3a 0x14b41ca81470f96 0x21c42c784bf0a4e 0x2dc013850b0522) (w 0xa8c0288369032e 0x24c142407d804e 0xa8a049c10b101e 0x2840494099804e)) (q (w 0x142c29481e71906 0x24e1e783cd0792 0x207433083950509 0x27627381330c9a) (w 0x12fa059c65b097d 0x17cc04e80b31736 0xe4431c84be813b 0x24c29f809d0142)))) (q (q (q (w 0xa442f9825905f2 0xf341e780991242 0x65c30e807d0792 0x1241b18369002a) (w 0x9c2ce804d00a2 0x1362fc845c8093 0x234402682a318e5 0x2dc013861d0092)) (q (w 0x234403d402d805a 0x14a40ad8c888093 0x1ec02a83cd04b2 0x2e1c2aa850b0c3a) (w 0x1440168049089e 0x540cb80b706d2 0x94c151402d8b3a 0x205a024c29b0522))) (q (q (w 0x15ea026c303059e 0x95c2cb40558186 0x1ee13a816904de 0x5c48389c70ea1) (w 0xeda03ec013001a 0x5140a182b31592 0x52437e89c10eca 0x2d400b800d0026)) (q (w 0x188c32c86fd0c2e 0x1f43a687690292 0x1d94009800d002e 0x2c44419400d9382) (w 0x2492009c6090d6e 0x10c0754093825a 0x39c5e3827b0eb2 0x27630b89ac8133))))) (q (q (q (q (w 0x2ce13f81830501 0x3b602e89e30d19 0x1e4207cc65b0719 0x16e42cc81a90a6a) (w 0x4664c38a9c8213 0x4ce3c781471331 0x55434386cd0b41 0x5040f084768283)) (q (w 0x142c09985c5040a 0x8bc5de89050f22 0xc6c1898a790f1e 0x1a41c083fb06fe) (w 0x137c42483928267 0x14bc2ba85c50b32 0x14c45dc85690f06 0x1e3c189878d0266))) (q (q (w 0xdcc53c837f11a6 0x67422885130b72 0x51c482817100d2 0x422099c22f177a) (w 0x14d41ba87910c36 0x462084c5c50b92 0x2ef4099810903c6 0x144c11782a3120a)) (q (w 0x14f2084c19d08a2 0x141449441338302 0x50e47687948283 0x2da0a2c93d016d) (w 0x136c0834155930a 0x5ae272880c820f 0xad20c1c6030c61 0x15bc05741a3868a)))) (q (q (q (w 0x6a63088b96815f 0x2d820e9c61103a5 0x187451d41e3877a 0x7a630888fe83cf) (w 0xb92002c0690009 0x1a423b41f3995e 0x27c106809483eb 0x7dc08b409f814a)) (q (w 0xd0c43c40a58276 0x19743148ce0822f 0x1864438895e8277 0x816006887083ef) (w 0x17bc45882090a91 0x3c2ce42098c2a 0x1f9444487e6841b 0x9ae0a487ce84af))) (q (q (w 0x1452142c3ff0f89 0x3cc4c642b583b2 0x14aa15bc61f0022 0x9fa15cc5530666) (w 0x20ea15ec2a9054e 0xafe30d850b0aa6 0xb0630b84df159d 0x1f740a480310fa1)) (q (w 0xb3e44e86388587 0x7360e681d10485 0x90e3c080310ee5 0xb4e10182070a79) (w 0xb561c082e306fd 0xdfa0b5c16b0a01 0x2b7c34c42e3975a 0xc062228aa085cb)))))) (w 0x18dc0e70645 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026920227353051177),(1,139101711269940),(2,3800470679781305139209),(3,495452590638030889),(6,163),(7,119860593524869),(9,13503521121745284743238),(10,119860593524871),(12,119860593524883),(13,968354193227153521),(16,27448631381),(17,3221561349),(19,127008962437301),(22,4868350302393597628638938247872644),(24,16980287575),(28,1139537711398051893),(32,139104395632813),(36,9076653868810889379990),(37,13825794191),(38,34088551686166),(41,8892371100950370828488),(42,1787976883573596178),(44,16980516926),(47,328789163828887559),(48,55528558764037),(55,69218862422775455957721223),(61,8449455563656137850993),(62,1745059),(63,69823878703367138647023751),(64,16980517052),(68,69823399142073764716929186),(73,1085491220153868433),(76,391859351230799900),(77,1139536611954278573),(78,123709488275606),(79,62871743399174749788635270),(81,62870636581025026227159176),(82,9298240007364391731357),(86,2393579379407872094343848624570387),(87,101167352160406),(88,1139543212849610967),(89,727944410174865749708068012038),(90,139104395911375),(91,1966243),(92,131955757547605),(105,4169419077551936315400),(109,6789226072426266509462),(113,531454995955236871),(114,63778452963373),(117,26297235908875983100362756),(118,161084158320649),(120,56630687752199),(124,1139545960756265122),(129,1126021967331434643),(131,139103322202328),(132,6641336820027475001385),(136,743157717439127620),(137,968391029953372212),(139,132506655170631),(140,46732465766441),(144,60480052568102),(147,6308741139),(151,74357129229057795260227592),(152,117659019157544),(153,5963320610572122838348518360678406),(154,77380107892408975294390422),(155,8523427204580276338740),(156,30240126844950),(157,132506655138011),(158,34088551882790),(159,117661972627496),(160,9076870067981147463751),(161,14362771508),(162,15571148963),(164,712789),(166,454917444138770437),(168,10773132750418941878276),(169,10773348923201055662084),(170,125908377215139),(179,8707908163811694452869),(181,77379554490087315441574048),(182,1026915284316102788),(183,15052998081041377378381),(186,8523368657784918950023),(190,1013428127752855750),(191,16980475965),(192,10846928735012546469894),(193,486445391383535689),(194,10847144912193109417993),(196,1139527816062607517),(204,609138438975003871658447847592),(205,968375087236694163),(207,47833655205929),(209,436896997912944662),(212,495452587550883862),(214,125908377215123),(215,200118431785009),(217,9335133491666540486862),(218,77380586962747860722294825),(219,8302034751047320445073),(224,13490356276),(227,252556090025577527100190015492),(228,609138438975003871660595593416),(230,131953946140840),(231,55530236723205),(233,4058747614811174461495),(234,102266259734690),(241,3431499767861364768796),(243,594283158466672309414565298359),(244,463924641380319239),(246,636377653311096785366848798888),(249,633899657907494087653540135068),(250,40136201281540),(251,9445818455307559731362),(253,287232618106990083076927111196),(258,12819292332),(260,75868876875959185482023074),(261,105016045478050),(262,8855419053362740609158),(265,105014636109975),(267,31133566358615309953417220),(269,12080185396),(273,385041),(280,62125158727697),(284,8892168410377017901201),(289,92364815892520),(293,34155475169369097972916270),(296,274745968568901640),(299,69521647351997886754103337),(302,4280131069390273093677),(303,28110846098318650583334940),(309,125358553464919),(310,8744788123567508594866),(316,292188005152419547238335954948),(317,34088551759894),(321,1122326),(322,53332018831433),(328,855785096552431766),(332,67708074096648892068585638),(335,4161249325),(343,33538191892486),(344,62125158744100),(345,9335160511064878801074),(346,4280131069392286261293),(347,569519521387309359252769267859),(348,8523427210626784854149),(350,531458295094239254),(351,1040457422434017446),(352,1013428677844287623),(353,139103657705574),(356,76473007717344430653874309),(359,9335178530957926088861),(361,531481385576685615),(362,97926681115942210632744964),(363,40136872099845),(368,70126220901793330300764310),(369,222854899623056137107407962118),(370,4564091872093495685051753457533088),(371,138001058799772),(372,9335070433022601216147),(383,100067638149143),(384,1031448024424554697),(386,4899266567),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(394,1139534412461129885),(395,4169419074803425943564),(397,712759),(398,64877494984723),(400,125908511531141),(402,55),(406,16980517069),(412,1108009767845642418),(413,1139537714687090857),(414,954875284611965060),(415,29140279697416),(416,1026937276964839556),(419,4353895526038445301828),(421,4990047236500455050183853022150791),(429,8781695141206782714022),(435,60147491025595662605033500),(438,1035941177416278150),(439,508936997549875206),(440,1035950524204638342),(445,35062833720452264814215177),(450,26374217734),(452,8707894637619850805385),(454,1153060609338359970),(455,828762948696850582),(458,139103724535895),(459,8560262142083443753095),(465,1567305453124878364),(467,224306412503116),(469,923326993851793540),(471,932334193106534532),(473,9298244508218461790415),(474,986377388634980484),(483,454917444139032612),(485,1044961022799651021),(488,8302007728899599286406),(493,1139545961830006946),(494,53332622827535),(496,1139548158437138620),(497,62128782958640),(499,584376917884737610024945615016),(504,17531453724441157293981700),(505,16040190086),(514,62126568169521),(516,30239321464838),(520,626470504595802700874704461969),(521,75566756056459235562979490),(526,40135731576873),(534,9076883573833167290420),(538,137455463973027),(554,3691323399),(560,118761551593619),(566,51682885550102),(569,6510272582),(570,34637569253380),(574,26642407428),(576,122608969900183),(578,999917878962077846),(581,26105864236),(595,74357129229057795260227625),(596,1783478785128644684),(597,828761848849604741),(598,9076816020391130185906),(599,1040455223679312073),(607,16913187028),(608,8560329705973458854023),(609,1031427681043259561),(618,98531217871284160220946438),(620,9445872500154771898583),(634,531476439183843350),(637,8560320698772861894829),(644,1139545961830031567),(646,15436906723),(648,74356280566225577106915463),(649,117661972725812),(678,1071984270166769830),(691,117658213859381),(694,77380587593317786634698909),(696,30829748429675369062522886),(697,62128917159965),(713,1080994217999302828),(714,1135039063399170220),(715,80273342496881),(718,131951194325124),(723,74357830281905344559308966),(724,4868352778273971378819967776604294),(726,16980295843),(731,1080995317645164718),(736,65894242622850079749456006),(746,53331481927709),(748,70125999540869394259697826),(749,118211795820677),(750,4353823453049633685526),(758,999917878962077875),(770,4169369527510876217373),(771,222105241526313),(777,92368641335345),(784,139104396026081),(789,6789226075725002719382),(793,9445872513900076630225),(794,1153060609002537133),(798,1157556511042060466),(799,14362787959),(809,140753462083774),(810,1135032463845400645),(817,213856219611140),(819,216055242866692),(820,4161183773),(821,9335097462319832473769),(823,222652312633348),(824,224851335888900),(826,21762140573662811898560516),(828,3350793),(829,1837521980522930254),(830,3186959),(831,16980517037),(832,3099287206958534279172),(833,8892371097102147199144),(834,3318043),(837,3252517),(839,3350821),(842,3252519),(844,8043748802220925706402),(845,7971279163146842526344248188829734),(847,217707194990636),(848,216060075294796),(849,222105241501740),(850,224854020571180),(852,619041958920279965994392551591),(853,30829748465705265861550086),(855,981902380337037398),(860,3318085),(862,9445818460806795624557),(864,3252551),(865,981902380739707084),(867,222657145061452),(868,71939609662750368669941926),(869,217709342736460),(871,491579),(872,53331213451281),(873,1548350),(876,139104194666711),(877,131953475846229),(880,756685010740740136),(884,954843394345042004),(886,3285357),(888,4021840609816753848364),(889,138548264091780),(893,9334903782244068171938),(895,819735405523927094),(897,1008886589873487968),(898,810728206269186100),(899,139104396042430),(910,16979877973),(923,132506252411087),(925,1139543212379529385),(927,1139543212245295261),(928,1044962122311327951),(929,76473413554725100480798930),(930,1013427027636928646),(933,9335137990865302495394),(935,7932987261437885997188),(937,495452589698629654),(940,180229),(941,9445872511701120172207),(942,139103322169534),(943,8892393620595224207441),(944,5838921781),(945,77379443638467942919012514),(947,3431499767861163425820),(951,463918595274473513),(958,508967237274173517),(962,454900949786730537),(971,3557163037),(978,52232104517700),(981,56630687899703),(984,17181941933),(985,7933059326179957014580),(986,16980476092),(987,15302557813),(988,2353009607533532761797753332678692),(1001,34155475169369098375569457),(1007,108308271325257),(1012,1076480171736342663),(1016,47832446869511),(1019,6510272567),(1022,508950742586228783),(1023,609136625549358428175966994583),(1025,491575),(1027,9076653869361651949718),(1028,531481387455291399),(1032,53332622876701),(1033,71939646596753318401589398),(1034,531481387657347079),(1035,34088551809046),(1036,140753462083795),(1037,117661972742198),(1039,51682885394454),(1040,508967237811183693),(1041,531458844581601302),(1042,47832917008437),(1043,17181941996),(1044,609136020754375712235035672776),(1045,47834259308599),(1046,17248821360),(1047,515045322516465967765447049350),(1048,1067452075250319412),(1049,531485236082286662),(1050,1085494517279801510),(1051,17181941948),(1052,139103321890989),(1054,7969961829224622252167),(1055,968391031967555785),(1056,140754468831420),(1057,16980385980),(1059,118761551667401),(1060,1564720),(1061,9445872503450890420381),(1062,3320765255823988736044),(1064,125908511531209),(1065,103366442524819),(1066,7933005284632488460420),(1067,55617081735402543207481477),(1068,14497276117),(1069,855785096552530070),(1070,77380476935315260978020374),(1071,1153060609606459549),(1072,1108016365452378302),(1073,32437338030094),(1074,8892371076209278525576),(1075,1153060609002676412),(1076,623994323909329235072704127109),(1077,571989053461507392895953584260),(1078,8781695141206178586793),(1079,1139534964633034933),(1080,105015642783906),(1081,139103254085719),(1082,522474188402360356),(1083,1044962120432017583),(1084,132506655170758),(1085,950360688727212182),(1086,1139532766213980314),(1088,7932928714643804045462),(1089,7583793169),(1090,8560320698775009566884),(1091,1153060609338491102),(1092,463926291520200745),(1093,56627600588807),(1096,1139514621721690274),(1097,522450545815232548),(1098,30226466255621554296102916),(1099,9335097462319832735945),(1100,9335160511064274591891),(1101,531458844581601318),(1102,1139514621251829917),(1103,16980517095),(1104,9076798001594171441302),(1105,9224412492627606724791),(1106,454892702644117542),(1109,62128917282889),(1110,9445818464106941382829),(1112,138000387637410),(1113,712712),(1115,1237000),(1116,62128917299217),(1117,125356405981269),(1118,12080873557),(1120,218254266122244),(1121,2751643665),(1123,40136872591401),(1124,8412616116498780954676),(1125,27179327494),(1127,846777897297813668),(1128,1031444175731146949),(1129,508960089106333737),(1130,8449437548707872874653),(1131,218257957208073),(1133,131951865233493),(1134,101167217918125),(1135,71333560125763489279221905),(1137,14966071388),(1139,1004420928095289396),(1140,1153060609338491070),(1141,8560320698775009263749),(1142,139102583685172),(1143,454903698095939622),(1144,9224480046622218576019),(1145,64874877460518),(1147,74357719556380712880103558),(1148,4026867729),(1149,178676478173188),(1152,522476937181290532),(1153,9445818464106941358256),(1154,40135395975206),(1156,531485236082139206),(1158,100066027806774),(1159,62127306489873),(1160,51133398310982),(1163,120410953269398),(1166,51132458672198),(1167,463926292258414633),(1169,855784546461073558),(1171,569516195697485668369336287366),(1173,62127306473489),(1174,950368930701697046),(1176,277329702366427932968436203593),(1177,139103321333801),(1178,9445818460256838688944),(1179,139104396026044),(1180,463918595878494230),(1181,31132385744477693917077543),(1183,1013428677844189334),(1185,1031425481885761669),(1188,77380587359119061139497122),(1189,1085494519158989001),(1191,1013428677844287638),(1192,75566940523902166983606320),(1193,1126035161671917631),(1194,131951059410985),(1196,846767450393649285),(1197,1040453574143418569),(1198,9076770979996205498439),(1199,77380329338910101019656354),(1200,7583809553),(1201,100617462030469),(1202,35667591602512827207032873),(1203,16913301621),(1204,29319919532424863888818204),(1205,109963377180735),(1206,15302295669),(1208,1085494515803168934),(1209,64877025083411),(1210,454896551270432809),(1211,15089968124883896418308),(1214,508960089106317320),(1215,62128917225549),(1216,56826302738913760392159300),(1217,31131979875570177766735876),(1219,26642915369),(1220,218256749289476),(1221,1837530776884428881),(1223,56630687899667),(1224,9335178504565552709680),(1225,6510305365),(1226,1639370194458222636),(1230,1139548160047554717),(1231,7583793193),(1232,1139548152262303761),(1234,970580657874800283588296359942),(1235,64875347238931),(1237,807172572984494191654445105224),(1239,522470889196527684),(1240,1153060607727689918),(1243,1335381),(1244,2250764014361342476316),(1245,3099287206958198734852),(1246,118211795894473),(1247,4899397673),(1249,450608),(1250,3020234781),(1252,138001058799780),(1253,954843394345041973),(1254,9335137992516583219381),(1257,531458295094239270),(1261,4899282966),(1262,393263),(1264,14430150857),(1265,27179786246),(1266,16912711765),(1267,6510215247),(1268,1837530776884428879),(1269,1126030763626258622),(1271,103366241091748),(1272,8560262142083443769477),(1273,4132561614353581309989),(1274,4132561616003654074417),(1276,30239858483222),(1278,531481385576587302),(1280,9076798001594171465878),(1282,1237129),(1283,8191327264457543311495),(1284,69823657410009289765077124),(1285,1135025315879510148),(1286,1139543211775811774),(1288,1139542110049312935),(1290,522476937315917860),(1291,59380540940324),(1292,8043721778971679006760),(1293,531481387456012367),(1294,140754468872397),(1295,6789217068525882196125),(1296,1126024165750923445),(1297,8892375605650248040624),(1298,522476937315917892),(1300,53331616145476),(1301,4899127303),(1302,3431499764562493751300),(1303,1139534964633034930),(1304,4132561606655657517102),(1307,1153058960069877823),(1310,14430150852),(1311,3691372566),(1314,64878099079215),(1315,1787957642321526821),(1316,7919296562),(1317,1067478469435760772),(1318,6510207049),(1319,98531217821736868141146180),(1321,56628540227631),(1325,8560118005452541853745),(1326,4169401059305471795229),(1327,609136625549358436973267959942),(1328,4026900497),(1329,892973),(1330,120411020517574),(1331,722992045518114597826852093956),(1332,450598),(1334,6510313559),(1336,4899397639),(1337,9445872507299181199522),(1338,65894242622850078675615876),(1339,8560329707622524969126),(1340,454910296508121096),(1341,131404995559591),(1342,62128917299273),(1343,62129655521297),(1344,4353940564784773193801),(1345,1085497268072390693),(1346,1139548160047677613),(1347,14698586308),(1348,2069021197763733339731811557851140),(1349,8892375604550803300525),(1350,8855193813450605797416),(1351,6510272592),(1352,887265758219247657),(1353,69218862224589580804358277),(1354,9076770979996407218326),(1355,9445818464107209556049),(1356,97314363261036),(1357,30829305680793252013326340),(1359,1031443076219551945),(1360,1031448024021876937),(1361,15101255893),(1363,53332488708183),(1364,34088551882774),(1365,19608181894653600073719141759136612356),(1366,1153054010657718447),(1367,9445818456959444771017),(1368,118761551634565),(1369,10846928735012546469897),(1370,139103724904655),(1371,9076883578784056991945),(1372,1044962122311262409),(1373,1153058959735447774),(1374,8781695141208057897161),(1376,70126147096801536703266948),(1377,7932924209393097015348),(1378,7919296565),(1379,574468863618817452035002777672),(1381,9076770979996205965462),(1382,4161085457),(1383,9076798002144061571207),(1384,1080994217999245484),(1386,9076770979996205637767),(1387,4899127313),(1388,508950742452011053),(1390,118211795853513),(1391,8302034751047589240992),(1392,122105787695947765250334756),(1393,125908578640073),(1394,1153045214162247888),(1395,14497259667),(1396,77380144857966262831538351),(1397,5838807047),(1399,1139534415481462938),(1400,11953981098307493601284),(1401,8781695141207319584934),(1402,1135039063399170237),(1403,9076798003793396162695),(1405,959382182841344197),(1407,1049465172316979241),(1408,9445818460806795878576),(1409,4990042282019735149658621567631494),(1410,1564732),(1411,9076798003793396162710),(1412,69823915520293541906776200),(1414,7932955736241568268438),(1415,16980517093),(1417,16980476129),(1420,101167352160420),(1421,459401799561175046),(1426,69822882502617717389164677),(1427,117112082866375),(1429,8523251547150365376678),(1430,1040432131384615062),(1432,1837528577726980174),(1433,1085495069048881318),(1434,9224371949235441213587),(1435,727944410211952903635519995910),(1436,1040457421293019305),(1437,1013429776953188487),(1438,222105509896221),(1440,53332421566493),(1441,981897982156013608),(1443,131957436235919),(1445,5839069225),(1447,1130507972356915350),(1449,125908377288905),(1452,10773348927599706152964),(1453,131957302001805),(1454,51682885427238),(1455,1153045214162182304),(1457,1152978135294746679),(1458,13355458647),(1460,14026547294),(1462,69823804902881143901438114),(1464,279805279438555332391464910852),(1465,999917878961578119),(1467,7919591511),(1468,27447959558),(1470,15235457220),(1471,6510329933),(1476,8892402627796626940069),(1477,17531416839961858464342022),(1478,508967237542551600),(1479,1008926177124515936),(1480,31133160660864922755940356),(1484,999917878961954963),(1486,116558702215221),(1488,218254601764868),(1489,55528894382125),(1490,7583752239),(1493,9224444015624163000482),(1495,132506655170726),(1496,9076870068535266394247),(1497,30830929165428868883472390),(1499,463904850171043881),(1501,109408320004134),(1502,40135395975204),(1504,454896551404675113),(1506,26575626284),(1507,47833453936695),(1510,224854221955118),(1512,3800484189480675614761),(1513,1564849),(1516,4095636594410358423596),(1517,34156250045217882449068076),(1518,7859195769997474447492),(1519,508967235126427693),(1522,34156176249234388490338350),(1525,255033179546553315131432206340),(1526,31131979925116371476004908),(1527,2140070035821533782020),(1528,531458844850053158),(1530,55528357437448),(1532,53331481927688),(1533,4280099542545560346697),(1534,382837857251065897),(1535,405370700942639145),(1538,30226466287147851467784261),(1542,62129789599789),(1547,35667591764660558150385714),(1552,1139537714419056815),(1554,6241632285),(1555,8523251547150365376681),(1558,222105577119788),(1559,16980385847),(1560,138553096519884),(1564,1153060607727411379),(1567,7231862353554427674757),(1569,27448221702),(1572,222105442885678),(1574,9445872513896787927202),(1576,76472823092258458837975068),(1578,9335137972723360481437),(1580,62129655382061),(1581,463924093772226582),(1582,62129655373872),(1584,9335128966624020021405),(1587,1153058959735447647),(1588,810727102663262230),(1592,1112516666678870180),(1596,12819284141),(1600,9335137999114860945570),(1602,8560320698774204096645),(1604,70126220951326327857029282),(1610,2250741493062791380996),(1611,1153060609606852813),(1612,77380587431177754084917405),(1614,222108932620341),(1615,1044962122512392367),(1616,9335083938325132976273),(1617,1139511872942481555),(1618,1013429776953188485),(1621,92369446412328),(1625,224857711657009),(1626,9335137995813104820386),(1628,70126220757667695589400738),(1629,70126220762173494240026786),(1632,125909182619849),(1633,1819487788119498793),(1636,1040457422299799716),(1638,2353036843121386543772753092526116),(1641,9335092956518296076445),(1642,222105442828317),(1646,364833905914200072),(1650,108306794856489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2202191c0c50e69 0x2ebc3fd433584a6 0xe7a1a2c17102f2 0x17f4512435d86ba) (w 0x20c4541836c86c7 0x2b5456586db034e 0x126c03481090912 0x17e43ca80030f0e)) (q (w 0xa8c30f84e9052a 0x143c2288171033a 0x22ec5dd848886d7 0x64c3c8836b124e) (w 0x10440ea81950422 0x69c4dc8147054a 0x126c03480c7117a 0x13a43ca80030f0e))) (q (q (w 0x11440b8861f0e7a 0x89c10f8acd0e16 0x1e4c18182c50442 0x6741518307045e) (w 0x1a44ae8a78832b 0x1e5400187870936 0xa541b585f90f1e 0x13a4228819505d6)) (q (w 0x6560ce82a30c3e 0x234c3c980b10f29 0x28041a18a7b0f0e 0x44c27684c9091a) (w 0x187c0ca87890886 0x2e842544195833a 0x1a45fc84f107b2 0x12341a188c7004a)))) (q (q (q (w 0x28043c380a90886 0x35408984ed0992 0x11ca0d3c7890c2e 0x33741c042958692) (w 0x1bd437b86a111ae 0x1a4069436b8b3e 0x34e3ca80030f0e 0xc084c1090f0d)) (q (w 0x123c3a1436d8f2a 0x1e341b687890886 0x23b42dc850f01a6 0x261c5e240d38f2a) (w 0x123c45b894e86eb 0x38423643918886 0xe9619b84648727 0x26ea11cc23f0471))) (q (q (w 0xfe4277423f92e6 0xf3e0ac8b24876f 0x18740f3864b0919 0x1c14038885687a7) (w 0x1c2c0a183d306d2 0x36c183821f0466 0x96c2fb887b0e7a 0x25c43c9829105d6)) (q (w 0x21aa148c18f071e 0x1c121e9c18f079e 0xcec434815b0696 0x25c41e982910aaa) (w 0xe3c06d85f704b6 0x36e0c7861d0e7a 0xe2403c802b02cd 0x6ec584823b03d6))))) (q (q (q (q (w 0x15540288cbb02b6 0x31a203cc18f1672 0x3540c781b90476 0x1e1c06a828301b6) (w 0x3d400d416781b6 0x21943c981430336 0x63c0b38159140a 0x120432b401b81b6)) (q (w 0x9640ea8b6d0b62 0x21c461385f30bee 0x63c30e873d0036 0x15c52d401b81b6) (w 0x309c17580fd060e 0x32ec1e7870504b6 0x1e400d855b00fe 0x63c39e80db01aa))) (q (q (w 0x1e61af82e08037 0xc1a03fc8ab0f19 0x19c1198097023e 0x195a033c40b15ae) (w 0xfec2e44097969e 0x2f1417a85a10af2 0x14c423e83070dee 0x1d7206dc1c10f0e)) (q (w 0x2e343c687951092 0x36e0e0878701b6 0x15d428c88c90d01 0x1e541628cd50f6a) (w 0x2f14343830302a2 0x35c23e86630cde 0x6740e0896d01ba 0x7406d82250456)))) (q (q (q (w 0x1fa06bc7930f1e 0x1ed203fc113013a 0x14642ba87950da6 0x25b40a88bc501b7) (w 0x235c07688c9003a 0x1fc3c480fd017e 0x1e1c3c7879301ae 0x2324072819d0382)) (q (w 0x1e1c4b6807f0f12 0x3963c787930382 0xc242e481e106f5 0x22a08fc22b0af2) (w 0x49c11281230f4a 0x122c33183070156 0x1334516408b8cfa 0x101c2788a7d1452))) (q (q (w 0x15dc3ca875d0f1a 0x22c34381510a32 0x25b407e811f00ba 0x22ac3d9408b8f1e) (w 0xc4c46487890226 0x35c07282870116 0x1e1c3c98067003a 0x6e00d819d0382)) (q (w 0xe0c36283d706ad 0x37407d8c4306fe 0x22c17580da8157 0x32c29884670156) (w 0x1fc3c4896d1192 0x1e3c033801b1586 0x6743c981c10f0e 0x19c08f815080cf)))))) (q (q (q (q (q (w 0x32c05580fd01da 0x25b43c784670a62 0x2b0c03f87891192 0x6743c387930036) (w 0x1cec3ca401b8382 0x11fc14d401b8036 0x21c465c8c891146 0x15543ca866b0c46)) (q (w 0x1cf400d850b1672 0x6e0a1818f0c3a 0x19e0ea88b11145 0xe443c681a713b5) (w 0x27c203fc06908a2 0x12441af88e70842 0x1fc3c386830aae 0x4dc3c780d30f26))) (q (q (w 0xdb43c4407f8ed6 0x1dac3c9814300fe 0x188c330407f8036 0x137c471878c8117) (w 0x34e38387948157 0x16645c6407f80fe 0xc31187870cae 0x1e4c11784e90cc2)) (q (w 0x1e34249810881af 0x1cf4504813501ae 0x50c03f8ac30c3a 0x34c3c9801b0ed6) (w 0x1e3453e821a81af 0x50c06b84c909be 0x122069c0d30f26 0x1e2404e878d032a)))) (q (q (q (w 0x50c03f8ac301a6 0x12600d876b0c3a 0x1e4c3ca86590c69 0xc1c181822f058a) (w 0x12417582050ed6 0x374621401b8036 0xe9c36588d701fa 0x29341428993017e)) (q (w 0x1e340e087870093 0x27626f80f880ff 0xc3c380490f1a 0x144c30f873d0f2a) (w 0xa543c540d388a2 0x1e4a06bc4ed0226 0x1e2c08988ab085a 0x35c26486190e7a))) (q (q (w 0x34c3c4878d0436 0x86c14a801b0f22 0x6e00d87910f1a 0x34e0fe82010a79) (w 0x35e30482d3060e 0x1cf426f80f90f29 0x25a00dc01b0c32 0x14dc29d859902e2)) (q (w 0x6c0a140978c32 0xc743ac8b908037 0x36e268847301c2 0x1e4a03fc07f0f11) (w 0x185c45580ab07b6 0xc47687870226 0x1e3403f87950e7a 0xc36c88ec8007))))) (q (q (q (q (w 0x2ae0bc8a6880ff 0x1c8400d804d0f05 0x50c3ca875d05d6 0x1fc10c83150006) (w 0xc39e87950eba 0x6c17f40038286 0x124c17240038006 0x13612780b28037)) (q (w 0x1fe3ec88110e55 0x1aba059c7070fb9 0x1c6a072c4db09c2 0x154454540ed9186) (w 0x5e40d441098a16 0x47e55187e28227 0x9aa093c4bb0fad 0x20c05041358062))) (q (q (w 0x50e0ba859c826f 0x1f520a8c2e70005 0x21520b3c0310292 0x5d631484e30206) (w 0x65630b84e3160d 0x1f840d3c1671001 0x70650283988353 0x80607a80f30b39)) (q (w 0x1f7210dc4df03ed 0x1ca2119c60b0c12 0x211a127c72b0292 0x23410e426b892a) (w 0x5243e6408d8326 0x1a6424641938fb2 0xa0e43987d8843b 0x1f6a148cb690ba5)))) (q (q (q (w 0x109c2814295826a 0x50e100814285a7 0x50c2cb819710f5 0x600080028287) (w 0x1ef20cbca1f1955 0x71a170c7c9072a 0x132c27a42e5860a 0xbfe1d2800e85cf)) (q (w 0xe742a687e9073d 0xd2e4c080028677 0xdb63b883190ee5 0xdee277849f0ecd) (w 0x17021c4cca513e1 0xe3e20f84151676 0xcea1c8c00f14e9 0x9b219dc045009e))) (q (q (w 0x54106426d8bf2 0xe562bc8900841b 0xb4a106c0190419 0x541c842d3825a) (w 0xe7e16385708723 0x2cca1d2c41f0419 0x136c10643cf82e2 0xb4e16984fd16be)) (q (w 0x17142e483bd17b5 0xe84223838e87a7 0xe3e19783011542 0xd761068b3b06b9) (w 0x2d0a158c1790561 0x27e43fe43d789c6 0x9be137800287b3 0x90a1f2c0850239))))))) (q (q (q (q (q (q (w 0xfbe3ba82438292 0x2bca13ac2750005 0x112c370441f8aae 0x87639c8201043a) (w 0x30c51689891455 0xc1c0698cd4884f 0x1243b840d38606 0x2d0c1968780885b)) (q (w 0x114412f4437893a 0x10dc5464439821a 0xd0c5268439093e 0x73c533443786ca) (w 0x1de428283130bfa 0xc0138a21147a 0x109c311876d018a 0x29341d386cb0d1e))) (q (q (w 0x10dc38f84b70f02 0x73e1a1891d0886 0x73e0e780490ee5 0xd0c0e784730ee9) (w 0x168c0588780839f 0x1dfc2648a6d0eea 0x73e0e788ab09da 0x10e445583db0efd)) (q (w 0x1243b98a4d0e72 0xd0c23987750c2e 0x2134115877e884f 0xbac1778309141a) (w 0x175436380d319aa 0x13343c084270e3e 0x1dec06b86090992 0x11cc3ba8a4d039e)))) (q (q (q (w 0xcb41eb40d38686 0x185c39c80b507b6 0x29f43bf8781039f 0x34c1a184730eea) (w 0x16ac574864e81a7 0xede26783b687af 0x109e1d884e31051 0xa16cc2d90005)) (q (w 0x55c001416382c6 0x9c6138800282af 0xa21bc4ab0005 0x9cc0014439900e) (w 0x5760ae800284e7 0xa14ec29d0005 0x954001425384a6 0x57e0af800284ab))) (q (q (w 0xa0b2c1650005 0x984151416982d2 0xb7616e80028547 0xa16dc2db0005) (w 0x217c001443b9072 0x11364678002887f 0xa227c8dd0005 0x2524001445d9122)) (q (w 0x11c64a1800288d3 0xa23bc9630005 0x10400144818e96 0x12264f780028083) (w 0xa254ca110005 0x235400144ab943e 0x12ee39f80028963 0xa263c2611581))))) (q (q (q (q (w 0x30e400144e79632 0x13d6596800289e7 0xa261c4c30005 0x62400144f790a6) (w 0x13f665180028313 0x7ca280cc850005 0x273400141f384c2 0x144e65a80028a07)) (q (w 0xa01cc2610071 0x9840f645238df6 0x14b6437800283db 0xa057c0af0005) (w 0xb2400145338b52 0x13ee27d80028593 0xa1f3c26107cd 0x1ec001409b8136))) (q (q (w 0x9e013800280f7 0xa052c2610149 0x27240014335866a 0x65e0cb80028a77) (w 0xa130c26105c1 0x9b400141098212 0x9b628582b88007 0x14ba15cc66f1859)) (q (w 0xb862c085d70792 0x185432b808b0ca5 0x17d4354854c8117 0x1d042d7886d0bde) (w 0x11721e4c36509ca 0xd0428f884103e6 0x245b9835d0732 0xea426c84df07a2)))) (q (q (q (w 0xc540d983ed082a 0x2dc32d86170926 0x7ce3ae86d90432 0x228210cc4150749) (w 0x84c32b43158c2e 0x2ae42d7855b0d92 0x120c2fa85f1090a 0x22a1a0c35f0c36)) (q (w 0x7ac417435d8b5e 0x124c22f43a58396 0x77c15a43d18886 0x18a4271864c856b) (w 0x2dfc36544158c2e 0x226cc0c91182 0x137c0b5453d804e 0x9f40f482b882d7))) (q (q (w 0x38a0f4c5e3087a 0x157429340e382ee 0x173a0bbc32b0b02 0x1ba15cc8e90416) (w 0xe44263830f082e 0x15741978155088e 0x105c2108c3080df 0x2d4a195c32f150e)) (q (w 0xcac2bf85270bea 0xe42195c55d065e 0x1fb21c8c447088a 0x11414d44178506) (w 0x1442023c39b008e 0x594297405180a2 0x17a4430443d8b06 0xc6c58787e2898f)))))) (q (q (q (q (q (w 0x1ba18dcae30922 0xc43d4406f888a 0xc6c57184910f3a 0x11e02880468637) (w 0xe6c1b883ed1755 0x160c55b80090052 0x17ac2f8839100de 0x2d4c442852702ee)) (q (w 0x1574197815516fa 0xc6c1958ae30922 0xc3c438804680a3 0x2d4c28085eb088e) (w 0x10f4195815516fa 0x144129832f0aba 0x2ddc06d40518636 0xd3c484846a80df))) (q (q (w 0x313206dc4cf0b36 0x6da0bbc6230c8a 0x2a8c1f741b7892a 0xcae01e86708637) (w 0x2fea1b8c16504e5 0x6243bc85050c02 0xa2c1438321145e 0xbac40b876d0402)) (q (w 0x170c11585990cae 0x1e943b383c50b92 0x123406a84630626 0x22ac06984c9093e) (w 0x188c3bf8a7d080e 0x110c2288617039e 0x43418d87770ee2 0xa2e12187750f02)))) (q (q (q (w 0x17451687df08c5 0x12dc264812f00c6 0x101c4558a7d097a 0x110c30b81cf0efe) (w 0x1dc43c082430eea 0xc6c3bb828b0e3e 0x90c3ba8443137a 0x90e10f80a0839f)) (q (w 0x2e2a145c21909f1 0x33416e431b8086 0xfbe58787808737 0x1ec0b482010541) (w 0x1ac16e80350912 0x35407e8759019a 0x1ae3bf81cf0ee6 0x216c28e82a30911))) (q (q (w 0x1634102825b145e 0x2e9412584fc80f7 0x112c03d876d0542 0x3340b4803280f7) (w 0xccc019c08300e6 0x1b82041c1cf0ee6 0x843b9407b80f6 0x20c03d4021839e)) (q (w 0x1ac010839b0f6a 0xff43c0898b0cf2 0x13bc3848771096a 0x22e453e897f09da) (w 0xfbc3bf81490eea 0x73c3b988110e3e 0x185c26f838c8107 0x1ce409f824b8cb6))))) (q (q (q (q (w 0x1ddc09fc781039e 0xce2041c083087b 0x112424687ff051a 0x154c30d850b0992) (w 0x2d0a146c35f057e 0x154c28588970e82 0xa363c08083051a 0x15d43da81ed08b9)) (q (w 0xe343bf84070b86 0x1ce42cc85a30b62 0x186c28580830992 0xce63c0828d0ee2) (w 0x9c2c681ed0f69 0x22c108819903aa 0x1ce4587838d11ee 0x15245d880830992))) (q (q (w 0x13a43c083390a16 0xfec2e141998c36 0x6660cc843c83db 0xce60e780cd0ee5) (w 0x126c15085ed032d 0x4fc0e787730e72 0x20c264853f0b62 0x153a0cbc28d0332)) (q (w 0x126c06984850426 0x73c09f87770116 0x186c28580830992 0x6642a8828d0ee2) (w 0x2584175808a81a7 0x65c069421389d2 0x34e0e78773019a 0xc0c14287d3060d)))) (q (q (q (w 0x73c3b984cd09a6 0x1ddc013877f0106 0xa4c24d85ec832f 0xbac045853f0a82) (w 0x13240e7813f032e 0xa343b8861b0106 0xa8c06981990aa2 0x1c7a069c0d3004e)) (q (w 0xa7c181413f89fa 0xe841e58698832f 0x17d42958029073a 0xc1a014c3330892) (w 0x286430985c712a6 0xb220ccc77f07ee 0x1a643c0858b07ce 0x66419985f506b2))) (q (q (w 0x112439c80290aba 0x20c26486170be2 0xa340e08484851b 0xccc014855d0332) (w 0x185c04184c90e72 0x19d2014c4490be2 0x205c07e87590452 0x35417980bf060e)) (q (w 0xd8450384850eda 0x112c014830f006a 0x13240e787730e72 0x1e02014c3730106) (w 0xa8406680c7027e 0x4fe0e787731732 0x66624482dd0f01 0x31c38f80cd02d2)))))))) (q (q (q (q (q (q (q (w 0x4fc37081cf0ee6 0x20c2648029159e 0x32ac3b940298c2e 0xcc384413f839e) (w 0x2c3c311877f1342 0x73c3b9813f0f02 0xccc01484930eee 0x100c1f7877e8067)) (q (w 0x1ac010807a8383 0xe6c3bf86391342 0x1e0433c8b0f0c46 0xdcc27884b90cf6) (w 0x13340e78773027e 0x124c3bb80830066 0x177c40440218052 0x225423e845b01fa))) (q (q (w 0xe9c36580cb1886 0x13ac0e086090bfe 0x20c28784cd0042 0x1dcc249877706e6) (w 0x34c3bd8029039e 0x124c26987768043 0x10b401080830052 0x4c421e81cf0ee6)) (q (w 0x9ca010c1cf0ee6 0x3cc246402982d2 0x208a019c61f0896 0x301201fc89b007e) (w 0x2272035c45b0776 0x10842c2886707ae 0x2f92041cb4300f7 0x22e453f82ef09a6)))) (q (q (q (w 0x13c425a89610446 0x843bc877f081a 0x20a069c1cf0ee6 0x1ce405a86590c46) (w 0x19fc0ea40838c2e 0x105443e81050b56 0x1964041844909c6 0x1e02041c7390f02)) (q (w 0x137c24984f90cb6 0x8640838780820b 0x4160418493020a 0xf8c10382a717c9) (w 0xc1c18485c90b8e 0x143429641c189de 0x299407b835f019a 0x2cd4224819515ee))) (q (q (w 0x184c20c8a190846 0x12d43c086230382 0x1dfc010877909e2 0x4143bb86170106) (w 0x3de1fb81cf0ee6 0x2134516803710c5 0x354269875901fa 0x112443e891701fe)) (q (w 0x184c11584ef1432 0x12e43c081c1044a 0x3dc278838b096a 0x20c3bf80210ef2) (w 0x73c3b981050eee 0x34c38440f787ee 0x20c07b84e31432 0x2852069c1050eee))))) (q (q (q (q (w 0x1b140a389ab0b76 0x13c40668c430912 0x141c30488150c06 0x843bc81cf0ee6) (w 0x3dc621867a81ef 0x1de42838609102a 0x1dcc1b984670042 0x87207bc3d5039e)) (q (w 0xbec0ea848902c6 0xe9c4268bcd054a 0x24404782251326 0x65c18183070e12) (w 0x16bc175821307ea 0x1ce407b877b06ba 0x1dcc4bf80d30c2e 0x1ddc041877f039e))) (q (q (w 0xf541d883a9020a 0x73c3b9839b06b2 0x7440e6882e811f 0x2403983ad0216) (w 0x7c40b685930016 0x1c245ad84890236 0x23c1cd89a10c72 0xce40e787730c46)) (q (w 0x4143bb80d30042 0x1222005c0830efe 0x18e42ba84590222 0xe6c00584c909da) (w 0x1ddc19c87810c46 0x843bc8603020a 0x18e2005c1cf0ee6 0x318431d408385ba)))) (q (q (q (w 0x23e32d86d90eba 0x1e0431180cd0105 0x2460e787730aea 0x14640a383390331) (w 0xdb43b986030122 0x843bc800b039e 0x860f2825c8017 0x73c3b9800b0261)) (q (w 0x41c145400b827e 0x24624984df0cb6 0x2b12069c39108bd 0x10c53c40f78c1a) (w 0x130c005403b8076 0x155c2178b8881ff 0xdf400f832a820b 0x11fc491410b8706))) (q (q (w 0xa041788bee8223 0x75c27d824504fa 0x49c39a411b8c1a 0x4c602487c8824f) (w 0x2a09fc35f02f9 0x57c00541638386 0x65626b846e82bf 0x17720ccc1bf0015)) (q (w 0x151c2a4834302e2 0xd0c1e741bf81ce 0xbac5e3827b0383 0x168c07381bf098e) (w 0x2f4c48141c38c2a 0x19643f641cd8c9e 0x81e2c28b8e839f 0x84e16288370fc5)))))) (q (q (q (q (q (w 0x93a10ec2d907c9 0x13d2114c72b0062 0x97600584770402 0x9ba13dc4670a7a) (w 0x148a145c253053a 0x1d6a145c28b001a 0xa3630c82050cb2 0x16b404082db08ba)) (q (w 0x117414c8434853f 0x23a4146875d0952 0x188c1028659141a 0xa7c30f82db016a) (w 0x138c0008206851b 0x283449b88410eba 0x10405a82050cb2 0x2c14f820788ce))) (q (q (w 0x153a145c28b051a 0x16941b2848d0512 0x219a144c61f09ba 0x844dc428d8cbe) (w 0x1e6c276881108b2 0x1e7c53e879915ba 0x1e9c3d085fd0eba 0x13244a840218b16)) (q (w 0xbbc17a85750042 0x185c3d382fd0c46 0x16645ef402185d6 0x13242668657109a) (w 0x13c41fe840309da 0x1e74018881a8533 0x138c272820c853f 0x17142cc86570547)))) (q (q (q (w 0xa7c30b86230042 0xbac17987a705fa 0x27a442640218aea 0xbee1658bcd0593) (w 0x12d417d802102fd 0xbd417e82990972 0x1e9c30b862305de 0xbac14f875d0f3e)) (q (w 0x1a94164402185e6 0x12e425a83090456 0x1e6c01082ef05ea 0xa7c3ae879f0f4e) (w 0x21320bfc2f305d6 0xff420182ef1326 0x8ac11284f10606 0xbee024879a8593))) (q (q (w 0x2b92195c71d0dd1 0x26dc18543398cba 0x1f6185807d0dd2 0x1bcc19585ad147a) (w 0x1f603e8bdd0617 0x158c005432b9396 0x866215821886b3 0x39200bc0170615)) (q (w 0x185c21340e589be 0xd0627283408617 0x104215bc44b056d 0x197410d435d85be) (w 0xfe306803e8437 0xb4a1b0c0b70a65 0x5541c742d3825a 0x36e30780da82ab))))) (q (q (q (q (w 0x50a1b6c61514bd 0x196415c41438402 0x1be307806e8573 0x2a1c1c5071029) (w 0x8f4005423b8476 0x5660ac800a847b 0x2a0abc1570015 0x1554005438b8abe)) (q (w 0xe6e2b0800a871f 0x2a1cec5590015 0x90400543a18ab6 0x8de11b800a8483) (w 0x2a11ac2350015 0x1dc00541b18362 0x1c6038800a80ef 0x2a036c06d0015))) (q (q (w 0xa74005415d82ba 0x61e0c3800a853b 0x2a0c5c18b0015 0x63c00541918322) (w 0x56e0ad800a831f 0x2a0b0c1610015 0x634005407580ea 0x6ee0dd800a831b)) (q (w 0x2a0dcc1b90015 0x6740b6400b837a 0x6f60ce82a082db 0x29220cec19d0ac9) (w 0x185c31185fb048a 0xed4361830f0622 0x5c1d5807d075e 0x1bfa03ec60d0de6)))) (q (q (q (w 0xc3c188807d0a5a 0x5e379832b002e 0x152a03ec15f0a55 0x151a150c61d031e) (w 0x16742d18145061a 0x18542ce839d0622 0xc3609087f4828b 0x2a6a188c19f0f91)) (q (w 0x10e02183490192 0x66c195c0cd0539 0xea625f87d7002e 0x81414381590331) (w 0xa4a0ccc07500f2 0x17dc3eb81990656 0x12fc30f835f0a96 0xe1c24341998752))) (q (q (w 0x8dc0ea432b891a 0x19642b64237847a 0x7b62cd81ec870f 0xea623380390585) (w 0x1c0a1d5c0310f75 0x1a621d6c5db08c2 0x2a54286825b095a 0x1d3c044832b0e06)) (q (w 0x187c3aa83310652 0x2992044c443107a 0x58a0bacab102ea 0x58447542418482) (w 0xcae1c7850b0653 0x3252044c0890759 0x2144044433181d2 0x1fb2044c443107a))))))) (q (q (q (q (q (q (w 0x57c27343ad90e6 0x9a64fe8268875f 0xe742d1818f1025 0x181c6168bf08763) (w 0xe3c53b43b5844e 0x1c412043bb831e 0xae615c863a8483 0x2e3a1e5c0cd0f99)) (q (w 0xa0c05a83cf865a 0x1664089879e87ab 0xf54271841503ee 0x44e02082830eaa) (w 0x1f9c2d1841507a9 0x1e7a089c2830226 0x1fb408980df0516 0x25d449d81208227))) (q (q (w 0xb343f387e504ae 0x7dc62881d7161e 0xbac3f38bb70f3e 0x10544d88abb0b32) (w 0xa0c2dc875509c6 0xa0c05a83cf0c46 0xe32089c7ed0226 0x27ca090c61709c6)) (q (w 0x141c0c18875068e 0xa2e4688a3c84af 0x169a0ddc1570375 0x5a166c39d0316) (w 0x3e00780150032 0x2c0a00ac63503ed 0x6630b84df0582 0x822160c0cd0fad)))) (q (q (q (w 0x8262d18a23115a 0xd1e21285890ba5 0xe3627084db001d 0x56c042823b03f1) (w 0x16340ad8528810b 0xba612d82e883f3 0x9c21e7c1570899 0xbec3cc43d582ba)) (q (w 0x19bc64e42fb8f3e 0x13341b3848487af 0x29f44558a4d0992 0x3343dd87d5018a) (w 0x2f121b3c49b0796 0x19c464e8b3118b2 0x17405e88d70cde 0x29f44558407149a))) (q (q (w 0x3343dd87d501fa 0x354100801d0796 0x1f2a1b3c2fb06ce 0x97a1e5c7bd0092) (w 0x22ac06283490996 0x59c06d87bb14fa 0x59e16183cb0292 0x97e33083670506)) (q (w 0xa740c680f50669 0xa7416d83ce866b 0x61c22e826e8797 0xf3e1e582050526) (w 0x97c1f1c29d04a6 0x2dc33082fb0c32 0xf96234863684bf 0xd9c0c98167097d))))) (q (q (q (q (w 0x2dc31183e482cf 0x32cc1d34193853a 0x64c09887d686cf 0xbec0b381930fda) (w 0x76c56c416784be 0x97e4d383d683b7 0x10120b3c32502cd 0x20ca1f2c9c305e6)) (q (w 0xf14378884d07be 0x195c2cc85c3181a 0x132417582ed05e2 0x26bc12b43e7893e) (w 0xfbe234808084af 0x1c9a12bc31904ad 0xc660068799070e 0xc2c1faca1d001d))) (q (q (w 0xfba185c659016a 0xfbe0068659053a 0x2c3c14282570529 0xc2c11987dd0f7a) (w 0x126c2ff81670b72 0x305a119c1310292 0x244455342578942 0x4d42838bfb1262)) (q (w 0x16e458783b70f6e 0xc943cd41358692 0x59c18587d6880b 0x1f5a206c2330936) (w 0x1f4420687cb026a 0x4d60b382330f76 0x1f6424d830b0fd9 0x59c09a87cd0292)))) (q (q (q (w 0x3e464b80e4826b 0x13fa0b3c6230cb6 0x196c0d986d907d2 0x196c169423389be) (w 0xc2e582875c85a7 0x2f1421c88d7116d 0xc24175822b017e 0xc2c3d4829d0606)) (q (w 0x20021f4c8030c2e 0x9d21f4c3e90616 0x1fd428383c7028e 0x210c3d4829d01fe) (w 0xf1e1f482c5064a 0x185c1e380f90ff5 0x8a21e3c0b709be 0x196c311843f018e))) (q (q (w 0x4d41e38229897e 0x3744f143c7819a 0x1a8c05f88d701fa 0xeba1f4c2f5178a) (w 0xc2c3e443af853a 0xf1c09a81490f7a 0xb1442187c8881b 0xf1e09a83c7081a)) (q (w 0x4d41e3830b0fad 0xb1442187d6881b 0xf1c09a840d0823 0x125c1698b9c881b) (w 0x1f5444187110fae 0x64c3cd42d38822 0xb4c3eb865b185e 0xb4e09a83c7081a)))))) (q (q (q (q (q (w 0x18d21e3c2eb0cd1 0xaec577440d8cba 0x10342d5800f03aa 0x1d7436c80b5051a) (w 0x3412587a8851b 0xaee17783e88497 0xaec18182c504e9 0x12040eb81570f92)) (q (w 0x137c125821b053a 0xb4c09a8325001a 0x106c58042bb819a 0xe2c0af82e1001e) (w 0xfbc25f42e18cba 0x33415d83251036 0xb1420642bb85a6 0x1f5c3a6821b0616))) (q (q (w 0x4d415d82d30f36 0x38442e4135864a 0xdaa185c6190c46 0x2ddc3a980d709ae) (w 0xd2430480e10726 0x4d43e58393931e 0x16e415d87bb0fa2 0x7c4be413585a6)) (q (w 0x1ec007401f804a 0x188c32c80b50242 0x4862cc8c0c80f7 0x279a03dc61700f5) (w 0x138c00a42bb87fa 0x2d41c38c55001e 0x197455740158cb2 0x9a21c3c4df05a7)))) (q (q (q (w 0x3f40a98ab3007a 0x324337847d042e 0x1a8c3458695017a 0x182430082ef178a) (w 0xc0c184822b03fe 0x40201ec7d10faa 0xdc0958123099a 0x1a1433780dd01fa)) (q (w 0x12940924123993a 0x17241e984eb024b 0x3f41c18037132a 0x11d414c88c10dce) (w 0xbf417a8bc50916 0x324091860905d6 0xf416582c7017a 0x3143ea86170c46))) (q (q (w 0x3343e687d70fa2 0xbb41158bea807b 0x2e9412383030612 0xb1c5f541238192) (w 0x2e9406481230596 0x1f443ea803d048e 0x1ec3eb403d819a 0xf400680c50e52)) (q (w 0x1f5a01ec0cd026a 0xf406681350122 0x4ac21583388257 0xf609a803d0926) (w 0x30fa042c58d0109 0xef4037412b8666 0x1f34037ca8f14da 0x9a63e587d102a7))))) (q (q (q (q (w 0x2f12199c03d019a 0x312419cc30314c2 0x19d4460866f0446 0x3844598759017a) (w 0x101432d830b06a2 0x1f4409a87d706e6 0xccc01e80cd0f96 0xc240bf82c8807b)) (q (w 0x27aa0bfc5b90606 0x75410882150546 0x57c0058ca1010a 0x84603b86230736) (w 0x141c1c18353166d 0x1c8c10887a10447 0x8941b38cd5054a 0xb140108307043e))) (q (q (w 0x1b2c34b86c102fe 0x264c15d870d0d8e 0xdcc3cf89a112fe 0x8631185b90292) (w 0x840bfc61707c5 0x86006803d026a 0x1b0411183af0fe9 0xaec36386cb0d2e)) (q (w 0x1fb43d4897f1326 0xf409a83730042 0x5fc3fd40218292 0xf401082118f46) (w 0x842010c5b9016e 0x16e405b80210c12 0x5fc3d34021807a 0xaca108c00d1002)))) (q (q (q (w 0x143400784e309e6 0x2d432c8b0f143a 0x282c31542b38c2e 0x94c00684b108e2) (w 0x1ee45238bc48593 0xc0c18482ef056a 0x141c50d8a451326 0x114c1b1430b8bfe)) (q (w 0x115c1a5433393ea 0xab418385e50666 0xb140fd82a9054e 0x141c5228a1b0616) (w 0xa7408682c90fea 0x1ea44f285ff1326 0xf410882b30fda 0xacc3fd41fb8042))) (q (q (w 0xf40fd82a98ff2 0x182415441fb8042 0xc9401e802103f6 0x94c30c83ce8043) (w 0x1d4401e84bf053a 0x206a0fdc0210292 0x8601081fb064a 0x3409a817f03e5)) (q (w 0x17642db84c683e7 0x3426f839b0a02 0x185c14e8293030e 0x82c0b141fb84a6) (w 0x341cd80ff03f6 0x1d60ae8075053a 0x88c0c0859b0619 0x19c433386c50d26))))))))) (q (q (q (q (q (q (q (q (w 0x1d43fa8383148a 0x2e6400b80bf003a 0x1fec3d48609066a 0x124c26f814906e6) (w 0x17dc13940758b72 0xc9403a40ff8a52 0x842dc81f3026a 0xacc0f94075807a)) (q (w 0xb4c4004163807a 0x4d426f807502c6 0x188c21f40758042 0x8403a8228826b) (w 0xf943ea4021807a 0x840b1c79b00eb 0x7ce0bf87d68303 0x843a6803d0302))) (q (q (w 0x60415987d68303 0xc720c0c021007a 0x1d644dd8441015a 0x2b6304838301c2) (w 0x6e20c9c65b0325 0xdba0fdc28f0416 0x8a607380f1147e 0x1f2a147c1930fad)) (q (w 0xd3c11f42a98fee 0x43407080ad0eb2 0x1f3c3e586090706 0xc0c15a8bc4815b) (w 0x30c15788c10612 0x291405687290176 0x1edc3e785070706 0x18240c08405075e)))) (q (q (q (w 0x8601e80210fa2 0x1e8a01ec4e3001d 0x1f2a056c6090c1a 0xda41f9418182a6) (w 0x12e02585490a96 0x7f401f8197073d 0x23cc17989c31006 0x17e408841fd8c1a)) (q (w 0x142c0fc820500ce 0x63c1c78a77193e 0x5140b0826c8223 0x3c0ea84491132) (w 0x142c1d0889703f2 0x62e15f818b0322 0x1e630a80790535 0xe24225833b061d))) (q (q (w 0x12bc1af813f127e 0x734007413f8926 0x188c05a8659082a 0x196464082b88323) (w 0x3a0fcc5a30c2a 0x17bc1048741084a 0x4ec32e84df1576 0x7c2038b70847f)) (q (w 0xfc55480e904db 0xe8409f403f827a 0x22ac21b8126827b 0x2cac3f687c910e2) (w 0x63c0cd817f0286 0xbec24d8253053a 0x3341088021001a 0x142c55c818a824f))))) (q (q (q (q (w 0x90a09fc3a10c2a 0x170c2e2804b07ee 0x16643da857516b6 0xe8430a8abd1572) (w 0x12e09f807705ba 0x51c28a85750f69 0x12c2fb850504e6 0x1c3416e813f0f42)) (q (w 0x5fc3cf89a1121a 0x8442ff800d0c46 0x12e0108127019a 0x1ea40c783350331) (w 0x8409383a10096 0x1054007404b819a 0x49e05a8659143a 0x1b440ae82410e35))) (q (q (w 0x107c32a8a0b0f92 0xa740c780270762 0xe742d187ed0f52 0x75412a8270827f) (w 0x142c084815f059a 0x49c09f4109801a 0x334010804b0b46 0x814595404b864a)) (q (w 0x94c14e818f0796 0x4fc192829e827f 0x12c0668021097e 0x50e192879e8097) (w 0x5c413e82ed0235 0x165430681eb0016 0x17ec122809d0f52 0x7401586290892)))) (q (q (q (w 0x1d041e6833d041a 0xe3c0af85290a56 0x33430a850b004e 0x34010804b027a) (w 0x137c30a80f8803b 0x2cac10e8870813b 0x3e6129829d031e 0x3e408dc3250f51)) (q (w 0x24ac39a871b025a 0x20043e48655018e 0x12c04e813d003a 0x760068021019a) (w 0x3340c98c2f053d 0x7600e84bf0096 0x31e32e850907e9 0x2ebc17081b10211))) (q (q (w 0x73207cc13b0c2a 0x3c21282090cba 0x197406380f90766 0x742d1839d0276) (w 0x3340108615001a 0x7f43cd401d8096 0x14c400681110097 0x42600e87d70042)) (q (w 0x24745fd85990281 0x2f446b413d9042 0x13141ef86dd0702 0x29f424f813d0ece) (w 0x18540c788ab018a 0x101c3e786010042 0x743e687d50f76 0x42401085310096)))))) (q (q (q (q (q (w 0x87c09b404b803a 0x15d42e185c507ee 0x3d404a87b500ee 0x1e444e87110402) (w 0x17dc2cc87291342 0xa8443b854d018a 0x1f34006818f0792 0xe843eb86230faa)) (q (w 0x74010804b06be 0x1f2a025c01d080a 0x8400e804b0072 0xff426784ee80f3) (w 0x2565a085730c0a 0x12e0258079097d 0x7430a81910fad 0x84025839d0b46))) (q (q (w 0x8401c87d68097 0x12e00e804b0f96 0x1a9420083fb074d 0x83411285c3093a) (w 0x23c64c83070aea 0xc0c0eb8729058e 0xbdc43885990cd2 0x1b643dd8c2105d6)) (q (w 0x1f2c04884df0eba 0x3432d83a9156a 0x1f5402580210a62 0x1e600e87d7003a) (w 0x7403c80f70f35 0x17bc0e686c280f3 0x2ebc2a483a90766 0x14c43b0879b031e)))) (q (q (q (w 0x1f2c09d85a30c2a 0x1e432e839d047e 0x7400680210096 0x7400681f28097) (w 0x1e600e81630096 0x12c09f87f70f35 0x1f2c3e6801d0042 0x743eb8079003a)) (q (w 0x74025828e80f3 0x1e600e840500f2 0x1e42d181270fad 0x6ea047c01d0042) (w 0x2cac17b8871046e 0xe74129829d031e 0x1e6c04782a88123 0x8402580790122))) (q (q (w 0x3d600e87cd001a 0x9fc1048c67103d 0x1b0c07782f3084a 0x197407c80c70766) (w 0xe7430a80f50276 0x1e6c04787cb0c16 0x8402580790122 0xc0a00ec01d001a)) (q (w 0x17a010c3071986 0x5ac0d9404b82f6 0xcc44b2405f8cb6 0x23cc17981731552) (w 0x1e6306824701c6 0x17140f282f51371 0xbac15389eb0b32 0x74117899f060e))))) (q (q (q (q (w 0x15f2047c623019a 0xb4452286ad0dda 0x17141df81e51372 0xa9c4f585990b8e) (w 0x8bc4cf830705d6 0x271408c40918c12 0x74117808f01df 0x1ed42c58000811f)) (q (w 0x103a07ac99f058a 0x1b5c1188bbd18ba 0x261c0ed81e103ca 0x3d44cf822f0232) (w 0x33404782a30772 0x2ffa047c01d08ce 0x3d64bf82bb1326 0xbd414c40f78fda))) (q (q (w 0x3e618382eb054e 0x3da084c22f1385 0x9ca047c01d011e 0x27402f40f792b2) (w 0xa9c0f0898280bf 0x2ef406580bf060e 0x1fec3e48309120a 0xb641b840bf845e)) (q (w 0x8cc05f801c8197 0x6c0be40bf811e 0x6e26f85f10c52 0x6c00e80910ff5) (w 0x3340068233017e 0x6e086808f09be 0x2fd4183803b1635 0x1a43fa822f120a)))) (q (q (q (w 0x14c43d487c9004e 0x23c00d809d003a 0x83201dc00d019a 0x124c56f84af0682) (w 0x23c26f801b0076 0x1cd411780ee8037 0x2fc249805f003a 0xee00d808f001a)) (q (w 0xec04e801b13c9 0x74084800d011e 0xee32d81348037 0x261c11881e11789) (w 0x255438d899f060e 0x279202fc12d0076 0x8bc18382eb0eba 0x334047801b00be))) (q (q (w 0x1243e3401b803a 0x94408c405f8fd6 0x1c644aa88f900ca 0x248c014820080cb) (w 0x78417581a502e2 0x94c1848119060e 0x2c32047c4670002 0x8145d581d5042a)) (q (w 0x5942c688de813b 0x328403240bf85ba 0x4aa077c2a31002 0x274100816900e6) (w 0x89c05f869f054a 0x194047821f0442 0x4129800d130e 0x7400d87eb08ce))))))) (q (q (q (q (q (q (w 0x3bc06682dd0c46 0x1fac233800100be 0x236c00e801b019a 0x17e00d87a71002) (w 0x684074835705c5 0x9344e982bd01c6 0xa14365884d0d82 0x200c5268221044e)) (q (w 0x19630689c31326 0x200202fc32500bd 0x33402f88db0076 0xc943d3401b8036) (w 0x6c07a87d88077 0x84a02fc01d0292 0x5244cf84bf0cb6 0x2e400d805f003a))) (q (q (w 0x16c460401b8036 0x2f1405e833f00b7 0xc2416580c9060e 0x1f54039c22f00bf) (w 0x242047c01d0036 0x188c0868ca10546 0x2e608780f8813b 0x101c3dd809d0e52)) (q (w 0x14f438889910fa2 0x267c4d082c50002 0x1e6c30b8467011e 0x743ea822f0f9a) (w 0x23e00d87d70c46 0x1f5c3ae822f1091 0x6c00e87d5011e 0xea203ac01b00ea)))) (q (q (q (w 0x6c03a87cb02a6 0x602047c01b0fae 0x28b204ec01b00ea 0x1f3c0308a6d16ee) (w 0x100c04e87d1004e 0x2bac162899107fa 0x1f2c305822f0612 0x743ea80750f9a)) (q (w 0x6c3eb8623011e 0xff42018bb280c3 0x26ec4c88973013a 0x11544ed8759058a) (w 0x23c1178309012a 0x39c17387d70c46 0x743ea80610f36 0x1d43e587cd0c16))) (q (q (w 0x2ecc4bb40618036 0x1d61fe84031316 0x1f5403089330fad 0x1b1a00dc01d0036) (w 0x1864c98285149a 0x72047c0b3097d 0xa4505409d80be 0x1ea430b82530536)) (q (w 0x1fb2014c937097e 0x43ec879f040e 0x7840d281710052 0x6c18482c50232) (w 0xbac04e801d0292 0x6ac1018184813b 0xf2059c14b114a 0x196450680b5143a))))) (q (q (q (q (w 0x276179809c807b 0x257a05fc3750039 0x38e32e861709be 0x7dc26d8619018d) (w 0x38c25f81d70cba 0xbac04e80bf03ae 0x206a074c00d0036 0x75c07180e905e6)) (q (w 0x34175809d017e 0x44a04ec3070036 0x2c3c3e440bf839e 0x144c3ce40e39296) (w 0x3a60068149097e 0x82077c22706e9 0xb1c5fe406180c2 0x88411380ef0606))) (q (q (w 0x4a207ac01d013a 0x1aa07cc4d307ba 0x12e429c84f10bbe 0x5c407c86cb0b3e) (w 0x1bdc34f82ab0052 0x143c2dc8993130e 0x1240778303058a 0x17fc01e87fb0c12)) (q (w 0x3d404e82270442 0xa600e801b017e 0xf63d486d3126d 0xb14098855d01fd) (w 0xc0c2c1804102ca 0xa4175803d10e2 0x7400d800d017e 0x1ec3cc402981ea)))) (q (q (q (w 0x1e843d4872317a2 0x54397403d8f46 0xc7c66640418fea 0x25d43c285e10492) (w 0x5bc36340498296 0x1a144c9810101f2 0xbf4067806b8182 0x1245e68c49058e)) (q (w 0x88400d85b90bfe 0xf4020809d003a 0x7400d800d019e 0x6c00e80bf0002) (w 0x1202014c0290292 0x3406788110992 0x3154040403d8036 0x3425f803d0e56))) (q (q (w 0x206c3ec81490036 0x1e2014c1490052 0x7403dc5ff01a2 0x49c2d5845c8183) (w 0xd141da40d1926e 0x304068845513c6 0x183404e801b001a 0x30400040d1803a)) (q (w 0x3060a4801d01a2 0xc0c26482eb1559 0x33425d845d00fe 0x5240068937058a) (w 0x1a6a068c01b0cb2 0x167c0a686f503d2 0x1f6c48f80070a0e 0x1f7425f817901a2)))))) (q (q (q (q (q (w 0x88411380bf0182 0x183404e801b0b72 0x52400e80290bfe 0x9c0778060800f) (w 0x6c0718b0f0f52 0xa600e8007013a 0xa440d81f9097d 0x1c00d800d0aa2)) (q (w 0x10a40da87168053 0x161449a85d30632 0x196405a8415001e 0x168c04e821f003a) (w 0xbf403540618036 0x1246248bcd058e 0x8b406780610fea 0x16e42ff8029000e))) (q (q (w 0x27400e82210036 0xa40a4801d0002 0xd7408287bc80c3 0x196401e824f036a) (w 0x3a438987db10e2 0x18440d808f097e 0x74006822d0052 0x168c298809d043e)) (q (w 0x2fc0a4801b000e 0x38a014c01b003a 0x1c298801d00ca 0xf601481490036) (w 0x132400785850521 0x196405a80b1082a 0x2030c5a3043e 0xa40a4803d00f6)))) (q (q (q (w 0x10fc03f403d803a 0x196455d807b0992 0x6c01e84bf0c46 0x740148149000e) (w 0x1e00d801d017e 0xa63d48b0f0f41 0x2c3c38d80930645 0x27400e822d09be)) (q (w 0x1d7201ec0070036 0xf43fa8041078e 0x6c0038029001a 0x1fd406589e4807b) (w 0x6c006848104a6 0xa4006821b007a 0xa600384df0036 0xa43ed8621097d))) (q (q (w 0xa600381490036 0x1fec1c38bd10f91 0x16e402482c5051a 0x2bfc35e403d8442) (w 0x12628783730306 0x10c40248aaf0f91 0xf424087fb0e36 0x87c2ff800d0496)) (q (w 0x74116801b0cba 0x1c26f8029013a 0x7c4144853a8053 0x10c41a385d3001e) (w 0x1ea438d88710582 0x1b6432988190bde 0xa42d1813b1576 0x197410f800d09be))))) (q (q (q (q (w 0x74116801b000e 0xdd402c4007813a 0x2741138007097e 0x1e192801d0036) (w 0x120450683c70e51 0x6c3eb800d002a 0x1f5a014c0070f36 0x3c003801b065a)) (q (w 0xa601484e509c6 0x1f4401480ab0039 0xa60038269000e 0x1c445478239152d) (w 0x192c4388acd0b0e 0x196400682eb05ee 0x19a400a8728807b 0x221c175803d0f96))) (q (q (w 0x3432c85130e0e 0x743eb85a30c2a 0x1e6c00d80290f9a 0x1844e14015800e) (w 0x1c3e6801b0fae 0x1f3415480150052 0x28c200ac015000e 0x1ca412487970442)) (q (w 0x18ec1628c5512ea 0x52c50a85750786 0x1f5c58787cf1112 0x197400385b9001a) (w 0x180400e801b002a 0x120200ec0070fa2 0x1f5c30c80c709b6 0x3400d8015003a)))) (q (q (q (w 0x82c31d401d800e 0x3204539800f068e 0x186432e85090e0e 0x743eb813b0b46) (w 0x1c00d800d0f36 0xf5a003c325002a 0x27ac1758015817a 0x1741e285c30b32)) (q (w 0x1c221812f00c6 0x1bb44ca401d8c2e 0x7b436f850714c6 0x743b384c51502) (w 0x31453e84c9093e 0x1e8c3cc84071156 0x1c22887a70f3e 0x195a00ec0ad0c46))) (q (q (w 0x2b1400e40298242 0x16643be401d815a 0x188c1758657145a 0xc5201ec4c9093e) (w 0x146c1b0800b009e 0x147c29280a70686 0x28f44dd891d15a2 0x27ac63c8c25145a)) (q (w 0x1ed42ba85c30b32 0xc0c18382c5043e 0x188c2288a4d007a 0x18c02e8057093e) (w 0x110c53e84c9025e 0x1e9c2038617000e 0x1e64455800b8f3e 0x7600e87a70f3e)))))))) (q (q (q (q (q (q (w 0x26e448e853513a5 0x7b42e18a5d0ece 0xb1411287b50aea 0xf9c1818197060e) (w 0x114453e84f1093e 0x12620380070c46 0x19bc34a89890099 0x16646068c2d0d3e)) (q (w 0xbac17682f10cae 0x89455586a2809b 0xc0c18381970cde 0x174031804d134e) (w 0x185c2038049025e 0x12631180070886 0xd0c1bc88b70629 0x1b4038859c809f))) (q (q (w 0xc9400e87a880b3 0x1864f08006803b 0xf400a401d803a 0x4bc02e8063002b) (w 0x185c53e88ab080e 0xf615d80070886 0x16643e0899d1755 0xf041e285c306c6)) (q (w 0x13bc278849f0ece 0x1c393862308a2 0x15d454c813680cb 0x123416780590402) (w 0x185c1f685b50066 0x166431180b70886 0x21c10780a08067 0xadc10685b700b2)))) (q (q (q (w 0x85a035cb470066 0xc0c18387c1058e 0xbac0eb82df150a 0x1c9c31189eb1756) (w 0x83c051406d818a 0x40c25985b700b2 0x1b45a3806b0066 0x1941fb80bd0192)) (q (w 0x1f0c38780c50e4e 0x5fc22182bb007a 0x188c00389a1016e 0x1fcc19082008067) (w 0xf141a18363091a 0x127c3b383c1123a 0x110c22884ef09e2 0x1a4c2cf813280b3))) (q (q (w 0x17446b83850dee 0x2f451e831306fe 0x293402c804f01ae 0x18240628617000e) (w 0xcc3fc87c704ee 0xce00e80b702fe 0x19bc1158bc51939 0xf1405e85c911ae)) (q (w 0x127c15d80c50ece 0x18c02e88ab14fa 0x114402cc407025e 0x1f2400384430c2e) (w 0xa74227876280cb 0x1984400806504a6 0xce00e80b70066 0x17ec283824504ad))))) (q (q (q (q (w 0x234428687c100cb 0x1824062846303c6 0x114453e83fd0f86 0x138c27284430c2e) (w 0x188c26484ed09de 0x1fca036c601000e 0x118c468850d00ca 0x18241fc80c503c6)) (q (w 0x180403687f90f8e 0x185c228862302fe 0x139405b80070886 0x132427784ed09c6) (w 0x132453e87c880cb 0x7401980651002 0xbac0148bc48067 0x2f446b866f193a))) (q (q (w 0x185c097805d00c6 0x195a014c0070886 0x327424e82eb00d6 0x17446b866f0d96) (w 0x32451e831306fe 0xfec0278715017a 0xa41fb840b0802 0x188c3df87eb0c2e)) (q (w 0x2dc0bf80c50e5a 0xcc00e87ed000e 0x8d4046859c80c7 0xb3c38a82e90c82) (w 0xcdc495850d104e 0x118c18988d1079a 0x5fc0bb80c50e5a 0x2dc00384430c46)))) (q (q (q (w 0x138c27282a30fd6 0xcc3df80630fda 0x7600389e1003a 0x46c019c61707b5) (w 0x1a0402782d680c7 0x185c22880fd025e 0x72035c0070886 0x2a4a036c0071546)) (q (w 0x7f43cc407182c2 0x1c4ad8531007a 0x1ea40a1806d0076 0x1b429881fc80f7) (w 0x1ee0038aa300f6 0x248c1b4825b002d 0x63c30b8201091a 0x1ed45258a3c80ff))) (q (q (w 0x1fc1758303058a 0x1b4088895b0886 0x20ba043c00d000e 0x1ed456881cb0476) (w 0xf4387809f022a 0xac10684330966 0x256c51e8337005e 0x188c4d0806d0222)) (q (w 0x110c03d80870012 0x1c9a046c00d000e 0x256c062808d007a 0x2cd201ec00700da) (w 0xda416780170b22 0x1fc24682f910e2 0x188c22186170402 0x235c1bf407f801a)))))) (q (q (q (q (w 0xfec200804f0d96 0x83424e8029017a 0x1fc51e8313066e 0xf43df80c50e5a) (w 0x1ec036895b0c46 0x1643e44029800e 0x114430b80290fda 0x1c036895b0886)) (q (w 0x1ed41d28ad08053 0x1c64259809f022a 0xac368820d0866 0x28f41898337005e) (w 0x188c08887330012 0x1f1c40080c5010e 0x256c22180290fd6 0x34003807b00da))) (q (q (w 0x87c02b81b88013 0x13c2014c30701fa 0x564014402b86f6 0x21c414380d50402) (w 0xd94045848d05d6 0x110c30b80090b5e 0x1ec003806d031e 0x2a8c0034009801a)) (q (w 0x183402440098012 0x2e00488ab0016 0x50c00583e50f31 0xec003806d12b6) (w 0xec1f287a88017 0x2412e8aa30016 0x1a62004c00700da 0x342488175108e)))) (q (w 0x3403180088017 0x124459384828053 0x282a017c4430c2e 0x104c2638b4f0652) (w 0xcc0e885ab030e 0x282a01dc00d0716 0x185c1a1848d0642 0x1ec0070886))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026874047126208553),(1,8744788131264694026292),(2,3800470679781305139209),(3,212),(4,131956295262248),(5,968391031363526813),(6,163),(7,14631420108),(9,13503521121745284743238),(10,42041825119263627089673707439960145924),(11,9798992004),(12,69521536635570077950394568),(13,1966292),(14,1080990369440260136),(15,62128917127173),(16,222105509994537),(17,3221561349),(19,127008962437172),(20,122060220579880),(21,3579046696654052360220),(22,4868350302393597628638938247872644),(23,122060220833993),(24,16980287575),(25,1139543211775811746),(28,139103723774005),(29,40047638594530191968436159931370274856),(30,9298190459524502446151),(31,279805280065893262332160024616),(32,72846193315453555402637340),(33,215423632351540509353345081362),(35,4990047229548098434626918186107015),(37,463910897015136263),(38,2787928024553848583309938553544353727062786052),(39,8191322759750350348359),(40,132506520821961),(41,8892371100950370828488),(42,1787976883573596178),(45,1787951593262489604),(47,3557163049),(48,1761481),(50,5132043910464192443872541489766440),(51,69823804956922690296709282),(53,67103315417354976282869766),(55,6913007703),(56,69218862193057785738993704),(57,7583735849),(58,19608405102681809550238081985791705092),(59,110510650499112),(60,522447796901847044),(62,8560320698773867495464),(64,16980517052),(65,1139548160517185588),(66,76473007546182902513541160),(68,67707815860250107673239648),(72,619037122958287664450097192988),(74,508960090045734941),(75,549702808171324472740910219334),(76,391859351230799900),(77,1139536611752910900),(82,9298240007363049529397),(87,101167351906356),(89,727939574434729834040864931881),(92,75566940032958676819378205),(95,132506184319017),(105,118761551675596),(109,508963389251969103),(114,123710025072726),(117,26297235908875983100362756),(118,138548129112086),(120,56630687752199),(123,6936777500419930759220),(131,139103322202328),(132,7583752233),(133,1842016232959148050),(136,76473081517829873563090984),(139,132506655170631),(143,138553566339158),(145,508963386768678965),(146,423389498370605070),(156,30240126844950),(157,132506655138011),(158,40878446518035762688594151984522174537),(162,1040411787265081384),(164,712789),(168,138001058594868),(170,70126147159862928817594504),(171,95118829191208),(173,125905692565544),(174,90718635196456),(175,125905154768936),(179,9335160512714548461654),(180,125905155432500),(182,1026915284114505769),(187,1139533314090524834),(195,100617059360808),(196,1139527816062410804),(198,100616522227752),(199,127005875298344),(202,531472590289100822),(206,1080992019110461481),(207,47833655205929),(209,436896997912944662),(211,16107044951),(212,16107880560),(214,125908377215123),(215,200118431785009),(219,8302034749398053003409),(222,12416630825),(223,609138438975003871654152167479),(224,1085495069047840807),(225,72846340961485176640823351),(227,252556090025577527100190015492),(228,609138438975003871660595593416),(230,77380476935391137415102669),(233,4058747614811174461495),(234,102266259734690),(237,62127776178221),(241,3431499767861364768796),(243,594283158466672309414565298359),(250,40136201281540),(251,9445818455307559731362),(252,9335137996366081876130),(253,3874408231249658874001166062125096),(254,56078784438312),(258,12819292332),(267,31133566358615309953417220),(268,123709689569481),(273,54172004148843778249769255118813184040),(276,508963388580618269),(286,132503030833192),(287,8892375605650248097954),(297,12282388532),(303,35667480922045636036050948),(304,1040449175089119285),(309,123709353992393),(310,279805280065893250236458090502),(311,103366442500148),(312,101167016476724),(313,103366039732276),(314,103366442385460),(316,292188005152419547238335954948),(317,8855477605104289062964),(321,139103255052384),(325,1031444175865422030),(330,139103523487844),(334,101717106917416),(335,139102583701558),(344,508963386433019940),(349,7584096335),(350,531458295094239254),(353,139103657705574),(362,97926681115942210632744964),(365,139100905906228),(370,2068986535140217422234470829850628),(371,531478088451285014),(383,981903480318443653),(384,1031448024424554697),(386,4899266567),(392,1135017063099064361),(395,4169419074803425943564),(397,21460573363691889757585447),(398,64877494984723),(401,16912711733),(402,55),(405,1040457422299242536),(406,16980517069),(410,968374534258720808),(412,26575601681),(428,132506789158952),(429,8781695141206782714022),(437,277332119812184741712528523282),(438,70126220951341722898841734),(439,508936997549875206),(449,64878099079175),(450,26374217734),(453,132506789388328),(454,15101321420),(455,128108608659496),(456,117112150016204),(457,61579564081225),(458,4280153587387268964388),(459,8560262142083443753095),(461,128108474212392),(462,132506789404712),(464,128108608430120),(465,1567305453124878364),(467,224306412503116),(468,139095066730549),(469,1139520662726672456),(470,15033172055),(471,125906362728488),(473,9298244508218461790415),(475,53332153065545),(477,1040457421293019176),(485,1139511322648936488),(488,123709488275657),(490,828760196896948264),(492,4169324483266855952406),(496,1139548158437138620),(504,17531453724441157293981700),(516,30239321464838),(523,15034138720),(526,40135731576873),(541,139103321825332),(550,846777897297674292),(554,3691323399),(558,1139514621251829812),(566,51682885550102),(569,6510272582),(574,26642407428),(576,9335137990865302339636),(595,74357129229057795260227625),(597,6789203555527171481652),(607,16913187028),(608,8560329705973458854023),(611,130857119236286),(618,98531217871284160220946438),(620,29319919518907465856073734),(635,103366442246196),(641,9335137992516583219252),(646,15436906723),(662,1139534964633034804),(670,8523219974117707382825),(691,117658213859381),(784,139104396026081),(793,9445872513900076630225),(798,1157556511042060466),(799,14362787959),(817,213856219611140),(819,216055242866692),(823,222652312633348),(824,224851335888900),(826,21762140573662811898560516),(839,3350821),(847,217707194990636),(849,222105241501740),(853,30829748465705265861550086),(860,3318085),(867,222657145061452),(869,217709342736460),(871,491579),(899,139104396042430),(923,132506252411087),(930,1013427027636928646),(940,180229),(943,8892393620595224207441),(947,3431499767861163425820),(951,463918595274473513),(981,56630687899703),(984,17181941933),(1016,47832446869511),(1025,491575),(1040,508967237811183693),(1042,47832917008437),(1045,47834259308599),(1046,17248821360),(1050,1085494517279801510),(1055,968391031967555785),(1057,16980385980),(1061,9445872503450890420381),(1064,125908511531209),(1068,14497276117),(1082,522474188402360356),(1084,132506655170758),(1090,8560320698775009566884),(1093,56627600588807),(1097,522450545815232548),(1103,16980517095),(1109,62128917282889),(1112,138000387637410),(1113,712712),(1120,218254266122244),(1121,2751643665),(1123,40136872591401),(1125,27179327494),(1129,508960089106333737),(1131,218257957208073),(1143,454903698095939622),(1144,9224480046622218576019),(1149,178676478173188),(1154,40135395975206),(1159,62127306489873),(1166,51132458672198),(1174,950368930701697046),(1177,139103321333801),(1180,463918595878494230),(1197,1040453574143418569),(1203,16913301621),(1204,29319919532424863888818204),(1205,109963377180735),(1217,31131979875570177766735876),(1223,56630687899667),(1224,9335178504565552709680),(1231,7583793193),(1232,1139548152262303761),(1234,970580657874800283588296359942),(1244,2250764014361342476316),(1245,3099287206958198734852),(1247,4899397673),(1250,3020234781),(1261,4899282966),(1262,393263),(1291,59380540940324),(1304,4132561606655657517102),(1307,1153058960069877823),(1310,14430150852),(1311,3691372566),(1314,64878099079215),(1318,6510207049),(1319,98531217821736868141146180),(1321,56628540227631),(1329,892973),(1331,722992045518114597826852093956),(1336,4899397639),(1337,9445872507299181199522),(1342,62128917299273),(1348,2069021197763733339731811557851140),(1352,887265758219247657),(1357,30829305680793252013326340),(1359,1031443076219551945),(1361,15101255893),(1368,118761551634565),(1379,574468863618817452035002777672),(1383,9076798002144061571207),(1384,1080994217999245484),(1390,118211795853513),(1392,122105787695947765250334756),(1395,14497259667),(1397,5838807047),(1400,11953981098307493601284),(1402,1135039063399170237),(1405,959382182841344197),(1414,7932955736241568268438),(1415,16980517093),(1417,16980476129),(1421,459401799561175046),(1429,8523251547150365376678),(1433,1085495069048881318),(1438,222105509896221),(1445,5839069225),(1449,125908377288905),(1452,10773348927599706152964),(1454,51682885427238),(1457,1152978135294746679),(1458,13355458647),(1462,69823804902881143901438114),(1467,7919591511),(1468,27447959558),(1470,15235457220),(1471,6510329933),(1484,999917878961954963),(1489,55528894382125),(1493,9224444015624163000482),(1495,132506655170726),(1502,40135395975204),(1504,454896551404675113),(1506,26575626284),(1507,47833453936695),(1516,4095636594410358423596),(1517,34156250045217882449068076),(1526,31131979925116371476004908),(1532,53331481927688),(1533,4280099542545560346697),(1558,222105577119788),(1559,16980385847),(1572,222105442885678),(1578,9335137972723360481437),(1581,463924093772226582),(1592,1112516666678870180),(1614,222108932620341),(1615,1044962122512392367),(1632,125909182619849),(1636,1040457422299799716),(1641,9335092956518296076445),(1650,108306794856489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x166431e85050a6d 0x22c40ea865704b2 0x185c10281f70076 0x1c30480090886) (w 0x1d7c1be403b801a 0x14bc28283130a6e 0x8f42c1815b0a52 0x18241c5803d0076)) (q (w 0xee00680090066 0xe1402786f50025 0x141c1c18bfb0056 0x1144062803b0082) (w 0x182452686010b72 0x1f2400680070012 0x3400480330ff6 0x2401987ed0052))) (q (q (w 0x182404b4013801a 0x2e6455880168077 0x185c0098491159e 0x4e01480070886) (w 0x17442ba82670a29 0x29345fd802b07ee 0x1f243fa8303018a 0x8f41ce86010fda)) (q (w 0x14142638bab05d6 0x63c5d785490bde 0x4c2d1839d12b6 0x2401984510c2e) (w 0x4e0068029000e 0x2bc07983d5002d 0xf6129829d066a 0x8fa009c0290026)))) (q (q (q (w 0x62014c00d073a 0xf4424780290e6e 0x1c22180090026 0x4e20384a68013) (w 0xc8a00cc7a70f32 0x62005c4830016 0x28f200cc4430c2e 0x1f1c253804f19ca)) (q (w 0x2400384430c2e 0xa403980088053 0x30b4010402980c2 0x115411380d90cde) (w 0x106064841d13b6 0x7d423e82c70d3d 0x32420e8221044e 0xcc00487c913b6))) (q (q (w 0x2a024c00d0052 0x110c30b80490922 0x3400380290066 0x1154204806a8017) (w 0x64014c00900d2 0x66004800b000e 0x6401980290f51 0xc1a00cc00d0016)) (q (w 0xcc3e3822f12d6 0x2400c87c9001a 0x26c102803a8033 0x129c07e804f01aa) (w 0x20043fc852d0a0a 0x4034853d0026 0x1c221861708ce 0x222a009c00904a6))))) (q (q (q (q (w 0x198c347804b16b2 0x9419386b30d76 0x3f402780a9118e 0x143c3fd84a707fe) (w 0xcc00080690a7a 0x114430b84670026 0x3400480070886 0x8bc05c80908027)) (q (w 0x9ec3e387c3133e 0x4c3e486230902 0x2c00486170032 0x21440004013801a) (w 0x2400384670026 0x26fc3df40138016 0x24003879f005e 0xc1458d40198026))) (q (q (w 0x2a415381e11306 0x24145de83070046 0x1fac117899f01fa 0x1fb400680690902) (w 0x4c004800b0032 0x1efc24880888013 0x1c00980190012 0x1e9a004c0071546)) (q (w 0x1e7c3d4832d14fa 0x138c00784df0992 0x2e192800909ca 0x79c5b686410f61) (w 0x11ec58685f704b2 0x3c0bb832d08f2 0x4e00684e509c6 0x740c7811108be)))) (q (q (q (w 0x137c0038443065a 0x2427284e3001e 0x145200cc00d06e6 0x9943758309035e) (w 0xe0c2f288c104c6 0x128414587f50a0e 0x78c06480bd0946 0x18242778a4d09da)) (q (w 0x139400384510ff6 0x1fb4264860109c6 0x51200ec00909be 0x11e41b482ff15ce) (w 0x741ce818f1666 0x1c53e8801018a 0x1fb427284e30992 0x2426f800b0032))) (q (q (w 0x6401e800a8033 0x2f406e84d88017 0xb141f0401981fa 0x20040fa862308c6) (w 0x110c0038a7d0192 0x138c00784c9000e 0xa6005800909ca 0xa4017c28b0001)) (q (w 0x1394271800708ce 0x71a014c00b0012 0x7406e814b0a62 0x276c03483250fea) (w 0xa2c05e80c50192 0x3c014832d0016 0x1c00484e509c6 0x13940038467005e)))))) (q (q (q (q (q (w 0x76005800909c6 0x78410189830d55 0x2ef41838023054e 0x8e117899f120a) (w 0x37401180bf0fd5 0x1a407e80a901be 0x137c00e800b0047 0x63c009401d8012)) (q (w 0x1f2419680650222 0x138c00783250f32 0x3400e800909ca 0xa60c78b328027) (w 0x4e0098859000d 0xcb43e3403380c2 0x3c02f822f0f92 0x2400e84e509c6))) (q (q (w 0x138c007803315ba 0xce003800909ca 0xcc233802f0025 0x24272800709c6) (w 0x3c0038443107e 0x4e00484e509c6 0x1c00e8add0f7d 0x4c27284e3001e)) (q (w 0x14a2004c00909be 0x142c0ad8013871e 0x6402d86ca803b 0xb7c04240198576) (w 0xce006845c805f 0x12aa01dc00d0e89 0x34539403d801a 0x12e0068c548093)))) (q (q (q (w 0x334a027c00d1095 0x340334059801a 0x17e006816680b7 0x7ea030c00d03f1) (w 0x142c009400d801a 0x63c1c785488027 0x12c04040638a16 0x17d457d8b7c8097)) (q (w 0x168c0c788350a92 0xd6a032c3590c32 0x106400740678b5e 0x1b64b484ec80d7) (w 0xd3403dc05d0701 0x127c1ef876680ff 0x22ac5fc80cd018a 0x216469806914fa))) (q (q (w 0x29f453884c90099 0xb0c30a8623080e 0xa7c01f801f0012 0x1ea026c0090c7e) (w 0xa041ec826d0086 0x91c01f80e7017a 0x18fc02687a90fc6 0x1b1201fc4070012)) (q (w 0xac1e08a4f0216 0x22ac06282bb017a 0x6c20384510062 0xd0c1dd87f48087) (w 0x314015891d027a 0x101c30088ab076e 0x10c3fd87e3031e 0x6c228803f0c32))))) (q (q (q (q (w 0xea4400403f8012 0x2401f80438fc2 0x13616187fa807f 0x1ee39a80310e55) (w 0x240218085007d 0xb1417e8990807f 0x7c311812304be 0x1824004879d0fc6)) (q (w 0xaa00fc40700fe 0xd2406d80c5123a 0x52015c8ab080e 0x7c30c82bb0192) (w 0x29f4455802b0fc6 0x1fc004801b08a2 0x200200ac03f080e 0x6c00a87e10062))) (q (q (w 0xe144d240158012 0x182c12380e714e2 0x2400a8416803f 0x14dc18d8538802b) (w 0xfe0c382928057 0x200c3ce80590acd 0x243f18843058a 0x10e00480150fba)) (q (w 0x85c30c805f0fb5 0xc243ce82ef0456 0x210c16283250606 0x32405e80090fc6) (w 0x12021c0150086 0x23ec16a40058bbe 0x16c052801c80bf 0xb438d8445025a)))) (q (q (q (w 0xd0c2d78011121e 0xeec64f806306da 0xdcc285832b071e 0x460c7801b0c2a) (w 0xc5c5e281dd0b91 0x32741d184010aee 0x2de433786dd074e 0x9e402e88d709ae)) (q (w 0x1fd45bb80e11166 0x13a400f87a90022 0x32401881490c16 0x6c062807b017a) (w 0x10c5a58467009a 0x1449c4011802a 0x443d580e11166 0x3ec02f40058086))) (q (q (w 0x33455187d48023 0x140d48005002a 0x5600587dc800b 0x2e0fe800b0f39) (w 0x1f8a00ec0090f39 0x541ce800900c2 0xb600487dc802b 0x2e00280150015)) (q (w 0x1ea200ac0090fc5 0x10e2858063037e 0x7c3d48b650051 0x7e233804d073a) (w 0x72400785ef0399 0x1fb4416813b0766 0x18542d18043003e 0x182c1d4804d073a))))))) (q (q (q (q (q (q (w 0x16e41b9800b08ce 0x324172400b800a 0x52c05e88ef00d2 0x104027879c801f) (w 0x2406286590e56 0x54016800b000a 0xdcc18887a8803f 0x4408b87f48053)) (q (w 0x9dc06489db001e 0x52400580050052 0x7c1d48467009a 0x3e00487d88017) (w 0xb5200fc24717d9 0x19bc46b834d0706 0x1824351869f0d72 0xc2418181ff05de))) (q (q (w 0xa416280808053 0x5406480bd019a 0x2458782948053 0x298c18481d9142e) (w 0x1400a80290596 0xa7c3d440298016 0xa42dc83928083 0x5a002c00b000a)) (q (w 0x13b2005c32b035a 0x208436384cd024a 0x3f401b800b0fb6 0x2f64337847d006a) (w 0xa615d86a30d3e 0x1f6401482c70d9d 0x243de872b00b2 0x31406480bd0036)))) (q (q (q (w 0xb400a8325003a 0x8944ee401b8b72 0x1f8200dc0050036 0x227c01640298012) (w 0x6e00d80150052 0xb63e383d10fa9 0x2e28584c10015 0x2f409c82f11511)) (q (w 0xd607388250192 0x1b2005c3a10015 0x20045bb84d10576 0xde30580c50292) (w 0x1254135806701a5 0x63c0328037075a 0x12fc1d080350082 0x119c1d4804d04c2))) (q (q (w 0x2b1a00dc0050036 0xb2c5d18893028e 0x6c30080cd0f96 0xe400282610742) (w 0xd61238009009a 0x1f84165822b0611 0xd43ce82050e0e 0x13400d81d70072)) (q (w 0x2a2409c40358012 0x71407380c9017a 0xe545d140378fc6 0x1943fa8801029e) (w 0x12fc01b80410016 0x240268261006a 0x2e00286010036 0x1e200dc42300d5))))) (q (q (q (q (w 0x18201ac6010192 0x1cc3f040378aae 0xd43ce80370087 0x134130800b0072) (w 0x1fd201ac0050012 0x224c5e081471992 0x2dfc00c40378c02 0x32405e8b7709a2)) (q (w 0xd43f1860b0016 0xb2c1f840198012 0xdc09c82ed017a 0xde06480e7104a) (w 0x8405982fd15c1 0x52c05e866f0d2e 0x6440080510fea 0x180457580c9006e))) (q (q (w 0x1402682610016 0x2401a87e3097e 0x9ac1c681b68033 0xeb407088c30e36) (w 0x12fc062807b0032 0x13413080350fc6 0x2e002800b0012 0x7a00cc6bf0445)) (q (w 0x91c52982cb058e 0x764176801e8043 0x8418483031126 0x7e1238a530c02) (w 0x17e4222801b008d 0x1c45a98205002e 0xe6c19781ad005e 0x6200dc0770c32)))) (q (q (q (w 0x1f6c1c183850d26 0x268438982bb0036 0x188c3de801f0c12 0x1ec02587e10062) (w 0x31400f80410062 0x2c0028009000e 0x7402580428033 0x7c062803100f6)) (q (w 0x2c00c8009000e 0x21d457885148033 0x180462482670d72 0xe6c0aa401b8a0e) (w 0x18843f0401f892a 0xbe1d587bc8043 0x86427c826b01c9 0xc424a81070cb6))) (q (q (w 0x240038283005e 0x660028019019a 0x2c00c806f0029 0x230419c8674806b) (w 0x1fd41c18a450036 0x1d6402b80bd003e 0xd43f680e11166 0x1c0a480050f92)) (q (w 0x2c3048019002a 0x119454887f48037 0xd43f684951982 0x643e480070036) (w 0x20c002c0050016 0x263c173836a8017 0xd245e382f103a6 0x6607381a30c16)))))) (q (q (q (q (q (w 0x21e41f585510385 0x119c00c804d00a6 0x1f242dc80150c16 0x1bc026401980a2) (w 0x6400dc041004e 0x66002801508ce 0x1b463885ef146d 0xcbc1cd888501d6)) (q (w 0x1f243ac822905ce 0x11440788c5b16c6 0x6433088010c16 0x57c00a80e709d2) (w 0xc22f401f800a 0x1f41e6849915ea 0x142c1c780131992 0x13a40af801f009a))) (q (q (w 0x1400a801908ce 0xac403a81da8007 0x2540a382f11372 0xaf43ac845505ce) (w 0xb140cf8275060e 0xc4cf822f037a 0x54305827701ce 0x6c00280191002)) (q (w 0xe002801508ce 0x4e001811f0fd9 0x119c19283af0081 0x4200cc0050026) (w 0x1dbc1a480fd004a 0x24b41cc401180d2 0x38407e8057153e 0xcbc18084950432)))) (q (q (q (w 0x13400c80110f92 0x182c1928041004e 0xc3f6801308ce 0xe00284510a1e) (w 0x72008c005075d 0xc19280110062 0x4e58780028023 0xc1c39582f106dd)) (q (w 0x6f4117818908aa 0x1f8400282770062 0xc01880110026 0x11c00b40198012) (w 0x2c13981690a42 0x141978253035a 0x2c05c872a8017 0x26441fb8407005e))) (q (q (w 0x267c18382c505d6 0x18643118451045e 0x1f8400c80410062 0xc01880110026) (w 0x24cc010400b8012 0xc018800b0fb2 0x1f82001c0110012 0xbcc04c400b805a)) (q (w 0x14138401188a2 0x66002826e8027 0x9d200dc00504e5 0x14129401f800a) (w 0x9600282da8043 0x1132013c0050875 0x14019402d800a 0xd600281508067))))) (q (q (q (q (w 0x201bc0051375 0x1401e4001800a 0xf600285028073 0x2ba021c00509ed) (w 0x145334047800a 0x136002815c8097 0x55a027c0050539 0x141e54051800a)) (q (w 0x15e002833480a7 0x6a002c00501ed 0xc9400e4059828e 0xe0018006803b) (w 0x11a02dc04d0025 0x15c02d801701e6 0x7a023c021009e 0xcc0218017009a))) (q (q (w 0x7e0278187031a 0x10e00182950fe9 0x1400d81ef02d9 0x1e72002c003023a) (w 0xb1400c401b864a 0x63c59582eb0606 0x119c1928040809b 0xd44784057803a)) (q (w 0x8141494017802e 0x54029801f0c32 0x28c200fc04f0042 0xf0c177802b17b6) (w 0x145c181830903be 0x640a382c5142e 0x291400f8b770026 0x9dc02185070bfa)))) (q (q (q (w 0x8402780470c12 0xbe401f401380ae 0x6630c804f0042 0xb200bc619002d) (w 0x1141028051001a 0x5c0c682970526 0x13c010805b0072 0x1a006c0190c32)) (q (w 0x70423640118022 0xe740e184c916ba 0x4400e401781ce 0xdbc00b87f28023) (w 0xd541bb804b0fde 0x17842f1882b032a 0x2a6c34686bf0502 0x2ec3f888cb0cce))) (q (q (w 0x4407e8a3f0eb2 0x2431f801301ce 0x1c00e803112ce 0x4600480410006) (w 0xc286800d000d 0x440278021009a 0x461d6800e801b 0x134403784d508e5)) (q (w 0x19c4362800d15d6 0xc7401b40138176 0x2bac07084d10eb2 0x43058017801a) (w 0x660068003021a 0x2bac39a80c30025 0x3400c80010062 0x1f22008c0110006)))))))) (q (q (q (q (w 0x2a009c009005e 0x1cdc1c8400b834e 0x6624a845f04d6 0x232c02a8bc51679) (w 0x2bac39a89c50176 0x64008401d801a 0x1c00980110016 0x465a580008017)) (q (w 0x2c00880230019 0x6a008c00d0006 0x2c00680091696 0x4c01e80148027) (w 0x340058b4b0022 0x2d2c0144011800e 0x2e006800b0022 0x9c3198ad1072d))) (q (q (w 0x196c589803b0c46 0x3a008c003092a 0x600680030002 0x5a007c0310039) (w 0x182c1d6800f021a 0x210c00a40018002 0x6742d88048801f 0x196c00880250066)) (q (w 0xc0068015001e 0x4b407080ec8007 0x740068021000a 0xc0188309058a) (w 0x2c02b822f0b72 0xba001c00d0002 0x400187c91546 0x40034003800e)))) (q (q (w 0x10461780148003 0x42402040058012 0x2c006800508ce 0xb1402c40018002) (w 0x3403483090356 0x40068021045e 0x1c228800b0006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h12 h15 h16 h28 h32 h33 h44 h52 h53 h60 h62 h64 h76 h96 h110 h122 h127 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4163 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),Z2023,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z270 u5 5),(R (R Z1365 u28 28) u155 155),Z2214,Z3413⟩,⟨(R Z643 u5 5),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2486,Z3868⟩,⟨Z957,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2791,(R Z4032 u62 62)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1187 32),Z2049,(R (R (R Z3129 u53 53) u62 62) u63 63)⟩,⟨Z402,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u37 Z2281 37),Z3522⟩,⟨(R u15 Z743 15),Z1732,Z2580,Z3944⟩,⟨Z995,Z1870,(R (R Z2832 u53 53) u63 63),Z4057⟩⟩,⟨⟨(R u1 Z103 1),Z1227,(R u57 Z2080 57),(R u127 Z3245 127)⟩,⟨(R u10 Z469 10),(R u85 Z1493 85),(R Z2352 u62 62),Z3645⟩,⟨(R u85 (R u65 Z868 65) 85),Z1763,Z2627,Z3986⟩,⟨Z1040,(R u37 Z1910 37),Z2875,Z4106⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R (R Z2167 u74 74) u122 122),(R (R Z3316 u96 96) u124 124)⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z1547 u96 96),(R u127 Z2416 127),Z3747⟩,⟨Z925,Z1800,Z2689,Z4008⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R u57 Z2927 57),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2029,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z300,Z1375,Z2220,Z3489⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2511 u33 33) u53 53),Z3900⟩,⟨Z968,Z1848,Z2795,Z4039⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1196 32),Z2053,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u21 Z1452 21),(R u37 Z2291 37),Z3598⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1749,(R Z2589 u122 122),Z3950⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R u127 Z2840 127),(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),(R u121 Z2102 121),(R u127 Z3252 127)⟩,⟨(R u12 (R u10 Z473 10) 12),(R u32 Z1503 32),Z2382,Z3663⟩,⟨Z896,Z1773,Z2642,Z3994⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1932 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4112 u62 62)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z1310 u28 28) u154 154),Z2188,Z3321⟩,⟨(R u15 Z524 15),(R Z1552 u96 96),Z2435,Z3811⟩,⟨Z929,Z1811,(R Z2698 u124 124),(R Z4014 u62 62)⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),(R u121 Z2936 121),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),Z2034,(R u57 Z3014 57)⟩,⟨Z336,Z1388,Z2251,Z3498⟩,⟨(R (R Z695 u16 16) u142 142),(R u101 (R u65 Z1704 65) 101),Z2560,Z3907⟩,⟨Z972,Z1855,Z2799,Z4043⟩⟩,⟨⟨(R u65 Z71 65),Z1201,Z2057,Z3199⟩,⟨(R u65 Z446 65),(R u21 Z1462 21),(R u101 Z2322 101),Z3613⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z1753,Z2594,Z3954⟩,⟨Z1020,(R u101 Z1895 101),(R u127 Z2850 127),Z4086⟩⟩,⟨⟨(R u65 Z129 65),Z1256,Z2117,(R u127 Z3260 127)⟩,⟨(R u10 Z479 10),(R Z1525 u62 62),(R u15 Z2389 15),Z3670⟩,⟨Z904,Z1785,Z2674,Z3998⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),Z2908,Z4117⟩⟩,⟨⟨Z179,(R (R Z1338 u74 74) u122 122),(R (R Z2194 u44 44) u171 171),Z3327⟩,⟨Z532,(R u32 Z1558 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3817⟩,⟨Z936,Z1817,(R u101 (R u85 Z2745 85) 101),Z4022⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),(R u121 Z2940 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),Z2044,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z384,Z1392,(R (R Z2274 u76 76) u124 124),Z3506⟩,⟨(R Z721 u110 110),Z1726,(R (R Z2567 u52 52) u178 178),Z3914⟩,⟨Z983,Z1866,Z2806,Z4053⟩⟩,⟨⟨(R u1 Z90 1),Z1218,(R u57 Z2067 57),(R (R Z3209 u110 110) u122 122)⟩,⟨(R Z455 u74 74),(R u85 Z1482 85),Z2340,Z3639⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,(R (R Z2616 u52 52) u179 179),Z3982⟩,⟨Z1036,Z1905,Z2859,(R Z4100 u62 62)⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1274 121),(R u10 Z2135 10),(R u127 Z3292 127)⟩,⟨(R u12 Z515 12),Z1543,Z2409,Z3694⟩,⟨Z921,Z1796,Z2680,Z4002⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),(R u57 Z2917 57),Z4124⟩⟩,⟨⟨(R Z189 u76 76),Z1358,Z2201,Z3359⟩,⟨(R (R Z560 u76 76) u79 79),(R u127 Z1597 127),(R Z2482 u110 110),Z3823⟩,⟨Z945,Z1825,Z2766,Z4026⟩,⟨Z1128,Z2016,(R u121 Z2944 121),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1140 21),Z2025,(R u57 Z2954 57)⟩,⟨Z284,(R (R Z1366 u28 28) u155 155),Z2217,Z3417⟩,⟨Z651,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R Z2487 u110 110),Z3870⟩,⟨Z959,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2792,Z4034⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u32 Z1190 32),Z2050,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z404,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u37 Z2284 37),Z3524⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R Z1734 u33 33),Z2583,Z3945⟩,⟨Z1001,(R u37 Z1875 37),(R u127 Z2837 127),Z4058⟩⟩,⟨⟨(R u1 Z104 1),(R Z1230 u96 96),(R u121 Z2093 121),(R u127 Z3246 127)⟩,⟨(R u12 (R u10 Z470 10) 12),Z1496,(R Z2353 u62 62),Z3649⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2630,Z3990⟩,⟨Z1041,(R u37 Z1911 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4107⟩⟩,⟨⟨(R u12 Z156 12),(R u10 Z1294 10),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3317⟩,⟨(R u12 Z520 12),(R Z1548 u96 96),(R u127 Z2420 127),Z3756⟩,⟨Z926,Z1801,Z2692,Z4009⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),(R u57 Z2928 57),(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),Z2030,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z323 u5 5),Z1379,Z2221,Z3491⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3901⟩,⟨Z969,Z1849,Z2796,Z4040⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1197 32),Z2054,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u21 Z1455 21),(R u101 Z2313 101),Z3601⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1750,(R Z2591 u122 122),Z3951⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1890 101),(R u127 Z2841 127),Z4080⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),(R u121 Z2106 121),(R u127 Z3257 127)⟩,⟨(R u12 (R u10 Z474 10) 12),(R u32 Z1511 32),Z2383,Z3665⟩,⟨Z898,Z1774,Z2644,Z3995⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),Z2889,Z4114⟩⟩,⟨⟨Z164,Z1325,(R (R Z2191 u44 44) u171 171),Z3322⟩,⟨Z528,Z1553,Z2437,Z3813⟩,⟨Z930,Z1813,(R Z2699 u124 124),Z4017⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z2937 121),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),Z2035,(R u57 Z3015 57)⟩,⟨(R (R Z350 u69 69) u79 79),Z1389,Z2254,Z3500⟩,⟨Z699,Z1712,(R (R Z2562 u52 52) u178 178),Z3908⟩,⟨Z979,Z1858,Z2802,Z4046⟩⟩,⟨⟨(R Z87 u74 74),(R u32 Z1202 32),Z2058,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R Z2325 u110 110),Z3632⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1754,Z2610,Z3957⟩,⟨Z1023,(R u101 Z1896 101),Z2851,Z4088⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1265 121),Z2122,(R u127 Z3261 127)⟩,⟨(R u10 Z484 10),Z1532,(R u15 Z2391 15),Z3689⟩,⟨Z906,(R Z1787 u33 33),Z2676,Z3999⟩,⟨(R u85 Z1069 85),(R Z1957 u110 110),Z2909,Z4119⟩⟩,⟨⟨Z180,(R (R Z1339 u74 74) u122 122),(R (R Z2195 u44 44) u171 171),Z3328⟩,⟨Z554,(R u32 (R u15 Z1559 15) 32),Z2467,Z3818⟩,⟨Z941,Z1818,(R u101 (R u85 Z2746 85) 101),Z4023⟩,⟨(R u85 Z1110 85),(R u101 Z2000 101),(R u121 Z2941 121),Z4144⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1171 85),Z2045,(R u121 Z3039 121)⟩,⟨Z396,Z1393,(R (R Z2275 u76 76) u124 124),Z3517⟩,⟨(R (R Z722 u74 74) u110 110),Z1727,Z2573,(R Z3916 u62 62)⟩,⟨Z985,Z1867,Z2812,Z4054⟩⟩,⟨⟨(R u1 Z91 1),Z1220,(R u57 Z2070 57),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u12 (R u10 Z460 10) 12),(R u85 Z1487 85),Z2342,Z3641⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,(R (R Z2618 u52 52) u179 179),Z3983⟩,⟨Z1037,(R u37 Z1906 37),Z2862,Z4103⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1277 121),(R (R Z2138 u44 44) u170 170),(R u127 Z3293 127)⟩,⟨(R u12 Z516 12),Z1544,(R u127 Z2411 127),Z3696⟩,⟨Z922,Z1797,Z2683,Z4003⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),(R u57 Z2921 57),Z4125⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1362 u28 28) u155 155),Z2203,Z3375⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R Z1600 u79 79) u96 96),(R Z2483 u110 110),Z3825⟩,⟨Z946,Z1831,(R (R Z2777 u53 53) u62 62),Z4027⟩,⟨Z1129,Z2017,(R (R u121 Z2945 121) u122 122),(R Z4152 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1142 21),Z2026,(R u57 Z2955 57)⟩,⟨Z287,Z1372,Z2218,Z3447⟩,⟨Z654,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2488,Z3872⟩,⟨Z962,Z1845,Z2793,Z4037⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u32 Z1191 32),Z2051,(R u121 Z3137 121)⟩,⟨Z405,Z1447,(R u37 Z2285 37),Z3525⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R Z1735 u33 33),Z2586,Z3948⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1879 37),Z2838,Z4060⟩⟩,⟨⟨(R u65 Z116 65),Z1235,(R u121 Z2096 121),(R u127 Z3247 127)⟩,⟨(R u12 (R u10 Z471 10) 12),Z1500,(R Z2354 u62 62),Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),Z1770,Z2639,Z3992⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4109⟩⟩,⟨⟨(R u12 Z158 12),(R u10 Z1296 10),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3318⟩,⟨(R u12 Z521 12),(R Z1549 u96 96),(R u127 Z2425 127),Z3773⟩,⟨Z927,Z1808,(R Z2695 u124 124),Z4010⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),(R (R u57 Z2929 57) u185 185),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1158 85),Z2031,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z332,Z1381,Z2222,Z3495⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),Z2537,Z3902⟩,⟨Z970,Z1852,Z2797,Z4041⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1199 32),Z2055,(R u121 Z3150 121)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u21 Z1456 21),(R u101 Z2316 101),Z3602⟩,⟨Z818,Z1751,(R Z2592 u122 122),Z3952⟩,⟨Z1017,(R u101 Z1891 101),Z2842,Z4082⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1248 57),(R u121 Z2109 121),(R u127 Z3258 127)⟩,⟨(R u12 (R u10 Z475 10) 12),(R u32 Z1512 32),(R u15 Z2386 15),Z3666⟩,⟨Z899,Z1775,Z2645,Z3996⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),Z2906,Z4115⟩⟩,⟨⟨Z173,(R Z1336 u122 122),(R (R Z2192 u44 44) u171 171),Z3323⟩,⟨(R u15 Z530 15),(R u32 Z1554 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3814⟩,⟨Z932,Z1814,(R u101 (R u85 Z2736 85) 101),Z4018⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z2938 121),(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),Z2042,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R (R Z352 u69 69) u79 79),Z1390,Z2260,Z3501⟩,⟨Z700,Z1723,(R (R Z2563 u52 52) u178 178),Z3909⟩,⟨Z980,Z1859,Z2803,(R Z4048 u62 62)⟩⟩,⟨⟨Z88,Z1214,Z2060,(R Z3206 u122 122)⟩,⟨(R u65 Z449 65),(R u85 Z1478 85),Z2330,Z3633⟩,⟨Z830,Z1755,Z2613,(R Z3959 u62 62)⟩,⟨Z1026,(R u101 Z1898 101),(R u127 Z2852 127),Z4090⟩⟩,⟨⟨Z139,(R u121 Z1268 121),(R u10 Z2124 10),(R u127 Z3262 127)⟩,⟨Z512,Z1533,(R u15 Z2395 15),Z3690⟩,⟨Z908,(R Z1788 u33 33),Z2677,Z4000⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1958,Z2910,Z4120⟩⟩,⟨⟨Z183,(R (R Z1340 u74 74) u122 122),Z2198,Z3351⟩,⟨Z558,(R u32 (R u15 Z1561 15) 32),Z2468,Z3820⟩,⟨Z943,Z1819,Z2753,Z4024⟩,⟨(R u85 Z1111 85),Z2009,(R u121 Z2942 121),(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨Z35,Z1180,Z2046,(R u121 Z3040 121)⟩,⟨Z400,Z1422,Z2276,Z3519⟩,⟨(R (R Z723 u74 74) u110 110),Z1728,Z2574,Z3942⟩,⟨Z989,Z1868,Z2813,Z4055⟩⟩,⟨⟨(R u1 Z92 1),Z1221,(R u57 Z2074 57),(R u127 Z3239 127)⟩,⟨(R u12 (R u10 Z462 10) 12),(R u85 Z1488 85),Z2344,Z3642⟩,⟨(R u21 (R u1 Z849 1) 21),Z1760,(R (R Z2619 u52 52) u179 179),Z3984⟩,⟨Z1038,(R u37 Z1907 37),Z2863,Z4104⟩⟩,⟨⟨(R u12 Z150 12),(R u121 Z1280 121),(R (R Z2164 u110 110) u122 122),(R u127 Z3298 127)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1545,Z2413,Z3745⟩,⟨Z923,Z1798,Z2685,Z4004⟩,⟨(R u21 Z1079 21),(R u37 Z1962 37),(R u57 Z2922 57),Z4126⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z1363 u28 28) u155 155),Z2209,Z3382⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1608 32),(R Z2484 u110 110),Z3854⟩,⟨Z954,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2778 u53 53) u62 62),Z4029⟩,⟨(R u21 Z1130 21),Z2019,(R u60 (R u57 Z2948 57) 60),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1144 21),Z2028,Z2999⟩,⟨Z288,Z1373,Z2219,Z3488⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3898⟩,⟨Z967,Z1846,Z2794,Z4038⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1193 32),Z2052,(R u121 Z3138 121)⟩,⟨Z406,(R u21 Z1449 21),(R u37 Z2290 37),Z3560⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R Z1737 u33 33),(R Z2588 u122 122),Z3949⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839,Z4061⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1239 57),(R u121 Z2100 121),(R u127 Z3251 127)⟩,⟨(R u12 (R u10 Z472 10) 12),(R u32 Z1501 32),(R Z2355 u62 62),Z3661⟩,⟨Z883,Z1771,Z2641,Z3993⟩,⟨(R u21 Z1050 21),(R Z1931 u166 166),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4110⟩⟩,⟨⟨(R u12 Z159 12),(R u10 Z1305 10),Z2170,Z3319⟩,⟨(R u12 Z522 12),(R Z1550 u96 96),(R Z2430 u79 79),Z3810⟩,⟨Z928,Z1809,(R Z2697 u124 124),(R Z4013 u62 62)⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),(R u121 Z2935 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),Z2033,(R u57 Z3013 57)⟩,⟨Z333,Z1384,Z2250,Z3496⟩,⟨(R u10 Z690 10),(R u101 (R u65 Z1703 65) 101),Z2541,Z3906⟩,⟨Z971,Z1854,Z2798,Z4042⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1200 32),Z2056,Z3193⟩,⟨(R u65 Z443 65),(R u21 Z1458 21),(R u101 Z2320 101),Z3604⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1752,(R Z2593 u122 122),Z3953⟩,⟨Z1019,(R u101 Z1894 101),(R u127 Z2849 127),Z4084⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1251 57),Z2112,(R u127 Z3259 127)⟩,⟨(R u10 Z478 10),(R u32 Z1514 32),Z2387,Z3668⟩,⟨Z901,Z1782,Z2646,Z3997⟩,⟨(R u85 Z1065 85),(R u101 Z1938 101),Z2907,Z4116⟩⟩,⟨⟨Z177,(R (R Z1337 u74 74) u122 122),(R (R Z2193 u44 44) u171 171),Z3325⟩,⟨(R u15 Z531 15),(R u32 (R u15 Z1556 15) 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3816⟩,⟨Z934,Z1815,(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),(R u121 Z2939 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),Z2043,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R (R Z378 u16 16) u136 136),Z1391,(R (R Z2273 u76 76) u124 124),Z3505⟩,⟨(R (R Z719 u74 74) u110 110),Z1724,(R (R Z2565 u52 52) u178 178),Z3910⟩,⟨Z982,Z1865,Z2804,Z4052⟩⟩,⟨⟨(R u1 Z89 1),Z1215,Z2064,(R (R Z3207 u110 110) u122 122)⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2333,Z3635⟩,⟨(R u21 (R u1 Z836 1) 21),Z1756,(R (R Z2615 u52 52) u179 179),Z3981⟩,⟨Z1030,(R u101 (R Z1904 u69 69) 101),Z2855,Z4096⟩⟩,⟨⟨Z141,(R u121 Z1271 121),(R u10 Z2126 10),(R u127 Z3263 127)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1536,(R u15 Z2400 15),Z3691⟩,⟨Z920,(R Z1791 u33 33),Z2679,Z4001⟩,⟨Z1076,(R u37 Z1959 37),Z2911,(R Z4122 u62 62)⟩⟩,⟨⟨Z186,Z1341,Z2200,Z3352⟩,⟨(R (R Z559 u76 76) u79 79),(R u127 Z1592 127),Z2479,Z3821⟩,⟨Z944,Z1822,Z2765,Z4025⟩,⟨(R u85 Z1112 85),Z2011,(R u121 Z2943 121),Z4149⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1182,Z2048,(R u121 Z3041 121)⟩,⟨Z401,(R (R (R Z1443 u76 76) u96 96) u124 124),(R u37 Z2278 37),Z3521⟩,⟨(R u15 Z741 15),Z1729,Z2579,Z3943⟩,⟨Z990,Z1869,(R (R Z2830 u53 53) u63 63),Z4056⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R u57 Z2076 57),(R u127 Z3242 127)⟩,⟨(R u12 (R u10 Z463 10) 12),(R u85 Z1490 85),Z2347,Z3644⟩,⟨(R u85 (R u65 Z862 65) 85),Z1761,Z2626,Z3985⟩,⟨Z1039,(R u37 Z1908 37),Z2869,Z4105⟩⟩,⟨⟨Z151,Z1282,(R (R (R Z2166 u74 74) u110 110) u122 122),Z3304⟩,⟨(R u15 (R u12 Z518 12) 15),Z1546,(R u127 Z2414 127),Z3746⟩,⟨Z924,Z1799,Z2686,Z4006⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R u57 Z2926 57),Z4128⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z1364 u28 28) u155 155),Z2211,Z3385⟩,⟨Z618,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R Z2485 u110 110),Z3866⟩,⟨Z956,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2790,Z4030⟩,⟨(R u21 Z1131 21),Z2022,(R u60 (R u57 Z2949 57) 60),(R Z4159 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
