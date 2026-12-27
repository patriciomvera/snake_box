import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2732388 : Store4 := (node (node (node (node (node (lf 57349) (lf 57179973910536) (lf 138549740404776) (lf 57349)) (node (lf 712727) (lf 1810525) (lf 1925222) (lf 712727)) (node (lf 7315365933) (lf 7047274537) (lf 7315365933) (lf 7315365933)) (node (lf 68723570745373) (lf 3178789) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 11074183301) (lf 7315628109) (lf 12885884992) (lf 11074183301)) (node (lf 123708011454621) (lf 123709890928797) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737416622121) (lf 16980484301) (lf 35737416622121) (lf 35737416622121)) (node (lf 69823350956091) (lf 3342661) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 2751602697) (lf 6510223439) (lf 16913031292) (lf 2751602697)) (node (lf 125906229436549) (lf 69825364418639) (lf 125906229436549) (lf 125906229436549)) (node (lf 3557187603) (lf 811059) (lf 3557187603) (lf 3557187603)) (node (lf 106115624304800) (lf 3342703) (lf 106115624304800) (lf 106115624304800))) (node (node (lf 5704425491) (lf 50583239688212) (lf 1925206) (lf 5704425491)) (node (lf 468400752277356552) (lf 129757943210180) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 1548349) (lf 139104060407996) (lf 1548349) (lf 1548349)) (node (lf 125908377182341) (lf 10469818396) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1106053) (lf 1794253) (lf 12080300084) (lf 1106053)) (node (lf 1476558856) (lf 53332555767885) (lf 983147) (lf 1476558856)) (node (lf 12684992653) (lf 15638241449) (lf 12684992653) (lf 12684992653)) (node (lf 139100906021045) (lf 3309863) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 2617434119) (lf 5436465223) (lf 14228676692) (lf 2617434119)) (node (lf 319523) (lf 53332690034775) (lf 319523) (lf 319523)) (node (lf 106114751783081) (lf 69826438291503) (lf 106114751783081) (lf 106114751783081)) (node (lf 8523341883) (lf 3260747) (lf 8523341883) (lf 8523341883))) (node (node (lf 79174032212100) (lf 12396644407632502292496) (lf 123159530176596) (lf 79174032212100)) (node (lf 1368103) (lf 1843297) (lf 1368103) (lf 1368103)) (node (lf 32988906012692) (lf 8389615675) (lf 32988906012692) (lf 32988906012692)) (node (lf 565315) (lf 13087408144) (lf 565315) (lf 565315))) (node (node (lf 3556941829) (lf 120960574849172) (lf 125359358771296) (lf 3556941829)) (node (lf 1044931881915957384) (lf 61029808365639) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 33539064504349) (lf 69826371108926) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912925767) (lf 704547) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 1597587) (lf 1794243) (lf 138550545711156) (lf 1597587)) (node (lf 163848) (lf 68725987057693) (lf 1032299) (lf 163848)) (node (lf 4228259887) (lf 1007723) (lf 4228259887) (lf 4228259887)) (node (lf 106115557073053) (lf 3244331) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10134560903) (lf 7449731143) (lf 15033983072) (lf 10134560903)) (node (lf 29140078370853) (lf 69825498701911) (lf 29140078370853) (lf 29140078370853)) (node (lf 106114751766697) (lf 130857723297968) (lf 106114751766697) (lf 106114751766697)) (node (lf 1581121) (lf 3277139) (lf 1581121) (lf 1581121))) (node (node (lf 7674638256168252833928) (lf 5839167571) (lf 15772319828) (lf 7674638256168252833928)) (node (lf 10847144907794593103878) (lf 6510313552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12617949348) (lf 68727732019293) (lf 12617949348) (lf 12617949348)) (node (lf 1614019) (lf 9664659472) (lf 1614019) (lf 1614019))) (node (node (lf 83418980840616371454885892) (lf 51682885648406) (lf 15033368672) (lf 83418980840616371454885892)) (node (lf 1433773) (lf 468430992672604198) (lf 1433773) (lf 1433773)) (node (lf 35738221977629) (lf 3227907) (lf 35738221977629) (lf 35738221977629)) (node (lf 56630687883271) (lf 11274838056) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 2483200005) (lf 6241787981) (lf 123158187999296) (lf 2483200005)) (node (lf 8117414157133615890572) (lf 105181121531399715726917660) (lf 16912466044) (lf 8117414157133615890572)) (node (lf 7449600047) (lf 68726792429645) (lf 7449600047) (lf 7449600047)) (node (lf 139100905971869) (lf 3227955) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 2751537159) (lf 4058707078566841466894) (lf 1597547) (lf 2751537159)) (node (lf 88255274378863047984037892) (lf 8523620447) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953460905) (lf 1007715) (lf 12953460905) (lf 12953460905)) (node (lf 4362567728) (lf 3309933) (lf 4362567728) (lf 4362567728))) (node (node (lf 10403111059) (lf 1744981) (lf 15033172054) (lf 10403111059)) (node (lf 1384489) (lf 59930162520101) (lf 1384489) (lf 1384489)) (node (lf 12752044182) (lf 16980476124) (lf 12752044182) (lf 12752044182)) (node (lf 6778691653) (lf 13087506460) (lf 6778691653) (lf 6778691653))) (node (node (lf 1237015) (lf 6376104027) (lf 15301804132) (lf 1237015)) (node (lf 4094042157) (lf 7047274597) (lf 4094042157) (lf 4094042157)) (node (lf 68723839311901) (lf 3326211) (lf 68723839311901) (lf 68723839311901)) (node (lf 5436383241) (lf 11275124776) (lf 5436383241) (lf 5436383241))))) (node (node (node (node (lf 548871) (lf 647235) (lf 11275321384) (lf 548871)) (node (lf 5838659591) (lf 53332555817045) (lf 983142) (lf 5838659591)) (node (lf 12685025453) (lf 8121032805) (lf 12685025453) (lf 12685025453)) (node (lf 106115557187765) (lf 3309861) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13221666949) (lf 14832738501) (lf 138551351017536) (lf 13221666949)) (node (lf 123708011454609) (lf 139103053717709) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416605737) (lf 16980484269) (lf 35737416605737) (lf 35737416605737)) (node (lf 4362592303) (lf 3162443) (lf 4362592303) (lf 4362592303))) (node (node (lf 139273) (lf 6510223437) (lf 1032259) (lf 139273)) (node (lf 810742502202318980) (lf 6376054863) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11289668610479358230546) (lf 679987) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 106115624206496) (lf 3252619) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 1946329093) (lf 120960776315076) (lf 983126) (lf 1946329093)) (node (lf 792726454291169416) (lf 129757943210148) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 35738222026805) (lf 69827176546398) (lf 35738222026805) (lf 35738222026805)) (node (lf 1026932878448541828) (lf 10469965852) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 1204357) (lf 1925325) (lf 123157382692916) (lf 1204357)) (node (lf 180244) (lf 68725987057749) (lf 1925240) (lf 180244)) (node (lf 15906349229) (lf 893035) (lf 15906349229) (lf 15906349229)) (node (lf 106115557138605) (lf 3326247) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 4764917767) (lf 6376005711) (lf 704579) (lf 4764917767)) (node (lf 417827) (lf 69825498701915) (lf 417827) (lf 417827)) (node (lf 11879702697) (lf 13503516619794991923246) (lf 11879702697) (lf 11879702697)) (node (lf 8523341871) (lf 3293515) (lf 8523341871) (lf 8523341871))) (node (node (lf 918828892453707908) (lf 15101206735) (lf 125358553464916) (lf 918828892453707908)) (node (lf 56628003282983) (lf 53332622934096) (lf 56628003282983) (lf 56628003282983)) (node (lf 29140413874196) (lf 8523833435) (lf 29140413874196) (lf 29140413874196)) (node (lf 581699) (lf 9664380944) (lf 581699) (lf 581699))) (node (node (lf 5704425477) (lf 990910679573102740) (lf 15033221216) (lf 5704425477)) (node (lf 1044931881915941000) (lf 61029808136231) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 68723570860085) (lf 3162371) (lf 68723570860085) (lf 68723570860085)) (node (lf 5839052807) (lf 835619) (lf 5839052807) (lf 5839052807)))) (node (node (node (lf 106662426886276) (lf 1925339) (lf 12080627764) (lf 106662426886276)) (node (lf 119859250946194) (lf 68725718556749) (lf 1925246) (lf 119859250946194)) (node (lf 7449485359) (lf 1941739) (lf 7449485359) (lf 7449485359)) (node (lf 139101174472877) (lf 3309867) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 11208302727) (lf 5302181903) (lf 15302418532) (lf 11208302727)) (node (lf 55528088969221) (lf 6510338135) (lf 55528088969221) (lf 55528088969221)) (node (lf 11879686313) (lf 130857723101360) (lf 11879686313) (lf 11879686313)) (node (lf 35738289143856) (lf 3277149) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 1543675923) (lf 6107619411) (lf 14228062292) (lf 1543675923)) (node (lf 11745435815) (lf 1013431976714698912) (lf 11745435815) (lf 11745435815)) (node (lf 12617949332) (lf 68727664902236) (lf 12617949332) (lf 12617949332)) (node (lf 1613893) (lf 138548129792016) (lf 1613893) (lf 1613893))) (node (node (lf 117110136283283) (lf 47834259308566) (lf 138553498501216) (lf 117110136283283)) (node (lf 1532077) (lf 495453140528185382) (lf 1532077) (lf 1532077)) (node (lf 68723839311925) (lf 3252619) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047094343) (lf 116559507521576) (lf 7047094343) (lf 7047094343)))) (node (node (node (lf 4630683653) (lf 7315529805) (lf 125357211287616) (lf 4630683653)) (node (lf 6375858199) (lf 105181121517887267174711324) (lf 6375858199) (lf 6375858199)) (node (lf 12819243183) (lf 68726792429613) (lf 12819243183) (lf 12819243183)) (node (lf 7084401006900703232156) (lf 3350935) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 73735) (lf 16040730831) (lf 983107) (lf 73735)) (node (lf 99517413531813) (lf 69825364451415) (lf 99517413531813) (lf 99517413531813)) (node (lf 11879653521) (lf 1007699) (lf 11879653521) (lf 11879653521)) (node (lf 106115691421873) (lf 3211631) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 1220629) (lf 50583239802948) (lf 15301640278) (lf 1220629)) (node (lf 468400752277372964) (lf 486445941139456068) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4228341811) (lf 16980476092) (lf 4228341811) (lf 4228341811)) (node (lf 6778560517) (lf 116558702215196) (lf 6778560517) (lf 6778560517))) (node (node (lf 188435) (lf 6376087635) (lf 138553766936676) (lf 188435)) (node (lf 7315267629) (lf 57731273498665) (lf 7315267629) (lf 7315267629)) (node (lf 33538661785629) (lf 3350935) (lf 33538661785629) (lf 33538661785629)) (node (lf 7046995977) (lf 11275165736) (lf 7046995977) (lf 7046995977))))) (node (node (node (node (lf 548883) (lf 12175328519692063703106) (lf 12080144436) (lf 548883)) (node (lf 10134634630) (lf 68725987057755) (lf 16912449638) (lf 10134634630)) (node (lf 12684992677) (lf 66527500738601) (lf 12684992677) (lf 12684992677)) (node (lf 106115557187741) (lf 3211559) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 2617319431) (lf 13758931085) (lf 12885934144) (lf 2617319431)) (node (lf 123158188531868) (lf 139103053717661) (lf 123158188531868) (lf 123158188531868)) (node (lf 26941055115281) (lf 1957999) (lf 26941055115281) (lf 26941055115281)) (node (lf 69823350956079) (lf 3195211) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 2751602697) (lf 53331750395921) (lf 1597566) (lf 2751602697)) (node (lf 1026915284316102788) (lf 8523604055) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1482805) (lf 67076786634802) (lf 1482805) (lf 1482805)) (node (lf 106115489988768) (lf 3187075) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 3557007381) (lf 120960776315028) (lf 16912449622) (lf 3557007381)) (node (lf 1044931881915957412) (lf 127558718357668) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 35738222026781) (lf 69827176546366) (lf 35738222026781) (lf 35738222026781)) (node (lf 5839118407) (lf 138548935098396) (lf 5839118407) (lf 5839118407)))) (node (node (node (lf 1597573) (lf 1695939) (lf 12080431156) (lf 1597573)) (node (lf 1476558856) (lf 68725987057741) (lf 16912449643) (lf 1476558856)) (node (lf 1433647) (lf 909419) (lf 1433647) (lf 1433647)) (node (lf 106115557138589) (lf 3162411) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 4765048839) (lf 7449747535) (lf 1597526) (lf 4765048839)) (node (lf 811043) (lf 6510338139) (lf 811043) (lf 811043)) (node (lf 106114751783057) (lf 13503584176538449985582) (lf 106114751783057) (lf 106114751783057)) (node (lf 12953575611) (lf 3342667) (lf 12953575611) (lf 12953575611))) (node (node (lf 113261375774854) (lf 15101206733) (lf 14227914836) (lf 113261375774854)) (node (lf 56627600613383) (lf 6510329948) (lf 56627600613383) (lf 56627600613383)) (node (lf 32988905898004) (lf 8523833403) (lf 32988905898004) (lf 32988905898004)) (node (lf 680003) (lf 125353990062096) (lf 680003) (lf 680003))) (node (node (lf 5704687637) (lf 52232641372183) (lf 15033262176) (lf 5704687637)) (node (lf 483373) (lf 495453140528414790) (lf 483373) (lf 483373)) (node (lf 68723570860061) (lf 3187075) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794631) (lf 983075) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 1409359877) (lf 1053962173398220994) (lf 116561118134336) (lf 1409359877)) (node (lf 1286173) (lf 51132995575837) (lf 16912449656) (lf 1286173)) (node (lf 4228243495) (lf 1958123) (lf 4228243495) (lf 4228243495)) (node (lf 139101174472861) (lf 3326251) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 1122313) (lf 7449862223) (lf 835651) (lf 1122313)) (node (lf 55528894341157) (lf 69825498701903) (lf 55528894341157) (lf 55528894341157)) (node (lf 106114751766673) (lf 130857454665904) (lf 106114751766673) (lf 106114751766673)) (node (lf 4362584124) (lf 3318163) (lf 4362584124) (lf 4362584124))) (node (node (lf 3422724115) (lf 5839151123) (lf 138552693194836) (lf 3422724115)) (node (lf 96218610196615) (lf 6913040483) (lf 96218610196615) (lf 96218610196615)) (node (lf 12148048020) (lf 68727664902204) (lf 12148048020) (lf 12148048020)) (node (lf 5704884293) (lf 9664708624) (lf 5704884293) (lf 5704884293))) (node (node (lf 117110136348821) (lf 51682885550102) (lf 15033417824) (lf 117110136348821)) (node (lf 128655344124076) (lf 1908841) (lf 128655344124076) (lf 128655344124076)) (node (lf 35738221912093) (lf 3260675) (lf 35738221912093) (lf 35738221912093)) (node (lf 5436399625) (lf 11274993704) (lf 5436399625) (lf 5436399625)))) (node (node (node (lf 4630814725) (lf 6241755205) (lf 12885737536) (lf 4630814725)) (node (lf 106113677893777) (lf 139103053766869) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040452239) (lf 13429720636300764741676) (lf 16040452239) (lf 16040452239)) (node (lf 1564735) (lf 3178821) (lf 1564735) (lf 1564735))) (node (node (lf 2751537157) (lf 16040714383) (lf 1597560) (lf 2751537157)) (node (lf 99517145063557) (lf 6376087639) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953460881) (lf 1007667) (lf 12953460881) (lf 12953460881)) (node (lf 869299194305052832) (lf 3244399) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 1946329107) (lf 50583239802900) (lf 835670) (lf 1946329107)) (node (lf 468396903785332744) (lf 486445941139456036) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 12819341499) (lf 16980345020) (lf 12819341499) (lf 12819341499)) (node (lf 97926681115943859833552900) (lf 10469687324) (lf 97926681115943859833552900) (lf 97926681115943859833552900))) (node (node (lf 5838659603) (lf 14832853147) (lf 15301853284) (lf 5838659603)) (node (lf 4094009381) (lf 8121032807) (lf 4094009381) (lf 4094009381)) (node (lf 68723570810925) (lf 3227925) (lf 68723570810925) (lf 68723570810925)) (node (lf 57179302821896) (lf 15771959336) (lf 57179302821896) (lf 57179302821896))))) (node (node (node (node (lf 9518817198302440767492) (lf 1679555) (lf 116560312827956) (lf 9518817198302440767492)) (node (lf 1543675913) (lf 53332555816989) (lf 1032294) (lf 1543675913)) (node (lf 11611185293) (lf 8121032745) (lf 11611185293) (lf 11611185293)) (node (lf 139101174472891) (lf 3227943) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 4764803079) (lf 1695823) (lf 14227767363) (lf 4764803079)) (node (lf 303139) (lf 1826911) (lf 303139) (lf 303139)) (node (lf 11215841098488869093392) (lf 69826438291535) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8523358271) (lf 3244363) (lf 8523358271) (lf 8523358271))) (node (node (lf 335881) (lf 6510223377) (lf 14227783764) (lf 335881)) (node (lf 1026919682631049348) (lf 8523604047) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 32988906012708) (lf 8523849851) (lf 32988906012708) (lf 32988906012708)) (node (lf 1597507) (lf 3219847) (lf 1597507) (lf 1597507))) (node (node (lf 5704491029) (lf 118761551593620) (lf 1032278) (lf 5704491029)) (node (lf 1044928033423917192) (lf 1062977070777794724) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 68723839311931) (lf 69827176415294) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912860231) (lf 10470015004) (lf 6912860231) (lf 6912860231)))) (node (node (node (lf 1597575) (lf 1925327) (lf 12080578612) (lf 1597575)) (node (lf 180232) (lf 53332555702301) (lf 16913358972) (lf 180232)) (node (lf 3288719399) (lf 876643) (lf 3288719399) (lf 3288719399)) (node (lf 139101174472885) (lf 3195179) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 9597689991) (lf 6375989319) (lf 15033172035) (lf 9597689991)) (node (lf 1351717) (lf 53332690001999) (lf 1351717) (lf 1351717)) (node (lf 12953460911) (lf 16040714415) (lf 12953460911) (lf 12953460911)) (node (lf 12953575599) (lf 3178833) (lf 12953575599) (lf 12953575599))) (node (node (lf 7674638256168252850316) (lf 15101206673) (lf 14227955796) (lf 7674638256168252850316)) (node (lf 10846892702916925472774) (lf 6510329936) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 103915996881045) (lf 2072701) (lf 103915996881045) (lf 103915996881045)) (node (lf 811075) (lf 15771762704) (lf 811075) (lf 811075))) (node (node (lf 46732801187861) (lf 51682885648454) (lf 15772418144) (lf 46732801187861)) (node (lf 10994736881380318609442) (lf 495453140528414758) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 35738221977645) (lf 3195139) (lf 35738221977645) (lf 35738221977645)) (node (lf 56630687948871) (lf 105564391079976) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 4630585349) (lf 5436448837) (lf 12885606464) (lf 4630585349)) (node (lf 6936696433977169445004) (lf 68725718556701) (lf 1032312) (lf 6936696433977169445004)) (node (lf 7449468967) (lf 1941613) (lf 7449468967) (lf 7449468967)) (node (lf 139100905971885) (lf 3211569) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1140924423) (lf 7449731087) (lf 1597542) (lf 1140924423)) (node (lf 55528894275589) (lf 6510338127) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953460909) (lf 129757943038128) (lf 12953460909) (lf 12953460909)) (node (lf 4362584112) (lf 3178861) (lf 4362584112) (lf 4362584112))) (node (node (lf 10134659219) (lf 102157552558725185994768402) (lf 14228111444) (lf 10134659219)) (node (lf 11342766215) (lf 1876069) (lf 11342766215) (lf 11342766215)) (node (lf 103366241058964) (lf 68727664771132) (lf 103366241058964) (lf 103366241058964)) (node (lf 6778626117) (lf 92369446043676) (lf 6778626117) (lf 6778626117))) (node (node (lf 117110136283269) (lf 1835225) (lf 15301656676) (lf 117110136283269)) (node (lf 3288703013) (lf 66527500755045) (lf 3288703013) (lf 3288703013)) (node (lf 68723839311917) (lf 3293443) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047012361) (lf 123156577386536) (lf 7047012361) (lf 7047012361)))) (node (node (node (lf 13221601413) (lf 7315497029) (lf 15772155968) (lf 13221601413)) (node (lf 123705863938193) (lf 139103322218709) (lf 123705863938193) (lf 123705863938193)) (node (lf 1450033) (lf 16980484325) (lf 1450033) (lf 1450033)) (node (lf 4362592315) (lf 3293509) (lf 4362592315) (lf 4362592315))) (node (node (lf 73733) (lf 1712209) (lf 16912449603) (lf 73733)) (node (lf 125906229469349) (lf 8523604059) (lf 125906229469349) (lf 125906229469349)) (node (lf 3959857203) (lf 811091) (lf 3959857203) (lf 3959857203)) (node (lf 106115624304816) (lf 3285391) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 3556941843) (lf 46734747664404) (lf 876630) (lf 3556941843)) (node (lf 468400752277372936) (lf 468429893160960036) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12685107355) (lf 139104060407996) (lf 12685107355) (lf 12685107355)) (node (lf 125908377247941) (lf 123155772080156) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 188423) (lf 122060556427418) (lf 876646) (lf 188423)) (node (lf 7315234853) (lf 66527500754985) (lf 7315234853) (lf 7315234853)) (node (lf 68723570810909) (lf 3277077) (lf 68723570810909) (lf 68723570810909)) (node (lf 57179973926920) (lf 11275272232) (lf 57179973926920) (lf 57179973926920))))))
set_option maxRecDepth 65536 in
private def p2732388 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a24dc1e904dd 0x944138449d868e 0x4140838096893f 0x128e19d83668943) (w 0x78a252c2b304e9 0x98c132831f0046 0xd0c138402386b2 0x12a6128825c894f)) (q (w 0x522255c34706ad 0x20425244ad80ca 0x12be16a82ec894b 0xb7a258c3c70749) (w 0xcec1b144b3867e 0x11a225bc26f096b 0x4c407a44b985ee 0x12ee09c81c48263))) (q (q (w 0x8141c983b50755 0x1cc0a944bd81de 0x8cc11b84b6897f 0x8de09c81be8467) (w 0xe5225bc18f06b9 0xb7a1cac0ef06f6 0x6641ae44c18682 0x10f621e80128987)) (q (w 0x54a262c2b1059d 0x34c0ac44c78332 0x132e128825e8993 0x3ba266c34b06cd) (w 0x128c13843938726 0x81425883ba899f 0x6da268c32b0963 0xf0c1b844d3834e)))) (q (q (q (w 0x135e003839109ab 0x13660c4819701e9 0x81400384d5074d 0x136e19c82dc89ab) (w 0xb3a26ec2b104dd 0xdec1bc44df8572 0xdee0d681c086f3 0x23a270c247059d)) (q (w 0x139602384e38102 0x1a273c079011d 0x2421b8c37306e2 0xae41664373808e) (w 0x13ae020808e89d3 0x22a276c3950781 0x87c1a944ef80f2 0x135e26b80ee89e3))) (q (q (w 0x7f21c8c39101dd 0xe9c10244f3808e 0x13d60c180f4874f 0x96c27bc33b06ad) (w 0x416082815289f3 0x1a27dc1d304bd 0x22a1b5c36d06d6 0x684276436d8102)) (q (w 0xd8c1b381190656 0x13f601f809089db 0xb3227fc047011d 0x1a404845018562) (w 0x52419e83568a07 0x141e0b981468a0b 0x13d2284c2b30599 0x5e40dc44f58316))))) (q (q (q (q (w 0xb140d383668a17 0x7a416282748a1b 0x9cc19f82ec8a1f 0x144e09781c28a23) (w 0x2600580090109 0x2160ec84b304bd 0x6160c2819101e9 0x12f20c8c13701e9)) (q (w 0xbc2259c3270652 0x6bc0c24515867e 0xdea28bc1c3038a 0x4dc09780f5030a) (w 0x4bc27a41378a2e 0xdee0ce849c825f 0x146623282c50931 0x64228dc28106b9))) (q (q (w 0x7040e281ad035e 0x14760f482748323 0xd6a28fc1ad01e9 0xb1424e4521863e) (w 0x14960f482728a47 0x13d21bcc379000d 0x149e0e281c3035e 0x552060c0c102a9)) (q (w 0x6740ac4105820a 0x14ae16a82f08a53 0xd1c286452d83d2 0x3d40d785128a1b) (w 0x3d2289c193030e 0xd920c3c193030e 0x4bc0c8452f868e 0x63c0a9412f8a4e)))) (q (q (q (w 0x78e0e881e28a4f 0x33a18ec30b0639 0x2a406840cf8152 0x2ae055814281a3) (w 0x7720a1c1cd04ad 0xc3419641dd8392 0xcae186832a84af 0x14b2053c0a70171)) (q (w 0x20428740b985f2 0x8e1088022865b 0xb32119c2c10465 0xc34259450f8522) (w 0xdde1bb80068967 0x1a1b7c36f000d 0xe34077400786ea 0x3be1c780ee86eb))) (q (q (w 0x812055c3990155 0xe94102438d8746 0xe661d48204871f 0x8121d1c3ab0409) (w 0xec40a14205875a 0xdd61e283748287 0xdba1c6c3c50719 0xf1c077436f878e)) (q (w 0xe3e1e3838e81df 0xe1a1bec3c306f9 0xf0c05543878786 0x1e1df80068157) (w 0xe7a1ccc3bf0731 0xed41bb439f876a 0xe8e1da83a286ef 0x4a1c5c39b0715)))))) (q (q (q (q (q (w 0x744009420d841a 0xe6e21c801283a3 0x4a0e3c1c70025 0x8440094207840e) (w 0xe9621980128423 0x4a1d4c4290025 0x111400943ab8882 0xec62168012875b)) (q (w 0x4a1dac4370025 0xf2400943bf8862 0x4e1ec80128787 0x852008c0110429) (w 0x3c10a400d801a 0x8e1048022801f 0x8560a0813f09ad 0x3400780110879))) (q (q (w 0x69c0da43c58916 0x10320b8c171078f 0x7ac1b843c983d2 0xf66138827504aa) (w 0x10a616182bd0745 0x11f2216c0bd02a9 0x4d428f44318606 0x4d60e281c1025a)) (q (w 0x61c09681af0385 0x74c1344135826a 0x55c05782de8383 0x98412d805b067e) (w 0x98615584cc82af 0xb32219c0630121 0xaac16642ad855a 0x10e614182ac886f)))) (q (q (q (w 0x1106030807b0115 0xdfa222c2810599 0xa1c21b437f800e 0x12e112804a850f) (w 0x802112c05d06ed 0xeb221bc04703b2 0x1336249800d001e 0x23a1b3c1a906cd)) (q (w 0xd5a26bc03900fe 0x14b60b6851f8692 0x14c6088811306c9 0x14ce0e681c904b5) (w 0x14d6088811306d1 0xd121d7c38d075d 0xdfc03842d985b2 0x14de01582f086ff))) (q (q (w 0x14e601e806b0121 0x14da29dc2d505b9 0xb5416d45378052 0x14fe02380dc8a7b) (w 0x5422a0c241074d 0x17414d4543831e 0xe641b883b300c2 0xc341b14545874e)) (q (w 0xb5429b43118622 0x152602381fe8a8f 0xad4167822d06c5 0xc6c07c83548a97) (w 0x153e0d081b48a9b 0xdfa16cc35105b1 0x67c0da435180a6 0x136c2a6437f82ce))))) (q (q (q (q (w 0xc8c06244db8636 0x150c293802106c2 0x1e427f4021831e 0x13fe00c80dc818b) (w 0x3822a6c241059d 0x3822a8c0b3007a 0x1dc1d54553808e 0x155e1de832a8aab)) (q (w 0x13522acc34d06c9 0x14e421c84d70882 0xe8c1dc831c8873 0x13561e0832a8773) (w 0xb322adc28109d1 0x90c21c455d8516 0x10de18284370482 0xd441bc82870409))) (q (q (w 0xae4276443980a6 0xb7c091833905aa 0x90c21c80b30aa2 0x7f4100802b0452) (w 0x111c13581d308ce 0x23c048805b086e 0x5141648277008e 0x105c22f842b07d2)) (q (w 0x153a059c45b060a 0x48c1c9414582ce 0x6940db41d38242 0x2cc2ad846684d7) (w 0xc1603a81528167 0x10de1ee818d831a 0x44006800f0761 0x10dc223443988c2)))) (q (q (q (w 0x119c274828b0522 0x6bc0df44378166 0x13a40c7851a89db 0x2cc233843708ca) (w 0x69c1b440b388c6 0x146e0ed81fc886f 0x994133822303c5 0xdc2005c00b00e6)) (q (w 0x88e26b84410a72 0x99e15a82ab0745 0x110624980110999 0xb42266c09b011d) (w 0x58427c4245848a 0x4f40e2415782ae 0x135e1a38362838b 0xb6a27cc1770371))) (q (q (w 0xb3a29cc1d70632 0xbb215bc241056e 0x95a2a7c22d0452 0x7640ab45518776) (w 0x5cc1aa41578606 0x156e03c815883b3 0x6422afc31f06b1 0xc8c1b041918a26)) (q (w 0x144e17e83f886c3 0x56228ac5150935 0x20c1bc45618192 0xe9c10283d900fa) (w 0x8ce11982388ac7 0xd1209ac0a30269 0x1940454239868e 0x159e12782d28acb))))))) (q (q (q (q (q (q (w 0x15a60e681cb09b9 0x15ae0e681cb04e5 0x72c2b6c30703f9 0x6541ae456f8392) (w 0x15be023856e8ae3 0x23a1afc2a506bd 0x4e419b45738086 0x7240e581fc866f)) (q (w 0x73c0e682388393 0x15d611d83308473 0xbc22bbc11704ad 0xbf417645798192) (w 0x15f605f81548af7 0x3c00680110751 0x2fc0a8445188a2 0x4c609481308aff))) (q (q (w 0x8122c0c25104e5 0x33a2c1c22104f2 0x161617682f1022e 0xd5a10ac2150291) (w 0x204138458782fa 0x127a2c5c2510b13 0x69c267458d8562 0x2042c644cf858a)) (q (w 0x2a40f482f08b1b 0x1dc21640a9815a 0x10b60b083c6815b 0x133a2c7c1af0991) (w 0x12d413844cf8102 0x1060208090896b 0xd8a2c8c3990285 0x15fa2c9c3470562)))) (q (q (q (w 0xbf405441838306 0x7060e082de8153 0x2a61f680a907d5 0xa6a0dec1390379) (w 0xcec26e429b8432 0xfa21f5c54b0452 0xbdc29540a98152 0xfb617b854687d3)) (q (w 0x8a295c30b0b05 0x3dc26d4023853a 0x151e05d854289b7 0xa2614182890409) (w 0x89605480630449 0x144a261c2a50985 0x2dc0a54513860e 0x33401c80dc8a97))) (q (q (w 0x95403e8272819b 0x7a4176458383d2 0x119a2cac2d505db 0xf0a2cbc2b90566) (w 0xf3c007800d0022 0x50e13d81428787 0xd2e1a582bb06c5 0x166604082c50969)) (q (w 0x166e04082bd04e1 0x86616782190599 0xdaa259c0a90965 0x2a4003436b8152) (w 0xdbe054836e800f 0xdc21bcc0a906f1 0x2a41bb43718152 0xe4e054839286ef))))) (q (q (q (q (w 0xe421cac0a90729 0x2a41ba43918152 0x3be05480ee86eb 0x12f21ecc0a907b1) (w 0x2a40e944bd8152 0x88e054822283a7 0xd422a2c0a90a89 0x2a42b143518152)) (q (w 0x2a605482148ac7 0x85614d83990765 0xef214dc3770725 0x8c40f5832b06e2) (w 0xf4a2cec49b09ba 0xe1c0674247848e 0x3c1df459f8722 0x362378011001a))) (q (q (w 0xdc22d0c3790409 0x44c19545a380fe 0xa5c03785048657 0x1626162858880df) (w 0xd6a2d2c13907f9 0xbfc2d2435b8626 0x123c29184388b4b 0x84c107820b06b6)) (q (w 0x6ee0dd819d0926 0x37c06484e702b1 0xff40dd811f008a 0x84c107813d0786) (w 0x4e424585a50416 0xd1c1a940458902 0x82e1ca84d48377 0x11420f811f036d)))) (q (q (q (w 0x116022841f034e 0xb72107c0af0381 0xdb207ec0fd0202 0x94424d421380da) (w 0xd6e0f4851485bb 0xe5603c85290945 0x156a022c0450925 0xd1c1aa419d833a)) (q (w 0xff60b983c68787 0xe262c283770711 0x124c11f84df08dd 0x11418983150666) (w 0x7fc0f48460883f 0x107c12783cf0086 0xccc17a823f0902 0x11418983150662))) (q (q (w 0xa2e1458156808b 0x51a189c05f0b41 0xc9c1b14315827e 0x6c1a842b5856a) (w 0x94c15d826e879f 0xebc12442bb83d2 0xfb413685848493 0x874168426d85aa)) (q (w 0x8021d7c2430402 0x20c1bc4201808e 0x5ac1aa441f80fa 0x6841c944618692) (w 0x93c19941a1834a 0xce619c82ee88df 0x912240c22d0979 0x4641774245851a)))))) (q (q (q (q (q (w 0xc2406342ef822a 0xde40f88272818f 0x56c0da448b883e 0x124e11884d6891f) (w 0xa661cc83b30531 0x100a1ccc03909c5 0xc6c1aa43b3899e 0x38408780d089ab)) (q (w 0x107c14440d181ba 0x94412e82af0116 0x9cc01680dc8a2b 0x9ca016c0830072) (w 0x14a620f837903d6 0xd521fbc2b307ed 0x85c16843498692 0x2422adc28904b6))) (q (q (w 0x94412f8515002e 0x156e2ad82048a2b 0xd1226ac17709a9 0x5427f42e985d2) (w 0xd9e1a68366868b 0xc5227fc0fb01c1 0x68c1c8431582d6 0x5d40dc419f833e)) (q (w 0x3fc07041a38246 0x3d602280f48b4b 0x61227ac04509e9 0x11428b4185808a) (w 0x4be022812e8a2f 0x13620c3c045030d 0x11400744d9808a 0x460228010801f)))) (q (q (q (w 0x4da0c8c0450321 0x11409a4137808a 0x1160228130826b 0xd52098c56101b9) (w 0x14dc2c24561867a 0x94403085288a6f 0x14a619e814680c3 0x169e0b1816f0725)) (q (w 0x7fa2d4c0610409 0x8bc1158273010e 0x96c00d85330b52 0x96c0ea84a904a2) (w 0xd5a0eac2bd04a2 0x43426c425b8a52 0x12bc2bb83e8857b 0x186035806087d3))) (q (q (w 0xdb2254c20506da 0x18428a452980b6 0x145601b808e80c3 0x12a60ea82790951) (w 0x4ce095813301e9 0x1612299c0810ac9 0xb0c254457785aa 0xa4e0ea82930886)) (q (w 0x12ee05081950975 0x18615780610511 0x16c14c821d04bd 0x94404a84c70586) (w 0x126422181d504f2 0xaf42bf42898526 0x9b4179847d019e 0x5c1b78487070a))))) (q (q (q (q (w 0x8bc11a808300fa 0x12a412f808b0122 0xa241f3829500ce 0x1264272840304a2) (w 0x75422180610526 0x5c1098412802f 0x1861c28576802f 0x3d200bc0170b15)) (q (w 0xb1400b40cf835a 0xd407140178b16 0x33e0d780ce835b 0x31e07180c701d1) (w 0x3a61b2832b0365 0xc3c18682ed08fd 0x28409b4017802e 0x75603383e2826f))) (q (q (w 0x97e18f830905c5 0x23204fc09f0acd 0x67a136c0830076 0x7bc2d0419f86e2) (w 0x16c27d41f183e2 0xa4e2a380ce8513 0x5a024c0310091 0xbf420e42958606)) (q (w 0xaf617d853a8533 0x166a00fc01f0095 0x72c0f8404b84a6 0xb8e17c859483e3) (w 0x242037c17f00dd 0x131c0ea42f98086 0x84c207836d00b6 0x754289801683ab)))) (q (q (q (w 0xcae25c846a85f7 0x11da14ac29503a9 0x5c14a838585fa 0xbf4243429583aa) (w 0x12a617e840c88ef 0x7560ea80170426 0xbec14a80bf04bd 0x13641ae41d583aa)) (q (w 0xa56181838484bf 0x137203ec07d0115 0x7d42b182fb84a6 0x3d21c2c03f0482) (w 0xac4222411b8236 0x5940ba8392888b 0x152c0ed84c082cb 0x4fc0a440b7816e))) (q (q (w 0x53407b81b882eb 0x440e840f782de 0x3e0f081df001e 0x9ba008c0870ad5) (w 0x155a0efc1cb039a 0x9d425a83d90462 0x9840d2859c83c3 0x9042b182530696)) (q (w 0xe740ee42418562 0xe7610b81fc8697 0x128a25cc2a50ae1 0x78425a82710232) (w 0xebc12082ce83c3 0x1502120c2b10622 0x9c610c82cf050e 0x9ba1d7c53307c1)))))))) (q (q (q (q (q (q (q (w 0x2ec0a844a3867e 0x99613b8264896b 0x242260c04307a1 0x9b405444c780ca) (w 0x1376294852684db 0x100a27dc18f0a41 0x61c1ae453b89ca 0x33c27784c88a83)) (q (w 0x99402d854101e2 0xa74151800c8a8f 0x2dc136400d8abe 0x31a05ac14d016a) (w 0x34c26480090092 0x3c409c8135019e 0x2de02184e28093 0x20413a81e9090d))) (q (q (w 0x2dc1ea40c7854e 0x9fc0af819b013e 0xd641ae8323018e 0xb8c24340f1853e) (w 0xd620afc333064a 0xa7c07884410642 0x53c0d6809081e3 0x34c0f1826900b6)) (q (w 0xa7c104835d015a 0x9340af40ad8256 0x11f405684410642 0x2b614f825f0256) (w 0xf9c021809f07a9 0x104c063853309c6 0x9ec1ec409f853e 0xef41c7841f0916)))) (q (q (q (w 0x75c12b83bb0782 0xb6c2c184af03b6 0x110c24382d503d2 0xc5c17a847d0922) (w 0x4ac1978333066a 0x92c113825f021a 0x100a04fc29f013e 0xfe2063c4e5065a)) (q (w 0xe52063c0c709ca 0xd6c28e849b0192 0xa3c168410d8562 0x4840db414f8486) (w 0x66e267847482bf 0x158a0afc1a502bd 0xb3c1f583850866 0x107a0d2c2870432))) (q (q (w 0xf421941ad807a 0x78e1f582ce83af 0x78a104c3110921 0x14dc13a41e38562) (w 0x89e24d81e9067e 0xe9a125c1ab06d1 0xcec1298387056a 0x936188849b044e)) (q (w 0x97e18682e308fd 0x2e41c781170aa1 0xde212fc25f05c6 0x9d2136c06900be) (w 0x9320fac2cf03ea 0x7bc10a424d8432 0x864299804b094a 0x77c10482cf059a))))) (q (q (q (q (w 0x93213dc34f03aa 0x104c20280c701b2 0xe14273424d84f6 0x11fc2a081af0992) (w 0x864063841d086a 0x121c1668281059e 0x17c120427b849a 0x77c1c280910a06)) (q (w 0x10342438219059e 0xacc13d824d08fe 0x63c149823683bf 0x936040851c8483) (w 0x694243427b8566 0x130c13d820907c2 0x9ec21a859703be 0xb820efc295034b))) (q (q (w 0xcc4011823b001e 0xa6418f8139066e 0xb240ef82f504ee 0x852007c1a5018e) (w 0xb3c10c81f305f6 0x15a415881e3059a 0x11dc0b882b10622 0x6940ea834f0952)) (q (w 0x34c072400f801e 0x15fc0c484d90266 0x31c0ef800f017e 0x13ca007c1a505ea) (w 0xa7c2af402383d2 0x5c620f83a08267 0x5ec2cf803b098d 0x36403280b502d2)))) (q (q (q (w 0x2e408b846d085e 0x90420582d505da 0x10642a382a507be 0x3c063832b08d2) (w 0x15041208048816b 0x2e614f80c70093 0xcb421240b5816a 0x27c05640b5816a)) (q (w 0x133c0078474815b 0x27c05680f082d3 0x31c05a81690362 0x2b601f851a813f) (w 0x27e05a84cf013d 0x2d60f485830711 0x4e419b85750019 0x3c20c8309063e))) (q (q (w 0x27c099800f0336 0x12ec1d7400d818e 0x27c25b840c813f 0x3c235829f018e) (w 0x34243400f801a 0x34007841d099e 0x89427e8376801b 0x1dc060400f8726)) (q (w 0xc3c186857a813f 0x31e0f884a48183 0x3c62a7822b0945 0x5a620a800d082d) (w 0x10220bdc19306c1 0xbe20c9c40703aa 0x6961e5819b80ca 0x77e203800d081d)))))) (q (q (q (q (q (w 0x77a024c29f0091 0x2841ed84dd0aca 0x2e605c81910102 0x13ec010829f088d) (w 0x2e422340218172 0x19425c83dc8323 0xfd402384090122 0x12405c80210322)) (q (w 0xf2a010c0b9088e 0x1022024c13505f2 0x75402d806d0a4e 0x8601081d50092) (w 0x12621c81d508a1 0x5604780150115 0x81205cc12309f1 0x9c1784135850a))) (q (q (w 0x961f6808f004a 0x7e404783510121 0xb5401282df03b6 0x5fc0a640278606) (w 0x34224419180ca 0x13d40a941db83aa 0x1024006819283bf 0x78e17e81fe8327)) (q (w 0x2420f8c4f704b9 0xd520f9c08f079e 0x4960c081250b4a 0x2d20fcc05f06dd) (w 0xb4205ac03f0076 0x119a104c243051a 0x4b40c2421589ca 0xec014808e825b)))) (q (q (q (w 0x40407d81b8830b 0x12fc06b83ac8477 0xb5405a808e8483 0x2fc23e84870862) (w 0x14ec03c844301b2 0x25a121c49708ce 0x6f202bc05700b2 0x9140634059819e)) (q (w 0x28404e847507aa 0x1244061848700b2 0x3424c819107ce 0x166209804b015e) (w 0xdc41678229074d 0xdc2cb8245094a 0x274047847507aa 0x12c22184910142))) (q (q (w 0x9f4049403788ce 0xdc25080570132 0x1e402c80f3020e 0x3424c819107ce) (w 0x17c02d80af08ce 0x2420984ef00d2 0x96c29583548013 0x1a4139848b045e)) (q (w 0xcf41a18141094e 0x5842438147029a 0x1e412184130012 0x3424c80af0886) (w 0x2624b845708ce 0x20415981f5011d 0xf9c233813708ea 0x3424c84130322))))) (q (q (q (q (w 0x119a01bc0af08ce 0x13d412040578a76 0x2f406784c902b2 0x2401b80570176) (w 0x702004c49708ae 0x5841ab82810682 0x1264209852902a6 0x10c4233800d067a)) (q (w 0x49a01bc2d7015e 0xddc1cb80830a2a 0x6d4088839301de 0x53403480578372) (w 0xdc0b98141027e 0x126405784430922 0x8542128467001a 0x115c00684990636))) (q (q (w 0xde24b800908ce 0xe4c1bb805506d9 0xf40db815b022a 0x124401680e101b6) (w 0xb61a180af0886 0xedc1ba8167091d 0x3424c8491063a 0x24212846708ae)) (q (w 0x80201ec037092e 0x48401e821f0436 0x242128467005a 0x154a016c497060e) (w 0x2bc183802d0246 0xb624b8009084a 0xddc0418429094d 0x6e40da81110726)))) (q (q (q (w 0x96c03482210476 0x5cc0a0813f029a 0xb420180bf0826 0x110c248803708fa) (w 0x115c0068499015e 0x125c004842508ce 0x104c18283e6805b 0x76401bc16102f2)) (q (w 0x126419e802d06aa 0x10942338457001a 0xda016c4970012 0x3424c80af0a0e) (w 0x119c0048425005a 0x10940dc8457092e 0x7a40f140378012 0x121c16a8027016a))) (q (q (w 0x100c05f847d0862 0xb428384130886 0x115c0068499015e 0x125c2338009084a) (w 0x7cc0118486804f 0xc1c02380dd030a 0xb42838443004e 0x115c0068499015e)) (q (w 0x125c2338009084a 0x136c02b4027812a 0x36405f847d0862 0xf624c84430922) (w 0x100c01c822503a5 0xdb400a805d007a 0x124404084e306fe 0xf9c24c81790886))))))) (q (q (q (q (q (q (w 0x141c2098037004e 0x2bc0048425005a 0x115c233800d0932 0x85c0ee4009892e) (w 0xb608e804c804f 0x71201bc32509ad 0x135a01cc517025a 0xb201ec52f0136)) (q (w 0xec1b8402d847a 0xae421b404d807e 0x5641bd841280ab 0x16609e846e80af) (w 0xd92049c29f06b9 0x1a40fc409785de 0x26e11480f08133 0x30e0ae81030235))) (q (q (w 0x67a063c06507b9 0x23c091807b00fe 0x168a06cc1b50372 0x3421340db80f6) (w 0x133c21140e1887e 0x3c6023856c81df 0x3ce22981d508c5 0x40e0eb839906e1)) (q (w 0xd5407482210961 0xd5c13c83470956 0x14bc24e8235068e 0x6cc07d835481d3) (w 0x46426b40fb82ee 0x62c25a4107893a 0x8e18080228223 0x2d208dc30d0415)))) (q (q (q (w 0x11c06c40b5808e 0x9617b802481b3 0xb9a08ec2fd0909 0x48605f857d0512) (w 0x4840b083170785 0xc1c20041218afe 0x4dc286841c8247 0x484254806f07c2)) (q (w 0x94417a82950a26 0xbf423b81d5023a 0x7542254121802e 0x10540908416824f) (w 0x5fc256412d8842 0x754006844c827b 0x56e11784928283 0x576116822b09ad))) (q (q (w 0x5ce200800d07e5 0x45608a811905e5 0x9e0ff802703f9 0x2fc0c1804501c9) (w 0x48424a40458612 0x132c0fd80908307 0x15120c2c495002e 0xb3401582290506)) (q (w 0x9bc10c82cf093e 0x11cc128843f091a 0x1602015c06b0306 0x5c20f808f03ee) (w 0xac15782a90ab6 0x10fc246818500d6 0x12540c1847304a2 0x1ae17b853c8057))))) (q (q (q (q (w 0x60e04581ad0121 0x3f618d80fd0785 0x7fa0c2c2b1020d 0xef41c7804d073a) (w 0x10420c5c2570776 0x15e03c819300ae 0xe420c8c08104e9 0x15220c9c15f0446)) (q (w 0x44c179419f860e 0x45608a81b7021e 0xa34165821b06a5 0x6ce254840e835b) (w 0x147419f857900ad 0x104c0d982c50936 0x103c204840d0792 0xb3c07c848080af))) (q (q (w 0x14d413083670432 0x69c0db83c700aa 0x6ce27a805680ab 0x15c0c785210165) (w 0x63e0c78056836f 0x15520dec21d09e1 0x70627a81df097e 0x56403c85190a39)) (q (w 0x342428111019e 0x34c06b81c083a7 0x54a0e0c00d03a6 0x5620e9c4f50a52) (w 0x2bc29f40c5818a 0x314064805b02aa 0x74c2008123035e 0x3260398554818b)))) (q (q (q (w 0x119424a80c506d9 0x48e0068126818b 0x49e232802b08a9 0x1020e9c16b0a3d) (w 0xfd41ee83cb00ce 0x4841ed4041888e 0x4bc02b41d987ba 0xcc0188158825f)) (q (w 0x6360c680568063 0xf0c07fc0ff0299 0x70406241dd82fa 0x1172062c465024e) (w 0x76c22c41418282 0x48e091845a8383 0x15a0efc0690625 0x8c408d40b38166))) (q (q (w 0x7ce1c6834a83c7 0x23601f80690119 0x1520fac2b90ab9 0x1d402b40558572) (w 0x7de157854c80eb 0x7e6246800d089d 0x15a05dc0bb00ad 0x54c02b415582aa)) (q (w 0x1ce039805682a7 0x15a03bc07700ad 0x62402b40bd817a 0x2fe05f80568313) (w 0x15a0ccc19900ad 0x54402b4197832e 0x416082805682a3 0x15a0fdc4d900ad)))))) (q (q (q (q (q (w 0x2c02b420b8a86 0x8662be80568017 0x15a0abc15700ad 0xa2c02b421d8986) (w 0x88e2bf8056843f 0x15a088c11100ad 0x31402b409f813e 0x3260648056818b)) (q (w 0x15a112c4b700ad 0x5840f84045808a 0x764223829700ce 0x15e01081270142) (w 0x104111815708b5 0x111c03782970146 0x8409380a103b2 0x56c0ff404180ae))) (q (q (w 0x4dc0ec405782ba 0x49c020812f00de 0x692020c4470042 0xdc2334067849e) (w 0xb4c18b82a700b2 0xf2c14083550146 0x4f40cd8505067a 0xf740bf8067018e)) (q (w 0xde09b802108ca 0x4c2033c2fd08b9 0x15cc06780af00f2 0xdcc02d810502aa) (w 0x83c0aa406f8086 0x22422d805b05aa 0x34c1408079008a 0x5840d984ab0b1e)))) (q (q (q (w 0x119c22e80cf046e 0x10c03783f50222 0xdc09780a30796 0x104010846500ce) (w 0x10e02e807c806f 0x10e021843b0205 0x13fa015c1d50055 0x15422c40458162)) (q (w 0x60c1cc826c80ab 0x1be015817280cf 0x1f61fa83b307dd 0xa6a007c181001d) (w 0xf5c0c6817d011a 0x9540c881eb001e 0x162416281ab0352 0xfc41fd85230102))) (q (q (w 0x1f420183f500de 0x6440f284d0801f 0xcb42cc82c50356 0xd5c11085230096) (w 0x100c1a3800f0786 0xfc41fd83f500de 0x1be2958348801f 0xffa03ec18f0a41)) (q (w 0xb741fa400f801e 0x2261fc800f07e6 0x28615f82c70409 0x40e298810f0671) (w 0xfd4044812107ed 0x3e1ff800f07e6 0x57419382c10465 0x416111800e8113))))) (q (q (q (q (w 0x119c01083c7082d 0x3a087c52102c2 0x4e400740eb81d6 0x2fe05f800e8223) (w 0x3a098c2ff002d 0x8d408d40e781ce 0xc640de806a8237 0xdcc03180d880d7)) (q (w 0x12c00a856280c7 0x3a00ac0810566 0x341d840d98432 0x84410683c50756) (w 0xac0704139840e 0x4f601581f881c3 0x134201cc09d0071 0xc2c1dc409d861a))) (q (q (w 0x40e089810282af 0x222089c2f707d1 0xb54012408983de 0x2ee05d800e804b) (w 0x3a094c129001d 0x4ec007415b8612 0x4ae095800e8277 0x3a05ec0bd001d)) (q (w 0x35400740d381a6 0x35e06b800e81ab 0x3a072c0e5001d 0xc340c5400f81c6) (w 0x834108804881c7 0x1261d582070272 0xb9209cc2850559 0xca404b4173817e)))) (q (q (q (w 0x5ce0ad8172812f 0x9a20bfc36d0761 0x5fe0bf805b03a2 0x5fc15085330025) (w 0x14241d840138762 0x520bfc013077e 0x5fc1468015856e 0xec4024839b038e)) (q (w 0x52009c013077e 0x84c1d84015835a 0x10f2009c0130752 0x122c1e0417f8606) (w 0x7a412f811304a6 0x107c2b941138b06 0x43415d8249040a 0x2d40ff854f0226))) (q (q (w 0x71c0f48539015a 0x5fc1da82d50736 0xe9421e83b10092 0x12427281728093) (w 0x4e1d881d10026 0x13a024c24d08c5 0x5d2017c051005e 0x2ec075405182d6)) (q (w 0xce06a803301ea 0x44a06ac0210829 0x14e405681ff0136 0xb5417e81e9016a) (w 0xce01980e4815b 0x54205ac031001d 0x167a05dc1970176 0xb0c07140f5822e))))))))) (q (q (q (q (q (q (q (w 0x6440258511022a 0x160c0f482fd0102 0xd5c0808352821b 0xddc2d380a88203) (w 0x24403f807b007e 0xf92054c0f70116 0x1340fe40f78aca 0x47c01a800e8227)) (q (w 0x3b40ab8460801f 0x18e0bc806281db 0x12f208ac0d3030d 0xf420b5c4b30496) (w 0x7b40ef417389c2 0x4a4276417583ce 0x56408a81be82f3 0x13c0168058822b))) (q (q (w 0x33c084810b005e 0x93c05181c50386 0x32c08180de805b 0x1260248482809f) (w 0x166048804d04e1 0x12423182c5092d 0x32e08b82f08093 0x105a06fc1410909)) (q (w 0x35422a40218042 0x86010846481ab 0x9a008c0110391 0x15840a4410982e2) (w 0x21e04381088217 0x122054c1030151 0x66c1e9410981be 0x44409b83e5005a)))) (q (q (q (w 0x23604681e0826f 0xa140ae81190139 0x137c0d684d7093a 0x4661a382b909d2) (w 0xf0a0a0c59105b1 0x4620a4c17d0636 0x466084846b086a 0xde0248037082d)) (q (w 0x42608483fd0232 0x23604082c50119 0x466186859308d9 0x4242c481cd0119) (w 0x4262b4842e811b 0x452046c08d090d 0x31c0458079019e 0x13a4140817b0222))) (q (q (w 0x1e40ca817880f3 0x1e627482810a82 0xf9403d806500b1 0xe421f82b901ee) (w 0x117c26f8079048e 0x119c01b8459082e 0x4e4104816a8073 0x1661a382b50572)) (q (w 0x2340ee805108be 0x25c2cf40658072 0x72c00181cf05e2 0xbf402881dd00ca) (w 0xe422f83470092 0x5040764065811a 0xc5423081d3050a 0x7cc0894079827e))))) (q (q (q (q (w 0x161c1428175074e 0x1a403682b50292 0xbf41a3820900be 0x117c03c80590092) (w 0x82402f806d056a 0xe4032842b068e 0x119c01b8459011a 0x166081826a8073)) (q (w 0x12417e80a909a5 0x10ac046803908be 0x7b4012802680cb 0xe441cf8377009a) (w 0x164012c2fd0726 0xf1c0b1804905fa 0x17c034806d08be 0x1340b783c6809b))) (q (q (w 0x10ac046803900ca 0x76c239403988ce 0x3409b8422809b 0x136024804d01aa) (w 0xdac1cf803b004d 0x3d201dc3810706 0xbb417885250052 0x29c0a583410686)) (q (w 0x1240f480c105fa 0xbf400b804c8053 0x3d4178404d8092 0x52c0be834105da) (w 0xfc0fe801d029a 0x7a406082fd0002 0x42a00ec04900a2 0xec014817d01fe)))) (q (q (q (w 0x7a402880ad003a 0x1242c182fd002e 0x9ec086804c803b 0x761968049003a) (w 0x94c11a80cb01c5 0x14742928511067e 0x1242c181e905fa 0x21c04c80608053)) (q (w 0x7403480290106 0xbf400b81e9065a 0x77412b401d8092 0x45c1c5859f0782) (w 0xbb4178853700a2 0x73c070856b0022 0x30400e82030006 0x23417e803903d2))) (q (q (w 0x461b980038092 0xd9c2ac814305d1 0x4fc0f680070352 0x9b40504007869a) (w 0x3c410b807f06ce 0x23c0128007033e 0x13c02f806900da 0xbf42b7845f008e)) (q (w 0x13341b140078092 0xcf401382eb06ca 0x3e413681470742 0x154c06680dd057a) (w 0x1b400380b1008a 0xbf4023856f00d2 0x23400884670092 0x19c10240078006)))))) (q (q (q (q (q (w 0x15bc01182170576 0x30417e819f0136 0xa2008c04903d2 0x1242b780110102) (w 0xe0468003000e 0xa1c133854d0745 0x8422c4007829e 0x7609e845e8023)) (q (w 0x44090800d01a9 0xa3409a40118382 0x9601b84588043 0x116a013c041082d) (w 0x6641af40298606 0x35c0ce40378006 0x16c06481b50116 0xc08280d902c2))) (q (q (w 0x23c00d80868073 0x11c011837303d2 0x119406f811d0072 0x8e21f825905ae) (w 0xc01180c50845 0x6d40ce808a8047 0x5840fd805b01a6 0x82c08280d902d2)) (q (w 0xc0118259017e 0x5940d081b48073 0x57c2b780070346 0xee001818c800f) (w 0x34003803707b9 0x1c03e8168800f 0x96418f801d0072 0x3423380030046)))) (q (q (q (w 0x43c22c40078046 0x1e011800d000e 0x1cc09580330879 0x56c04f81fb0312) (w 0xc05f810501b2 0x9c2011c007092a 0x10ec24482b10086 0xc7c01b83e3092e)) (q (w 0x8c003849508c6 0x8c09984708047 0x552003c007092a 0x802011c00300e6) (w 0x4040ab821b037a 0xce18383470376 0xe2c04e82fd044d 0x61408c8021050a))) (q (q (w 0x164c0d682cd03ee 0x861a382c90562 0x15c16682ab0065 0xc2019c307008e) (w 0x35c07280e70186 0x142c00780908063 0x4c0ad8030801f 0x2fc082809f0046)) (q (w 0xbac01e40318006 0x641a280f101a2 0xe1c03880010036 0x23c1c8805306fa) (w 0xdcc05c815f028a 0x6001804708be 0x2540038259082e 0x119c0018031031a))))) (q (q (q (q (w 0x18c00083e68033 0x119a000c56f08be 0x15bc16b82910066 0x14b40b6806e8037) (w 0x4941c8837906ce 0xf2c06d807f00ba 0x28c1b9808f03ae 0x13c1a38057025e)) (q (w 0x11742338459082e 0x15bc02380070036 0x6400083dd0006 0xc4003825908be) (w 0xc4183803109ca 0x1394018400188c6 0xc0aa40018002 0x660018152800f))) (q (q (w 0x1ca00dc00300e9 0xc03b40318006 0xde001818e8067 0x6ca01cc00302a1) (w 0xc097403d8006 0x10600180aa807f 0x2ca005c0030015 0xc10e40438006)) (q (w 0x11e001821e808b 0x312024c003036d 0xc112404d8006 0x14600180be809f) (w 0x412029c0030179 0xc06c40578006 0xe00180ba80b3 0x14bc0b381770235)))) (q (q (q (w 0x64a02ec0e9093a 0xd1c0d380fb06fe 0xd40ad80ea80bf 0x1440dc811f0122) (w 0x16402d805702c2 0xf406980e4806b 0x10540ad80598222 0xd402b80510002)) (q (w 0x1842c6842480c3 0x56c02c8419082e 0x18601a805100ae 0x40ad80590259) (w 0x18401a805700a2 0x140208238806b 0x121c0988496800b 0x1060008457006a))) (q (q (w 0x133c215810f00a9 0x409380f3003a 0xd422f805e803b 0x15e267844680a3) (w 0x402b842b00a1 0xd410a801d0a1a 0x1460008446803b 0x105c22c8049024d)) (q (w 0x12600e80350002 0x14402481f508b1 0x7400080268093 0xd2000c04908c6) (w 0x119c000c00109ca 0x4a000c0010082 0x1a00ec0310066 0x152013c03300a6))))))) (q (q (q (q (q (w 0xc620b842b08be 0xce01b8111037d 0xca01ac5970a1d 0x1194019c003019e) (w 0x10c01d83dd006a 0x11c09340358002 0x116401a844708b6 0x10c01980010062)) (q (w 0xc6000803108b2 0x118a019c55d08a5 0x3407740318062 0xd402b8414806b) (w 0x4ec017402b8056 0x98c009801f02e6 0x9c02282770016 0xa04000800301e6))) (q (q (w 0x2942628501047e 0xc407980450562 0xe018802b092a 0xc01881090041) (w 0x140414082648017 0xf8c01980310036 0xac4001800b0a1e 0x3421140038062)) (q (w 0x1394018400b8842 0x13424a40038006 0x7c222804e803f 0x52001c0310006) (w 0xd1c15881090232 0x11ea001c0310006 0x5600084790246 0xc018832d08d5)))) (q (q (q (w 0x86000845a8007 0x56010850d0029 0xfc05180b70799 0x8400180150836) (w 0x1ac25e40158002 0x14c411a82bf00ba 0x69c269852f093a 0x541a384d5028a)) (q (w 0x14c400283908043 0x1354269837f0042 0x111a002c015068e 0x2bc02d80850126) (w 0x119421680390032 0x400a80290006 0x6422f80048033 0x6c40124005882e))) (q (q (w 0x118c00182c9000a 0x2a00cc4cf000b 0xb2406a8011003e 0xd9c0b5400b8242) (w 0x4600282c50096 0x166200fc1cd0b11 0x3f40084021861a 0xd1c16a806b0112)) (q (w 0x1400a8021003e 0xd9c08381e28023 0x1416285990322 0x7c19f80fc803f) (w 0x5400280110b12 0x6400580150606 0x1082005c0050006 0x13042714011899e))))) (q (q (q (w 0x642108111005a 0x5600280030016 0xfc05184eb07a1 0x1400180810022) (w 0x119c001c00b002a 0x340018498800b 0x35c0074005800a 0x16c00d801d07ce)) (q (w 0xc12c8009000e 0x5c2334005800a 0x1422b8431000f 0xc24b80010006) (w 0x4a40d780b4800b 0x8c009803d01ae 0x115c00480270072 0x160018005084a))) (w 0x11f424b8303000d 0x8540008003000a 0x6 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2732388 : (runProg 5 (evenMask 217) (s2732388,get4 s2732388 0) p2732388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h12 h15 h16 h28 h36 h44 h58 h59 h64 h76 h81 h91 h92 h100 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732388 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R u36 Z1844 36) u44 44) u164 164),Z4032,(R u1 Z3 1)⟩,⟨(R u15 (R u12 Z519 12) 15),Z2329,(R Z4149 u115 115),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u21 Z1085 21),(R u36 Z2657 36),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1520,Z3488,Z1520,Z1520⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1913 37),(R Z4076 u124 124),(R u65 Z69 65)⟩,⟨Z819,Z2368,Z819,Z819⟩,⟨Z1187,(R u120 Z2793 120),Z1187,Z1187⟩,⟨Z1557,Z3641,Z1557,Z1557⟩⟩,⟨⟨(R u12 Z158 12),(R u36 Z2016 36),Z4100,(R u12 Z158 12)⟩,⟨Z929,Z2399,Z929,Z929⟩,⟨(R u57 Z1245 57),(R u57 Z2927 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z1655 u92 92) u128 128),Z3825,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z463 12),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z4128 u107 107),(R u12 Z463 12)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2588 u113 113) u122 122),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1500,(R (R Z3210 u122 122) u128 128),Z1500,Z1500⟩,⟨Z1758,(R Z3954 u115 115),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u101 Z1891 101),(R Z4040 u107 107),(R u65 Z19 65)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z2340,(R Z4156 u124 124),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,⟨(R u85 Z1110 85),(R u120 Z2686 120),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1533,Z3505,Z1533,Z1533⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1959 37),Z4082,(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2383,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1213,Z2824,Z1213,Z1213⟩,⟨(R u15 Z1569 15),Z3666,(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z2035 u56 56),Z4115,(R (R Z189 u76 76) u100 100)⟩,⟨Z936,Z2435,Z936,Z936⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z3112 57),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3905,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z2168 u105 105) u122 122),Z4133,(R u12 Z473 12)⟩,⟨(R Z1040 u92 92),Z2606,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1506,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1506,Z1506⟩,⟨(R u36 Z1773 36),(R Z3997 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1898 101),Z4048,(R u65 Z32 65)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z2345,(R Z4160 u127 127),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1131 21),(R u37 (R u21 Z2720 21) 37),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1540,Z3521,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1970 37),Z4086,(R u65 Z116 65)⟩,⟨Z894,Z2388,Z894,Z894⟩,⟨Z1219,(R (R u120 Z2907 120) u128 128),Z1219,Z1219⟩,⟨Z1606,Z3703,Z1606,Z1606⟩⟩,⟨⟨Z405,(R u57 Z2067 57),Z4119,Z405⟩,⟨(R Z962 u27 27),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3166,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3915 u124 124),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z484,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4138 u124 124),Z484⟩,⟨(R u85 Z1060 85),(R (R Z2618 u59 59) u179 179),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1512,Z3321,Z1512,Z1512⟩,⟨Z1785,Z4020,Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1907 37),Z4070,(R u1 Z43 1)⟩,⟨Z723,Z2353,(R Z4167 u127 127),Z723⟩,⟨(R u21 Z1144 21),Z2770,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1545,Z3557,Z1545,Z1545⟩⟩,⟨⟨(R u12 Z149 12),(R Z1983 u167 167),Z4093,(R u12 Z149 12)⟩,⟨Z906,(R u15 Z2392 15),Z906,Z906⟩,⟨(R u120 Z1226 120),(R u57 Z2923 57),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z3816,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z443 65),Z2117,(R Z4124 u107 107),(R u65 Z443 65)⟩,⟨Z989,Z2548,Z989,Z989⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨(R u36 Z1726 36),Z3948,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨Z512,(R u37 Z2278 37),(R Z4145 u124 124),Z512⟩,⟨(R u21 Z1078 21),(R u36 Z2650 36),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1516,Z3327,Z1516,Z1516⟩,⟨(R u36 Z1831 36),(R Z4027 u115 115),(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u37 Z1878 37),(R Z4033 u127 127),(R u1 Z11 1)⟩,⟨(R u12 Z521 12),Z2330,(R (R Z4151 u115 115) u124 124),(R u12 Z521 12)⟩,⟨(R u85 Z1104 85),(R u36 Z2661 36),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1527,Z3495,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1936 101),Z4077,(R u65 Z70 65)⟩,⟨Z823,Z2372,Z823,Z823⟩,⟨Z1193,(R u120 Z2794 120),Z1193,Z1193⟩,⟨(R u15 Z1561 15),Z3661,(R u15 Z1561 15),(R u15 Z1561 15)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u36 Z2022 36),(R Z4101 u127 127),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z930 u81 81),(R u15 Z2400 15),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1256 u27 27),(R u57 Z2928 57),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R Z1657 u92 92) u128 128),Z3854,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z2164 u105 105) u122 122),(R (R Z4130 u107 107) u124 124),(R u12 Z470 12)⟩,⟨(R Z1036 u92 92),(R (R Z2589 u113 113) u122 122),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1501,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1501,Z1501⟩,⟨(R Z1761 u100 100),(R Z3958 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 Z1892 101),Z4041,(R u65 Z21 65)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z2341,(R Z4157 u124 124),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1111 85),(R u37 (R u21 Z2710 21) 37),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1537,Z3506,Z1537,Z1537⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1960 37),(R Z4083 u107 107),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2385,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u120 Z1215 120),(R Z2829 u56 56),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u15 Z1573 15),Z3668,(R u15 Z1573 15),(R u15 Z1573 15)⟩⟩,⟨⟨(R Z298 u69 69),(R u120 Z2045 120),Z4116,(R Z298 u69 69)⟩,⟨Z943,(R (R (R Z2456 u44 44) u64 64) u176 176),Z943,Z943⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z3117 57),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3908 u107 107),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u12 Z474 12),(R Z2169 u122 122),(R Z4134 u115 115),(R u12 Z474 12)⟩,⟨(R Z1041 u92 92),Z2613,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1507,Z3317,Z1507,Z1507⟩,⟨(R u36 Z1774 36),(R Z4003 u115 115),(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u101 Z1901 101),(R Z4049 u127 127),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R Z670 u69 69) u79 79),Z2346,(R Z4161 u127 127),(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1133 21),(R u101 (R u85 Z2736 85) 101),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1541,Z3524,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1971 37),Z4088,(R u65 Z117 65)⟩,⟨Z899,(R u15 Z2389 15),Z899,Z899⟩,⟨(R u120 Z1221 120),(R (R u120 Z2909 120) u128 128),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3746,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z408 1),(R u57 Z2076 57),(R Z4121 u124 124),(R u1 Z408 1)⟩,⟨(R u91 Z967 91),(R Z2485 u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1712,Z3916,Z1712,Z1712⟩⟩,⟨⟨Z495,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4139,Z495⟩,⟨(R u85 Z1062 85),(R (R Z2619 u59 59) u179 179),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1513,Z3322,Z1513,Z1513⟩,⟨(R u36 Z1824 36),Z4023,(R u36 Z1824 36),(R u36 Z1824 36)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1908 37),Z4071,(R u1 Z44 1)⟩,⟨(R u15 Z743 15),Z2354,(R u15 Z743 15),(R u15 Z743 15)⟩,⟨(R u85 Z1157 85),Z2771,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1547,Z3613,Z1547,Z1547⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u101 Z1987 101),(R Z4097 u124 124),(R u36 (R u12 Z150 12) 36)⟩,⟨Z920,Z2394,Z920,Z920⟩,⟨(R u120 Z1227 120),(R u57 Z2924 57),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1634,Z3820,Z1634,Z1634⟩⟩,⟨⟨Z459,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z4125 u107 107),Z459⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2562 u58 58) u178 178),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u21 Z1458 21),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u36 Z1728 36),Z3950,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R u37 Z2287 37),Z4146,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u21 Z1080 21),Z2651,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1517,Z3328,Z1517,Z1517⟩,⟨(R u36 Z1834 36),Z4028,(R u36 Z1834 36),(R u36 Z1834 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u37 (R Z1888 u5 5) 37),Z4036,(R u1 Z16 1)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z2332,(R Z4152 u115 115),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨(R u85 Z1107 85),Z2662,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1529,Z3500,Z1529,Z1529⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1938 101),(R Z4078 u127 127),(R u1 Z91 1)⟩,⟨(R (R Z826 u76 76) u79 79),Z2374,(R (R Z826 u76 76) u79 79),(R (R Z826 u76 76) u79 79)⟩,⟨Z1194,Z2806,Z1194,Z1194⟩,⟨Z1562,Z3663,Z1562,Z1562⟩⟩,⟨⟨(R u36 Z160 36),Z2026,(R Z4102 u127 127),(R u36 Z160 36)⟩,⟨(R Z932 u81 81),(R u15 Z2401 15),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1288,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1288,Z1288⟩,⟨(R (R Z1658 u92 92) u128 128),Z3866,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z2166 u105 105) u122 122),(R Z4131 u107 107),(R u12 Z471 12)⟩,⟨(R Z1037 u92 92),(R (R Z2591 u113 113) u122 122),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1503,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1503,Z1503⟩,⟨(R u36 Z1770 36),Z3959,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1894 101),(R Z4043 u115 115),(R u65 Z23 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2343,Z4158,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1129,(R u37 (R u21 Z2716 21) 37),Z1129,Z1129⟩,⟨Z1538,Z3517,Z1538,Z1538⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1961 37),(R Z4084 u107 107),(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u15 Z2386 15),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1216,(R Z2830 u56 56),Z1216,Z1216⟩,⟨(R u91 Z1580 91),Z3670,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u120 Z2051 120),(R Z4117 u115 115),(R (R Z352 u69 69) u79 79)⟩,⟨Z946,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z946,Z946⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z3118 57),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3910,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u12 Z475 12),Z2188,Z4135,(R u12 Z475 12)⟩,⟨(R u21 Z1046 21),(R (R Z2615 u59 59) u179 179),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1510,Z3318,Z1510,Z1510⟩,⟨(R u36 Z1775 36),(R Z4011 u124 124),(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R Z1904 u69 69) 101),Z4068,(R u1 Z37 1)⟩,⟨Z671,Z2347,(R Z4165 u124 124),Z671⟩,⟨(R u21 Z1140 21),(R u101 (R u85 Z2742 85) 101),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1542,Z3525,Z1542,Z1542⟩⟩,⟨⟨Z141,(R u37 Z1972 37),(R Z4089 u115 115),Z141⟩,⟨Z901,Z2390,Z901,Z901⟩,⟨Z1222,(R (R u120 Z2910 120) u128 128),Z1222,Z1222⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z3756,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u1 Z414 1),(R u57 Z2080 57),Z4122,(R u1 Z414 1)⟩,⟨Z968,(R u57 Z2490 57),Z968,Z968⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u36 Z1723 36),(R Z3917 u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨Z504,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4140 u127 127),Z504⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2647,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1514,Z3323,Z1514,Z1514⟩,⟨(R u36 Z1825 36),(R Z4024 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1910 37),(R Z4072 u115 115),(R u1 Z45 1)⟩,⟨Z817,Z2361,Z817,Z817⟩,⟨(R u85 Z1171 85),(R Z2776 u56 56),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1553,Z3632,Z1553,Z1553⟩⟩,⟨⟨(R u12 Z155 12),(R u101 Z2000 101),(R Z4098 u124 124),(R u12 Z155 12)⟩,⟨Z923,(R u15 Z2395 15),Z923,Z923⟩,⟨(R u120 Z1228 120),(R u57 Z2925 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1653 u92 92),Z3821,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z4126 u107 107) u115 115),(R u12 Z460 12)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2563 u58 58) u178 178),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u85 Z1475 85),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1737,(R Z3951 u107 107),Z1737,Z1737⟩⟩,⟨⟨(R u12 Z516 12),(R u101 Z2311 101),(R Z4147 u127 127),(R u12 Z516 12)⟩,⟨(R u21 Z1081 21),(R u36 Z2655 36),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1518,Z3415,Z1518,Z1518⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),Z4029,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1890 101),Z4039,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z567 12),Z2333,(R (R Z4153 u115 115) u127 127),(R u12 Z567 12)⟩,⟨(R u85 Z1108 85),(R u36 Z2667 36),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1530,Z3501,Z1530,Z1530⟩⟩,⟨⟨(R u1 Z92 1),Z1958,Z4081,(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2382,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1205 u56 56),Z2823,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u15 Z1563 15),Z3665,(R u15 Z1563 15),(R u15 Z1563 15)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u36 Z2029 36),(R Z4114 u107 107),(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z934 u81 81),(R u15 Z2402 15),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z3106 57),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1659,Z3868,Z1659,Z1659⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z2167 u105 105) u122 122),(R (R Z4132 u107 107) u127 127),(R u12 Z472 12)⟩,⟨(R Z1039 u92 92),(R Z2593 u122 122),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1504,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1504,Z1504⟩,⟨(R u36 Z1771 36),(R Z3960 u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1896 101),(R Z4047 u124 124),(R u65 Z27 65)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z2344,Z4159,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1130 21),(R u37 (R u21 Z2719 21) 37),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1539,Z3519,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z115 65),(R u37 Z1969 37),Z4085,(R u65 Z115 65)⟩,⟨Z883,Z2387,Z883,Z883⟩,⟨(R u120 Z1217 120),(R u120 Z2842 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u91 Z1584 91),Z3689,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨Z403,(R u120 Z2057 120),Z4118,Z403⟩,⟨(R Z957 u27 27),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1331,Z3158,Z1331,Z1331⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3913,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z478,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4136,Z478⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2616 u59 59) u179 179),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1511,Z3319,Z1511,Z1511⟩,⟨Z1782,Z4019,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1906 37),(R Z4069 u107 107),(R u1 Z39 1)⟩,⟨Z718,Z2348,(R (R Z4166 u124 124) u127 127),Z718⟩,⟨(R u21 Z1142 21),Z2753,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1544,Z3546,Z1544,Z1544⟩⟩,⟨⟨(R u12 Z146 12),(R u37 Z1974 37),(R Z4090 u115 115),(R u12 Z146 12)⟩,⟨Z903,(R u15 Z2391 15),Z903,Z903⟩,⟨(R u120 Z1223 120),(R (R u120 Z2911 120) u128 128),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z3810,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z434 65),Z2086,(R Z4123 u127 127),(R u65 Z434 65)⟩,⟨(R u91 Z970 91),Z2541,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u36 Z1724 36),Z3943,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨Z505,(R (R (R (R Z2274 u76 76) u100 100) u107 107) u124 124),(R Z4141 u115 115),Z505⟩,⟨(R u21 Z1077 21),Z2649,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1515,Z3325,Z1515,Z1515⟩,⟨(R u36 Z1828 36),Z4025,(R u36 Z1828 36),(R u36 Z1828 36)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1911 37),Z4074,(R u65 Z68 65)⟩,⟨Z818,Z2367,Z818,Z818⟩,⟨Z1182,(R u120 Z2790 120),Z1182,Z1182⟩,⟨(R u15 Z1556 15),Z3639,(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z2011,Z4099,(R u36 (R u12 Z156 12) 36)⟩,⟨Z924,(R u15 Z2398 15),Z924,Z924⟩,⟨(R u57 Z1242 57),(R u57 Z2926 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3823,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z462 12),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z4127 u107 107),(R u12 Z462 12)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2565 u58 58) u178 178),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u85 Z1481 85),(R (R Z3209 u122 122) u125 125),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1755,Z3952,Z1755,Z1755⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z2325 u105 105) u125 125),(R Z4148 u115 115),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u21 Z1083 21),Z2656,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1519,Z3417,Z1519,Z1519⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z4031 u124 124),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2732388 ok2732388)
