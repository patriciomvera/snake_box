import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 3288703013) (lf 16040730831) (lf 1007667)) (node (node (lf 7379454317793297612932) (lf 123156577386536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1482805) (lf 999917328870719638) (lf 1157564759124410608)) (node (node (lf 10268893319) (lf 16644636744) (lf 10268893319) (lf 10268893319)) (lf 103916399665309) (lf 14967038159) (lf 3440955)) (node (lf 29139809902597) (lf 127008023109831) (lf 1117024664419893416) (lf 3342701))) (node (node (node (lf 1122437) (lf 117658213859356) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 62127843385361) (lf 8389615707)) (node (node (lf 13892706439) (lf 126455917625396) (lf 13892706439) (lf 13892706439)) (lf 105015777091735) (lf 68725987057741) (lf 3547567)) (node (node (lf 153933305790472) (lf 131956428636256) (lf 153933305790472) (lf 153933305790472)) (lf 12819325111) (lf 140752589652176) (lf 3293511)) (node (lf 56628003282983) (lf 12101424440460528091144) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 123709085524113) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 136901614182553) (lf 15101304989) (lf 3293467)) (node (node (lf 990895282651873420) (lf 139653412798566) (lf 990895282651873420) (lf 990895282651873420)) (lf 680003) (lf 1612349146651181126) (lf 3211601)) (node (lf 8486322024707362447522) (lf 1053962173398220994) (lf 69826572574823) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 1335403) (lf 40134926082057) (lf 40134926082057)) (lf 797232803100295312) (lf 14765670596) (lf 140204578693311)) (node (node (lf 1482909) (lf 1925315) (lf 1482909) (lf 1482909)) (lf 12550824091) (lf 69825364418639) (lf 3326251)) (node (lf 204817) (lf 15369543813) (lf 16175128777) (lf 3490145)) (node (lf 385069) (lf 15906611405) (lf 8855513644349823500462) (lf 15771762704)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 95117487743109) (lf 15771959336) (lf 95117487743109) (lf 95117487743109)) (lf 169328347856932) (lf 6376087579) (lf 3187075)) (node (node (lf 118207768879239) (lf 125358687682646) (lf 118207768879239) (lf 118207768879239)) (lf 139100905971885) (lf 1843297) (lf 3408193)) (node (lf 55528894275589) (lf 8486466157489772093634) (lf 909419) (lf 3375473))) (node (node (node (lf 13221798021) (lf 10469859356) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 123709085573321) (lf 8255135803)) (node (node (lf 114908697059469) (lf 16644472884) (lf 114908697059469) (lf 114908697059469)) (lf 828762948696850582) (lf 12839366271999406604316) (lf 3211535)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 140200551833775) (lf 8634112179769926238370) (lf 3457353)) (node (lf 56628540203047) (lf 14027399365) (lf 110016824881924623630434348) (lf 3375485))) (node (node (node (lf 13356032135) (lf 13422362659) (lf 13356032135) (lf 13356032135)) (lf 3288703017) (lf 1728595) (lf 1139548160517701820)) (node (node (lf 1253523) (lf 13422362691) (lf 1253523) (lf 1253523)) (lf 1116994424628641944) (lf 16980353229) (lf 3211559)) (node (node (lf 14966841499) (lf 2031851) (lf 14966841499) (lf 14966841499)) (lf 1728707) (lf 1612349146650951718) (lf 3473751)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 69826572574767) (lf 9663963152))) (node (node (node (lf 110510650499207) (lf 2031651) (lf 110510650499207) (lf 110510650499207)) (lf 1080961228892078224) (lf 47834326425623) (lf 1153061708313116862)) (node (node (lf 30238247673875) (lf 2031811) (lf 30238247673875) (lf 30238247673875)) (lf 4094124085) (lf 140202833862875) (lf 3391797)) (node (lf 1335331) (lf 56630151028807) (lf 15503794345) (lf 3424613)) (node (lf 10994736881380318609442) (lf 1695823) (lf 62129856946257) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 10469269532) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 112711552966797) (lf 139649252048936) (lf 112711552966797) (lf 112711552966797)) (lf 846777897163571364) (lf 16846151899) (lf 3293443)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 141302345490653) (lf 3522881)) (node (lf 125905692598437) (lf 8486466157489704943750) (lf 1958123) (lf 3482023))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 132505178595473) (lf 17114816731)) (node (node (lf 936828446616682632) (lf 13087719478) (lf 936828446616682632) (lf 936828446616682632)) (lf 101717107974297) (lf 15101305051) (lf 3490067)) (node (node (lf 14698127515) (lf 16644866148) (lf 14698127515) (lf 14698127515)) (lf 4228358193) (lf 1603336999258325028) (lf 3195211)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 40133852209159) (lf 15033172003) (lf 40133852209159) (lf 40133852209159)) (lf 7583703081) (lf 1761491) (lf 1720444884832075870)) (node (node (lf 10537345157) (lf 15033172035) (lf 10537345157) (lf 10537345157)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 3424553)) (node (node (lf 122056126677134) (lf 17047576702) (lf 122056126677134) (lf 122056126677134)) (lf 42336097181701) (lf 16040911015) (lf 3178845)) (node (lf 1333091880732491784) (lf 100344827939109294114897932) (lf 110621361578709332567638062) (lf 100065222246416))) (node (node (node (lf 92918464454789) (lf 17046683683) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 1540278906820018198) (lf 141304359002337)) (node (node (lf 47832447000599) (lf 17047249022) (lf 47832447000599) (lf 47832447000599)) (lf 4094074909) (lf 15101321431) (lf 3522869)) (node (lf 811043) (lf 56630687948871) (lf 16711983273) (lf 3359079)) (node (lf 1925293) (lf 6375989319) (lf 1657386792661942320) (lf 92369177608216)))) (node (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 62127843418185) (lf 17249018041)) (node (node (lf 9731956871) (lf 109963242962996) (lf 9731956871) (lf 9731956871)) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3416479)) (node (node (lf 118209782145159) (lf 125359358771296) (lf 118209782145159) (lf 118209782145159)) (lf 8523341879) (lf 123709958095056) (lf 3293509)) (node (lf 8412526037914533249156) (lf 44535120453641) (lf 68727060930661) (lf 3391859))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 132506252353741) (lf 68726792364093)) (node (node (lf 10109185075051814371347) (lf 125356540198966) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 136901614297241) (lf 14832853149) (lf 3375385)) (node (node (lf 6241624093) (lf 15772467302) (lf 6241624093) (lf 6241624093)) (lf 175926021685296) (lf 15369543845) (lf 3342667)) (node (lf 127004935774343) (lf 1695939) (lf 139104127393965) (lf 3383707))) (node (node (node (lf 40134925950981) (lf 15435874339) (lf 40134925950981) (lf 40134925950981)) (lf 132503030849681) (lf 14430134419) (lf 14093884496544365527102)) (node (node (lf 1253509) (lf 15435874371) (lf 1253509) (lf 1253509)) (lf 16845873339) (lf 53332690001999) (lf 3162411)) (node (node (lf 237593) (lf 16913465468) (lf 237593) (lf 237593)) (lf 13758963909) (lf 16711999717) (lf 3211615)) (node (lf 12416589993) (lf 14027432077) (lf 132507191861423) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 11274838056) (lf 92919001391241) (lf 92919001391241)) (lf 12550840499) (lf 122060220809414) (lf 141304224751857)) (node (node (lf 10256777027746147745798) (lf 126457259802696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33538661785629) (lf 140202699612375) (lf 3473719)) (node (lf 1859747) (lf 113812943986823) (lf 16711753897) (lf 3506535)) (node (lf 1532067) (lf 7449731087) (lf 16174948529) (lf 13087473688))))) (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 7315267629) (lf 14027448463) (lf 811091)) (node (node (lf 1155085) (lf 125355600674856) (lf 1155085) (lf 1155085)) (lf 33538661834789) (lf 1794139) (lf 1157564759124345056)) (node (node (lf 12282175639) (lf 138551887888456) (lf 12282175639) (lf 12282175639)) (lf 139100906021045) (lf 17114587351) (lf 3522875)) (node (lf 55528894308389) (lf 118211393151111) (lf 1117024664285675688) (lf 3211631))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 62128917192721) (lf 8389615675)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 105015642841255) (lf 68725987057693) (lf 3383707)) (node (node (lf 12416393367) (lf 16644833376) (lf 12416393367) (lf 12416393367)) (lf 140200551866551) (lf 1859683) (lf 3375433)) (node (lf 30239321546759) (lf 1477220814650114056) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1597475) (lf 13355835527) (lf 13355835527)) (lf 3288719401) (lf 132506252353681) (lf 1153060609606910172)) (node (node (lf 12013756563) (lf 16644489270) (lf 12013756563) (lf 12013756563)) (lf 833265998702641304) (lf 139103322218701) (lf 3211553)) (node (node (lf 12819062935) (lf 16107044971) (lf 12819062935) (lf 12819062935)) (lf 811075) (lf 1612349146651181094) (lf 3359063)) (node (lf 8486285992611741450374) (lf 1679437) (lf 62129856897103) (lf 3539327))) (node (node (node (lf 79790579942186610048679940) (lf 1925283) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1080961229026328744) (lf 1761367) (lf 1153061709118554334)) (node (node (lf 1482885) (lf 16107044931) (lf 1482885) (lf 1482885)) (lf 16845856923) (lf 12913153249393756520526) (lf 3522861)) (node (lf 794649) (lf 8412634141899923931268) (lf 16175128745) (lf 3514795)) (node (lf 368675) (lf 14832738445) (lf 9372026984762365821102) (lf 131951059927056)))) (node (node (node (node (lf 1597573) (lf 16644243480) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 16040845519) (lf 2056419)) (node (node (lf 95118293082253) (lf 131952670539816) (lf 95118293082253) (lf 95118293082253)) (lf 169328817643556) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 139100905906333) (lf 53332690051153) (lf 3440961)) (node (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 876643) (lf 3408241))) (node (node (node (lf 1105927) (lf 15771861020) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 132505178595529) (lf 17114833147)) (node (node (lf 114910844559503) (lf 138550545711156) (lf 114910844559503) (lf 114910844559503)) (lf 855785096552431766) (lf 12839492374438441861148) (lf 3244303)) (node (node (lf 1270064576834273307) (lf 15301697636) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 17114325175) (lf 1876069) (lf 3490121)) (node (lf 56628540137479) (lf 936859236700815496) (lf 110016824868412175078228012) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 13423108168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672361) (lf 6107619411) (lf 1153060608667254972)) (node (node (lf 12147990675) (lf 13423370312) (lf 12147990675) (lf 12147990675)) (lf 1116994424494424216) (lf 14832738461) (lf 3227943)) (node (node (lf 14966841495) (lf 16912449643) (lf 14966841495) (lf 14966841495)) (lf 1859779) (lf 13208364209366475784230) (lf 3490135)) (node (lf 1333091880732508196) (lf 6241755205) (lf 69826438291535) (lf 10939924496))) (node (node (node (lf 92919001325703) (lf 2031779) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 52232641372183) (lf 1148555359906676926)) (node (node (lf 47830433718291) (lf 16912449603) (lf 47830433718291) (lf 47830433718291)) (lf 8389107771) (lf 15101321435) (lf 3424565)) (node (lf 303139) (lf 56630687899719) (lf 16712081637) (lf 3457381)) (node (lf 1433773) (lf 5436465223) (lf 62129856946225) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 1712209) (lf 1859763)) (node (node (lf 918828892453707908) (lf 100067638165556) (lf 918828892453707908) (lf 918828892453707908)) (lf 1499191) (lf 14967070875) (lf 3318163)) (node (node (lf 12282159239) (lf 16644751446) (lf 12282159239) (lf 12282159239)) (lf 4228341815) (lf 141302345490641) (lf 3547567)) (node (lf 125906229502117) (lf 1646665) (lf 1925347) (lf 3506545))) (node (node (node (lf 1543626759) (lf 139648446742556) (lf 1543626759) (lf 1543626759)) (lf 11879702671) (lf 123709085556937) (lf 17114816699)) (node (node (lf 936845489248256140) (lf 109963377180726) (lf 936845489248256140) (lf 936845489248256140)) (lf 136901614297269) (lf 139103322218715) (lf 3211543)) (node (node (lf 981886983818403986) (lf 138553766936676) (lf 981886983818403986) (lf 981886983818403986)) (lf 516157) (lf 1603340847750348836) (lf 3244363)) (node (lf 100617059377319) (lf 1679555) (lf 139104127590605) (lf 3506557))) (node (node (node (lf 40134925950983) (lf 15033720928) (lf 40134925950983) (lf 40134925950983)) (lf 62125695639569) (lf 1794259) (lf 1720444884832075838)) (node (node (lf 12147990681) (lf 15033983072) (lf 12147990681) (lf 12147990681)) (lf 12819341499) (lf 1826911) (lf 3457321)) (node (node (lf 122058542629014) (lf 16644964464) (lf 122058542629014) (lf 122058542629014)) (lf 55530236715013) (lf 15503777959) (lf 3195229)) (node (lf 97318121824393) (lf 14027432133) (lf 140203907735783) (lf 9664225296))) (node (node (node (lf 110510650499205) (lf 17046986878) (lf 110510650499205) (lf 110510650499205)) (lf 3959873587) (lf 1540282755446259734) (lf 141304358969585)) (node (node (lf 47832446984211) (lf 117661166649416) (lf 47832446984211) (lf 47832446984211)) (lf 8389107765) (lf 140202833862863) (lf 3359031)) (node (lf 1351843) (lf 56630687883271) (lf 15369576617) (lf 3408231)) (node (lf 1433763) (lf 7449731143) (lf 1657386792527724592) (lf 98966247473176)))) (node (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 62128917192781) (lf 17181909176)) (node (node (lf 113809185431687) (lf 117659824472116) (lf 113809185431687) (lf 113809185431687)) (lf 1396146124410372118) (lf 1810525) (lf 3449251)) (node (node (lf 7896026202252887867526) (lf 126458870415456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8523341871) (lf 140752589668572) (lf 3342661)) (node (lf 8412526040113556504708) (lf 44535120437257) (lf 62129722662989) (lf 3473779))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 1237139) (lf 126456051843126) (lf 1237139) (lf 1237139)) (lf 101716973658265) (lf 139103053766813) (lf 3408153)) (node (node (lf 10537361549) (lf 131956831289446) (lf 10537361549) (lf 10537361549)) (lf 1597507) (lf 1062975421309026468) (lf 3490125)) (node (lf 100617059360903) (lf 1794255) (lf 8855504637150434525356) (lf 3408255))) (node (node (node (lf 22541666230281) (lf 15436374118) (lf 22541666230281) (lf 22541666230281)) (lf 97318390276241) (lf 1810643) (lf 141304358985951)) (node (node (lf 1482905) (lf 15436636262) (lf 1482905) (lf 1482905)) (lf 12819325107) (lf 69825498701911) (lf 3195179)) (node (node (lf 6509797401) (lf 17047683198) (lf 6509797401) (lf 6509797401)) (lf 125907840344261) (lf 15504023753) (lf 3318163)) (node (lf 11879653513) (lf 14832738501) (lf 140203773452495) (lf 123154966773776))) (node (node (node (lf 110511187435657) (lf 13087604776) (lf 110511187435657) (lf 110511187435657)) (lf 12550856883) (lf 122060220809366) (lf 141304224751841)) (node (node (lf 10268893331) (lf 13422649416) (lf 10268893331) (lf 10268893331)) (lf 68723570810925) (lf 14967070935) (lf 3506487)) (node (lf 1351717) (lf 127008023060679) (lf 1117024664420122792) (lf 3539303)) (node (lf 1925307) (lf 100949364644900102929432590) (lf 9445818464107209818288) (lf 109961363914776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 14966972615) (lf 811059)) (node (node (lf 9887797121271134789636) (lf 126455112319016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1387141674136125476) (lf 6376104027) (lf 1157564758855909600)) (node (node (lf 14429659287) (lf 139651399532616) (lf 14429659287) (lf 14429659287)) (lf 139100906021021) (lf 17114587343) (lf 3309885)) (node (lf 55528088969221) (lf 127007486173319) (lf 1925227) (lf 3285391))) (node (node (node (lf 1351813) (lf 125354795368476) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 101553310987325458780586000) (lf 8523833435)) (node (node (lf 1140973577) (lf 15772057652) (lf 1140973577) (lf 1140973577)) (lf 855785096552530086) (lf 68725718491165) (lf 3211529)) (node (node (lf 12416393353) (lf 138553498501216) (lf 12416393353) (lf 12416393353)) (lf 17114325179) (lf 6913040483) (lf 3408201)) (node (lf 56628540153895) (lf 1477224663142154248) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 8855446076609906966728) (lf 1153060609606910140)) (node (node (lf 10537345171) (lf 138550679928886) (lf 10537345171) (lf 10537345171)) (lf 1116994424628740264) (lf 123709890863261) (lf 3178789)) (node (node (lf 14966546583) (lf 16108052592) (lf 14966546583) (lf 14966546583)) (lf 1614019) (lf 13208364209366475784230) (lf 3408215)) (node (lf 1384489) (lf 5436448837) (lf 62129856897071) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 1080961229026328720) (lf 52232641470535) (lf 1153061709118554302)) (node (node (lf 810733705035399300) (lf 16107724912) (lf 810733705035399300) (lf 810733705035399300)) (lf 9224227824150620029082) (lf 12913288357932669026382) (lf 3457327)) (node (lf 794641) (lf 1630279) (lf 16711999689) (lf 3375461)) (node (lf 483373) (lf 15906480269) (lf 9372022478413690945710) (lf 16644177936)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 14966972559) (lf 2056403)) (node (node (lf 112710479126669) (lf 16644374568) (lf 112710479126669) (lf 112710479126669)) (lf 12685090997) (lf 14967087323) (lf 3227907)) (node (node (lf 12282159251) (lf 14362173526) (lf 12282159251) (lf 12282159251)) (lf 851282596235411612) (lf 6510338141) (lf 3473729)) (node (lf 88255274414894044026257412) (lf 8486430125394151096454) (lf 1007723) (lf 3441009))) (node (node (node (lf 1543577607) (lf 131951865233436) (lf 1543577607) (lf 1543577607)) (lf 91277957943850287122137102) (lf 132506252353743) (lf 16980599003)) (node (node (lf 114910844559501) (lf 139650057355316) (lf 114910844559501) (lf 114910844559501)) (lf 855784546461073558) (lf 12839492372788972978204) (lf 3490065)) (node (node (lf 10537361555) (lf 15772450916) (lf 10537361555) (lf 10537361555)) (lf 17114325167) (lf 1603340847750594628) (lf 3539273)) (node (lf 88858040197222780681601030) (lf 745549) (lf 139104396091621) (lf 3416479))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (lf 7583703085) (lf 5839151123) (lf 2089087)) (node (node (lf 1286291) (lf 14362001475) (lf 1286291) (lf 1286291)) (lf 4228358203) (lf 16980353181) (lf 3375401)) (node (node (lf 14966841487) (lf 16913358972) (lf 14966841487) (lf 14966841487)) (lf 1613893) (lf 15504007367) (lf 3539287)) (node (lf 1333088032240467976) (lf 7315497029) (lf 69826438291503) (lf 92368640737296))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 3691421747) (lf 1540282755446358086) (lf 141304359002361)) (node (node (lf 30238247673863) (lf 16913031292) (lf 30238247673863) (lf 30238247673863)) (lf 68723570860085) (lf 123710025162959) (lf 3473717)) (node (lf 319523) (lf 47833655336967) (lf 16175112393) (lf 3506533)) (node (lf 1417379) (lf 6376005711) (lf 1657386792662171728) (lf 10200834072)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 62127843434569) (lf 1728691)) (node (node (lf 1216014781417381894) (lf 12080144436) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 34638307581975) (lf 14698569883) (lf 3326211)) (node (node (lf 14429642887) (lf 138552827412566) (lf 14429642887) (lf 14429642887)) (lf 8523341883) (lf 141302345474257) (lf 3178821)) (node (lf 6641602578041397330052) (lf 44535120453701) (lf 2056427) (lf 3539313))) (node (node (node (lf 2617434119) (lf 11274616867) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 132505178579145) (lf 9372081034554964132026)) (node (node (lf 936845489248256136) (lf 117659958689846) (lf 936845489248256136) (lf 936845489248256136)) (lf 101717107875993) (lf 123709890977949) (lf 3277079)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 516145) (lf 15369789637) (lf 3260747)) (node (lf 100616656707719) (lf 1794253) (lf 139104127590573) (lf 3539325))) (node (node (node (lf 22541666164741) (lf 15301640227) (lf 22541666164741) (lf 22541666164741)) (lf 7583703057) (lf 1728659) (lf 1720444884831944766)) (node (node (lf 1286297) (lf 15301640259) (lf 1286297) (lf 1286297)) (lf 12685107379) (lf 53332690034775) (lf 3506473)) (node (node (lf 122058542629006) (lf 138554572243056) (lf 122058542629006) (lf 122058542629006)) (lf 11953832472922519257092) (lf 1071983720075411622) (lf 3277149)) (node (lf 11879653543) (lf 14832771277) (lf 140203907735759) (lf 13087408144))) (node (node (node (lf 92919001325701) (lf 98967321215016) (lf 92919001325701) (lf 92919001325701)) (lf 3691405331) (lf 12617996332616565440534) (lf 141304358969569)) (node (node (lf 47832446984199) (lf 123158724870216) (lf 47832446984199) (lf 47832446984199)) (lf 8389107757) (lf 15101321423) (lf 3408183)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 16712081609) (lf 3424615)) (node (lf 1532079) (lf 5302181903) (lf 16175194349) (lf 100065759117336)))) (node (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 62128917192777) (lf 2056315)) (node (node (lf 11745239183) (lf 123157382692916) (lf 11745239183) (lf 11745239183)) (lf 1396149973036613654) (lf 68725987057755) (lf 3482023)) (node (node (lf 1253401) (lf 15033262176) (lf 1253401) (lf 1253401)) (lf 69823216705591) (lf 1153045214564942032) (lf 3211591)) (node (lf 1368103) (lf 1477224663142154308) (lf 62129722662957) (lf 3506547))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 132505178579089) (lf 1711436586065690684)) (node (node (lf 1269907) (lf 12214689846) (lf 1269907) (lf 1269907)) (lf 136901614280873) (lf 15101305037) (lf 3490073)) (node (node (lf 12684861595) (lf 16644882534) (lf 12684861595) (lf 12684861595)) (lf 565315) (lf 1892455) (lf 3359055)) (node (lf 127005875364007) (lf 1925327) (lf 9298240007368015970476) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 876579) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 1728709) (lf 141304358985919)) (node (node (lf 12147990661) (lf 1925187) (lf 12147990661) (lf 12147990661)) (lf 12819325083) (lf 69825498701903) (lf 3244331)) (node (node (lf 237585) (lf 139654889193596) (lf 237585) (lf 237585)) (lf 15369576645) (lf 15504023721) (lf 3375457)) (node (lf 12416524425) (lf 15906480325) (lf 140203773452463) (lf 125353990062096))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 118211594469526) (lf 141304224686305)) (node (node (lf 100615582834835) (lf 15772221512) (lf 100615582834835) (lf 100615582834835)) (lf 68723570810909) (lf 17114587355) (lf 3522871)) (node (lf 29140078370853) (lf 118210990497927) (lf 1080990369708572840) (lf 3178861)) (node (lf 1053944579064430754) (lf 14027448519) (lf 1007715) (lf 117657945423896))))) (node (node (node (node (node (lf 1106053) (lf 15771828248) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 16040714439) (lf 679987)) (node (node (lf 86321394720901) (lf 11275165736) (lf 86321394720901) (lf 86321394720901)) (lf 169328817643570) (lf 6241869907) (lf 3162371)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 103915996946589) (lf 9371954918371161194702) (lf 3375425)) (node (lf 55528894341157) (lf 127008023044231) (lf 893035) (lf 3342703))) (node (node (node (lf 1613957) (lf 126454307012636) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 101553901350691461298487312) (lf 8523833403)) (node (node (lf 82209907429028706310520840) (lf 131953475846196) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 855785096552530070) (lf 12839492374438441861196) (lf 3178765)) (node (node (lf 101165338640520) (lf 139653010145376) (lf 101165338640520) (lf 101165338640520)) (lf 12819292335) (lf 15504023779) (lf 3424585)) (node (lf 56627600613383) (lf 1477224663142137864) (lf 110016382146554406048989228) (lf 3219847))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 7583703087) (lf 8855378520966094717072) (lf 1153060609606779068)) (node (node (lf 12147957907) (lf 139650191573046) (lf 12147957907) (lf 12147957907)) (lf 1116994424628740248) (lf 139103322218653) (lf 3227941)) (node (node (lf 12819062927) (lf 2031723) (lf 12819062927) (lf 12819062927)) (lf 1630403) (lf 1612345298024710182) (lf 3424599)) (node (lf 26940786663461) (lf 6241787981) (lf 69826572574799) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (lf 1080961229026295952) (lf 52232641470487) (lf 1153061709118423230)) (node (node (lf 1237015) (lf 2031683) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 123710025195735) (lf 3375413)) (node (lf 1297089471120080912) (lf 47834058006599) (lf 16711999657) (lf 3391845)) (node (lf 483363) (lf 8707854109071898083468) (lf 1974385) (lf 138548129792016)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 16040714383) (lf 2056371)) (node (node (lf 112711552868493) (lf 138549740404776) (lf 112711552868493) (lf 112711552868493)) (lf 12416622757) (lf 14832853147) (lf 3252619)) (node (node (lf 14429642899) (lf 15772336214) (lf 14429642899) (lf 14429642899)) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3506497)) (node (lf 99517413531813) (lf 8486466154191170060422) (lf 1941739) (lf 3457393))) (node (node (node (lf 2617319431) (lf 16644276252) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 123709085573265) (lf 16980598971)) (node (node (lf 792713258540826760) (lf 12214362166) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107974313) (lf 12839492374438441746460) (lf 3358995)) (node (node (lf 12550643867) (lf 131956697071716) (lf 12550643867) (lf 12550643867)) (lf 1144019321196298414) (lf 1603340847750594596) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 22541666164743) (lf 14362632278) (lf 22541666164743) (lf 22541666164743)) (lf 3288670225) (lf 6107586579) (lf 69826438225983)) (node (node (lf 1482899) (lf 14362894422) (lf 1482899) (lf 1482899)) (lf 4094124083) (lf 139103053652125) (lf 3408169)) (node (node (lf 104463940632718) (lf 17046683755) (lf 104463940632718) (lf 104463940632718)) (lf 55530505183301) (lf 16040911047) (lf 3359067)) (node (lf 1333091880732508168) (lf 7315628109) (lf 110620845065368920025317422) (lf 98965710602256))) (node (node (node (lf 84122371432581) (lf 16912769148) (lf 84122371432581) (lf 84122371432581)) (lf 3959857203) (lf 1540282755446358038) (lf 141304359002353)) (node (node (lf 47830433718279) (lf 17046683715) (lf 47830433718279) (lf 47830433718279)) (lf 4094074925) (lf 140202833862871) (lf 3506485)) (node (lf 417827) (lf 56629748359175) (lf 16711983305) (lf 3539301)) (node (lf 1532077) (lf 7449747535) (lf 1657386792662171696) (lf 10939990040)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 62128917192783) (lf 137454121795762)) (node (node (lf 1216014783430647814) (lf 13087703092) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1396149973036711974) (lf 16846119067) (lf 3350935)) (node (node (lf 14429905047) (lf 139652339056726) (lf 14429905047) (lf 14429905047)) (lf 4228309039) (lf 1153045214564942032) (lf 3227973)) (node (lf 8412490009117514285188) (lf 40136939708425) (lf 1941613) (lf 3359091))) (node (node (node (lf 4764917767) (lf 11275624488) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 114912724066449) (lf 2072701)) (node (node (lf 936845489248239752) (lf 123157516910646) (lf 936845489248239752) (lf 936845489248239752)) (lf 136901614297257) (lf 16980353243) (lf 3293463)) (node (node (lf 6241361947) (lf 15435915366) (lf 6241361947) (lf 6241361947)) (lf 499761) (lf 15906676933) (lf 3293515)) (node (lf 127005875314855) (lf 1925325) (lf 130307497500845) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 15302156388) (lf 40133852209157) (lf 40133852209157)) (lf 97318524493969) (lf 14698602707) (lf 1720444884026638398)) (node (node (lf 12147957893) (lf 15302418532) (lf 12147957893) (lf 12147957893)) (lf 12685107355) (lf 69825498701915) (lf 3522857)) (node (node (lf 122058542596238) (lf 139654083887216) (lf 122058542596238) (lf 122058542596238)) (lf 11953940561512599404548) (lf 16175128805) (lf 3293533)) (node (lf 11342766217) (lf 15906513101) (lf 140203907735727) (lf 109960827043856))) (node (node (node (lf 110511187370117) (lf 100066832859176) (lf 110511187370117) (lf 110511187370117)) (lf 12282405043) (lf 118211661586583) (lf 141304358904033)) (node (node (lf 10256632912558071889926) (lf 125357748158536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 8389107741) (lf 17114603743) (lf 3424567)) (node (lf 1466531) (lf 118211393167559) (lf 16712081577) (lf 3457383)) (node (lf 1925295) (lf 7449862223) (lf 17248952497) (lf 10201096216)))) (node (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 53331750363153) (lf 8523849851)) (node (node (lf 13892722831) (lf 125356405981236) (lf 13892722831) (lf 13892722831)) (lf 105015777091763) (lf 68725718605853) (lf 3514795)) (node (node (lf 1677910025) (lf 15772418144) (lf 1677910025) (lf 1677910025)) (lf 69823216672815) (lf 140752589668560) (lf 3227975)) (node (lf 30239724216359) (lf 12101424440460528091144) (lf 68727060930637) (lf 3539315))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 132506252353737) (lf 1711436586065559612)) (node (node (lf 1466515) (lf 15772074038) (lf 1466515) (lf 1466515)) (lf 136901614280857) (lf 16980386013) (lf 3522841)) (node (node (lf 14832345229) (lf 138553901154406) (lf 14832345229) (lf 14832345229)) (lf 581699) (lf 61029808136231) (lf 3178833)) (node (lf 127005875298439) (lf 1794243) (lf 1957999) (lf 3473791))) (node (node (node (lf 40134926016521) (lf 1925155) (lf 40134926016521) (lf 40134926016521)) (lf 132503030800529) (lf 1810629) (lf 141304358756543)) (node (node (lf 1286277) (lf 1597547) (lf 1286277) (lf 1286277)) (lf 16845889723) (lf 69825364451415) (lf 3309867)) (node (lf 794653) (lf 15369609413) (lf 16712081639) (lf 3408225)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 131407143362735) (lf 126453501706256))) (node (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 6863008549520194945170) (lf 122060220711062) (lf 141303956250849)) (node (node (lf 118207768879251) (lf 131954818023496) (lf 118207768879251) (lf 118207768879251)) (lf 95509714816837451367415836) (lf 140202699579599) (lf 3359035)) (node (lf 55528357437477) (lf 127007083520135) (lf 1117019166727536808) (lf 3309933)) (node (lf 1417261) (lf 14966989007) (lf 1007699) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b24afc36b08d9 0x20ba4b0c37109b2 0xb9c1788649099a 0x259613b82a692c7) (w 0x19524b3c61f0ca9 0x1eb43b349698bfe 0x11e24b5c78b0ecf 0x1ee43a1496d89fe)) (q (w 0xa6a4b8c72312df 0x1ddc37d85470c0a 0x1d243a5869d0d3e 0x1a761b581a508e6) (w 0x1eaa4b9c7b90de5 0x25de3af89758f5a 0x170432949798c76 0x25f6306866292f7))) (q (q (w 0x11842d6802706c5 0x25fe229862d0c86 0x19544c0c6010531 0x1a7c3de86fb1307) (w 0x26163a3874b0d36 0x261e27a84eb0781 0xa624c4c60708dd 0x18ac321498b84da)) (q (w 0x263e082847a931b 0x1ea44c8c7b90f6d 0x3ec08080169327 0x13b41bb847e932b) (w 0x26664ba878a932f 0x4ca4cdc5ed0c76 0x26324cec27d04f6 0x22ac456899f8cda)))) (q (q (q (w 0x14942a049a19152 0x26963d687089347 0x191a4d3c7a70e61 0x1ee43ae49a98c56) (w 0x1a8c3cb86089357 0xaec15f888c8f2f 0x26be19681fc935b 0x1d22375c7a30dd5)) (q (w 0x1b9a4d8c7770f22 0xcac15549b392e6 0x26de19582a6936b 0x26e6400856f1015) (w 0x1b9a3a1c9ab0e85 0x1d8c3b049ab8d46 0x26ee4d286e88ec3 0x26f634c86e90511))) (q (q (w 0x11ea4dfc37b08f9 0x17fc32849c189e2 0x1f024e2c46d1387 0xd6423049c78d3e) (w 0x21d416088a89393 0x18ac32249ad935a 0x27361be847e9397 0x1c1a4e7c3190ca9)) (q (w 0x1ee43d449d18f72 0x275635980f693a7 0x275e41782c11029 0xa5a4ecc0db102d) (w 0x10fc29049db8de6 0x277e3dc878893bb 0x36c44949e18ee2 0x27962d6864a93c7))))) (q (q (q (q (w 0x22b2349c6930d6d 0x25ac2f946b781b6 0x1b7c3ad873693cf 0x27124f4c1e9075e) (w 0x1b821fac3f507f2 0x11b21fcc1e90d2e 0x140c4c746e192d2 0x271606a89d8931f)) (q (w 0x1ba24ecc20d03f9 0x23a400b49eb8f5a 0x16bc32548e990d6 0xdf423e49ed899e) (w 0x27c60d982aa93df 0x1eda191c32303f9 0x165c32549d193a2 0x27d625f851a93e7))) (q (q (w 0x1dc24fbc4f108fd 0x27ee3b289f98f72 0xaa24fec6250ca9 0x27ec2a349ff8c2a) (w 0x280e31684989403 0x147a36fc6df03d1 0x277c3db4a0589ee 0x195c503c5f113bf)) (q (w 0x282e247851a9413 0x11ba506c9df0ca5 0x233c4ca4a0f92d2 0x20fa4cac105109e) (w 0x28460ba81770552 0x231c08380fd002d 0x1bac3d74a1391e2 0x241250bc287142b)))) (q (q (q (w 0x1e8c3d74a198a06 0x287650a863e9437 0x128c31f4a1f8516 0x288e0af88209443) (w 0x11ea512c78b0be5 0x25cc3d44a2788a2 0xc6431f82971453 0xacc3fa4a2b8c3e)) (q (w 0xafc4494a2d8fe6 0x273a516ca2d0572 0xc6414b4a2f89a6 0x28ce0af87ea9463) (w 0x1b3a4d2c9a50f55 0x72c51ac6e90f5a 0x28de0c18251050a 0x101451cc4930a0d))) (q (q (w 0x1ed251dc157029e 0x28741424a3d8d42 0xebc4d38782947f 0x1d2c3704a418b9e) (w 0x1bec34d869f0f7a 0xc6426d82970dee 0x1a7e24d84608d37 0x1ef4370c7a30e8d)) (q (w 0x273c521c46d0e8f 0x136c34d86010c0e 0x29163d187268d37 0x28f637e8a3d0c79) (w 0x1bda523c62b0cc5 0xa5c37bc7bd0f46 0x17c3e24a498caa 0x1b743d0868c9497)))))) (q (q (q (q (q (w 0xc240fe4a4d800a 0x1b463d186d08613 0x143a181c3030611 0x1eac31f430992f2) (w 0x25dc31f49798d32 0x293e136828492ef 0x14ba528c7a10e65 0x136c2364a538bfa)) (q (w 0x4c425d849894ab 0x2966136829694af 0x7f252dc08d0161 0x14c2182c3050616) (w 0xb741974a5d8306 0x1a52197c15702a2 0x32c00b46958d2e 0xbdc3f987eb01ba))) (q (q (w 0x1d84287469785e6 0x297e4b787a88ec3 0x1bec530c7630e95 0x29960c181ca94c7) (w 0x2962533c27b03f9 0x18b430b4a698632 0x29b630f863e94d7 0x7f2537c7a90c7d)) (q (w 0x298c14d46338c66 0x3c4136847314c7 0x29ce2d0863c94e3 0x1b54395c7630e55) (w 0x107453ac1cf074a 0x17ac31e4a7784a2 0x1afe35086be94f3 0x1a36347868d0009)))) (q (q (q (w 0x54a347c6a313b5 0x166447f49db825e 0x1841d14a7b91ee 0x29fe1fc878694fb) (w 0xa9a540c3cd0c75 0x2a0e0ba81bd14ce 0x2292542c2770521 0x1a8436b4a8784ee)) (q (w 0x1bf635086fc8daf 0x10741d24a89852e 0x1a843784a8b80c2 0x293652681e8951b) (w 0x7a2547c41d0739 0x181414b46dd8dba 0x1cce39983ae9523 0xc1e183830103f9))) (q (q (w 0x24d23c7c7910f1d 0x2552549c9330cda 0x255a54ac66d0ce6 0x2a5654a895d0cf2) (w 0x13f454bc1310931 0x1eb435d4a998c62 0x1d9c3924a9b8dd2 0x2a7e1288a64953b)) (q (w 0x1e52550c7670d9d 0x1a8638885f30d42 0x9fa394c7910e51 0x18044e740c38186) (w 0x1a8c37987b71462 0x107421187d68d47 0x2a961598a849547 0x1952553c2b312c9))))) (q (q (q (q (w 0x1a1c0024aa98c02 0x1e4436946878d12 0x298e53184708d13 0xf02319c5950c65) (w 0x18ac3324aab8262 0x173c18a8a7e955b 0x29fe32886550456 0x2082557ca9b0511)) (q (w 0xcac3354ab182b6 0x2ad60c181cc9567 0xa1c55bc6010c7d 0x1a6437487ab1573) (w 0x1ba612e80b28d33 0x22423d5c0611569 0x190255dc87f09b6 0x2ae255ec59905ee))) (q (q (w 0x2c255cc7b30dde 0x1ee43664abf80de 0x20c2379c6f31583 0x166431d4ac382be) (w 0x2b1e24d863a958b 0x2b2617182e10c2d 0x2b2e2d082fb0c79 0x1d623a1c7430a1d)) (q (w 0x2afa4d3c3af134e 0x8dc0514abf810e 0x18f43c887b08147 0x28dc54f86010da6) (w 0x17ba369c59905e6 0x914566c65113be 0x26cc14342458b92 0x54c2048aaa959f)))) (q (q (q (w 0x2aae1a3898702ae 0x289a568c4f10a31 0xff428c4ad389e2 0x2b5e36b81ca95ab) (w 0x1d9256cc1591045 0x40c1534adb8f72 0x18142974add8572 0x1da4570c28915bf)) (q (w 0x1ebc38987a30de2 0x1840e746f18f6a 0x283650685ee95c7 0x19662a085fd0cb1) (w 0x11c4572c6030a81 0x2ba621083a495cf 0x1942575c09d0169 0x2b6c3db4aed8b82))) (q (q (w 0x281e503865095b7 0x259a577c7a30f79 0x286c3b449c7938e 0x11e2578c63d1437) (w 0x945524af389da 0x115c273847895eb 0x2be6228847c95ef 0x16e030805b0fad)) (q (w 0x14ea57dc4f70ccd 0x274c3b84afd869a 0x14942cc85430c7a 0x9e40cb829093a7) (w 0x1241544aff83de 0x17344f44b01808e 0x180c2a34b038b96 0x17bc4f08540960b))))))) (q (q (q (q (q (q (w 0x2c263d1878c960f 0x70a585c7750bde 0x27fc1538b0d846a 0x137c4f44b0f8c2a) (w 0xf242d0831d063e 0x17bc329865107da 0x1e8c3c487bd0be2 0x15243b887750f72)) (q (w 0x2c462e0861f034a 0x150a589c7890be1 0x49a585c5991616 0x2c045864b15807a) (w 0x42c23e82a9054e 0x187c2e089d2961b 0x14942e08b0a93a7 0x2c5e4fd852e9617))) (q (q (w 0x150258cc96b0bdd 0x10cc2904b1b8bfa 0x1da258fc4c3163b 0x15d44a247698f46) (w 0xe642f84b2191fa 0x1ede4d587b68733 0x1dd24d5c5970c89 0x134c28f4aef95de)) (q (w 0x281e30f8a069647 0x261a592c74908d9 0x1dda4c3c897114a 0x10b428f47778f22) (w 0x2ca6278851e964f 0x2c34595c10b1421 0x10b4276851e961b 0x2cbe2628520965b)))) (q (q (q (w 0x139c598c4b50a35 0x1dc656087709667 0x1552560c5990c79 0x16fc3314b3586ca) (w 0x11f42a982a8966f 0x1dae3c8876a9673 0x1c9a59dc021024d 0x27411f47279612)) (q (w 0x2cf60de82a49613 0xb9259fcb0508e1 0x12fc32542e5825e 0x2d0e2d686449683) (w 0x2d16488836b11fd 0x281a4ecc23113b1 0x26642f94b478b82 0x184c1484b498c76))) (q (q (w 0x2d361f280929697 0x11fa34ac6950009 0x187c5a44b4f89ce 0x2d4e277847e96a3) (w 0x15225aac1bf0551 0x2740ab4b5786d6 0x2d6e04c80b496b3 0xc3a191c3290645)) (q (w 0x104c28f4b5d83ea 0x199411c82a496bf 0xaa25b0c62b0652 0x259613b8965046a) (w 0x17042f887270749 0x14942a14b638842 0x2d9e277847a96cb 0xaaa5b4c7270be1))))) (q (q (q (q (w 0x2db60ce8b6b8622 0x1f8a5b7c5c10bdd 0x1c425b8c251049e 0x10842f947118e26) (w 0x2dd622180b696e7 0x2dde1b585250a8d 0x20225bcc61d0c91 0xc0a5bdc7c504a6)) (q (w 0x25525b0c27716c2 0x1d2a5bec7e704a6 0x104057474b938e 0x187430b49c7807a) (w 0x2e0602282a496ff 0x1dd25c1caef0cad 0x10843e247758f46 0x2cae1498b2a8f47))) (q (q (w 0x2e1624d84d30a35 0x194a5c3c5370c85 0xbdc40c4b898c3e 0x175c3194b8b918a) (w 0x209a5c6c6690cce 0x199a5c7c93f05ee 0x294438b4b918622 0x40c4db4a51875e)) (q (w 0x26bc5c64b9384ee 0x7f41928666935f 0x10405146338c66 0x7060ba81c08147) (w 0x18d213fc17704fd 0x16442f246358b2a 0xe461a383908bcb 0xe222f0c5910bc1)))) (q (q (q (w 0xd1c1c64389868e 0x14a61a58528871b 0xd8a1c5c3470715 0x5d40e14363868a) (w 0xe3e1a3838e8387 0x16ea2f1c5910bc5 0x163c2de45bb8b1e 0x65e0b981968b7b)) (q (w 0x6620cac1730329 0x5cc0cd419982e6 0x30e17080c28337 0x2762170c2b11725) (w 0x161c2d549d982e6 0x16a62c385a88b57 0x6b22d3c5870b4d 0x5b40d841ad82da))) (q (q (w 0x6be0b681ae8363 0xdd21abc33d06ad 0x16242e84375867e 0xd5619e83548ba3) (w 0x62a2e7c5890b9d 0x5ac0c6418b82d6 0x284e4398a12831b 0x2bfa5c9c67b0c35)) (q (w 0xefc4bf4aff83f2 0xfd627083f492ff 0x1a5a581c5891605 0xa4c58646978ff2) (w 0x1a463488004961b 0x2e2002c68b0009 0x1ac405c468b8d5e 0x1abe36c81e88173)))))) (q (q (q (q (q (w 0x82a0f4c6db03d1 0x1b94116420b8dc6 0x1ac637f82d0845b 0xb4236cc70105a1) (w 0x1cbc1d742d18e06 0x1b8e39883ae8db7 0xeba372c735075d 0x1ce41d746ff8e6e)) (q (w 0xf4639d83d0875f 0x122a1fdc73d07f5 0x1e64304448b8e9e 0x1c0e3cf86088e03) (w 0x1822397c79d0c11 0x1ee434546098f36 0x1ac63dc86b08d17 0x122a1fdc7b907f5))) (q (q (w 0x1eb4380448b8f72 0x8b63c8822c8e03 0x1af2356c7630d59 0x1d8c05c46bd8ec6) (w 0xf463b183d08173 0xb42105c7130415 0x1e9435742d18e26 0x1b6e3d286da8d5f)) (q (w 0x12389c7a70ea5 0x1e9c0f440058f4e 0x1b8e3d386e283d3 0x1b2a363c7a10d8d) (w 0x1e8438b46cb8f42 0x1c7e3d0871e8e2f 0x1b02372c7850dc9 0x1d6c38c46c18eb6)))) (q (q (q (w 0x1c863ad87208e33 0x1a42398c75b0ead 0x1d6c37f46918eb6 0x1cd647080168dff) (w 0x5a1dcc3b9002d 0xd1400b43498692 0x1cde4218016868b 0x5a39cc8df002d)) (q (w 0xd1c00b433b8676 0xd2e1a58016868f 0x5a1d9c3b3002d 0x21ec00b43bf877e) (w 0x1cf646b80168e77 0x5a3a7c8cb002d 0x23c400b475391da 0x1d6e47280168eaf))) (q (q (w 0x5a3b1c8cf002d 0x236c00b47859162 0x1e663fc80168f23 0x5a3cdc8d3002d) (w 0x1f5400b479d912e 0x5e40e80168f3f 0xf0200ac0150781 0x2c1e047a1908e)) (q (w 0x4600883c08017 0x1cd21e0c8630f41 0x5e4294473590c6 0x30e0bb80c28a53) (w 0x1ce239bc1690e6d 0x211419d473990c2 0xd2e0bc834a8677 0x1cf239dc8370e75))))) (q (q (q (q (w 0x212c3a7473d90ae 0x1d4e43787528e9f 0x1d6a3abc8730ead 0x213c3b1475b90ce) (w 0x1e1641f87848ec7 0x1e623c8c85b0f21 0x214c3cd47998fde 0x1e7641d879c8f37)) (q (w 0x5a3cfc7cb0f3d 0x2a0c15540179026 0x1e961da897e8f43 0x2b8234bc7ef0d2d) (w 0xbcc41847a78306 0x9bc52647ad85e2 0xa1c0c087b984e2 0x5447447cb8516))) (q (q (w 0x1f564a4800b0022 0x23a23fcc7670a5d 0xa1240ec10701fa 0x1ebc546876915be) (w 0x60c2cc863d0f6a 0x210e37e8298907f 0x13cc00848478f86 0x86c323487b89d2)) (q (w 0x1cea458c5bb112f 0x2dca465c0c901b2 0x2282467c2550b32 0x1a32469c89906d6) (w 0x11bc239844d06da 0x229c2e088a091af 0xbcc17b881691b7 0x22c6458864291bf)))) (q (q (q (w 0x2386279842d0a2d 0x239623083dd1161 0x23b608380fd0f39 0x23c6376876b0a5d) (w 0x60c41f82850bfa 0x1334325497f8b32 0x20fc300897e9507 0x25fe0128290907f)) (q (w 0x18ea570caff04f2 0x1d9c4ba852f0bfa 0x6840d38a4c95ff 0x2e563158666949b) (w 0x1a325cbc5bf0bdd 0x6942a14b9981d2 0x27f25cdc5250b82 0x106c1d749fd89ae))) (q (q (w 0x166c2f64417882e 0x2e7e0d28b64973b 0x2e862df84d30cc5 0x2e8e2c385890bdd) (w 0x2e960b6816b0395 0x18b427d845714ad 0x1bfc3bf85aa94af 0x2e9e13a82988b57)) (q (w 0x140c5ca40e981d2 0x2eae31786469753 0x11ea5d6c09902ad 0x6942a34baf822e) (w 0x33c071833a9763 0x2ed61bc83aa9767 0x27225dbc3e10c8d 0x17042a04bb98992)))))))) (q (q (q (q (q (q (q (w 0xa5a5dec5251777 0x68c14d4bbf8c02 0x2c00887569783 0x1cc05b4bc392a2) (w 0x1a45ad4073810e 0x26404580ae96b7 0x5c42978854978b 0x3b45cc4bc782d6)) (q (w 0x273608a89cc81db 0x14b24c1c9911305 0x23544758b998b32 0x252a5e4c33d0686) (w 0x2f2e2c3858d0c7a 0x27ba5e6c61f1581 0x140423f49ef822a 0x2f46311863e979f))) (q (q (w 0x1ce0398b5b11d1 0x88e11182250ca5 0x161c36d877d0b51 0x1cfe36d873e8b53) (w 0x2d6e1aa86950e35 0x291a584c3271611 0xcac5ca4bd38cde 0x2f5e08b8a2697ab)) (q (w 0x14ba5ecc0e7144d 0x5ac0e64bdb8b16 0xdc2a34bdd82da 0x8941108b6497bf) (w 0xd601a8bde844b 0x25725efc3c506a9 0xc4414b4be18a06 0x2f96292852c97c7)))) (q (q (q (w 0x14ca5f3c0610399 0xab25f4c3cb079e 0x16243284beb822e 0x189c32a4bed8b1a) (w 0x149401a4bef862a 0x2fce03083a497e3 0x1cf25edc58717b5 0x2fd600580150022)) (q (w 0x1560c2805503a1 0x11fa5fbc3110ca9 0x194a5fcc36509a6 0x541a34bfb8c4e) (w 0x1bfc3bf85a697fb 0x173e3c385ce97ff 0x5400580110ec5 0x264432a4787921e))) (q (q (w 0x46423e4c018e0e 0x11442404c0386fa 0x2fbc4f44c0586ca 0x301e317864897df) (w 0x73a4c1c9731305 0x18342304c098ee2 0x30361a983a29817 0x14b2607c1a50399)) (q (w 0xf1431d8a1b9436 0xfcc2a34c118b46 0x304e0d28525173e 0x1f5260ac37708f1) (w 0x2b82215c42b086a 0x10d631a82d985b2 0xacc5428af5032d 0x305e005836295c3))))) (q (q (q (q (w 0x1bfa60cc6fd0ef5 0x1cca60dc4dd09ae 0x1b3226bc4dd09ae 0x545e1468f8d1e) (w 0x140c4774bc392a2 0x6946048546983b 0x19b44e54c1f8a4a 0x5dc0b982909397)) (q (w 0x308e1c3847c9843 0x38c00b4c25822a 0x30a608a8c2781c2 0x2ff61bb837d17f9) (w 0x251400a80110eb5 0x1c1c4b982989857 0x30be310863a985b 0x30c61bb850108f1))) (q (q (w 0xf02613c0cf184d 0xd2c1a3817714d6 0x260e18c898294d7 0x1782619c5930a51) (w 0x2edc4e54c358476 0x26ae17389aa976f 0x14bc5b281c70bdd 0x11641a44c378f1e)) (q (w 0x30ee30f86509873 0x30f62d784c91319 0x30fe12c809d0165 0x31062eb832d0cc9) (w 0x186a621c3271679 0x1a0c30d4c458cf2 0x312604c80ae988f 0x14b2625c4010bc5)))) (q (q (q (w 0xd8a626c34f0b46 0xe41ba4c4f87ba 0xc5c0d4829686eb 0x314e0d5829a98a3) (w 0x31561f783eb0a81 0x23222e8c7830ba1 0x1e0e19f833d073a 0x7e05a801f0165)) (q (w 0x11e262bc3d30fa9 0xbcc31e4c5989f2 0x3176203838c98b7 0x2c1a34c5f8a9e) (w 0x118425e84b10176 0xb7c31a4c61808e 0x1ad407b42df8cba 0x318e07382aa8d6b))) (q (q (w 0x13d4632c4290a3d 0x170430f899a98cf 0x31ae38087ba98d3 0x2b362e0861f1599) (w 0x1eec636c9751581 0x31c633a861a98df 0x28362cc861f1419 0x2702639c36b16c5)) (q (w 0x2b1c28c4c75820a 0x166450d8640958f 0x42c23d4a1b85e6 0x187c4bc87ba98ef) (w 0x42c4ff847c98f3 0x31f6036834898f7 0x11f423d84050719 0x49a640c45918ff)))))) (q (q (q (q (q (w 0x1502641c0650202 0x195a1b4c5c306d2 0x4240934c858b82 0xa429c8196990f) (w 0x257c5d085408053 0x27842a4419786d6 0x3226582895e8a73 0x2b72645c59916a1)) (q (w 0x44c39d4c8d864e 0x2e045534c8f821a 0x2d843234b8184ee 0x17ea5b0c62b0cda) (w 0x70a648c5970826 0x6741554c93808a 0x3ac0778694992b 0x325e39983af11ae))) (q (q (w 0x171c1b383f507f5 0x15021fac99112de 0x326623983fb9362 0x151a5ccc5251731) (w 0x6742398c9b9362 0x327615382a501ce 0x118264fc9df0bd9 0xd742304ca188a2)) (q (w 0x329602e8c729947 0x2b9e4b789f915cd 0x194a653c7230749 0x46457c4ca995de) (w 0x32b6292852e9957 0x32be0b6816f052d 0x23ba658c0f108e1 0xbcc41f4cb38632)))) (q (q (q (w 0x32de0138460996b 0x32ce28d86751965 0x125465b80bd0675 0xc644c24495891e) (w 0x19b44778cb989b6 0xcfc1a08cb101e2 0x23645d888789977 0x1074471855f0aee)) (q (w 0xd0c19e833f073a 0x194a65ec7770e52 0x1eec3d4833914f2 0xbcc38087970e12) (w 0x187c1a1834104da 0x19ec28d4a798632 0x330606b833a997f 0x2a3a661c43f0a2d))) (q (q (w 0x206a662c33d067e 0x110c28e4cc785e2 0x332e2e986629993 0x29ba666c451131d) (w 0xd0413682f30f2e 0x13b456a4a6f8686 0x333e279866895ab 0x334600a800b0675)) (q (w 0x19dc5024cd3885a 0x335e201815699ab 0xcf452e4cd98a3e 0xcfc5d84cdb8686) (w 0x10e46694cdd8686 0x330605e8cc099a7 0x19a266fc4f70cd1 0x1922670c5d50a0a))))) (q (q (q (q (w 0x25bc6584ce3899a 0x339e264864699cb 0x33a605e80df0675 0x4ca421c8430e99) (w 0x183432382d719d2 0xcec33d84bf196e 0x33b60af881a99d7 0x23440b180d90fed)) (q (w 0x2362675c33b19d6 0x2b5c3b74cef8aca 0x33c615f897e95af 0xd0c1a0861d0f2d) (w 0x31063158c4099e7 0x33ae473849519d5 0x147a67ac16311a1 0x2a343b74cf7885e))) (q (q (w 0x11f267dc28919f3 0x234267ec47b080a 0x1b9c1434cff99da 0x19b45ca4d018f2e) (w 0x34160ac881a9a07 0x1822675c0bd19d5 0x1dac2984d07997a 0x337443c4d098dda)) (q (w 0x1fda686c8d91a17 0x33a467f4d0f82c6 0x237442289ae99d3 0x33fe2bb8d0a935f) (w 0x1502685cbc911c5 0x23746694d118b7e 0x199a689ca0519a7 0x146a171c2e305ba)))) (q (q (q (w 0x187c4e74d158982 0x31d62288c749a2f 0x238c24d8cd30a31 0x2254537ca7914de) (w 0x29ba68cc61f057e 0x31ac68b4a6f8c3e 0x134c27b88ef0c3e 0x31ae13683430682)) (q (w 0x1c0419c861d1721 0x33743bd87730e22 0x20fc46a855911b2 0x19d468988e304a2) (w 0xbcc6358d1911de 0xafc43c889504da 0x2e461a183410582 0x33ac67488eb18e2))) (q (q (w 0x31ae457849511ce 0x25ec689caef0a81 0x34661a1833f0b82 0x23bc5378cc11129) (w 0x33ac4758ce918d6 0x2f22537c8af092a 0x330646c8c6b8ab2 0x346e475861f1a32)) (q (w 0x1eec3b3831911ce 0x187c53784d3139e 0x34764578ceb11d6 0x238c2af8cff11b1) (w 0x273c3de87751a3a 0x239c67588eb0c3e 0x29be53784d3115e 0x2e445378c7111dd))))))) (q (q (q (q (q (q (w 0x33ac4758495115e 0x2bb2537c8e719d2 0xd0c19f85c11a26 0x1cac53e4b918c3e) (w 0x232443c8cdd0ef2 0xcf419f85750aee 0x344e33f861a99ff 0x33fc68ec55f11b1)) (q (w 0x1cac53e887899ff 0x346c46c876d0ace 0xcf419f83191a32 0x206a68fc8eb0c3e) (w 0xc643294d218982 0x15043bb87bf1a47 0x23242b288d90b82 0x187c1a1833f1a3e))) (q (q (w 0x126c28c4d1f91d6 0x1ec42f9863b0826 0x2f243b3876b0f16 0x349647588d50b32) (w 0x1fdc67f8d1f11c5 0x22bc4738ceb14de 0x11d6078847499ff 0x1ef437084f1119a)) (q (w 0x23ac1a0833f1a2e 0x349e3b38d1a9a3f 0x11d2694cd170f76 0x233223ac341067e) (w 0x9b43974d2b89e2 0x1cbe30f83430682 0x174c685c5591a15 0x19942df854111b2)))) (q (q (q (w 0x1ddc14c861d0622 0x1d2437e87670e02 0xd0419f874d0e8a 0x27ec66e4d2d8686) (w 0x34b46584d2f9792 0x34b61a0833f01e2 0x1e5c2a0861d166d 0xd0c1a0833f13f2)) (q (w 0x15c41618c70966f 0x13bc59b87651792 0x22541368d2d119a 0x34b645787f70cea) (w 0xcec09984c1196d 0x3062288b670182 0x34b64718d2d11b1 0x33ea698c56b0ab2))) (q (q (w 0x34ce66d8cfb8306 0x21e42b385771a59 0x9b469888d51a66 0x29bc67588af112a) (w 0x239c6748cff11de 0x13bc17180c09a5b 0x298465840c18cea 0x34c61a0833f0ef2)) (q (w 0x238c5e48ce50ec9 0x33961a0833f0abe 0xaf46384d358a56 0x34d446c8cdd10f2) (w 0x30606088cd1a62 0x33740d280611811 0x238c46c88c904a2 0x15ac2ac856f10f2))))) (q (q (q (q (w 0x30446a861b057a 0x33fc47786751a5a 0x33ac6748a6f0fee 0x306457849511ce) (w 0x1f4c24ac4430a3d 0x14f460f857d049e 0x29be46a81c5067e 0x11ea604c45108f1)) (q (w 0x342a674c479008e 0x27e466e88d90abe 0xe8c39287230ece 0x11444f788c900c2) (w 0x304457833d067e 0x11442818ce899d7 0x1d944fc8bbd11de 0x235446c88e31792))) (q (q (w 0x21e42b885670aee 0x33ae060833f19d6 0x30742b58b9111c5 0x3540998ac91866) (w 0x134c249838711b2 0x4242288ce908fa 0x344758ceb0fee 0x14a45644ceb8182)) (q (w 0x354230813306be 0xe1c1c180110992 0x124c006810908fa 0x341a67fc45119d2) (w 0x234413686170c3a 0x38427888950186 0xd042948ac90266 0x124c00688af0686)))) (q (q (q (w 0x11444f788c919d2 0x2342294c8dd0182 0x1de43958a8b09e2 0x15c4471887919ba) (w 0xcfc46c85290ad6 0x27bc4648ce9115e 0x33ac67f87f708a2 0x16ea294c8dd0182)) (q (w 0x51423e4a8b87ba 0x11446748529070e 0x114467445298182 0x2cde59b88ee9593) (w 0x2e464718b9111dd 0x170418c8b830a81 0x19e433688e311de 0x33fe18c8d1899d7))) (q (q (w 0x33ae1a1833f19d5 0x3492683c04508f9 0x187412a8d0b8ab2 0x10bc47186630fa6) (w 0x1314008842d0bb6 0x4cc28d851f098e 0x19d4171800d11ba 0x13dc06086751416)) (q (w 0x1fdc6818ce49417 0x50e08081430ab2 0x3396296896b0bd9 0x23544648599083a) (w 0x23ac2df85590aca 0xd0c19e8d030cd2 0x2892696c55f11c6 0x23243b38251083a)))))) (q (q (q (q (q (w 0x159c2b2852d10f2 0x28962cc8343067a 0x94420e8b690745 0x12c43c88c9009a) (w 0x15442a785670aca 0xcf419f8a470b7e 0x23522a7c55f11c6 0x15464758a250ab2)) (q (w 0x50c69681470a9e 0x22520a1c55f11c6 0x15420a3c879196a 0x50c50588d10cda) (w 0x304457855f11c6 0x282c4688529119a 0x232465e8b248287 0x153e1a0833f0aca))) (q (q (w 0x282c468814309a6 0x50e29488cd115e 0x153a2a8c72f1129 0x25c4658472f89b6) (w 0x21e43fb80610746 0xd0419f82bd057e 0x28bc6924a0b867a 0x21e43b282511322)) (q (w 0xc642ac85671a36 0x19fc47588e30c3e 0x23bc39788d10cf6 0x1e5c3b28c6a8e5f) (w 0xd0c1a088eb0c3e 0x13340994a2f84da 0x123c1f085bb03de 0xa1417386470c8a)))) (q (q (q (w 0x1dbc3b28a8d19e6 0x21e446a818314ba 0xd0c19e85670ab2 0x282c44a8a2f04da) (w 0x238a517c61b0bce 0x15944648a2f0abe 0x22bc0a188ef0e5e 0x14a446680c1001a)) (q (w 0x1cbe3b58bc88287 0x33fa517ca8f11c5 0x23bc47588e30c3e 0x2c9633a867b0cfe) (w 0x2da65928a0b0c35 0x2342635c4f50a2d 0x18743804b6996d2 0x4f465886470e8a))) (q (q (w 0x186c16087f701ca 0xd0c1a0833f0afa 0x9b446c8b250726 0x2d02679c4bf112a) (w 0x4409985b305ae 0x32fc06a84f50926 0x1bf414d80f10fee 0x21e40d28cdd0ef6)) (q (w 0x3446e8cf30ae2 0x22541368b25000e 0x236446884bf16d2 0x34cc2bb8878997f) (w 0x4ca679c89511aa 0x33cc4f282d7027a 0x3425f8cbf0f4a 0x9b44688b250726))))) (q (q (q (q (w 0xb5e46c8b69112a 0x124c1ff84390021 0x55a249c51b0a42 0x104c1ce49e58202) (w 0x32c43a487290a3e 0x13d419e8341067e 0x28416e89e50fee 0x1304008813309ea)) (q (w 0x3446e848f097a 0x2e42247c8d1164a 0x146c24984d309ee 0xb5c475848f11ba) (w 0x233446c88d1164a 0x198c61a866685af 0x1dec37e8a30891f 0x34642a586010927))) (q (q (w 0x6941a1833f0b82 0x238c2a5c8790632 0xb5c46485750af2 0x304294814311b2) (w 0x319c24749e5915e 0x2da627b862b0aea 0x15e44718d2f10f1 0x2da45c8c56f0aea)) (q (w 0x232459289e511de 0x14a406088d105ae 0xb5e0a188d9115e 0x27961a0833f1961) (w 0x1fdc06d8a9f1129 0x1de436b8a6113ca 0x21e40d28cdd0ef6 0x15d42bc88d511c6)))) (q (q (q (w 0x22bc29488cd0ade 0x26ba5b4c14311b2 0x2c405a82e30422 0x23bc3e988e30132) (w 0x107c20e804d09a6 0xe8c4af8a550826 0x1de43958a61073a 0xcf41a0833f19ba)) (q (w 0xb8e160861a8423 0x1d2220fc9e50fee 0x84443c841f197a 0x23340608b691192) (w 0x50c46c88af0a52 0x136c68b421185ae 0x28bc20fc67311de 0x298447587290f82))) (q (q (w 0xcfc6588cbb0e92 0x107a4d7c33d0682 0x23bc4758a550e8e 0xd0419f86730cf2) (w 0x1f4c46788d493cb 0x19b44758c830ae2 0x29544774a2f8582 0x1cac4b78793145e)) (q (w 0x1fdc20e839d0e46 0xcf41a0833f135e 0x23224d7c9e511c6 0xa1a4d7c9af0af2) (w 0x10743c14a2f84da 0x23bc3368b911192 0x1de43958a6114aa 0x21e44f288e319ba))))))))) (q (q (q (q (q (q (q (q (w 0x236416b8211135e 0xcfc29488cd0286 0x30606088af0682 0x4ca0a1c4511771) (w 0x33a2108c62f092e 0x13c44e642d78c1a 0x14a62198518892f 0x239a4d7c4c10a39)) (q (w 0x4466940c18182 0x27962778516939b 0x27325b4c01119a1 0x2da24e6c42d11ba) (w 0x13d428c4b6991ba 0x139c2768b689977 0x13a43188498997b 0x33462758b68997f))) (q (q (w 0x33a41a34cd389ea 0x33fe2288af299e7 0x118468dc60d0c85 0x280a696c3d307ae) (w 0x280e6968b6908a6 0x23aa697c4bd0a31 0x19fc47184d31a52 0x34bc25e85210632)) (q (w 0x19ec15f8c7111de 0x238a694c4bd0a42 0x19fc47788eb14f2 0x1484697c6750cf6) (w 0x34a625e8d29112a 0x9b423a80f11085 0x13dc47783191a56 0x11d626988af0fee)))) (q (q (q (w 0x238a421c4bd0a41 0x347c4774d199a32 0x134c42186750cf6 0x502421cd290fee) (w 0xbd45394d1f811a 0x34ae262851894e7 0x210c69487f71a0a 0x2362421c8af11ce)) (q (w 0x1fda682c55f19ba 0x145c69082bf02b2 0x282e50588cd197a 0x337446c85651192) (w 0x13042904cbd93f2 0x2a341428cc71a43 0x9b452e81830ede 0x156446a8cbd112a))) (q (q (w 0xd0c19e8cdd11b2 0x27e442188e7115e 0x2cde5de8b36997b 0x236446a826d08ea) (w 0xaf42b38571112a 0x186c65e88790582 0x27e447388af067e 0x34a618c8298997b)) (q (w 0x34ce0788d3184da 0x34d644a82bd0a95 0x331a69bca0511dd 0x145c5e48287098e) (w 0x1b9c160857108ea 0x9b44738cbd0eca 0x22bc69b854b115e 0x34dc45788e71a6a))))) (q (q (q (q (w 0x95421085f08a97 0x239c2a5861a998f 0x2254505861a8a97 0x232446a887914ba) (w 0x23642b285590ace 0xcf465e87650a96 0x210c47388af0686 0x29bc03088c88a97)) (q (w 0x21e43fb85750ad6 0x2972505c2bd057e 0x235443c8cdd13f6 0x282c44a856b0aee) (w 0x23641a1833d19a6 0x210c2a588e30abe 0x239c30d88af11ce 0x23ac30f8d188a97))) (q (q (w 0x21e41288d249417 0x1262537c5590ace 0x29bc46c4cbd8962 0x187c18c8cd31416) (w 0x19fc47788eb11c6 0x210c2a586750cf6 0x23ba2a5c8e7115e 0x114c65f8bb30aa2)) (q (w 0xcf419f839f0e56 0x18425880c1115e 0x33a22a8c54b0826 0x25c41cf484388ae) (w 0x154442188cd1962 0xcf41a0833f00c2 0xe7e2a58413115e 0x36c44a8d2f0a35)))) (q (q (q (w 0x154647388af0962 0x1fda537c0c90675 0xe7e464839f0aa2 0xe7c2a8cb9119dd) (w 0xe7e31b88e7115e 0x33740ce855511b1 0x1c8c36b89f9039e 0x94c02f83a10e5a)) (q (w 0xff447188c90fa6 0x2734214842f0802 0xcf419f839f16d2 0xe7e2a58413115e) (w 0x1d9c4fc8cdd1981 0x17c1d087250e46 0x10bc47188c90fa6 0xcfc5b489cd0852))) (q (q (w 0x2e4631b8413067a 0xe7c30586111979 0x239c2a58b910182 0x182c458439f915e) (w 0x67446c85590aaa 0x1b5c4fc81cf19ba 0x17c1d0872d0e46 0x238c46487d304a6)) (q (w 0x10a4217840107fa 0xcf419f8b69139a 0x280a5c8c67b0826 0x22bc25f8b910776) (w 0x23ac33d854b0182 0x33421cfc8e7073e 0xe7e2a5839f07fe 0x239a501c57711c5)))))) (q (q (q (q (q (w 0x12cc4584b918aee 0x123c4778a7911d6 0x182253cc8e30776 0x29e430e862d0e5e) (w 0x225413685670ae2 0x238c1a18341057a 0x22bc47384eb1722 0x239c30d839f10f2)) (q (w 0x1cbe2b388d88c13 0x14544778cb31416 0x1824505c6750cf6 0x239c45784eb1722) (w 0x18261cf88790a96 0xe8439189f9166d 0x22543fb826d00ba 0xcf419f82bd0582))) (q (q (w 0x159c46c857111aa 0x23243e98a0b0c36 0x10a41ff842f11c6 0x22bc3048b69139a) (w 0x21e42a5841311ce 0x1cac3c1439f873e 0x15044e6c7790c13 0xb0423a88949417)) (q (w 0x11d6473861b057a 0x2f2453cc3d51a59 0x27e466e88d90ab2 0xe8439287230ece) (w 0xcfc23a887900be 0x104c47388af067a 0x10e447184331192 0x152c1cf843b0fa6)))) (q (q (q (w 0x152c1cf83d50a36 0x2c9468588d888eb 0x23bc475861f04aa 0x11d433a867b0a26) (w 0x10e421d88e30fa6 0x239c457854b073e 0xe7c66288d0873f 0x159468644758e52)) (q (w 0x1ddc23a88c90af2 0xafc6874475915e 0x152e30d839f11a2 0x1dcc3b38cdb112a) (w 0x21e446c88d519ba 0x22bc2bc85650ade 0x2cde15f861a964b 0x232420e89cd19b9))) (q (q (w 0x22bc1cf88d1164a 0x2974304876c939b 0x273446c855911aa 0xd0c19e854b112a) (w 0x234459288c9083a 0x3074523454b873e 0x2ef42a088ef0b7e 0x1c8c3b389f91792)) (q (w 0xd0c19f87830e4a 0x234459288c9083a 0x23642b888d5073e 0x18262a588790ace) (w 0x27e45e4862b032d 0x23bc39287230ece 0x18244668a550f06 0x21e42b3857111b2))))) (q (q (q (q (w 0x2c94464841d0a96 0xd0419f84750e92 0x65e1cf88d10686 0x236223ac2510be1) (w 0x136c341854f19d6 0x179c1cf88d10c9a 0xa122a5c8af032e 0x25c43c1454f85e6)) (q (w 0x232420e895f0c13 0x1544457476d8682 0x152c47781970cda 0x2736188815292e3) (w 0x2f242b885591a19 0x1c94391876713f2 0x232420e8b258f06 0x19b44b8839f11a2))) (q (q (w 0x22bc0cb854b11de 0x25c61cf8cf48a97 0x154445786371649 0x2322592c637115e) (w 0x18dc592841d0aa2 0x15461cf88d1115e 0x33aa4dfc459137d 0x114423c8b2589a6)) (q (w 0x23ac0cb856511b2 0x152c46688af0aa2 0x12dc59284989767 0x2ecc1bb8b690c5a) (w 0x159446c814308a2 0x23ac2a588cd0182 0x30645781970aa2 0xd0c19f85c11415)))) (q (q (q (w 0x232420e872f0a97 0x23ac33688ef0182 0xe7c46881970aa2 0x282e069881a8e5f) (w 0x22540b1815f0fee 0xcf4397887914ba 0x1d9c2ac88d50686 0x152c46c87830e4a)) (q (w 0xe7c46888c9083a 0x23ac33688ef0182 0x29ba060c1970aa2 0x2cdc44a419781b2) (w 0x34143b9876714ba 0x15dc43c8343115e 0x304471856b11aa 0x4145134551867a))) (q (q (w 0x107c26988cd0e5f 0x19cc47588ef1a2e 0x1ddc3df85510cf2 0x22bc2bb88791a0a) (w 0x304471839f11a2 0xe7e0d2869a8183 0x107e21e808d016d 0x30606089710fed)) (q (w 0x239a2a8c66f1881 0xe3423c40c18182 0x25c61ae8ca0915f 0x11ea537c3110559) (w 0x42c5134b2588ae 0x2ece13e82a896d3 0x30460ec2b911cd 0x32ce03681269883))))))) (q (q (q (q (q (q (w 0x234447784db0ed9 0x27fa65ecb930cda 0x32fe0608107162a 0xe8455cc72b1571) (w 0x13403287d30842 0x232419e833f024e 0xe8624d80c1020e 0x41c655803f024d)) (q (w 0x23ac17e83a08fa7 0x11843e988cd197a 0xcec44a881b197e 0x32406c80db01aa) (w 0x238c46c80c10c36 0x239c2b585590ade 0x32f619582ac8743 0xe8265fc3110671))) (q (q (w 0x190a1d0c0c1183a 0x330631585ad0cde 0xa92662c66d0c35 0x286a668c0c10656) (w 0x9dc23088950936 0x151c0ce8cd10c2a 0x28943b288d913f2 0xcfc66288eb1792)) (q (w 0x30446a8343067a 0x36c66d88949437 0x1dcc2bc876710f2 0x235419f8bbd0eda) (w 0xe8450d88ef09b6 0x1074304846c8edb 0x1db446c85651192 0xcfc50d88ef09b6)))) (q (q (q (w 0x182647383a10682 0x32723b6c6730c35 0x187c188870104d6 0x186c33c88eb12ce) (w 0x29543a28a610f82 0xcfc3b688ef09b6 0x347406083430682 0x307430488e311ce)) (q (w 0x1f4c0cb46098182 0x18244668c410182 0xbdc50588948c13 0x1dac3d88ac105e6) (w 0x23bc471861f1792 0x235430d8c710cfe 0x23445c988eb0742 0xe8606082b90c12))) (q (q (w 0x336c5e48a0310f1 0x12fc230460991aa 0xe861d088e68fa7 0x233601e803f18f5) (w 0x1c9447383111a4d 0x13401e83a30556 0x49c060833d067e 0xd740cb88c90c6e)) (q (w 0x280e0608c1d0742 0xf446f8cbf0555 0x49c06d819701aa 0x1e0c39687110182) (w 0x234443c841d04a2 0x280c4778c710ae2 0x239c1d0835d1192 0x65a1d0c0c1183a))))) (q (q (q (q (w 0x6742a388d9037e 0x1e0e0608343067e 0x1e5c30f832b11dd 0x1e0c15582a904d6) (w 0xd045e4876513f2 0xe8431b80c10686 0xac415a81468f07 0x3041d088d50f06)) (q (w 0xac6546828a828f 0x239c30483a18ede 0x182629586370306 0x238c3048b9110f1) (w 0x36c44a4609828e 0xbdc4e246098c12 0x239a304c60905e6 0x238c30488d50ad6))) (q (q (w 0x3546764147828e 0x30415c8b9311a2 0x51e473814711d6 0x3040a38107032d) (w 0x65e03f8126828f 0x18261a1833f1775 0x6523c1c6cb0361 0xe1c61c4a03842a)) (q (w 0x29221c3c47f08f6 0xc6430f8a2b0a1a 0xf3c24283ae9417 0x18ec1e5839c9437) (w 0x301a512c59f0832 0x1e625c8c1fd060a 0x201c0058011002a 0x2f2616e81329777)))) (q (q (q (w 0x301e306867115f5 0x307621484330021 0xa62620c3231559 0x25bc4b980f11312) (w 0x86c16981fc98f7 0x30aa10dc6470c86 0xaaa615c9450016 0x1ee41434c9d8206)) (q (w 0x316622b8c588f73 0x2e5465fcbc902a1 0x2882668c3bb0a0a 0x11fa510c61f05fa) (w 0x12f44e44cd38216 0x3d45e0818a9393 0x1b7c36e86910d8e 0x2f0610386408317))) (q (q (w 0x8f611e840f0bc1 0x27ac17d8bc10509 0x1bcc5d24bc192ea 0x219443882511462) (w 0xc6426d8a0e8de7 0x33ae0b1885099bb 0x16fc42685030cd1 0x2d94438831101e2)) (q (w 0x27e45188caf0536 0x9445d286cd12e6 0x15d42b2886510b2 0x2e92676c16f02da) (w 0xdac12885470ee2 0x15642b5885910ca 0x153a677c17102da 0x30e22a7c16b02de)))))) (q (q (q (q (q (w 0x4144c78c831676 0x25cc38383389873 0x5bc0b68a310632 0x2ddc4d8847299eb) (w 0x9445d24d0586d6 0x2162686c6d71a17 0x37439b4d0f8b82 0x2ec0ac88110226)) (q (w 0x3476159861a9a33 0x5a418381591021 0x3464159896510be 0x1cdc10a89c69a4b) (w 0xc8406581fd13b2 0x5640b088110f92 0xa44154885f02d2 0x259413b8d2515ea))) (q (q (w 0x5a668c8aa70566 0x5b44e3c36b0a8d 0x2a845e349d982e2 0x21541288599174a) (w 0x2a862b38559106a 0x5a457ac0db0fd9 0x34662af8c4682d3 0x2f9a692c10b08f9)) (q (w 0x21a25f3c16b02da 0xc9c155416982d2 0x110c05a4d278366 0x270e4e1846e9a5b) (w 0x34be424857510c9 0x5b42a189d90b82 0x12fc3214d3582e2 0x34e65c988689a6f)))) (q (q (q (w 0x5b433e86710de5 0x13dc4fa4d3b82de 0x1b344b98a3110e2 0x1cda69ec16f02da) (w 0x12340058011002a 0x147c290840d07c6 0x1f242218d2d016e 0x21940268241049e)) (q (w 0x34f46858bdd174a 0xaec41a8d3b10be 0xaee0b4883d1a72 0x21521f1c67b10d1) (w 0x21a41f1856f19da 0x5a441e82bb0fda 0x340c1888cae87c7 0x5bc518887109ee))) (q (q (w 0x734366897310d2 0x5b41f1884900c2 0x20f415d87ed02d6 0x3c414d42bb82d2) (w 0x20d415e8b9287c7 0x212215dc8690576 0x157c2ba885913b2 0x33b659b87ec8f93)) (q (w 0x186c15f81630fd9 0x2ea269cc2bb10a2 0x2ab269dccaf0622 0x34ec4264d3d8ba6) (w 0x28c414d887101e2 0x21a269dc16f02da 0x19b44344d399a72 0x342c41a4d3f9a72))))) (q (q (q (q (w 0x21a433c88649a83 0x1be43bb85430b82 0x5c40b7816d1462 0xc6437c8cae9a87) (w 0x9442b388349a8b 0x1594424841d0be2 0xaec4288d450f1e 0x20f469c867910ca)) (q (w 0x1c1417f4d4582d2 0x1f0c4fe815f0dfe 0x5b45188cf50dfa 0x21040f381e302de) (w 0x214431b828110ba 0x5a441e83190576 0x171c5e385eb0b36 0x215469c867910ca))) (q (q (w 0x32ba0f1cd450ab2 0xc640f1876f0dfa 0x21644348169107a 0x20f469f88711a86) (w 0x1bca0f1cd3902d2 0x5bc0b6866d0cf2 0xaee5c1854283cf 0xbfe2af8aa110c9)) (q (w 0x2d4a379c1e310da 0x151c073887106ca 0x25cc4fc829b1462 0x1c160b8816f02da) (w 0x2e9403082511a5d 0x1c1436681cd1083 0x5ac0b686f310b2 0xaf441a8169107a)))) (q (q (q (w 0x194a379c2bf0fda 0x28c4382c3190dee 0x20f40b7816d0c3e 0x21760f1886d02d2) (w 0xafc3f686f319d5 0x58c66687ec8de7 0x19ac30684809543 0x31c4550885096a7)) (q (w 0x58c57a4aa18de6 0xbfc687886495eb 0x2bd4428861b0cfe 0x21b4550887110ba) (w 0x2bb2379c6f303c6 0x28c4438485d89a6 0x20f40b7816d18e2 0x31c44384aa182d2))) (q (q (w 0x1ddc17f88591a6a 0x78c4368aa10df2 0x2f7217fc6f3109a 0xa6c37c86891082) (w 0xafc41a87ed01e2 0x5bc0b682ff057a 0x1bcc4268169107a 0x14bc686876e85ff)) (q (w 0x219442a88418b32 0x15e42ba856f106a 0x78c436817102d6 0x1fe63fc86ce9543) (w 0x21b40b8816b1081 0x3c4676484183c6 0x1bf4438829b0ce6 0x27641b5877b0d36)))))))) (q (q (q (q (q (q (q (w 0x2104432855f10b2 0x5bc0b68cef10aa 0x2a844248169107a 0x1bcc42682ff10a2) (w 0x166458b89d882d3 0x159c432885510b2 0x5a441a85770ae2 0x5c40b58aa11092)) (q (w 0x1bcc42681e310da 0x5bc0b683e282d3 0x187c26d865083c7 0xf8e2d3863c85ff) (w 0x20420b4c16910d1 0x27ac2a7469b82b6 0x2192379c1691072 0x15dc42a8bc70b32))) (q (q (w 0x153c41c48418ae2 0x342c432454f82d2 0x20d454f88549543 0x5b42bc856f15eb) (w 0x2bd258bc1691072 0x276442c85590ace 0x20e40b68b171092 0x1bcc3b986cf02d2)) (q (w 0x1f2443249d990d2 0x1bcc3b989d90f93 0x2a3414249d990d2 0x27ce17389f295eb) (w 0x2e4a58bccef1091 0x13344084b838572 0xdac5384bc78c8e 0xbc45e34a7189b6)))) (q (q (q (w 0x1bd44f5828505ce 0xa24546877a978f 0x159c42c8d3517bb 0x5a441c816b02de) (w 0x33b64de86ce99d7 0x33ac41a8251174a 0x3314622887110ca 0x20e40b5816f0572)) (q (w 0x33ae4ec886d02d2 0x2a7a58bc56f162d 0x5bc0b6886519da 0x5a441c885502d6) (w 0x2f9c3b88b7699df 0x15d42af884910b2 0x5b458b885519de 0xa225f3cceb0fda))) (q (q (w 0x2f745bb4ceb951a 0x159c424885510b2 0x5bc0b685790ae2 0x2f760b4883902d6) (w 0x2f9e5ee8be71069 0x32bc5d283310509 0x5bc37e86d7151a 0x20f40b4883902d6)) (q (w 0x32be5ee883517ce 0x19141738a370f91 0x79c0b7816d0c1a 0x2f9c41e8bdd106a) (w 0x165c3bd89d910da 0x5c4657876f0a5e 0x1f260b4883902d6 0x20e45348cd110e1))))) (q (q (q (q (w 0xa6c07381e702d2 0x25cc050816f02da 0xa2439b86e70022 0x36406484c9096e) (w 0xd343e480d508c2 0x5bc657876f0a62 0x20d40b8816b10be 0x21b45f3883d17ba)) (q (w 0x79e0b4883913b2 0x1fb40f189bd0de9 0x20e40b5816f03ce 0x78e5f3883d02d2) (w 0x20d40f18b1710a9 0xffc29041e397ba 0x1cde312870083cf 0xb923e4c3c70959))) (q (q (w 0x78c434427b84f6 0x14c41cb854683c7 0x27e4344876b039a 0x5ac0b686e70dda) (w 0x212442c828902e2 0x15ac2ba855f10aa 0x5a441c816b02de 0xb942bb883485cb)) (q (w 0x5ac0b7828885cb 0x2a82424c1691072 0x2124376868905ca 0x153c67c88409093) (w 0x26f6336886d10bf 0x21b469d862b178d 0x186c15b883d10be 0x20d40b5816f137a)))) (q (q (q (w 0x20f60b488391092 0x1f4c266869b10a1 0x14c4436834d08c2 0x150c3b987671082) (w 0x216441e88710b82 0x20d42b8856710aa 0x5c40b5816d1092 0x213422882e510ca)) (q (w 0x2bd43bd41e383c6 0x21c42e082f10a86 0xb8c2b3866d10b2 0x5c40b5816f02da) (w 0xb9443281691072 0x78c3f680d51022 0x1a24376828a82db 0x9441788ba502df))) (q (q (w 0x354408816d106a 0x21940b4883902d6 0x5a60f187ed05ca 0x5ae0b4854f10d9) (w 0x1bb43b588411a81 0x219437986cf02d6 0x5a60b4886d05ca 0x7320b5c0ff137d)) (q (w 0x16c4325416d809a 0x78e5778aec82e3 0x1fda0b4c16910d1 0xacc5c04147828e) (w 0x153e3378d3c85cb 0x286a34dc67711c1 0x12dc3d246f38b0e 0x1fb60068c808f4b)))))) (q (q (q (q (q (w 0x30a23fbc62b176d 0x161c2d548118176 0x20d61e38c108b57 0xfd241cc2b316c1) (w 0x7ac13443f589c2 0x19b43fb426784ce 0xfd620a83f484d3 0x1f6446807d0fc9)) (q (w 0x1fea3fbc52514b9 0x16ea02dc05b1496 0x9b4675483d87ca 0x8ac34781ca9083) (w 0x8965cf81a5044a 0x1a3e0c1826d19d9 0x6c1cb83cd06a9 0x21043b785310a5e))) (q (q (w 0x1b7c38c868f039a 0x89429281a50a8e 0x2e7c2c4818304da 0x113c381422582d2) (w 0x1c5c1aa444f8c52 0x1a3e1e686298e66 0x894347844f16b5 0x14bc1cb83cd0406)) (q (w 0x304420876f0a62 0x2e7c2c48c130526 0x151c0e680310396 0xc60b48525034a) (w 0xe5e0d3804f0399 0x3322227c671148d 0xf74325468f8cee 0x210622085208e07)))) (q (q (q (w 0x212622680eb08e1 0x904648484d86d6 0x1dac0e883a50a5e 0xa22428c6890e52) (w 0xb3c14b48559a12 0x2a442a142cd859a 0x217e1b5854090b3 0x3c409048658a4a)) (q (w 0x21b64968bf490d3 0x11ba438c02f0359 0x3fc3ab48e181d6 0x1d6427249bd8212) (w 0xdac23844e58dc6 0xd3c2cd852c8eb3 0x306414d49bf8c06 0x9d414d49d996ee))) (q (q (w 0x13f43ea4a1b81e6 0x294c5604a4b8a0a 0x40407d879a9523 0x2c5e2cc8c689543) (w 0x282a11fc5bf047d 0x146a505c26d05e6 0x19b452341e783ce 0x2d86263864896b7)) (q (w 0x2e0611082290be1 0x16aa5d2c7670f4d 0x2ede2f685f10406 0xc641368c2d0671) (w 0x114024847e978f 0xec01f847e97bb 0xdee1bd8af697cf 0x2fd631284df0ca1))))) (q (q (q (q (w 0x5a426f84e113d1 0x1ed438883389823 0x10ec217800a9827 0x30b63388bd49853) (w 0x2c4253fc16914fd 0x5a45814b1182d2 0x1f2e0b487ca9607 0x1a1a526c1691499)) (q (w 0x5a4002468782d2 0x1a560b48694800b 0x1a42346c1690d19 0x5a436f469182d2) (w 0xfe60b483f88dbf 0x1aba36ec1690db9 0x5a40f446af82d2 0x235e0b488d683d3))) (q (q (w 0x27a25f7c16917dd 0x5a407649e982d2 0x32060b48c9681db 0x62a3dcc1690f71) (w 0xd3c296416982d2 0x1b943aa418b93d2 0x151a3e4c7c90eab 0x60c43f436f86de)) (q (w 0x1e40ef4c919212 0x14942e082ba992f 0x332603c8126995f 0x334636e86cb0359) (w 0x17c2675c41d1411 0x443cd4ced883a 0x33be48f80150016 0x150a67ac695075d)))) (q (q (q (w 0x44423d4cf98c0a 0xf6c3814d0988b2 0x342e0c182888e07 0x1fea686c60f0c85) (w 0x12a23d1c8090f46 0x2752254c6db0ea2 0x7d41864751800a 0xabc54249d583d6)) (q (w 0x136426a87329a1f 0xa9c0d98a669a5f 0x14620d9c2b70556 0x1ef21f0c3e107ae) (w 0x67459a4a678da2 0x9b407882989a6b 0x163c2ca86449a73 0x2fcc69a8ae29a77))) (q (q (w 0x74269ac5930b22 0x34ec4a64d3d8306 0x34fe05d81269a77 0x350607e81070e69) (w 0x33d26a1c1a514b1 0x25ea6a2c0f301ea 0x17045064d478c3e 0x2b8c2b788fc9a93)) (q (w 0x2bf60bd8afc9a97 0x11746a0827f0c2d 0x34fc09380db01b2 0x14ec4a48d4b100e) (w 0x72c0e7817b009a 0x164c2c781fb0b2a 0x114445741fb9112 0x30142a44d419592))))))) (q (q (q (q (q (q (w 0x35362d089e8980b 0x17042a487711a95 0x353e302885e9a97 0x34de2ca858f1a6d) (w 0x8923b0c7610f25 0x350c142831d0412 0x27e44b989eb04da 0x1b3c3b3852f0d9a)) (q (w 0xa9a6a8c5250306 0xaaa649c2a51926 0x14ba6a9c8bf022e 0x35440e54ad795ae) (w 0x35561b5839c9aa3 0x1e3436b8a451a69 0xa9269ac5f30f2a 0x7440ce8183150e))) (q (q (w 0x28d41424a87839e 0x60c1368a3583a2 0x2534671882a9aaf 0x35662cc85ee99c7) (w 0x2c526adc44d0e01 0x130428c4b15808a 0x9c05e83469abb 0x136c65c8472817b)) (q (w 0x125627884949abf 0x34ee17382f31a75 0x136c403872f121d 0x2522397c4d302c6) (w 0x7dc0f882630abe 0xbcc1788ce29ac3 0x338e173858f0b2a 0x35866b085671291)))) (q (q (q (w 0x32da6b1c4510fa5 0x11ea6b2c4bf08a2 0xc6c4bd4d6793fe 0x35ae67183389ad3) (w 0x82610282090a5d 0x257a6b6c163100d 0x35be4b7899112d2 0xc3a6b8c9bb0671)) (q (w 0x35426b9c29101a6 0x29326a8c1a50306 0x24b26bac26f04e2 0x32226bbc2850306) (w 0x140c4874c8986d6 0x3d459f4d799912 0x6946bc4b3f86e6 0x358449c84d3117e))) (q (q (w 0x19926bcc9f912de 0x35ee2c885950656 0x60c30d82bf1149 0x35e40d286cd0396) (w 0x24e41208d7b117e 0x98c2b5892d1ac2 0x198c0fb81f1038a 0x58c40385910b2a)) (q (w 0x2c844a44d799292 0x71413185e71af2 0x1cd26bcc1f703e2 0x201c4158abf018a) (w 0xe24025816302be 0x201c61c814b029a 0x76c6b0886302c6 0x1654331866503b2))))) (q (q (q (q (w 0x7c40fb82650b22 0x14241db8577088a 0x35e444489490af2 0x34439a414b877a) (w 0x201c4158d3f1906 0x7640a6c16302be 0x7dc132826303b6 0x52e0a585f703e2)) (q (w 0x25220edc6c70db9 0x9960a5891f0cea 0x337a1dbc32b15f5 0x13dc33146c78622) (w 0x52c48f826510c7 0x32020a5c5910b2a 0x112c1a9834f0b96 0x27e4236853110ca))) (q (q (w 0x1b3c36687490ece 0x1840c181d110a2 0xae41598807114a 0x90446e85850b22) (w 0x17dc444814b12a2 0xdac2b5892d0a4a 0x7c413185e71642 0x9966b0893903ee)) (q (w 0x229403082bf100d 0x24e41208d51183e 0x2c8c13248519ac2 0x52c4a88851117e) (w 0x24b42fc85f71112 0x179c590836b0ad6 0x24e40fb81f104c6 0x98c2fb861b1ac2)))) (q (q (q (w 0x1f0a2fcc1f703e2 0x29544b48ce315ea 0x1c446b5485189b6 0x22940c188510e9a) (w 0xaa4188826b04ee 0xe7c45f82410556 0x24e40a5895106d6 0x40c6b648519ac2)) (q (w 0xdac1cf88bf10a2 0x358449c814b12a2 0x17e448f856b125a 0x7c413185e71642) (w 0x22fc132888903ee 0x17e448f84db073e 0x25446b0893906d6 0x179c59088890296))) (q (q (w 0x9960fb81f104c6 0x17dc30d82b91ad9 0x17e60fb81f104c6 0x58c4528b37100d) (w 0x9042fc88bf1aa2 0x17dc4448d611272 0x7c4131856b125a 0x17e60a5895103ee)) (q (w 0x17e448f849504c1 0x7dc0f882630bee 0x33aa132c265121e 0x25345c9891f0e5e) (w 0x24b40ec82411a92 0x17042bc88fd0ae2 0x25441328577128a 0x12566b089390296)))))) (q (q (q (q (q (w 0x17e618883191aa5 0x7640a58951092a 0x19ec69b449584ca 0x247c2cc894d0e5f) (w 0x27e43c48ced0bde 0x15e447e824110be 0x17042b8892d0a4a 0x25441328577128a)) (q (w 0x52e6b089390296 0x52e0a58495121d 0x2522132c06103a1 0xc44631414b8296) (w 0xf40e981c2892b 0x7040248caa83a7 0x12468348518386 0x25bc4fc8c88957f))) (q (q (w 0x307e024838c9647 0x52a61cc5c513d1 0x17dc13141d583aa 0x318e0fb81d503e2) (w 0x201c671c2b90c35 0x2ddc3bd86d715c6 0x2c844968851121e 0x24e41208c630ad6)) (q (w 0x98c2f38889033a 0x7dc0ea81c103e2 0x52e4a48d610296 0x706532877116c9) (w 0x7562c8859510c5 0x32e44c488470cad 0x214626d80f10632 0x2a34431c2f3145d)))) (q (q (q (w 0xc646a387c31643 0x341e4b7875898c7 0x357c4c4853f1491 0xc6442884db1972) (w 0x1274581453f81e2 0x32dc1b1846090a3 0x32b40e385429a6f 0x35026a9c7670eea)) (q (w 0x1da461b4d5f89a6 0x1ea43d787b113f2 0x180c42f4c378a4a 0x1b843ba8d6192be) (w 0xbfe26d82ff0f7a 0x2b042f7833112f5 0x1ddc4ba87890f7e 0x17042cc877313f2))) (q (q (w 0x278442f4d6b8c3e 0x1f8403c814c9af3 0x2a741ce414d82ca 0x5344034a9d8a5a) (w 0x18844f4414d82c6 0x35f606a84d09af7 0x53448f4d7f88c2 0x222430d8675029b)) (q (w 0x186c33d814c9b03 0xe542f6414d9112 0x1efc3b3878f0a5a 0x6742fc8d470f76) (w 0x2ef44328b65121e 0x5344a685991ad6 0x14946c089510b82 0x24e449688fd128a))))) (q (q (q (q (w 0x159c2b885790aee 0x2b84452414d9112 0x7140f882e705e6 0x35441541f1829a) (w 0x17e60b1880702be 0x251430d867f123e 0x32761888c9c95c3 0x14ac2be85991a69)) (q (w 0x34d647e85e7038a 0x36062ce859b13d1 0x360e2fc8c71123d 0x211a0eac67503a9) (w 0x3c468b89851312 0xc4454348478632 0x1ed438886d70672 0x2b8412881f11582))) (q (q (w 0x2b1a0f8c92d029a 0x1eec487897509e2 0x7c445f8d17108e 0x23f469a80610826) (w 0x94456689390aca 0x2b844968599029a 0x25445c9894d0c3e 0x7c62fc891f03aa)) (q (w 0x261669a84131ab9 0x170424d8c370c75 0x159422089390a32 0x187c0f884d3130a) (w 0x9445c9894d0b32 0x564415814d15c2 0x7544a881610fc2 0x7c649685f9123e)))) (q (q (q (w 0x243c27881171acd 0x14ec1a683a306d6 0x6740d2817b117e 0x1b5c5228ae303a2) (w 0x164c2c787c30f7a 0x2894608459380c2 0x2b9c3d4872314e6 0x352c0ce82ab01ce)) (q (w 0x94446e858506d6 0x24e42e0856f11fa 0x7544a8861f15c2 0x7c42ac85f9123e) (w 0x2ebc4874985829a 0x22fc6498615130a 0xc6418a831b09a6 0x164c4bd8aed0622))) (q (w 0x7dc5c9894d0c3e 0x5345708251038a 0x17e448f81d512a2 0x15bc47e85591272) (w 0x1f183e2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,936845489248256133),(20,108313439436965),(24,59488956659663841706005026728650768388),(26,1612345298024325127),(42,10920927381589449711621),(45,900803498021822473),(57,74961075566961964667256977),(62,1117003217700716560),(81,113260906021007),(92,15827675737901775372307),(94,896324638614970502),(96,1491011),(97,100067639189659),(116,1396149973036507155),(118,14647012062339038109700),(161,139102650998985),(163,548888),(165,1925297),(166,136904969748520),(180,28317776298909169624835092882556359134184931999748),(181,1040449724912705683),(182,1333140808999944228),(183,163281503690788),(184,9445872508950931800237),(197,3969679664935280474793129573946818688950059052),(198,10773348927599370608644),(202,810742502202318980),(203,905324691513876630),(204,1026919682362613892),(205,1026919682631049348),(214,10846928735012546469894),(215,10847144907794660253702),(216,10847144912193109417990),(217,616564868735153834017265303702),(224,33249260523574189116170278),(225,1035923583082487942),(233,1035925232752582793),(234,140204444573921),(237,1319612968828518444),(241,13245334269153927553118),(243,140752589652175),(244,1769972931565568044),(248,136904969748505),(253,89469181652622683429797926),(260,1603336999258267693),(261,130870204740245898366582796),(264,1139548704904274066),(269,633901773896631326170330546338),(273,1720444884831576111),(274,886396201694690895436865437737),(278,128452426897000134244352014),(286,131957436235919),(287,7010555477762455486575),(290,38387896287284599256899625),(306,10920801280799883427865),(307,131953274978448),(308,1148557009912176828),(317,9224227824150620070045),(319,837769598330101906),(344,238048294379556),(349,38387453520385336395939878),(358,1396149423549374502),(360,130870721258093759498174490),(363,138003609215111),(364,9261292448533922095272),(367,1157563659545428159),(368,140200014946457),(369,140754199847065),(370,1121500773102297223),(383,38388006954235494054682697),(385,9335106447525834768546),(386,9335106447525364908189),(387,8633927506343123763357),(388,37783433354953239219109968),(401,9408893424920318804130),(407,9371945888628964769934),(413,80273342496835),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(426,1459208065542299652),(427,1459221259950268420),(433,1026932878649892996),(436,13208377720165357969481),(439,13208332681418627137543),(442,12027664488512367419431),(445,1040455223679312073),(451,8523395679379461947524),(452,1035945575865450695),(453,963883583378350214),(454,1035941177416278150),(455,1035945575462789254),(456,1035945575865442438),(459,10920936384940078211079),(460,111225344864142638381924361),(463,38387195238940657773371433),(464,196266852524068),(471,15053020595190753755202),(473,923326993851793540),(475,1153061709118447799),(476,932334193106534532),(479,986377388634980484),(480,119860593524899),(488,129661279064764051601522700),(496,130307229204685),(497,7708216907519667890909367838933036),(506,15237582624165011775561),(508,1842030525603495980),(509,1544795152240623686),(523,123314603042287727034376258),(527,8892253978219175354504),(533,1117025213370474697),(538,628949711544901366863113920680),(551,1148557009174143198),(570,1657386792661942313),(581,124826092304153396034289690),(583,77380661420845722727334094),(585,1616862088905768998),(586,828762947890700311),(587,123709488177287),(596,262472305979671133941301526556),(619,119688342092277903713206338),(626,311992929976338370547801489474),(660,1013431976714674377),(668,1661888742552027174),(671,38387896242242555199545369),(677,7379269648765816537155),(679,1148557009375518910),(680,140204713058479),(723,13429734148748914294828),(724,307042983687519092713074475052),(725,307042076661112988414421516332),(733,1080994217999302828),(734,1135039063399170220),(743,15053047628335000698926),(744,14462814868921438027822),(752,1080995317645164718),(753,1144046262788145326),(754,1144045712428351662),(764,1925217),(772,1612358493171146819),(788,262470492037476336092465086468),(793,77380661348778229326250146),(794,1144052860663316666),(812,945894393560854486646461612094),(835,1751936540138848260),(836,3481897),(837,15237379927543069720595),(838,1787965337157812228),(839,9408924968812025708689),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,684620819028484120),(844,1878069770264739893),(845,1148550411231920335),(846,31133308234815862091358230),(847,14094467165),(848,1445717610041311280),(849,1860056471401062438),(854,3514641),(855,1751958533056086060),(856,124826092160020613624643610),(858,14757638466543202484230),(859,139648245415988),(862,3514649),(863,3547417),(864,3318043),(867,1153061708313141311),(869,3252519),(872,3449129),(873,4612194980714175078438),(875,3547433),(876,126941712344346214680379418),(877,14352044320389790793794),(878,1783483730447679532),(879,1819512527466643500),(880,3449175),(881,14499618272979467206722),(882,14794766178158820032578),(884,8892267487367984693388),(885,3449141),(888,1715930838434488356),(889,15053034108739421585474),(891,3137847),(894,3547447),(895,14942340130748496445506),(896,1878068121400131634),(897,1153060606586691772),(898,1400689311288770615),(904,3547457),(905,3219805),(907,3252549),(908,3318085),(911,3252551),(912,3318087),(915,3023177),(916,3481929),(917,3514697),(919,139104932946145),(920,3318109),(921,14610298737421724516418),(922,129202415255684),(923,15385156568508619440178),(924,80273342496875),(925,756685010740740136),(926,1026900988382969956),(927,12433582936723997425730),(929,1544788004811014224),(931,3137879),(933,1544804499565822014),(935,900800198816596040),(936,19949268380100378662846468),(937,1134987379439861884),(938,12876304794493026664514),(939,1143994578694602878),(940,12618036865013211799574),(941,1080944183911415920),(944,1661881595122647120),(945,963850593599782998),(947,3416421),(948,3449189),(949,3481957),(950,140204444623032),(952,2941225),(954,3449191),(955,3481959),(961,14647174191377277050886),(962,819735405523927094),(963,981902380337037398),(967,3481969),(968,1035908187637710950),(971,1860053722890649650),(972,684627416702812184),(973,1008886589873487968),(974,810728206269186100),(975,657604719426961424),(976,70730683699002957085638806),(977,8855337958878606925848),(978,1153060609002791112),(979,13135468948546837192745),(981,89464237222577360865640473),(982,138548934582325),(987,3137845),(988,6247244621162532862840330510188548),(996,2515281262251981717995589676318748),(997,6247244621162532862840330510475270),(1001,139103322128580),(1002,136354073264332),(1014,1035946125218201747),(1019,13134545706772720951337),(1020,1337628469735735332),(1032,118209647927324),(1038,1116993323170717828),(1050,4612235513113841639501),(1052,631425893781167077472576381090),(1054,1080994217999040653),(1055,4612194980714644938793),(1056,1153045214430568593),(1057,122060489285767),(1059,4686035996358532849689),(1060,1540278906014343187),(1062,12618036865012607426579),(1064,21104030009139818081447655068085469228),(1066,3726683693039764258852),(1068,108210298332287599078989862),(1070,14094316844858177626215),(1071,13208364209366475923529),(1073,169333179736117),(1074,13208364209366677250121),(1076,1261055728110739464),(1078,1026940575633997924),(1080,10846928735012546469897),(1085,9408893443614701092999),(1099,9445872513899875238061),(1111,69521425950599287018160262),(1112,77380587633869427754893516),(1125,92369245487144),(1126,7932928714642126086279),(1127,13577366650332836864017),(1129,8486403092793753395252),(1131,983027757818548728225922727940),(1133,8855473082259450224692),(1135,98966516506685),(1136,12617996332616565071891),(1138,633901773896658357116427010258),(1140,136349240836228),(1142,6752319063033396625460),(1144,1391671665264181284),(1199,12618036868861838114889),(1200,12618036870511105556559),(1201,9335178537559155777589),(1202,828762948898250902),(1203,1720444885033271358),(1204,1720444882952806462),(1205,3023205),(1206,1148536116574019782),(1207,3383639),(1208,125908847091913),(1209,3383607),(1210,3416445),(1211,1589839396126556220),(1212,1878069772278267964),(1213,14093884496544566927422),(1214,1153061708313116883),(1215,846777897163571333),(1216,1396183508611162134),(1217,1860056471401062422),(1219,1013432525396541492),(1220,1540282755446104086),(1221,1396149973036736534),(1222,1153061709319864540),(1223,140202162667673),(1224,3383679),(1225,3137917),(1226,84122774044758),(1227,1013428127551529110),(1228,3121521),(1229,37783433377478385121067088),(1230,981885336094474395),(1231,1148557009912430812),(1232,8707854093673433104436),(1233,1612349146651205702),(1234,3121473),(1235,12950091770787864870978),(1236,1153061709319733436),(1237,1153060609605869629),(1238,101715093651496),(1239,1153045214564843677),(1240,2941271),(1241,2548021),(1242,1148519072331514006),(1243,1148519072331612310),(1244,110511119958040),(1245,2629941),(1246,9371914347487110922366),(1247,13134590742770001485897),(1248,123709488251030),(1249,115465033918161135642271766),(1250,10268082204),(1251,13208332681419566948390),(1252,123709152665801),(1253,1148557009912430780),(1254,122056126677055),(1255,1720444884831944759),(1256,3137857),(1257,38388006967746293205008422),(1258,103915929854108),(1259,833251703238492188),(1260,255046176679795867854066466838),(1261,999903583431532694),(1262,1153054010859290825),(1263,3137905),(1264,3023207),(1265,100065826226228),(1266,9445881507354093740240),(1267,1607847196626649136),(1268,262470492037476332793191841836),(1269,3416373),(1270,9445872508949925167261),(1271,118211594494087),(1272,7010591510958125162646),(1273,1153060607592603709),(1274,140754468741342),(1275,123709488152726),(1276,3383655),(1277,2941285),(1278,1720444883154198590),(1279,950360688727212182),(1280,1607841698397339686),(1281,810740302977540228),(1282,140754602959056),(1283,38388006967750141026107440),(1284,38387564232372776082063408),(1285,4686035998005652791334),(1286,38388006967750141495722032),(1287,115465033918152339079282710),(1288,101166009729078),(1289,9371635123209427206198),(1290,3121461),(1291,209460992057394),(1292,1004420927826411592),(1293,1396163716931960851),(1294,1391681012522254396),(1295,4612235508163488948260),(1296,14020097521897922011165),(1297,117658213949526),(1299,14899929238),(1300,3121463),(1301,38388006873147058443141158),(1302,1121498015665127448),(1303,169328817659957),(1304,1396185707164614694),(1305,85772108308504),(1306,18135842874297623232413704),(1307,34155880916661281571020838),(1308,9371954918370892693659),(1309,76775054650753708889129102),(1310,1400688211777126460),(1311,37783433282875301464260644),(1312,2271904730338006202848682145497134),(1313,1724930340168548422),(1314,3449161),(1315,1153061709319880926),(1316,38387896201690914952200230),(1317,140204377366732),(1318,2150190453584585897409895756611588),(1319,1387141674270367780),(1320,11990861078954968186946),(1321,1603349094557589540),(1322,12618144956902162448454),(1323,139102919516317),(1324,1396149973036736550),(1325,7674768858908179153032),(1326,13134536697924198768681),(1327,3121495),(1328,3514711),(1329,26297162157928486757777430),(1330,10920927384338698674214),(1331,3137833),(1332,1396185707164639270),(1333,626461136084909589234153734276),(1334,1711437685778513980),(1335,824256599484973119),(1336,2576121064631516120094526006411289),(1337,1711436586065731629),(1338,24181209932205710035435528),(1339,34155733401264832295256072),(1340,140754468610253),(1341,8855464086055177527368),(1342,12101392913613734617113),(1343,7748194942241286634894017040072748),(1344,14020088513049064480837),(1345,1153060608666992797),(1346,846777897297813668),(1348,1950092727203282982),(1349,1080994217999245484),(1350,3547445),(1351,12101573072442572193860),(1352,940942028867029695485570416676),(1353,9482747975546707083364),(1354,1157562001888608368),(1355,9224371956933029675165),(1356,1148538865957093533),(1357,2531609),(1358,32644723813294625893433412),(1359,10920981453922841731110),(1360,1008890439305035872),(1361,900799097895395409),(1362,1121499673590669476),(1363,1121500773102297238),(1364,1720444882952634419),(1365,70730462401132714161053846),(1366,1153061709319880894),(1367,154484940881956),(1368,963856088674517017),(1369,1148555359906676919),(1370,10920927384338228887560),(1371,1711436584052031539),(1372,1481753003056136245),(1373,9371909852130196578344),(1374,14020088508101866258461),(1375,118211594215559),(1376,14020088513050473963580),(1377,138548935098465),(1378,14020088513050473963612),(1380,14899929223),(1381,14020088513050473570349),(1382,38388006967749042118574128),(1383,170978085085234),(1384,123709823836368),(1385,15101255830),(1386,1013430876867518663),(1387,32644723813277031559643172),(1388,123155772080153),(1389,3137893),(1390,1121500773102272665),(1391,1603340847750209572),(1392,136904969748592),(1393,10920801280799883444249),(1394,1612349146651058246),(1395,15237506057473788264470),(1396,12101573059248230899720),(1397,936845491261546632),(1398,14093884496544566927454),(1399,3137895),(1400,1607853794636169276),(1401,1013428127752904902),(1402,1950091627557437476),(1403,123709756727494),(1404,14430027926),(1405,1153061709118447806),(1406,1062975421307985957),(1407,15385147566807594008612),(1408,896317493198864519),(1409,314470321470415540720478142508),(1410,1612345297018077222),(1411,34156213174254881468891184),(1412,8781474434586324025489),(1413,38388006967746293204910118),(1414,569517405582540486678446145689),(1415,569516195697485668369336287366),(1416,172884213875445638383925584918761343156265),(1417,1855545176266244144),(1418,101166278189191),(1419,38388006967746293205270608),(1420,1607847196761096240),(1421,1612356293946564678),(1422,1153045214430601417),(1423,1153060607928934601),(1424,238052656472117),(1425,15237474527328594370598),(1426,122060489285782),(1427,1153054010859307215),(1428,140752589611216),(1429,968375087236669593),(1430,1153054010859249871),(1431,1153045213625295005),(1432,1153045214564933789),(1433,1153045214363574429),(1434,1071983720075149383),(1435,140754199945369),(1436,69823399128553619046416534),(1437,101165338640517),(1438,8523251547150365376687),(1439,108211478892374322535776263),(1440,1153060608667295932),(1441,9445872513900143747260),(1442,8855401035659521876039),(1443,38388006967746292735410224),(1444,37783433377477284535599152),(1445,1022420481855627428),(1446,1067447680156934276),(1447,1013430327111630998),(1448,38388006967749041380261936),(1449,77077802650529023699435670),(1450,8523224525002509566087),(1451,13208364209365737611302),(1452,999903582626168977),(1453,1148557009912447198),(1454,1135011021691650204),(1455,140752589668433),(1456,9335178530961348853917),(1457,314470925933248783541657018376),(1458,1612349146651205670),(1459,1148541614467727510),(1460,122060220588185),(1461,828762947891413055),(1462,828762946816958503),(1463,13577375657532561612848),(1464,131951059410985),(1465,13577312604386650095633),(1466,8892344050210917417096),(1467,13208332683068834390054),(1468,1139540462862303355),(1469,8855121781692070961176),(1470,9298239956233342033961),(1471,124258908258427),(1472,1657386790648406055),(1473,1139547610023387289),(1474,140752588628061),(1475,9445872513899338367173),(1476,1720444885033402430),(1477,1135007172124975158),(1478,77380661380303427791585442),(1479,1135033560404377661),(1480,626468995135826796303411855517),(1481,139104932864184),(1482,1153061709319749822),(1483,1657456062096048176),(1484,13134644792563942072388),(1485,108203546837467422882455593),(1486,13577312605488041033805),(1487,13208364209366676987945),(1488,1153061709117513823),(1489,202317723689008),(1490,15385971725539402489897),(1491,1396149973036482579),(1492,1153061709319692478),(1493,1153060607593251003),(1494,999903580948406407),(1496,13208332681418425950249),(1497,828762947891413139),(1498,7674777890300112208007),(1499,61147003104704680988997221355635703874),(1500,139102315454665),(1501,981897982155882520),(1502,13208440776058035019846),(1503,1396183508611162150),(1504,15385147558008279416877),(1505,1144034165945630846),(1506,6494033123002691944583),(1507,4685743240939995267094),(1508,981889732597473426),(1509,208924121587772),(1510,14020097521898996146236),(1511,118211393142934),(1512,1711436584052031547),(1513,1148557009375576286),(1514,1153061709319749815),(1515,14899929271),(1516,14899929111),(1517,195720251220004),(1518,122060220457095),(1519,1459210814321369092),(1520,1135029716073300092),(1521,1396220891536703526),(1522,1603340847884836932),(1523,122060220211335),(1524,1603336998922854436),(1525,968378385771675814),(1526,210015244607582),(1527,63473212927221098099327446318045315116),(1528,1612345298225651719),(1529,12101424440460527869977),(1530,1720444884026613847),(1531,1720480069539807326),(1532,118207567093831),(1533,1720444884026376251),(1534,579421832775745762476176982148),(1535,2271899778577775274351287710793772),(1536,1445725307562344510),(1537,968389382095954055),(1538,108207052178234428816678950),(1539,1148557008301613246),(1540,14899929286),(1541,16846127300),(1542,12101519016052702380037),(1543,10920936392636995239944),(1544,2576128491667288936085707345477676),(1545,209461126332464),(1546,999917328870793417),(1547,70730573144651400432124101),(1548,2941239),(1549,122408425186410819356295234),(1550,8634089656273023344775),(1551,1035941177416278183),(1552,103366442524835),(1553,1040449725516660871),(1554,127008023134343),(1555,12147802140),(1556,8634089656273022886021),(1557,1080983771162443888),(1558,1148557008301703351),(1559,1711436585126035547),(1560,118211594543305),(1561,15436906723),(1562,1080995317645164735),(1563,115154353777909426801123369),(1564,18777597050402363529304283675741339692),(1565,1720444885033402462),(1566,1153061709319905485),(1567,1085481871150817420),(1568,633902378470239620021729198242),(1569,1040432681274720431),(1570,139104932995256),(1571,9372081033455855206584),(1572,792713258406576263),(1573,1144046262788169902),(1574,13134644785966536564809),(1575,1067478469435760772),(1576,1396172513025081391),(1577,11437445226701466550279),(1578,1612345298024800335),(1579,1117012568382750917),(1580,140202431144134),(1581,1711436586065690677),(1582,1076486768202145926),(1583,131405062922374),(1584,579423948211471653439678988439),(1585,4686036006804967055413),(1586,1153045214564835529),(1587,140752589545673),(1588,38388006967749042118557776),(1589,1153045214430625999),(1590,15385147574504980783164),(1591,14130768977492731273276),(1592,140204444491960),(1593,314470925933311835585707646984),(1594,15101255833),(1595,999917328870596761),(1596,1724948484660625468),(1597,15237433991081979469849),(1598,63778253305456582278062212),(1599,8486470663288422318214),(1600,465523892125557326400555437718122614956036),(1601,101165338599559),(1602,14093884491596093440062),(1603,968375085223182471),(1604,108211478892378172974243878),(1605,38388006967745193089564720),(1606,1121496924476006553),(1607,824251100920053800),(1608,8412679160296561352741),(1609,69520245219352135872135336),(1610,855785096552300583),(1611,55617081717386495296479377),(1612,33249260510085932839911446),(1613,1544791303614152742),(1614,828762947891437631),(1615,1724940787072729168),(1616,14765711556),(1617,125908847050953),(1618,314470925933311835585707712529),(1619,1855527031841275912),(1620,1616862093402554430),(1621,118210789040263),(1622,1603340847884836900),(1623,38387564200851427920691238),(1624,12617964804669589348377),(1625,905324690440110215),(1626,563012082606710825),(1627,14765670533),(1628,12655038445049581330454),(1629,123709823779023),(1630,1148518522240155798),(1631,67103426629301357362954382),(1632,1148557009375502556),(1633,9445818456959444811977),(1634,140204713124024),(1635,1657386792661884945),(1636,828755250437603473),(1637,9445881521099398504670),(1638,17114521753),(1639,9445881514501254799550),(1640,262460819745340580137078677510),(1641,999917328065290393),(1642,140203907621072),(1643,999914030134444182),(1644,9445746397715132563606),(1645,1603336997177827369),(1646,115465033918153988346667030),(1647,1153061708313141438),(1648,1153061708514320574),(1649,140754199961753),(1650,34156213174253781957345348),(1651,1153060609606656188),(1652,122060220809351),(1653,314470926191611300160465256496),(1654,13577312605487772540976),(1655,1008926177124515936),(1656,9187325324955051303045),(1657,67103316034428948330987652),(1658,262470492037476332790507159556),(1659,1153045214564835473),(1660,1612349146650796070),(1661,1607840595865649193),(1662,118211594543254),(1663,123709488226502),(1664,4501446951832616607794),(1665,1148557009912316094),(1666,31133566520765789206003734),(1667,15237474523479968129046),(1668,122060220588179),(1669,1387164214124494889),(1670,1153060608667254963),(1671,846777347407683748),(1672,1612420065151172678),(1673,136905372737720),(1674,140752589668509),(1675,1720444885033271351),(1676,9372081033455251226808),(1677,1153060608667254995),(1678,140754199961781),(1679,8117490733720444027025),(1680,140752589553821),(1681,1720444884832075831),(1682,968389381894627481),(1683,828762948495548566),(1684,1396185707164614678),(1685,1013431975909367965),(1686,8892344050210917433480),(1687,119687567288493311217205314),(1688,1396185707164639254),(1689,11437553330685045284889),(1690,4766861470656957983762929821229081),(1691,1026941675414061256),(1692,11437373172956055117849),(1693,140753259438133),(1694,10920927384338698674184),(1695,101165338615944),(1696,1035949974515990728),(1697,11437445230550093045801),(1698,2150158273491163044391432973639684),(1699,14093884498193834369086),(1700,38388006967746293205024816),(1702,20771479616327491572077834781940203566),(1703,13208364209365737611315),(1704,38387195256937462955900969),(1705,8539926918379562255679575762018345),(1706,12101528030949210136644),(1707,30527590802285351592599560),(1708,13577366650333441073200),(1709,15385134050510213890067),(1710,123709957996701),(1711,1035946125621264479),(1712,108211478923908318638039113),(1713,139103322169540),(1714,139103322169477),(1715,8191322743814277611670),(1716,14093884496544566927407),(1717,13245334270803194994789),(1718,15771828321),(1719,124826276812127629019258942),(1720,169878707732528),(1721,623978001639660807331530440857),(1722,2150190453584401461496005454520324),(1723,93095959106894793888120873),(1724,13614192578988086059081),(1725,2535605765745535260714062871642156),(1726,9298167940976811278489),(1727,76170591758966841065111705),(1728,2292182188181463838263381710028846),(1729,140204444573880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22922c9ca4315d9 0x2e4c4a68cb501b6 0x247c49681f1100e 0x26160a68ae10bf2) (w 0xce2512c4190be5 0x1dd442f4a4385ce 0x2bb42c987bd0c06 0x1cd22c9c36b0b82)) (q (w 0x1f8464181c31766 0x49c59d804d18e6 0xdac58888bf0206 0x71446e858503ee) (w 0x6940fd41f79272 0x233439a41fb838a 0x42c3f681271676 0x1f0c36b81fb117e))) (q (q (w 0x534570825115da 0x26142ac89390ade 0x201c5c9894d0c3e 0x25442fc891f03e2) (w 0x15bc1de8d5f1b06 0x23f20fdc9850ab2 0x1564128856f03ee 0x2e4c4a681fb121e)) (q (w 0x17e448f81f1100e 0x2b840a68d8312a2 0x75448f414d930a 0xa120eac95102c6) (w 0x9b46a181f19366 0x22940c18d3b03ef 0x201c15c82bf117e 0x222449c892d03aa)))) (q (q (q (w 0x25142bb855f0ad6 0x18644a886650622 0x7ee2c88595029a 0xa122c2c2b3117d) (w 0x15646bb45f98306 0x25cc4f58d431272 0x1cd619c87070e12 0x22941288d3b04da)) (q (w 0xb0415f88bf1112 0x7ec0ea88070572 0x16544a886650622 0x7560a686190b22) (w 0x247c22181610fc1 0x16444a285fb1ada 0x53430c814b0b1e 0x1cbc48f414b900e))) (q (q (w 0x318c45241fb9ada 0xadc15e8939117e 0x52c0ea814d0ace 0x2d7a2c7c1fb129a) (w 0x18644238d3509a6 0x58c48f856504a2 0x32d445282b3117e 0x163c4448559125a)) (q (w 0x201c0a581fb129a 0x2b022c8c14d03aa 0x126c5a845959826 0x2ca427884130a36) (w 0x58c48f8591121e 0x18642ac892d0b32 0x7ec4a68807029a 0x163c444825103aa))))) (q (q (q (q (w 0x161445245918296 0x5346b58cb51736 0x7ec4a6814b03aa 0x164449c858f1112) (w 0x351c5338ae28b0b 0x1cbe1288319034a 0x1f866a389d10671 0x187c2c984d31a29)) (q (w 0x23f430c8163123e 0x24e42c2892d0ade 0x52c0fd894d0b22 0x564415814d03aa) (w 0x10c1c6482b900e 0x45c23f81570087 0xc44415890f09e2 0x34ec0b1891f0fc2))) (q (q (w 0x1cbc45f82b3114a 0x1614496856f11fa 0x222412885911272 0x52c0fd894d0b1e) (w 0x53430c83bd100e 0x60c0f8414b83aa 0x15ac49c892d1a86 0xc6416088890abe)) (q (w 0x9b430c8d3b03aa 0xae445f82bf114a 0x1cd20f8c14d0296 0x9b40f8894504a2) (w 0x222445283191a76 0xae416082bf117e 0x53430c81d50296 0x3b607686dc8297)))) (q (q (q (w 0xa120a6c2e7050d 0x172c32841d584de 0x130456841f189ba 0x112c26f846c83f7) (w 0x1abc3be43bd86d6 0x5fc12481d089bb 0x109e39f84268b0b 0xe9a2c7c31517f5)) (q (w 0x110428c459180c2 0x1b740d1868c8e6b 0x201e12883388e7f 0x20ae31084850c75) (w 0x222607580ef0d29 0x229631182ed0c79 0x45c56948bf93d2 0x23f630f8aec91bb))) (q (q (w 0x243e17a824d0671 0x247e2f882030bd9 0x1b22496c2470dbd 0xc5436f493983d2) (w 0x52c4a449458636 0x252605181568297 0x17044a6cb1b12f5 0x26160ce854892a3)) (q (w 0x17f42a14a678556 0x2b1e2e08aed150f 0x1a32570c1a51645 0x6ac59f4b1181ea) (w 0x89c11585428357 0x29640e38284844f 0x1c4437e8a8d0672 0x13c0778120838f)))))) (q (q (q (q (q (w 0xfdc1f685f0809f 0x2cfe27b8c2c87db 0x55c02082370385 0x2d7e27b8cbd0656) (w 0x138423683f31875 0x1a3e27b868e975f 0x2ece19586770cd1 0x1942616c5a50c79)) (q (w 0xf8a68ac6490c3a 0x18f21f1c77d0c46 0x17b44a1477d8c46 0x34ee12881ce9a6b) (w 0xa2a6a5c2550be5 0x30b26afc2ef030e 0xbac3be4c2d85ea 0x1e0e3c186dc9adb))) (q (q (w 0x2db65638b6d1909 0xfce1f583f30bd9 0x35de0be82ef0515 0x195a6c1c20303a1) (w 0x2640254d858b92 0x75617681d48097 0x280a6c3c6010c75 0xa92011c53b0046)) (q (w 0xa2a501c17702ea 0x2e217cc17d05f2 0x3cc23840b981e6 0x362e0d285489b13) (w 0x2e9a227c5dd089d 0x52c0fe4ba781e6 0x1e860a587a083fb 0xc1a182c14b0609)))) (q (q (q (w 0x52c55543078296 0xc8e0a583229557 0x18ca181c14b0605 0x52c00546338296) (w 0x460a580108017 0x21ea00ac14b0029 0x52c60b487b8296 0x31860a58c60982f)) (q (w 0x2ff241cc14b1071 0x52c10d4bfd8296 0x31060a58c408437 0x2e4260ec14b1839) (w 0x52c6144b918296 0x52e0a581b29853 0x6ce31182730f2d 0x17ca3cbc00b0f39))) (q (q (w 0xc5c36f4d8d84a2 0x364600a87529b1f 0x10cc2148c1d0016 0x5400887909b27) (w 0x182c3314d958016 0x5400887969b2f 0x366601683a48f2f 0x366e00580150e75)) (q (w 0x55a6cec32d03f9 0x367e08080a1197e 0x36426d0c2f30c81 0x1b7a6c8c00b0022) (w 0x20526d1c2e905de 0xdb42384da585ee 0x36a629285309b4f 0xf026d5c23d02ad))))) (q (q (q (q (w 0x369a6d6c4290866 0x16642994da781ea 0xc9c19081fc8a67 0x36be2df89a28643) (w 0x2c00a8011002d 0x32c06e87989b63 0x14146774db38fd6 0x61c1424db589fa)) (q (w 0x91c19c4db785de 0x366e0088d9a9b73 0x1e726ddc6130549 0x44c3cd4dbd8176) (w 0x17243294dbf821a 0x370e2fe897a9b83 0x276e19089db03f9 0xce2533c31114cd))) (q (q (w 0x17242f742238446 0x371e199828a9b8b 0x2eea6e4c3c70739 0x150c49b4dcb89d6) (w 0x162c2c4819d036e 0x44c08688e89b9b 0x374608680169b9f 0x2b024d4c66d1351)) (q (w 0x4044744dd39332 0x10bc21d87d49bab 0x376664d8cb09baf 0x1f526edc4430a41) (w 0xf5c28e4ddd89ea 0x377e27b88b10c86 0x2f126f0c62b0ce2 0x170458d4bc580ce)))) (q (q (q (w 0x37962da81fc9bc7 0x1d5a6f3c0fb0f09 0x6ac34a4de980d6 0x14824b0c961075e) (w 0x37ae458864307ae 0x2a724d8c9b110c9 0x2f126f6c41d0b32 0x27e44b04bc584b6)) (q (w 0x6a42a1496192de 0x167c6a64def8b8a 0x37c607d879c9a9b 0x7760ee81d90169) (w 0x19626f9c4c70a35 0x1d2453087770f82 0xdc427085cb08da 0x13a427987d48cb3))) (q (q (w 0x1ddc6a782989beb 0x1d643a687490dfa 0x2d6c18885bf1bef 0x130c3cb4df99a06) (w 0xc6c1114dfb8966 0x37f61238dc48447 0x37fe07780510241 0x1f92700c36b1779)) (q (w 0x8f43354e0382c2 0xdb467a4e0582ae 0x52e190814a9c0f 0x1d5a6f3c1011bcd) (w 0x32b207dc10101f6 0x26c44af4e0982f6 0x2c0658083469363 0x382e08681130ea5))))))) (q (q (q (q (q (q (w 0x17041b58ae7194d 0x137626e85a6994f 0x1d0e20e874312bd 0xdac4af85fd07f5) (w 0x170426d83fb8b26 0x383e21687d49c1b 0x1482708c3270559 0x13a43ea4e138872)) (q (w 0x385e27b851a9c2b 0x34ba70cc32b15b9 0x184c2aa4e1b8d96 0x387e5778c849c3b) (w 0xce2211c4230be1 0x1c9c2f646a18d42 0x1cde39b87ba8e4f 0x1f52710c1610849))) (q (q (w 0x2402711c4b30986 0x363a712c923163e 0xcb45564d8f8626 0x9546394e278bba) (w 0xfee2e083fa9c53 0x3342715c2b70c35 0x38b618a831b049a 0x191a717c2c118e1)) (q (w 0x2e4c4404e31860a 0x38d6530846c9c67 0x177c205840f065d 0x22e42b588c0865f) (w 0x19942058b948bbf 0xbe43e54e378c56 0xa2c4f987a685f3 0x27ce54d81208f4f)))) (q (q (q (w 0x292254dc5c913d1 0x26445634e398c3a 0x13ac4ce4ac793f2 0x1d3a71dc157029e) (w 0x38f600a800b0022 0x7f266cc4f519b1 0x15844804e3f8b62 0x96457545618abe)) (q (w 0x3906554828895d7 0x310213dc27b03f9 0x390e182830b0bae 0x3252525ca4b17a9) (w 0x192264ac1cb0642 0x2c0a722c62d0976 0x194632a8651062a 0x2fda723c32115b9))) (q (q (w 0xc946ce4bf79322 0x39261b5839e9b3b 0xa12725c78b0bdd 0x3936173859711e2) (w 0x32b2727c5e11559 0x10a46354b199632 0x2c4119826298d7 0xc843d04233816e)) (q (w 0x2fb456d8bda8f43 0x3946081812695b7 0x18bc6f24e538572 0x2f566da8bd49bcb) (w 0x19242da832104f5 0x16cc267864284f7 0x13f42828e3c9cab 0x396627e8d9a9caf))))) (q (q (q (q (w 0x321272dc6ff1289 0x397e6a18e5d8dee 0x8b40e480a50129 0x67c53486f90d12) (w 0x1a346d186ab0b92 0x25618c82510d22 0x37ec28d8b1f130d 0x389c18240a598ce)) (q (w 0xf5c45841c98c8e 0x191c6f2864a845b 0x38dc72746ab860a 0x8b6116864298cf) (w 0xc140fe85b90c95 0x6f60de8e109bcb 0x162c5d18d79126d 0x12240954d798b12))) (q (q (w 0x2fb44ef8ba28257 0x25ae4b58d8c8913 0x10541fa85c71625 0x1aae26386aa93bf) (w 0x2aca61cc5c31871 0x2ace19581031b56 0x133c21b808d07cd 0x146a1adc5b306b6)) (q (w 0x5f414244cf9c2a 0x37ee6b8828a9b57 0xa1a70ac5db12f9 0x1c244c889eb1552) (w 0xa1a727c3390e0e 0x398613683191ae2 0x74a731c06511d1 0x40c6f341d3845e)))) (q (q (q (w 0x1d460a38750845f 0x390a05cc2750171 0x2cfc5ea42758cde 0x367e0068d9e97ab) (w 0x3532197c5db065d 0x161c6c04d4d8b0e 0x30e62c48c389b03 0x29fa018c1830061)) (q (w 0x113405c4a7f97da 0x367e1dd8d9e8173 0x86a13dc30504f5 0x21a2227cb95089e) (w 0x1814544486980c2 0x170464282bb0f86 0x192c3178e3e9513 0x24d26f3c3050c8e))) (q (q (w 0x2c7c6e54e3f8ade 0x372e2638df303ce 0xc24d9c9b31a85 0xab2018c9f90d12) (w 0x13ac6ee4df38c1e 0xc845ac89da9bbb 0x390e20c8c1096b3 0x3902732cc190a8d)) (q (w 0x6041444e4193d6 0x1b344c88e409ccf 0x39a60c18e418d9e 0x3192267c1e7099d) (w 0x133c7118c6589e6 0x248c33889011c4a 0x57c0b187ea899f 0x37643028a629c4b)))))) (q (q (q (q (q (w 0xf043194dd981e2 0x19b452385d50bae 0x39ae217851c8baf 0x130c7118ddd164d) (w 0x146c21c8ddc9cdb 0x1472736ce6d0a42 0x2a1c4bd4e6f9bba 0x93412383f89ce3)) (q (w 0x12cc275851a9ce7 0x32ee2148cba9ceb 0x7f273bc1130ead 0x191a181c3031756) (w 0xc841564bab8c16 0x37c60808df09cf3 0x1e9a73dc0e71a61 0x1e9e0c189eb0ece))) (q (q (w 0x20bc3d081eb1bcd 0x1aec090815901ce 0x248c33e84bf0f4e 0x2234498806102c6) (w 0x157c2b082cb1152 0x15842af886a8ac3 0x15842af880a8ac3 0x15842af88c28ac3)) (q (w 0xa2c0c487b88ac3 0x27ac5d24e7d9abe 0x39a44f58dc6974b 0x392a6e3c1d10d9e) (w 0x37046084e4b974a 0xccc740c6551cff 0xa2c2cd860104de 0x2e944c88d770512)))) (q (q (q (w 0x74436786cd13d6 0x29e46154e8380c2 0x12fc73a852103ce 0x249a742c9210cf6) (w 0x247446888f51d06 0x38f2741c18304a2 0x22c40e8862d00c2 0x79c3d38a790d9e)) (q (w 0x3a0c33d84bf0a42 0x3a0e0c18e8504a2 0x389c5ea830504d1 0x3a1633688531046) (w 0x56474284bf1bbd 0x377e741862b0cda 0x79c53c8e7510d9 0x246433d84bf0a42))) (q (q (w 0x98a6efc5651bbe 0xf9c62180730b72 0x2ee4046861508aa 0x14644178ddd06b2) (w 0x1f9422084bf02b2 0xb2c2c1892302c2 0x366a039c1631bbe 0x14840f38a791cea)) (q (w 0x2234440867b097e 0x261a039c16300e6 0x12fc290851b14f2 0x22a444e82638cf6) (w 0x1ce2b0816300e6 0x722017c02f0361 0x203c0e4c62b0cda 0x17243c18a9e9773))))) (q (q (q (q (w 0xbbc1998ceb1cd2 0x24e23c1c25105d2 0x2a7c6c6802f0b3a 0xc5418d86890f1e) (w 0x1e0c1458dfb0dda 0x1074128818300a6 0x9440c184db1b8e 0x57c3f584cd1772)) (q (w 0xbe40287ef0a7a 0x2eec029c62d1161 0x12fc29081e714f2 0x1fec01787ff0cf6) (w 0x1fc440088090aca 0x1584039880b0fe6 0x2e4c0b188b6805f 0xbc46187f50586))) (q (q (w 0x39fa039c559005f 0xe9413d84190c3a 0x39043d0846b03d6 0x484174833301ce) (w 0x1af43958d770516 0x1b3436a89eb1322 0x94403081d10d9e 0x11ae06f8dce84f7)) (q (w 0x14622b0c86b0f42 0x37743ea8783885e 0xc2c722853b06be 0x9ec0bd85610b6a) (w 0x1f944178b3f12b6 0x155c4a9816102b2 0x248c25f855b1202 0x239c4a3852702c6)))) (q (q (q (w 0x1cc16588c310d6 0x15644464073805e 0x2272039c02f00e6 0x1564454427b82c6) (w 0x202a039c02f00e6 0xbe01780730ab2 0x2632039c0690095 0xaa22b0c62b112e)) (q (w 0x1ca44bc17702ea 0x1e82039c1bf06fe 0x27c0ab437f912e 0xffc05a493989ea) (w 0x7f21ffc09f02ae 0x159c49142318462 0x310e0178bb982c6 0x147462583fd0aa9))) (q (q (w 0x6f419085b90faa 0x192c307862d1be6 0x2cfc43586471756 0x37740de8de48b73) (w 0x191c2dc860f0c5e 0x10ec6ee45b990d6 0x20ba317cb5903ba 0x11ac2dc4b3f82b2)) (q (w 0x11ae25f8159105e 0x27c22dcc4190bd9 0x274193886b0c5e 0x21c03880ae8c5f) (w 0x95c04e862f1b9e 0x56441783050616 0x158c23581610fca 0x11ae2b3886b036e)))))))) (q (q (q (q (q (q (q (w 0x1e845ac851303b9 0x37c4748bc50132 0x2cfc2b3886b019a 0x7762b381610fca) (w 0x7746e780df167d 0x230a0eec46b0ace 0xbc62181dd0ace 0x12dc2648db083bb)) (q (w 0x144e27e879688d7 0xf42317cda31cf9 0xf462cd834f0832 0x2fd41d7859b0b71) (w 0x112c4df87328b73 0xd8a3d0c46f11ae 0x13dc22749bf87a6 0x1262227c62b0ce2))) (q (q (w 0x9bc14349f189d6 0xc446dd85549757 0x270c4b483650b7e 0x25bc4c8846f08e6) (w 0x16fc59a846c9387 0x202a59ac65712d2 0xbe01781dd0ace 0x16ea0eec0cd0f39)) (q (w 0x7f45c8812f1a3e 0x23a2097c25b04ae 0x4bc0ef81b9019a 0xa24173817b01be) (w 0xb1c3f2882f050e 0x159c2b1855d10d6 0x113c4ad412f897e 0x12fc2b381b990d6)))) (q (q (q (w 0x249c26681c8858f 0x58c411892310a6 0x58c49141c982b2 0x72616381c8889f) (w 0x13f4677814d04d1 0x249c3368d031c6e 0x2ee22ddc1630ac7 0x34c437a89eb025e)) (q (w 0x1340ac826d0526 0xbc07881610242 0xb1c227412f8392 0x4bc35c89731a62) (w 0xb1c2dd802f01e2 0x25cc69c8d310622 0x4bc35d86b913d6 0x4be017826d01e2))) (q (q (w 0x4be09785671151 0x24042ad8d0b1261 0x1bec4f586bd10d2 0x726446826d0dea) (w 0x72425f8d310371 0x158a0dcc44f01e2 0x25cc69c8d310622 0x3c435d86b913d6)) (q (w 0x159447a41c984da 0x22040e48869058f 0xb0c0dc8b9302c6 0x6e6097802f0526) (w 0x21f20e4c5591231 0x2e4c13d444f8aca 0x6e445482930586 0x202c097c02f025e))))) (q (q (q (q (w 0x158e2b382c28373 0x28ca2ddc2931726 0x2e9c04a4b91899a 0x1b9c0d1805912e6) (w 0x342c7308a9f03a2 0x20044ef8e690306 0x157c404855904a2 0x15943fd85670fe2)) (q (w 0x9b440282930182 0x6e42dd87ff09b6 0xbc09783190fe6 0x2ee62ac88008347) (w 0x28cc621c4cd1c61 0x19b431587ef1c4e 0x16ec3ff81a3101e 0xbe09781b9005e))) (q (q (w 0xd12097c6150559 0xd7c1e08011002a 0xd3c70341a386c2 0x11b20dcc3a7074a) (w 0x2a5a19fc33f0682 0xd06266862d08a6 0x5a21b0c0f119b9 0x283a0b4c18302fa)) (q (w 0x34c465c83a78dee 0x5a22ddc4db0632 0x5a614980c104da 0x2d6a507c27513d9) (w 0x32e62ed8a978a0a 0x12dc66ec4c90f2d 0x137c225846e99d7 0xc7c0cf8a5888df)))) (q (q (q (w 0x347e04c8e3a863f 0xd8a6d8c06b024d 0x114c30b87d30a4e 0x10ec6eb8211053e) (w 0x12fc28c815102ae 0x4ba108c8e90132 0xf7c04784610642 0x8446ee843b0162)) (q (w 0x1f94641809900ca 0x21ac25f80d502ba 0x32447481bf103a 0x354417839301b2) (w 0x57403987e4811f 0x20bc40e88e91202 0x36406a8923011e 0x1f32039c02f0192))) (q (q (w 0x1e6a047c25104aa 0x2c2108c0c901b2 0x28bc46145278132 0x18b422989f09b77) (w 0x189c36c8dd70252 0x1f940f48099016a 0x90412a824d0d92 0x29a419c8221035e)) (q (w 0x27ac37589730e12 0x12fc29e8dbb0dce 0xac4a98947038a 0x256c461831904da) (w 0x49447489d705e2 0xbc06480d901aa 0x6be03982c5038a 0x36c444682511cc1)))))) (q (q (q (q (q (w 0x230c474882f05e2 0x36406a895b12a6 0xbc03981af0192 0x3646ea40739152) (w 0x1cc01781af8192 0xd143e940739246 0x2c00a83c10692 0x79c3d284390022)) (q (w 0x19f425f89dd0a42 0x17e2039c0730db3 0xfe42e746eb95be 0x1ce03989228b9f) (w 0x18344eec3630fa5 0x15642908deb14f2 0x12fc33d856501b2 0x35441149f18abe))) (q (q (w 0x5bc0e84adf85e2 0x36ee093804d1b63 0x60c56f8dc78206 0x1564719891904a2) (w 0x157c49082b90ace 0x27ac2fc81c89bab 0x9b418c83390e12 0x94456f8dd5116e)) (q (w 0x157c49085671102 0x1cc4f8889d124e 0x35c42fc4073805e 0x375613685f89ae3) (w 0x11826efc9f90449 0x37ae25b8de588a6 0x342a6fdc0c90eb5 0x9b4703c6f513d6)))) (q (q (q (w 0x38ce1738a2e9c63 0xffc0a78a3902ad 0x17448043ff813a 0x114c30b405d8fca) (w 0x28e60bb81790782 0x17ea16ac2d50c2d 0x20622d8c5b1041e 0xd2416a4e3b85e2)) (q (w 0x54005801103fa 0x338427e8c330782 0x15443158d030a9e 0xeec28285d685ab) (w 0x191c16a821b1472 0x30f43158cc10ac2 0x57c23542d58aa2 0xb542668ce108d7))) (q (q (w 0x175e2ea8a968aa3 0xc96192832b04fd 0xf041a486170aa2 0x18ac00580110696) (w 0xb5425b85d7002a 0x2c0724551987a 0x9fa660c5b3002a 0x86a720c617017e)) (q (w 0x1182722c62b065a 0x39fe3218cb7189e 0x9b40c18cfb1959 0x17e43038a5499f7) (w 0x1dbc3b28a8d12de 0x3a1654685f89d07 0x9b467d89ab0bf1 0x343472686469357))))) (q (q (q (q (w 0x39361568df304d6 0x1dc65bb87711569 0x241413680f113b1 0x200255ac8c7101e) (w 0x22e447b893514e2 0xa6c3018e6494e3 0x181c6fc4a6394c6 0x69434e8a6309a6)) (q (w 0x157c42d469d86d6 0x37643038a629bf3 0xa7460c8b9e9bb3 0x340c5ad83110b7e) (w 0x30f45ea4e65834a 0x246c722854e97ab 0x165c5ea88b719f6 0x153e44e8853131a))) (q (q (w 0x2dda5eac4e91995 0xd4c2984ccb834a 0x13246774e87830a 0x30f44824e89896e) (w 0x2772745c7a51c7a 0x35824eec4bf196e 0x3c46ec4e8d8b7e 0x3762747c1a51bb3)) (q (w 0x33d2748c1a506d6 0x1d6442683690896 0x3a4e05d80e499eb 0x153a567cacf1a71) (w 0x15dc44088531072 0x149c02f87da8a9f 0x60c3d386cf03a2 0x186c44e8211024a)))) (q (q (q (w 0x18ac1168919166e 0x3a56440892104a2 0x2274181ce270605 0x3c434e891b1aae) (w 0x214c74a87ff00c2 0x26341f285611232 0x2204128826905ce 0x1d9c37543e59242)) (q (w 0x60c0e886cf13d6 0x20e43ff889d00c2 0x9441f288b719c6 0x248448c88531102) (w 0x9a4173898d0b2e 0x1a76557886887cb 0x1bae1718cb90af9 0x2772557c4cd15b1))) (q (q (w 0x18343e949dd8c1a 0x2d043238c4f1973 0x742627c28d01c6 0x313a6abcb7100b6) (w 0x29e44ee4e95897e 0x37aa74bc4bf045a 0x32e25c3c62d170e 0x12fc5a086470a6e)) (q (w 0x330468d87d28a6f 0xd22660c4bf0346 0x39540088d1b8782 0x1f4c06680df0c1a) (w 0x32e2660c1a31982 0x2c7c29088b10752 0x26aa6f5c4bf163f 0x1dea74cc77b151a))))))) (q (q (q (q (q (q (w 0x1d9c7044e859d0a 0x28605084109c13 0x200a4d9c9b31355 0x1faa74dc82702b6) (w 0x17fc1fd4e9d81c2 0x302c32343fb8b26 0x302e610883a8b27 0x12b2610c3111c6d)) (q (w 0x60c14544ad8eaa 0x170c1b889a29d3f 0x1a1e34387149d43 0xffa751c1d30559) (w 0x17045fa43ff84b2 0x37ee06c8dfa9d4b 0x1e7a3d0c3670f41 0x3c0b98175192e))) (q (q (w 0x2c4264bc0130012 0x219449b4b1181e6 0x162469a4ea78b12 0x8a42e84d358b0e) (w 0x3a9c4328b770dc6 0xe7400d83568453 0x1c5c69745d1874a 0x310c4134ea78ba2)) (q (w 0x3622754c85b02be 0x18c3528005089a 0x6ac1ce83a50036 0x205a0d5c14706d6) (w 0x1502621c83b1886 0x1d5a232c60308ca 0x43473b4d898132 0x3aae25b87969cef)))) (q (q (q (w 0x29f2756c00b0691 0x11343a84a7d86d6 0x1b1e2df86c69d5f 0x301a758c4bf1bc1) (w 0x2a62603c6711c8a 0x1adc4074a9988a6 0x3ad608982ac9d67 0x84275bc4f50141)) (q (w 0xf242d44eb98202 0x314a2d4cbe5073a 0x363c36e86911622 0x38c3cc4c538626) (w 0x37a60648de89b1f 0x11ca606c0571819 0x238275dc0ef06e6 0xdcc57348e1889a))) (q (q (w 0xa542a44ebd81de 0x217a75fc9f915ce 0x2bbc42f4dc39b86 0x27e44c88dc295df) (w 0x1e842394dc38b82 0x38762f18e1c8f43 0x3ad2760c1f90619 0x3a646654ec3837e)) (q (w 0x3b160af88149d33 0x33ec49a4ec79102 0x18ac4d54ec99282 0x1dec4ad8a8d1d97) (w 0x24f44548ccb1c92 0x248c4808931111a 0x241418c89b29d9b 0x23e447b887d1132))))) (q (q (q (q (w 0x1b5c54f89529d9f 0x6944ad877b0cde 0x24f44548e491996 0x248c4808931111a) (w 0x3b4e1fd88909da3 0x2560e880590129 0x23fc26d83191cbd 0x23d443e8899120a)) (q (w 0x30f45254e5f91f2 0x11cc5f88eae9497 0x1e9c3a2877312be 0x57c4174ed586d6) (w 0x25ae4b58cac9daf 0x11cc5f880591d5d 0x35bc19881d112be 0x3a0c36b896f13f2))) (q (q (w 0xdac0c1876f0eca 0x175c6cd4bf189b6 0x1542741c679187a 0x3a6448c4eaf8cf2) (w 0x18ac33c8eaf1236 0x3a642eb87969d33 0x3a0e33c8c3d1d06 0x22647458c211365)) (q (w 0x3a0c47c88f710fa 0x19e43d2864d0c56 0x27f2610c57f0afa 0x351239bc44b0e6e) (w 0x366c0c4834f07d2 0x165c2d7852f17ca 0x3b1a4fec525110e 0x5343254e83899a)))) (q (q (q (w 0x1d9439b89fd1d06 0xc642dd8d6f0dce 0x2aec44188910a4a 0x9b42318881110a) (w 0x27f60af8832829b 0x3a0e7248abb81aa 0x26443b58a53139d 0x165c68586e70dda)) (q (w 0x3aa2745c18304da 0x190c32284cd13aa 0x1f0c1788af48c8b 0x187406a89cf104e) (w 0x60c26d8e8b0c8a 0x9b474189291282 0x332c60c8a688c8b 0x246c48c8927034a))) (q (q (w 0x4740a3814d0c8a 0x234c1cf88ac829b 0x534450889d10ea 0x15fc2be86790f4a) (w 0x136c71c414d9842 0x3b3c0d2826d0632 0x23d443e8899120a 0x19e4610814d11f2)) (q (w 0x20620a6c57f0afa 0x3b54266839f82be 0x231c26d8bf11d0e 0x21dc45985251d5e) (w 0x177c45b88bb1126 0x338c2f3811d029a 0x5362bf857d0cf2 0x1fcc44c8e9110e9)))))) (q (q (q (q (q (w 0x136c1fd457f9142 0x1ffc74888f48bbf 0x15f42a8891b1102 0x1fc2322c14d1d9a) (w 0x2ad45384af582c6 0x29c614981a51c92 0x200c55ac0f10b75 0x29c657a8a711282)) (q (w 0x246c4408e910ffd 0x187429f4a7194e2 0x23d43fd89051d9e 0x5343228a7111f2) (w 0x19e45388e5e8a7f 0x53429f8ed10cda 0x230a29fc14d0afe 0x202a2a8c5511496))) (q (q (w 0x2e444c6457f82c6 0x60c20e896b0b2e 0x2bd40b188011012 0x25ae0b188028c8b) (w 0x14fc0a685510c8a 0xf961f288b08aa3 0x56441184cd0a9e 0x246449188b70ffe)) (q (w 0x14fc0a6862b0aa2 0x3a1c5c88ed48a9f 0x203c29284db17e2 0x2bd44b581631002) (w 0x203c2ef88088aa3 0x393406f8dbe8c8b 0x14944298de7064e 0x13343b8819d0306)))) (q (q (q (w 0x15f403081591046 0x246444088b70ffe 0x5342a785511236 0x19e4322453f8a7e) (w 0x5340b1880b0cda 0x153e0a6896b0a7e 0x248c2a8c6790af9 0x1fea29fc53f0a9e)) (q (w 0x14fc47a854f82c6 0x175c755453f829a 0xb5633c8c3d05aa 0x53429f827b0fe5) (w 0x14fe74b8520829b 0x1b642be4645897e 0x38476b414d829a 0x534538c9231497))) (q (q (w 0x2cdc51987fe9723 0x2fc60a680e11722 0x22da610c1631101 0xdac74781631a3a) (w 0x5345c88bf11842 0x119460c82989723 0x19e453844658c0e 0x29c62be8b91029a)) (q (w 0x5340708b371d35 0x1544538891b127a 0x153a538ca71127a 0x23d4480814d166e) (w 0x29c4480855114e2 0x29c60ac880a8aa3 0x534070882f01b6 0x2e4474a8b929723))))) (q (q (q (q (w 0x2de20a6c551029a 0x251419c865305ce 0x10542cb859d0dfe 0x11d42f78bf50832) (w 0x1ddc38887890f7e 0x1704700877b13f2 0x24f44a9895b04a2 0x251c4808931111a)) (q (w 0x19ec33e867111ce 0x5362a884bf029a 0x57c2a8c0d5105d 0x534140802f16f3) (w 0x2e4452588a89723 0x157c0a64a4b9246 0x3847124b919496 0xc0a71cc02f17e3))) (q (q (w 0x38e40a643038ac2 0x249c55783029c73 0xbc71c88530ffe 0x1bac7444303829a) (w 0x5345c882c707ca 0x1f1a1f2c62b1496 0x149c557c15f02ca 0x36406a81250692)) (q (w 0x8b473f883d0192 0x186c5c8898d0ac2 0x4961f2862b1496 0x11ae26686eb08d5) (w 0x191c09280d51d81 0x18ac1f2846b0ac2 0x4965258b371722 0x249a1f2c0d51065)))) (q (q (q (w 0x49618181251576 0xc0e07080d5005d 0x39a407a80f30129 0xc642dd826d1ae2) (w 0x51c40f881913be 0x136c0c18adb04a2 0x11ae08e815f012b 0x11ac375c15f102d)) (q (w 0x20f60af882488d7 0x57c416446b88d6 0x338c762846b131b 0x292c5c88303005e) (w 0x3892235c125029a 0x292c181846b166e 0x5643ff446b829a 0x39361818adb9046))) (q (q (w 0xc6472fc26d1ae1 0x338c44e88b705e2 0xc0c4118e4d166e 0x220449082511232) (w 0x534525812508d6 0x36c03941259722 0x292c092866d029a 0x11ae07088228607)) (q (w 0xc0e0a683031c99 0x3936448831910ed 0x394c03780c9002d 0x1f1c04a82b91906) (w 0x20f408e816502be 0x39a66418dfa812b 0x27f437580951319 0x205204ac66d01aa))))))))) (q (q (q (q (q (q (q (q (w 0x2544fec15f01aa 0x2e441818e3901b6 0x207a04aca4b024a 0x27c4017412582be) (w 0x53433d8b931d2a 0x29c4417414d812a 0x292e32280948607 0x292c04a814d1cd9)) (q (w 0x292c33e85829497 0x195204ac095029a 0x16a2313c627063a 0x195c32c8b03069e) (w 0xfec1b5862712d2 0x19666b787650e46 0x16a41a783531a89 0x1ef43ba88650b96))) (q (q (w 0x1c8c3b28db70cb2 0x1cdc1fd8d6f0dce 0x9b426d83190b76 0x289a2d4c52506d6) (w 0x107469a465989de 0x58c40247379286 0x292e0b1891c92d3 0x2f6c3b587b118b5)) (q (w 0x29c62c685870306 0x1ce25c8cc1f0555 0x34d6153827d01b2 0x24725b3c11716cd) (w 0x11dc5b346598cb2 0x196445e84ef1812 0x253c4868969123a 0x11dc2818b6888ef)))) (q (q (q (w 0x11de48688bd129e 0x19662c6858718b5 0x94447d8579110d 0x25a64a18ba30e6e) (w 0x24dc4bd8dcd16d5 0x195a5d1c58d0ace 0xaac6b3831109a6 0x24dc2a9847e9a8b)) (q (w 0x163432b897b09a6 0x15bc60f497b8b12 0x11f449585010aa6 0x228c30a8a6508f6) (w 0x25ec1888aa7054e 0x221c1288d45033a 0x1b5c4fc89911746 0x250c4b487950f12))) (q (q (w 0x16245c18c45123a 0x34d24b4c2b90216 0x42c1538615157e 0x114459c497b8572) (w 0x16242c582bb126e 0xc440ce82b90216 0x1512151c97b0546 0xd942a989371952)) (q (w 0x163415184d308fe 0x674085858b0b12 0x1962151c97b0622 0x228c6a287bb12ea) (w 0x252c15182a904ee 0x42c2c482b912d2 0x2432151c8bd128e 0x243427888bd17ae))))) (q (q (q (q (w 0x268c4fd8bda8577 0x2c1a2a2c5890306 0xaec525455384a2 0x243423b82a3100a) (w 0x9cc6a6863c8547 0x11de0cf873e8577 0xce438489eb145d 0x19fc4aa458d84a2)) (q (w 0x17ac62d473f924a 0x2a344c887b50ca6 0x9b41438e610dce 0x5a414249698c3e) (w 0x25ee13686fd151a 0x27ee27584b10a31 0x14623c1c4f50f05 0x1902525c4f519ae))) (q (q (w 0x9740fe4b0792ea 0x27c0a88d2d05ba 0xb762168aeb1272 0x32b443281871871) (w 0x1d143a487670eee 0x1df42ff862108e2 0x31341b585990c7a 0x146a5d1c7a90eca)) (q (w 0x5e430b44b38966 0x1241564bd782ee 0x30246848cf297b7 0x11446b28cc109da) (w 0x33ce3b38be499af 0x185c2a6c54d1865 0x23c46854d3588f2 0x30562768c1491e3)))) (q (q (q (w 0x359e1fe80110719 0x541e083451ac5 0x35be21d8c290022 0x12ca6e6c4ed19ed) (w 0x12e454c4e3989ce 0xbd41758c109533 0x192431586849cdb 0x354c3de46858c96)) (q (w 0x23f42e08acd0f76 0x11826a9c5990a4a 0x36aa741c1a3097a 0x185423c4dab85f6) (w 0xd1c1a484789d13 0xc6430f85949d17 0x2e7620d8b9c9d1f 0x3a6631186211a99))) (q (q (w 0x17b229cc53919d9 0x9443f04ced9872 0x2e8e2928ba29d53 0x25bc5738ba108e5) (w 0x1de43958c0c9743 0x2b3e1368ace9d57 0xf02757c55906c5 0x15d43ad4ec1896a)) (q (w 0x3c00480130b82 0x21bc4f58eca9d8b 0x1cf453286d30d9e 0x694128856f0c32) (w 0x1e142ba879110ce 0xae439d85650f3a 0x2400982c1057e 0x7b46b946d3801e)))))) (q (q (q (q (q (w 0x35ce0fc817302ee 0x3b1e65a8579106d 0x21bc4338d730f3a 0x15bc66285750e7a) (w 0x3c00480130da6 0x159476287908da7 0x21cc00780090026 0x15bc42b46d38da6)) (q (w 0x350c37c8777173e 0x1e142b283190f22 0x1cec15f82b90f3a 0x4c00780090af2) (w 0x1c445218c0a9d8b 0x694128877b0382 0x1e444338319173e 0x15942ba87850e7a))) (q (q (w 0x1cec7628b2b0ade 0x2400988730af2 0x26ca521c6d3001e 0x319c39e87910622) (w 0x159439d879d0f0a 0xafc15c85750ade 0x3314315866d0582 0x7cc00780090026)) (q (w 0x1cf47428b9e9657 0x9b417987910ade 0x1cec3ce87850aca 0x4c16082bf0572) (w 0x2cac437800f0012 0x15d476388669d0b 0x15bc6b9873d0f3a 0x290c595886f1d0a)))) (q (q (q (w 0x3c00480130da6 0x90412a8c968da7 0x32d42ac88569487 0xae45084b2b90ce) (w 0x3c00480130f0a 0x7de18c81f69423 0x4c3c2810b1421 0x7da508c00f0012)) (q (w 0x1cf439d81f78306 0x318c3ad856b0aee 0xbcc00780090026 0x159c595873a992f) (w 0x4c64b885b0abe 0x35ca64bc00f0012 0x18dc64b883b057e 0x325e5088ccd10e6))) (q (q (w 0x57c6b9c0d51025 0x35ca742cb9310a6 0x9b418c8d7105e2 0x94450880db0f3a) (w 0x24160873b10ce 0x15226b9c013001e 0x1ddc3c781cf0732 0x6946a186f90d12)) (q (w 0x215c2ac87910b82 0xc6443382511ae6 0x284406d879d10e6 0x3c00482c10e76) (w 0x38c46a143998026 0x15ac3c8873d1ae7 0xb0439d83990abe 0x21bc06d879d1d0a))))) (q (q (q (q (w 0x21cc5088319192e 0x4c369874f199a 0x332a1ccc00f0012 0x20da369cd431832) (w 0x284618c86d30aee 0x1e1415c822f112d 0x8be00780090026 0x8bc50885751095)) (q (w 0x1e741cc884f10e6 0x4c004800f01b6 0x164179897a912f 0xc5c189877b01e6) (w 0x332c4ec877110de 0x15d43a7814d0da6 0x1cec3c2826d034a 0x225c3b682c10572))) (q (q (w 0x14ac1cc884f10c2 0x2400780db0f3a 0x225e4358df90026 0x21ac44b856b10ad) (w 0x1d3c2d4873c912f 0x2e4c2bc857110a6 0xe6442788610582 0x21141178c6310de)) (q (w 0x3c43580db0f3a 0x225c43380130012 0x1ddc3e18e708b53 0x6946a186f90dfa) (w 0x8bc18c85a90e76 0x3c06d879d0b82 0x225c43380130012 0xbcc19c422f90d6)))) (q (q (q (w 0x25ee2698c888b53 0x16fc2d4886f16b6 0x15bc3a7836b0a92 0x29843838a9f10ae) (w 0x1bec4b986890eee 0xe644278d430df2 0x36c3ce822f0eae 0x4c12881a510d6)) (q (w 0x225c433800f0012 0x28463368c6693b3 0x60436e8b1114c5 0x1b3437381cb1b56) (w 0x6941368861108a 0x30661b58313062e 0x15242df897b0cd1 0x25ee1b5896f13f2))) (q (q (w 0x35344b084a11691 0x257c53b84d500b2 0x17f43018853083a 0x15242a386750b86) (w 0x25bc4fc897b1436 0x1d3c1b58c1912e6 0x21bc65a88570ade 0xc4418b83131422)) (q (w 0x7cc0d2825113b2 0x225c4338861108a 0x1d5c1cc884f0a7a 0x21ac06d879d045e) (w 0x3c00480130fde 0x1e2c2ff8c6c92c3 0x166420e85f308e2 0x214c33a8cde92f7))))))) (q (q (q (q (q (q (w 0x219414a85bf12f6 0xdac4b789f916ee 0x188461c42958622 0x36dc62685ef12f7) (w 0x1b9c3b287890c7a 0xbcc2cc82950f52 0xc441898a1110de 0x14f4433884503e6)) (q (w 0x35ea14ac52504da 0x31446db863d0efa 0x27ac4ba8419082a 0x1c1c38486a112e6) (w 0x211417985a90b32 0xb8a4ecc26d10c2 0xa544ec886f0cda 0x15e42b8874f0e7a))) (q (q (w 0x258441b82c11486 0x36c3ce8399109e 0x8bc3ab889710ce 0x2400780130fde) (w 0x38643c2429590d6 0x5dc1178757052a 0x4c004800f10d6 0x15640a6422f8fde)) (q (w 0x2cac43782958aca 0x8bc42d85670e76 0x213c06d879d112e 0x4c3f7886b0732) (w 0x34aa117c00f0012 0x131476043998876 0x225e1e58dc88fdf 0x138a4b0c3cf0951)))) (q (q (q (w 0xf541e044e3934e 0x18c451c49a78a36 0x28e61288e8e93b3 0x14ea521c4570781) (w 0x5ce0bc81730b5a 0x27a2294c4c50a51 0x103c5a945ad87e2 0x5a207c1570812)) (q (w 0x28545104a7785fa 0x1fbe3f7851a942b 0x18342ea838d0901 0xe32510c6670cd2) (w 0x12f458e4b2b87fa 0x351c24a8ae6963b 0x302a24ac9910b82 0x20ea5a4c2e705e6))) (q (q (w 0x306c4a24b53984e 0xe045218a6a9833 0x3c00480130aaa 0xc3a521c17902ea) (w 0x1e12535cc0b01c2 0x5dc009831917d6 0xc440ba800f0012 0xeec1da89d882ef)) (q (w 0x2f5c1dd863493b3 0x302e22881f91a82 0xdd62a183750a81 0x30ba2a0c71b06a9) (w 0xc4376471b893a 0x2d4a018c26d0dce 0x8ba5a9c2f305ee 0x139c31a4c1b82c6))))) (q (q (q (q (w 0x11445eb81f91816 0x30be1ea851a9817 0x198c31889a71651 0x309a4d3c67509de) (w 0x1654633c00f05ee 0x269c43981770c3e 0x306c4298cb51076 0x130c29f459584a2)) (q (w 0x1654437867b1486 0x1cec2b28c5f0702 0x214c2ac873d0ace 0x2400985e71836) (w 0x33fc2f1453f801e 0x130c6f0459583e6 0x38e42ca85db0782 0x5e42aa85590cf6))) (q (q (w 0x13bc62543c182ea 0x1902261c51b0a42 0x179c261849b18ce 0x166460d885303e6) (w 0x1e2c4ba8cb51076 0x7ce12885bf1ab2 0x21cc5a481770671 0x1c440f986750c32)) (q (w 0xf044378d590f2a 0x94429f85550b7e 0x156439e85670e76 0x214c0bc81750bce) (w 0x3c00480131836 0x2b044cc8d5882ef 0x186439d8b4904a2 0x21cc437861f0ace)))) (q (q (q (w 0x306c42986750cf6 0x16fc00780090026 0x134c3f7881283e7 0x3c43d08159065e) (w 0x25bc3c2811b00aa 0x1d3c15986d70ece 0x20ec3ca878b0f12 0x32d46ac85650c36)) (q (w 0x2184422873b04a2 0x5dc427822f023a 0x156439e81f30b7e 0x240098c1b10a6) (w 0x53208dc567001e 0x21bc0f9c5650ace 0x5dc42785590236 0x7e40f68a6a8237))) (q (q (w 0x186428f41ed9076 0x10144378cb503da 0xff439e814d0e76 0x15642b285670716) (w 0x5dc427811b0aaa 0x306c429817902ea 0x46e00780090026 0x13040bac159002d)) (q (w 0x36b427b851682ef 0x19d44ec857d02ee 0x9440d28b0b10e6 0xaf4159873b0f0a) (w 0x306c42985e703da 0x4c08d8791045e 0x21bc295800f0012 0x374c2f741798502)))))) (q (q (q (q (q (w 0x7b62cc85c10c3e 0x33444c8831117f5 0xe43d482b71406 0x2b043c28221049a) (w 0x318c4e981ed1346 0x21846b585c10c3e 0x20dc179811b0f22 0x3c0048013196a)) (q (w 0x3c45d08ba283f3 0x2f5c228884f06d6 0x15e43a782f3108a 0x1e4463882b70f0a) (w 0x21cc33a822f0236 0x20dc60d885303f2 0x4c0078009196a 0x187450b8ac08443))) (q (q (w 0xadc3c2826d0442 0xbcc60d885318e2 0x240098cb5106e 0x1e740fc8873001e) (w 0x24009886f02f2 0x3c5a94179801e 0x19d42608e1683f3 0x5d460d88530443)) (q (w 0x3c0048013045e 0x18640bb851a865f 0xc443c284d31406 0x213c3f0872f07f6) (w 0x7e41978c0b10e6 0x1d3c2b8873b04a2 0x21bc0bc88570ade 0x1e441178c1b10a6)))) (q (q (q (w 0x3c00480130236 0x2e1c0f38cc082ef 0x12fc33d82b30afa 0x3a54146853682f3) (w 0x5e4161432f8cf6 0xe4c19786450ae2 0x46c117811d0bce 0x214c0bb867b1726)) (q (w 0x179c6f5411b9836 0x19ec08d884b0ade 0x46e60d885302ee 0x23a20bbc4b10a35) (w 0x3c00980090236 0x5e608289f68237 0xcbe278811b1d15 0x46c1a4834708f9))) (q (q (w 0x33bc0b18bbb132a 0xecc1dc83bf065e 0x18ea197c4630236 0xe54296438b8b3e) (w 0x130e1b489e88783 0x11e229fc71f06e9 0x15bc436459589de 0xee41df87d5196a)) (q (w 0x11822f1c11b0766 0x1f4c3a9472f8982 0x46c1a483450bc6 0x361c2fe88f08bc7) (w 0x16640c186f1158a 0x118424d856f0e7a 0x1bc608d83450692 0x1d4c266815f002d))))) (q (q (q (q (w 0xd241a284610de2 0xecc1dc85e319de 0x38f4474811b077e 0x46c1d983b9077e) (w 0x38f42bc88e88bc7 0x46c1d983b9077e 0x178e2f1873b0de3 0x1e860d285650f21)) (q (w 0x2e7c61c83c51b19 0x1ddc3c7852d02fe 0x1bd437c876715fe 0x314a296c5990676) (w 0xc5c56b817f030a 0x1ce450d829704a2 0x1e8419787870676 0x1bc42b287910e76))) (q (q (w 0xecc1dc83bf1c7a 0x1884311852d0236 0x1cf42cc86010bfa 0x15943c8873b0ade) (w 0xefc71e86f10faa 0xc5e08d83b30772 0x9cc0d984690535 0x61450d86910dbe)) (q (w 0x151c297837302fe 0x1bf44fc87690b8a 0x1ed43d487af186e 0x1e4418b8525158a) (w 0xcec39c87a10aca 0x1cf42cc86f10e76 0x1e1c71e87d50ade 0xefc1d983b9065e)))) (q (q (q (w 0x4f40aa41b38236 0x324c0f58237061e 0x186c32d865d054a 0x15bc16c86350aca) (w 0xacc13b86170de2 0xefc71e85e30f3a 0x46c1a483b30772 0x32b40bd8aa50696)) (q (w 0x1ebc3b485650f22 0x9dc30b861d158a 0x1cf42cc81b30f0a 0xd241a587d50ade) (w 0xecc1dc83bf1c7a 0x18dc2f1879d0236 0x46c1a483450d3e 0x1e640ad8cee8367))) (q (q (w 0x1d4c06d87d3184e 0xefc1a483450366 0x1e7408d83b30772 0x27e467a41b38bc6) (w 0x31c4677427392de 0x36c3cc82bd02c6 0x46c1df83b30772 0x2b142b8886c85b3)) (q (w 0x2b9c3d484610936 0xb643ab861f0b82 0x159c3c8836b0ea6 0x36c3cc80f10366) (w 0xcbc3c383450692 0x46c1df83b30772 0x33bc0ad801685b3 0xaf416c8b9301c2)))))))) (q (q (q (q (q (q (q (w 0xecc1dc80db0f32 0x1e6216cc11b077e 0xc5e06d830f82c6 0xa9439e819d13a5) (w 0x1d5c613857105ee 0x186c3a98c7105be 0x185c18b8cef1726 0x1e4416c878504ee)) (q (w 0xd241a582bd0ace 0x46c1df83b30772 0x18d40fa8c9285b3 0x3474638861705be) (w 0x3a443c282b304ee 0xb7e39d834b0a7a 0x156463884350c2d 0x2af218bc2b304ee))) (q (q (w 0x156435d873d12ea 0x1e4418b878510d2 0x126c3a98c2705be 0x1cec1a584610fa6) (w 0xd2406d879905b2 0xcbc3c381b3068a 0x46c1df83b30772 0xb640b18cee85b3)) (q (w 0xecc1dc80db0f32 0x21b216cc11b077e 0x14ea16fc5990ab2 0x18f218bc1950b7a) (w 0x25d43808cad0506 0x187c70087730ece 0x2e8a234c5250b32 0x38d43bc452d9a0e)))) (q (q (q (w 0x17843358b7709a6 0x26d4693860f033a 0x1e1419582b7136e 0x39c3c8836b01e2) (w 0x2eec7178d7e8a77 0x159c3c8852d0a76 0xcbc3c383490676 0x1cf40d983bf0772)) (q (w 0xd141d986370ae2 0x1e7417985e70236 0x159c3c8452d85b2 0x14b43ab84690a77) (w 0xcbc3c385710e7a 0x46c1df83b30772 0x11a616c879d0366 0x33146778e0d0ead))) (q (q (w 0x159c3c882c11726 0xecc1dc832f0f0e 0x14b60d9811b077e 0x134c458849b0e85) (w 0x18ac336848f0ae2 0x2e4c6778e0d0eae 0x1e1c2b387910bce 0xefc1d983b9065e)) (q (w 0x39022dec1b30236 0x1d5c508862b03ea 0x1bf469c8d330622 0xadc3c28cb10e9a) (w 0x179c29687990b7a 0xdac3ce83490696 0x11a43a985670f22 0xcbc3c381b305b2))))) (q (q (q (q (w 0x46c1df83b30772 0x14b63e98cee88d3 0x119c5d1872f14ed 0xbfc1fd89f919de) (w 0xd1419d85c11c02 0xee419787870692 0x1e7408d83bf0766 0x3922dec1b305b2)) (q (w 0x9ca2f1ce2f0e5e 0x1e6452281b900a2 0x1ea43d785c308ce 0x18ec4cd830901aa) (w 0x1ce4230849b09a2 0x17fc1a483450676 0xd4c1a7844b089a 0xdac677841d153a))) (q (q (w 0xecc1dc832f0f0e 0x1d4c2cc811b077e 0x1d5c2f181b30c06 0x1d4c2b8873d0b7a) (w 0xd141a482d908d2 0xc3a028c53b0236 0x177c3ab866d05c6 0x1e1c02885670f22)) (q (w 0xefc1d983b9065e 0x14429681b30236 0xecc1dc8345077e 0x2732028c11b0692) (w 0x48c3c2858d09ee 0x4cc0728c710572 0x20fc436831703de 0x1cec3a9801705fa)))) (q (q (q (w 0x1443e983b90f3a 0x179c1a583b305b2 0xd141a4872f077e 0x353c14341338236) (w 0x1ed43d48a8d13f2 0x1d5c30f85c10c7e 0x21b42ac87910266 0x126c3a982fd107e)) (q (w 0x1cbc23087d3002e 0xcbc3c38349068a 0x46c1df83b30772 0x14439d82d90f3a) (w 0x1a7c18440178366 0x2543a9861f05be 0x177c26d87910ab2 0xe4c1a483450eae))) (q (q (w 0x1074197878700a2 0xecc1dc801719de 0x4ce0d9811b077e 0xd1431b8d7f061d) (w 0xecc00b8cef0692 0x6e608d83bf0772 0x7d413f8ce3061d 0x185c2ac83251422)) (q (w 0x1d4c04a862b0cda 0x5c67781330372 0xd2c2f382d900a2 0xee419787870692) (w 0xe4c08d83bf0766 0x170442f40178366 0x4ce00b88e880a3 0x6ce2aa81b70b05)))))) (q (q (q (q (q (w 0x33a20dcc4f51b3d 0x139c67441ef89da 0xb7e2ff847084e7 0xc264a28d850dbd) (w 0xc5e07e81070ec5 0x22b2192c6751c2d 0x2c00b434b81c2 0x10cc60e80151856)) (q (w 0x146c0f3852109d2 0x1a429340178cea 0x11a60ac883288cf 0x27ac4ba8ab70bf1) (w 0x14b62fe863e88e3 0x14ee217843b1785 0x22b42c1c0e108d1 0x16f635b858d901e))) (q (q (w 0x178e4a08e911209 0x203a301c163101d 0x28d22c1c6b70b06 0x255c4ae825105e6) (w 0x36c2307c67f0cf6 0x25744ab82f304a2 0x196e5a0856b0c6b 0x196c33f867b0c69)) (q (w 0x6640ca82170426 0x2244140817b004a 0x66231ac89100c2 0x241432dc0250ade) (w 0x18d6140880f0c6a 0x256c31a8603124d 0x18d6136869c8c07 0x197605b8403015d)))) (q (q (q (w 0x94441982f11b75 0x15ac4ab80fb01aa 0x224406c819902f6 0x2a0c419469d8502) (w 0x1a7e17982f112ba 0x84c34f817b149d 0x84e1408195042e 0x255c10bc2510395)) (q (w 0x84c37686890ad6 0x5ec2ac8941034a 0x84e14081991122 0x293c34fc2f107c9) (w 0x9440e586cf13d6 0x1ade44881a512ae 0x1bc605780c91b11 0x1a240b287e902da))) (q (q (w 0x2a541798a4f0dda 0x22440d286b70bce 0x1ade27d8b2482db 0x84c0b685591281) (w 0x6640ca820d042a 0xae4463828102f6 0xdac531416d8d3a 0x32d44ae4199834a)) (q (w 0x5b6012816c8d3b 0x13402f86f10fd1 0x84c10682150c1e 0x196c0128905032a) (w 0x249c448828102f6 0x36ea0cac26d02da 0x255c12880d91426 0xae44ae867f05e6))))) (q (q (q (q (w 0x5ec4638b8319c6 0x5b60b689271122 0x5b2106c2510b51 0x5b64ad8603032a) (w 0x36407d8de9024d 0x3ee0b6895b0582 0x1d5a0cac52510a9 0x66a109cbc5019a)) (q (w 0x1fa401282130ae2 0xa040ac81611066 0xa143008ac0804b 0x1dbc3b58a8d0f62) (w 0x36820cdc599195a 0x944ad42138f6a 0x16f407d880f02da 0x12c425e8d66804b))) (q (q (w 0x11fa07dc51b0a3e 0x303a0b6c4070816 0x12e4005421580c2 0xe0457945bd8996) (w 0x183e25e8e128c07 0xd5a32dc2fd0515 0x60c0ca4357878a 0x1bc62738b24832b)) (q (w 0x280239dc4fb0345 0x1e8629287f7034a 0x17e43d083530061 0x31c449247a184da) (w 0x57441847d3998a 0x3543a980650fce 0x2e4c0938b3b0192 0x36406487530202)))) (q (q (q (w 0x18345b341019726 0x199c1508a268fdf 0x13bc33a8c710fde 0xec41dd84d08fdf) (w 0x2ff41bb800a89a3 0x212e25189c4908b 0x1f3a430c3190fc1 0x12c43cb842f02ba)) (q (w 0x13dc502851b097a 0x22841288861115a 0x12c43cb48f18ab2 0x147c28d842d132b) (w 0x229c4d3c60f130e 0x205c46f861911e2 0x264c6a348f1935a 0x269e33f89a6939b))) (q (q (w 0x276646f8c791a2d 0x23c24fbc11d145a 0x22ac08e8a2d01aa 0x104c69048f184c6) (w 0x16647478b5111be 0x237c583878a9403 0x146c20984c11b1a 0x280445684f7140a)) (q (w 0x22ac478889f0b32 0x94408e8a2d04c6 0x186c4d689a7114e 0xbac0ed818c9403) (w 0x190400c820518a2 0x25d40e781cb1b0e 0x1e543c586fd0dae 0x76e0d282511b1a))))))) (q (q (q (w 0x1abc6f7860518a1 0x72c00c818d0d8a 0x1bf436b89f9039e 0x69412887950f12) (w 0x10ec21787968033 0x25c019829c840b 0x25cc35680a70666 0x2140e586cd0daa)) (q (w 0x271c07c4033831a 0x69414b829d0c0a 0x1b344b989f90666 0xcc0e780030002) (w 0x226410287cf00be 0x1acc35386c50ade 0x120c0f486af0d52 0x11d461c85c30b8a))) (w 0x228c44a82eb0032 0x104c0d282510a56 0x3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12505390591189782728650027701991338352514525286710034747850776),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,9408961005855583207625),(15,936845489248256133),(17,71335072983970160288530573),(18,17047003262),(20,108313439436965),(23,1139537711398584407),(24,93393320049403090404974596),(26,1612345298024325127),(33,1035941177416278159),(37,7305658333200229924999),(39,1261055727171215367),(40,108203546837467422681391177),(41,77380587588826833874542796),(42,10920927381589449711621),(45,900803498021822473),(46,1117002668414541833),(57,9372085527155850346583),(62,1117003217700716560),(71,92368641335345),(74,1139536063473451095),(80,8781650092566125265031),(81,113260906021007),(82,9445872500153563643956),(92,1932092072588951571),(94,896324638614970502),(96,1491011),(97,100067639189659),(116,1396149973036507155),(118,2150098843603716468584700197396484),(125,9445768917363543572679),(128,1121520014622662780),(141,1335409),(146,109961632555080),(149,1270067325613342747),(151,950363987262095510),(153,80273342496881),(161,139102650998985),(163,548888),(165,9187302802008508219542),(166,9335174022961997086807),(180,421967749017621098016838501415330152333316),(181,1040449724912705683),(182,131406069620886),(183,163281503690788),(184,9445872508950931800237),(185,1139543212245418147),(186,702641815212294169),(187,140752589668571),(188,123709488152729),(197,3969679664935280474793129573946818688950059052),(202,3800484180133484576809),(203,905324691513876630),(204,31133049917338539434254358),(205,37783101291044111051563044),(209,125908712800453),(213,487341180580489076776048147448436835418128),(214,10846928735012546469894),(215,16644251799),(216,10847144912193109417990),(217,5030631864864080937448332884230327),(220,1013423726082072711),(222,1040432131183337622),(224,33249260523574189116170278),(225,1035923583082487942),(227,130868507639794965915516969),(228,1121523315841466464),(233,126455716831369),(234,1387177408666705956),(237,170159960996672405284630594661785352437801),(238,810734253583138868),(241,13245334269153927553118),(243,140752589652175),(244,1769972931565568044),(246,38388006967746293205008432),(247,1013428127752904839),(248,14093884496543895789647),(249,1139547610426409047),(251,38387195256940211869229097),(252,10939768893),(253,123709488234653),(254,102266259734690),(258,8302016732799110881332),(260,1603336999258267693),(261,130870204740245898366582796),(262,11806479219254102499369),(264,123155571064928),(265,1945623765749301301),(266,89464311009554755215458329),(267,1333127614860410916),(269,77380587633858430155210914),(272,140204444491933),(273,14094753694022032130095),(274,886396201694690895436865437737),(275,1612345298024652847),(276,3992146471252161624255490651304732565120294978),(278,77380587633869427754893521),(279,1335320),(280,860289795288826018),(281,72543223797123918272233608),(286,131957436235919),(287,7010555477762455486575),(290,38387896287284599256899625),(305,1139547610023362612),(306,10920801280799883427865),(307,131953274978448),(308,1148557009912176828),(313,1013430327111729287),(314,77078356138405333248000157),(317,123157382332441),(319,837769598330101906),(330,1139547610425917527),(337,7181353014),(344,238048294379556),(349,517249969381994377072934743620515988398126),(355,1121523315841433672),(358,1396149423549374502),(360,130870721258093759498174490),(362,9408979025202968428596),(363,138003609215111),(364,9187293780513253261425),(366,596755109204193318312871075976),(367,1540298698364862486),(368,140200014946457),(369,140754199847065),(370,1121500773102297223),(380,6247244621162532862840330309050374),(383,38388006954235494054682697),(385,16644276376),(386,1139514621251829917),(387,851279847053607069),(388,1000371008844342418965220769836),(391,684627416702812257),(395,7896030706402270937174),(399,11437553313092724973609),(400,105015642783906),(401,1148522920622260386),(402,140204444491996),(407,968354193227153521),(413,80273342496835),(415,188022797295683),(416,139103120875677),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,139648513851444),(426,1459208065542299652),(427,1459221260285812740),(429,9335083938325132976273),(432,115465033918153988346667033),(433,1026932878649892996),(436,13208377720165357969481),(439,13208332681418627137543),(442,886463599641378489965073776712),(445,1040455223679312073),(447,1040432681274671254),(451,8523395679379461947524),(452,1035945575865450695),(453,14020088513050473889869),(454,1035941177416278150),(455,1035945575462789254),(456,1035945575865442438),(459,10920936384940078211079),(460,1013431975707648145),(463,100066027905078),(464,196266852524068),(467,103374632023873477340020758),(471,15053020595190753755202),(473,923326993851793540),(475,1153061709118447799),(476,932334193106534532),(478,12618144960200965808201),(479,986377388634980484),(480,107598382897339361682595911),(488,129661463572743782413180940),(496,130307229204685),(497,7870515798429769397531877688434732),(498,139648245415964),(502,1657386791655301168),(505,1657386792527716423),(506,15237582624165011775561),(508,1842030525603495980),(509,4685981958111276752969),(511,5152328794134201801638031211503752),(519,9408839394920540651670),(523,123314603042287727034376258),(527,8892253978219175354504),(529,13577312605487772336145),(531,2271892347914856037619194541916176),(533,1117025213370474697),(538,628949711544901366863113920680),(551,1121523312083140648),(562,272377941987911969985345806358),(563,936859233143586951),(564,139648446742553),(565,123157449801756),(567,1540300897656692758),(568,126035128835757662777286697),(570,1657386792661942313),(571,2150098843603716459575852614696964),(580,572019282264440880),(581,124826092304153396034289690),(583,77380661420845722727334094),(585,1616862088905768998),(586,68625127698899583332016240310006505542),(587,123709488177287),(596,262472305979671133941301526556),(598,307041169708493860410606764060),(601,1153060607929073883),(609,3991987215781190081523141789265487285484634156),(615,1148557009844174920),(616,1135030266232430748),(619,119688342092277903713206338),(622,277331515939669825596911108140),(625,262472306053458114634320543810),(626,311992929976338370547801489474),(649,9408843893572164288564),(659,936828446482432135),(660,1013431975708008605),(662,1711436584522055740),(665,13134644792563807584292),(667,1153060608197533884),(668,279807698139001512914401493030),(669,9371959419221404950654),(671,983032594112195068440603115592),(672,1837510434241421316),(674,3948067158065498464297),(677,7379269648765816537155),(678,15302680775),(679,109961364119624),(680,16644251676),(681,34156213174254881468891177),(688,1153061709319733421),(689,9187518981938320146584),(703,16644243553),(705,139650124464180),(706,1333121018059104264),(710,139648178307124),(711,210015244632123),(712,12101424440460393652249),(713,1153060607593316540),(714,1148541614467727558),(723,13429734148748914294828),(724,1441220604396478512),(725,307042076661112988414421516332),(726,2150170653798176453410861072367660),(728,77380587593335930254500013),(732,4549872033103966266778950729439387015143039042),(733,4685909891718528278550),(734,121509860581509),(743,277332120402588641210264829996),(744,99143871148963304418385990),(747,1148557009912471759),(751,4685981958111478079561),(752,1080995317645164718),(753,628943060570866151695617171481),(754,1144045712428351662),(764,11363649245956354228265),(769,1040455223410835663),(772,1612358493171146819),(775,140753663434957),(787,1720444882952609847),(788,262470492037476336092465086468),(791,1000348642941862232041174974470),(793,9445881505701738938530),(794,26296830048980065459666969),(802,9445872508401713160392),(808,7748194942240954539450896461873196),(812,208915598762037),(813,1387177408263913501),(814,932341889620869256),(834,76473708756679523212951740),(835,1463706163987136516),(836,3481897),(837,15237379927543069720595),(838,1787965337157812228),(839,1148550411231920273),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,684620819028484120),(844,1878069770264739893),(845,1148550411231920335),(846,76776087272057784441937961),(847,1143998426447847477),(848,4169450593402741030960),(849,1860056471401062438),(853,77380587539285585618550941),(856,124826092160020613624643610),(858,14757638466543202484230),(859,14698602646),(862,3514649),(863,3547417),(864,3318043),(867,1153061707439792191),(869,3252519),(872,3449129),(873,255046176679795871702692831273),(875,3547433),(876,16980517089),(877,14352044320389790793794),(878,1783483730447679532),(879,1819512527466643500),(880,3449175),(881,14499618272979467206722),(882,14794766178158820032578),(884,8892267487367984693388),(885,98966516277300),(888,123709756727446),(889,15053034108739421585474),(891,3137847),(894,3547447),(895,14942340130748496445506),(896,1878068121400131634),(897,1153060606586691772),(898,1400689311288770615),(904,3547457),(905,3219805),(907,3252549),(908,3318085),(909,1711436585126076507),(911,3252551),(912,3318087),(915,1481746407194722384),(916,3481929),(917,3514697),(919,123709152592029),(920,3318109),(921,14610298737421724516418),(922,1013431976714641553),(923,1657456611449118793),(924,80273342496875),(925,1031446924644434117),(926,1026900988382969956),(927,9482761497890326970464),(929,279805582297442758076450619465),(931,3137879),(933,1544804499565822014),(935,900800198816596040),(936,1992356458997280194564),(937,1134987379439861884),(938,12876304794493026664514),(939,1143994578694602878),(940,12618036865013211799574),(941,1080944183911415920),(944,1661881595122647120),(945,963850593599782998),(947,3416421),(948,3449189),(949,3481957),(950,140204444623032),(952,255046176679795866753950859272),(954,3449191),(955,3481959),(958,1711436585125773371),(961,123709823770769),(962,819735405523927094),(963,981902380337037398),(967,3481969),(968,1035908187637710950),(971,981897982156111924),(972,684627416702812184),(973,1008886589873487968),(974,810728206269186100),(975,657604719426961424),(976,255046176163273525740431646761),(977,8855337958878606925848),(978,1153060609002791112),(979,126039962567322489535766569),(981,89464237222577360865640473),(982,138548934582325),(987,3137845),(988,6247244621162532862840330510188548),(996,2515281262251981717995589676318748),(997,6247244621162532862840330510475270),(1001,1148554806526181472),(1002,136354073264332),(1008,38388006967746290587762736),(1014,1035946125218201747),(1015,1148554809278390455),(1019,13134545706772720951337),(1020,1337628469735735332),(1027,1441214007326769193),(1032,118209647927324),(1038,1116993323170717828),(1045,1711436585126060123),(1050,4612235513113841639501),(1052,77078356174451172697350306),(1054,125354795368545),(1055,4612194980714644938793),(1056,1153045214430568593),(1057,122060489285767),(1058,8043748802220925706402),(1059,4686035996358532849689),(1060,1540278906014343187),(1061,689119468974743604),(1062,12618036865012607426579),(1064,21104030009139818081447655068085469228),(1066,3726683693039764258852),(1068,108210298332287599078989862),(1070,14094316844858177626215),(1071,13208364209366475923529),(1072,38388006967746290453504048),(1073,169333179736117),(1074,13208364209366677250121),(1076,10330568534580795875353),(1078,1026940575633997924),(1080,10846928735012546469897),(1085,1148541615004549255),(1092,15089828501747556081668),(1099,1477231810236194886),(1106,1711436585125765173),(1111,69521425950599287018160262),(1112,77380587633869427754893516),(1119,517249969098023311461261407400700556984364),(1125,92369245487144),(1126,7932928714642126086279),(1127,13577366650332836864017),(1129,8486403092793753395252),(1131,983027757818548728225922727940),(1133,8855473082259450224692),(1134,15101255863),(1135,98966516506685),(1136,1540282755445891091),(1138,633901773896658357116427010258),(1140,136349240836228),(1142,6752319063033396625460),(1144,75264081893208058164879412),(1150,14093884498193834369118),(1159,1441220607819104301),(1167,1657386792661942317),(1174,14905478176593219559468),(1180,1013423728363749521),(1186,1819524075560099884),(1188,8191282214715092287632),(1190,945894393560868001294238400574),(1192,115465624213973144219205694),(1199,12618036868861838114889),(1200,269902968640626434001976442908),(1201,9335178537559155777589),(1202,828762948898250902),(1203,1720444885033271358),(1204,38388006967723750465134645),(1205,126454038577249),(1206,1148536116574019782),(1207,3383639),(1208,125908847091913),(1209,3383607),(1210,3416445),(1211,1589839396126556220),(1212,1878069772278267964),(1213,2535605767862373051751216791896108),(1214,1153061708313116883),(1215,846777897163571333),(1216,1396183508611162134),(1217,1860056471401062422),(1218,1612380483202375750),(1219,1013432525396541492),(1220,1540282755446104086),(1221,1396149973036736534),(1222,131951865233505),(1223,140202162667673),(1224,3383679),(1225,3137917),(1226,8302030241950336450612),(1227,1013428127551529110),(1228,3121521),(1229,37783433377478385121067088),(1230,981885336094474395),(1231,1148557009912430812),(1232,8707854093673433104436),(1233,1612349146651205702),(1234,3121473),(1235,1121528813467369524),(1236,1148557009912299708),(1237,6247616059698610531864942471454761),(1238,101715093651496),(1239,1153045214564843677),(1240,33249260523596731722121289),(1241,5192923331756370241040753789149225),(1242,1148519072331514006),(1243,1148519072331612310),(1244,110511119958040),(1245,2629941),(1246,9371914347487110922366),(1247,1026935627428962436),(1248,123709488251030),(1249,8377207150223629689048501349703702),(1250,10268082204),(1252,123709152665801),(1253,1148557009912430780),(1254,14056991010046415265854),(1255,1720444884831944759),(1256,3137857),(1257,38388006967746293205008422),(1258,103915929854108),(1259,833251703238492188),(1260,54407417838835188703658039),(1261,67102135280663800927461526),(1262,9335183030162929844424),(1263,4685981949314176983088),(1264,3023207),(1265,100065826226228),(1266,9445881507354093740240),(1267,1607847196626649136),(1268,262470492037476332793191841836),(1269,3416373),(1270,9445872508949925167261),(1271,118211594494087),(1272,1139547610426384537),(1273,169876224393224),(1274,140754468741342),(1275,41375974060287749998137006927796469812),(1276,3383655),(1277,15101288656),(1278,92369245184040),(1279,950360688727212182),(1280,77380439947293857011171380),(1282,140754602959056),(1283,38388006967750141026107440),(1284,38387564232372776082063408),(1285,4686035998005652791334),(1286,38388006967750141495722032),(1287,633902378470253114877692625053),(1288,77078356174462170967818414),(1290,11400659863431165681693),(1291,209460992057394),(1292,1004420927826411592),(1293,1396163716931960851),(1294,1391681012522254396),(1295,4612235508163488948260),(1296,42540468476322859470383818767812706438),(1297,117658213949526),(1298,13577312604386918735920),(1299,14899929238),(1300,3121463),(1301,38388006873147058443141158),(1302,1121498015665127448),(1303,169328817659957),(1304,1396185707164614694),(1305,85772108308504),(1307,34155880916661281571020838),(1308,38388006967745190941876265),(1309,76775054650753708889129102),(1310,1400688211777126460),(1311,37783433282875301464260644),(1312,2271904730338006202848682145497134),(1314,3449161),(1315,1153061709319880926),(1316,38387896201690914952200230),(1317,1013430876330508438),(1318,2150190453584585897409895756611588),(1320,11990861078954968186946),(1321,1603349094557589540),(1322,12618144956902162448454),(1323,139102919516317),(1324,1396149973036736550),(1325,7674768858908179153032),(1326,13134536697924198768681),(1327,3121495),(1328,3514711),(1330,10920927384338698674214),(1331,886420685468218481171663208511),(1332,1396185707164639270),(1334,1711437685778513980),(1335,824256599484973119),(1336,563008784071827497),(1337,1711436586065731629),(1338,24181209932205710035435528),(1340,140754468610253),(1341,8855464086055177527368),(1342,99135717629532080812924953),(1343,945824577910313307724025806892),(1344,14020088513049064480837),(1346,846777897297813668),(1347,1612356293946564646),(1348,38387564200847577482453030),(1349,1080994217999245484),(1350,3547445),(1351,12101573072442572193860),(1352,940942028867029695485570416676),(1353,9482747975546707083364),(1354,1157562001888608368),(1355,1148557009912447183),(1356,17114554525),(1357,21103786620225480697445307646606786604),(1358,32644723813294625893433412),(1359,10920981453922841731110),(1360,1008890439305035872),(1361,900799097895395409),(1362,1121499673590669476),(1363,1121500773102297238),(1364,1720444882952634419),(1365,8301953676907440742550),(1366,1153061709319880894),(1367,10470162529),(1368,963856088674517017),(1369,77078245453459833969107097),(1370,4685909891718528278553),(1372,1481753003056136245),(1373,139648245416033),(1375,118211594215559),(1376,14020088513050473963580),(1377,138548935098465),(1378,14020088513050473963612),(1379,15237582624166085640230),(1380,14899929223),(1381,14020088513050473570349),(1382,38388006967749042118574128),(1383,3210012724991399206937),(1384,123709823836368),(1385,15101255830),(1386,1013430876867518663),(1388,123155772080153),(1389,123155772538976),(1390,1121500773102272665),(1391,1008890435613466677),(1392,124825391327875845084078121),(1393,10920801280799883444249),(1394,1612349146651058246),(1395,15237506057473788264470),(1396,12101573059248230899720),(1397,1085481871150817416),(1398,14093884496544566927454),(1399,14130701413051953504329),(1400,1607853794636169276),(1402,92369178075176),(1403,123709756727494),(1404,14430027926),(1405,1153061709118447806),(1406,1062975421307985957),(1408,60150848751903525773131908),(1409,314470321470415540720478142508),(1410,1612345297018077222),(1412,8781474434586324025489),(1414,569517405582540486678446145689),(1415,569516195697485668369336287366),(1416,14647106643980540108804),(1417,1855545176266244144),(1418,101166278189191),(1419,38388006967746293205270608),(1420,34156213174254881670037540),(1421,1612356293946564678),(1422,140752589529289),(1423,77380587588826834210095305),(1424,238052656472117),(1425,15237474527328594370598),(1426,122060489285782),(1427,1153054010859307215),(1428,140752589611216),(1429,1035942826683719814),(1430,1153054010859249871),(1431,1153045213625295005),(1432,1153045214564933789),(1433,1153045214363574429),(1434,7748727289405614060789395989651518),(1435,140754199945369),(1436,69823399128553619046416534),(1437,101165338640517),(1438,8523251547150365376687),(1439,16644276249),(1441,9445872513900143747260),(1442,8855401035659521876039),(1443,38388006967746292735410224),(1445,1022420481855627428),(1446,1067447680156934276),(1447,1013430327111630998),(1448,38388006967749041380261936),(1450,8523224525002509566087),(1451,13208364209365737611302),(1452,67102135271651103778979985),(1453,1148557009912447198),(1454,1135011021691650204),(1455,77077507516117049700319382),(1456,9335178530961348853917),(1457,314470925933248783541657018376),(1458,1612349146651205670),(1460,122060220588185),(1461,828762947891413055),(1462,7748766889280406320438368174661726),(1463,13577375657532561612848),(1464,131951059410985),(1465,13577312604386650095633),(1466,8892344050210917417096),(1467,13208332683068834390054),(1468,16644251745),(1469,8855121781692070961176),(1470,9298239956233342033961),(1471,124258908258427),(1472,1657386790648406055),(1473,1139547610023387289),(1474,140752588628061),(1475,1153060608197492955),(1476,1720444885033402430),(1477,1135007172124975158),(1478,77380661380303427791585442),(1479,1135033560404377661),(1480,569514685130579030131716055190),(1481,139104932864184),(1482,1153061709319749822),(1483,1657456062096048176),(1484,13134644792563942072388),(1485,108203546837467422882455593),(1486,13577312605488041173069),(1487,13208364209366676987945),(1488,1022615853111144877463259627542),(1490,1878060425019826217),(1491,1396163717401862163),(1492,1153061709319692478),(1493,169328817692725),(1494,999903580948406407),(1495,115465033918169381509677135),(1496,13208332681418425950249),(1497,9408924975959052632247),(1498,7674777890300112208007),(1499,61147003104704680988997221355635703874),(1500,1121523311009628184),(1501,981897982155882520),(1502,13208440776058035019846),(1503,1396183508611162150),(1504,15385147558008279416877),(1505,1144034165945630846),(1507,4685743240939995267094),(1508,981889732597473426),(1509,208924121587772),(1510,14020097521898996146236),(1511,118211393142934),(1512,1711436584052031547),(1513,1148557009375576286),(1514,77380661420846272550281435),(1516,14899929111),(1517,7342659925882862485639),(1518,122060220457095),(1519,1459210814321369092),(1520,1135029716073300092),(1521,1396220891536703526),(1522,1603340847884836932),(1523,122060220211335),(1524,1603336998922854436),(1525,968378385771675814),(1526,210015244607582),(1527,63473212927221098099327446318045315116),(1528,12147949665),(1529,12101424440460527869977),(1530,1720444884026613847),(1531,1860091657988292702),(1532,118207567093831),(1535,2271899778577775274351287710793772),(1536,1445725307562344510),(1537,968389382095954055),(1538,108207052178234428816678950),(1539,9408979012007419863202),(1540,14899929286),(1541,76776087740493725991239843),(1542,12101519016052702519301),(1544,2576128491667288936085707345477676),(1545,209461126332464),(1546,1013428127752904905),(1547,8412697195593711812805),(1548,314468810091802611547632033836),(1550,1013429776953188487),(1551,1035941177416278183),(1552,123156576927769),(1553,1040449725516660871),(1554,127008023134343),(1555,12147802140),(1556,1013429776952729733),(1557,1080983771162443888),(1558,1711436586065633325),(1559,1153045214564851917),(1560,118211594543305),(1561,15436906723),(1562,1080995317645164735),(1563,115154353777909426801123369),(1564,279808000370424893023302664236),(1565,1720444885033402462),(1566,1153061709319905485),(1567,1085481871150817420),(1568,77380661434355418943291554),(1569,77380587633836438780805148),(1570,139104932995256),(1571,9372081033455855206584),(1572,792713258406576263),(1574,13134644785966536564809),(1575,633901773084934054531068010677),(1576,1396172513025081391),(1578,1612345298024800335),(1579,1117012568382750917),(1580,140202431144134),(1581,1711436586065690677),(1582,1076486768202145926),(1584,68009825913684786888851607),(1585,4686036006804967055413),(1586,1153061707440578761),(1588,38388006967749042118557776),(1589,1153045214430617801),(1591,14130768977492731273276),(1592,140204444491960),(1593,314470925933311835585707646984),(1594,15101255833),(1595,999917328870596761),(1597,15237433991081979469849),(1598,63778253305456582278062212),(1599,8486470663288422318214),(1600,465523892125557326400555437718122614956036),(1601,101165338599559),(1602,14093884491596093440062),(1603,968375085223182471),(1605,38388006967745193089564720),(1606,1121496924476006553),(1607,824251100920053800),(1608,8412679160296561352741),(1609,69520245219352135872135336),(1610,6004048859930054122425796314603556),(1612,33249260510085932839911446),(1613,1544791303614152742),(1614,828762947891437631),(1615,1724940787072729168),(1616,14765711556),(1617,125908847050953),(1618,314470925933311835585707712529),(1619,314470925933311839435676106760),(1620,1616862093402554430),(1621,118210789040263),(1622,1603340847884836900),(1623,38387564200851427920691238),(1625,905324690440110215),(1626,563012082606710825),(1627,14765670533),(1628,139105067081924),(1629,123709823770825),(1630,1148518522240155798),(1631,67103426629301357362954382),(1632,633901773121827541579378098328),(1633,9445818456959444811977),(1634,140204713124024),(1635,1657386792661884945),(1636,828755250437603473),(1637,108202661339699891323461673),(1638,17114521753),(1639,9445881514501254799550),(1640,262460819745340580137078677510),(1641,999917328065290393),(1642,140203907621072),(1643,42540427881791579919345364053066530968),(1644,1153045213558063254),(1645,1603336997177827369),(1646,9335047916675275325492),(1647,1153061708313141438),(1648,1153061708514320574),(1649,140754199961753),(1650,34156213174253781957345348),(1651,1153060609606656188),(1652,122060220809351),(1653,1139532215585505332),(1654,61146779985817524438604509915531132972),(1655,1008926177124515936),(1656,9187325324955051303045),(1657,1878060425154437188),(1659,1153045214564835473),(1660,1612349146650796070),(1661,3984960646211910934569),(1662,118211594543254),(1663,123709488226502),(1664,4501446951832616607794),(1665,1148557009912316094),(1666,31133566520765789206003734),(1668,122060220588179),(1669,1387164214124494889),(1670,1153060608667254963),(1671,846777347407683748),(1672,1612420065151172678),(1673,136905372737720),(1674,945862663279975253389777682526),(1675,1720444885033271351),(1676,9372081033455251226808),(1677,65894242622850078675615876),(1678,140754199961781),(1679,557130448407167379673374138503),(1681,1720444884832075831),(1682,968389381894627481),(1684,1396185707164614678),(1685,1013431975909367965),(1686,8892344050210917433480),(1687,119687567288493311217205314),(1688,1396185707164639254),(1689,11437553330685045284889),(1690,9224398979630037090482),(1691,1026941675414061256),(1692,11437373172956055117849),(1693,1333127614860410888),(1694,10920927384338698674184),(1695,101165338615944),(1696,1035949974515990728),(1697,11437445230550093045801),(1698,945851176566060885467527635054),(1699,14093884498193834369086),(1700,38388006967746293205024816),(1701,1657386792527724561),(1702,309519165997544756919495245870),(1704,38387195256937462955900969),(1705,38388006967746293205286953),(1706,12101528030949210136644),(1707,89469365989441437534855204),(1708,13577366650333441073200),(1709,15385134050510213890067),(1710,123709957996701),(1711,169331569106989),(1712,108211478923908318638039113),(1713,139103322169540),(1714,139103322169477),(1715,8486484173537817460935),(1716,14093884496544566927407),(1717,13245334270803194994789),(1718,208915598770235),(1719,76472860107361394892587153),(1720,30527664611779644701933609),(1721,3800484176835083935785),(1722,2150190453584401461496005454520324),(1723,169328347815977),(1724,8486011239493997764656),(1726,9298167940976811278489),(1727,76170591758966841065111705),(1728,279807395833728110513388732462),(1729,10920963408737201324040),(1733,13208364209364596613161),(1734,1657386792527724585),(1735,815235105236762648),(1736,1135026966690889852),(1737,9298172442926567202940),(1738,1035947774888738918),(1739,1153061708313157854),(1740,12101424440460527722503),(1741,981897982156013608),(1742,140200551743650),(1744,1711436585126035509),(1745,1819512527668027438),(1746,756690507694317608),(1747,12617964804669790674951),(1748,1603338098971279396),(1749,11363757328498919055401),(1751,1612420065151197254),(1753,815235104430587928),(1754,1148541065248735328),(1756,1441214007326769199),(1758,810730955048255540),(1759,1008906931979452512),(1760,14093884496544566591535),(1761,124826276857168573095288894),(1762,13577375657532561162287),(1763,455617248458241242120665243684),(1765,77380587521257991828602904),(1766,1153045214095073425),(1767,136351724003460),(1768,6752210975541687255068),(1770,11363649245956488470569),(1771,1117016417277452433),(1772,3800421130838347137049),(1773,1153054010859290769),(1774,136354543165644),(1775,1022569606016082725675769102377),(1777,13208440781556264263750),(1778,14765744324),(1779,77380587593326032367927453),(1782,309519165702432890982991708228),(1783,13208377720165357772847),(1784,810732055700734004),(1785,1130507972356915350),(1786,1148554259522642124),(1787,272377941692741541310297989142),(1789,131951664087152),(1790,1657394489444892719),(1791,1261055729318699015),(1792,108203546837467422882717769),(1793,16644177945),(1794,77078245453459833969164438),(1795,1400675013006606377),(1796,1878091761571389541),(1797,1135007721545826428),(1799,9150670551779823460556),(1800,824256600089084054),(1802,9445881510652762808527),(1803,140754602959068),(1805,89162190343223924555874370),(1806,628946084029473669839953707174),(1807,13245334264205454065726),(1808,101553310987325458780586009),(1809,1139547060267884750),(1810,10470228065),(1811,1153061709319823535),(1812,38387564200843729929641992),(1813,140754199961769),(1814,2576145826151499392545709246177286),(1815,1148554809278013593),(1817,169337474703413),(1818,1932095923027591238),(1819,1153061709319626942),(1820,1153060607929049303),(1821,819740898182479925),(1822,981897982156275784),(1823,1144051208039678052),(1824,9224389965831766196404),(1825,172882219891447854267765631997890252881964),(1826,9445881522747256332450),(1827,9187302805307244429465),(1828,38387195238940657974698025),(1829,34156213174253778937184297),(1830,1144014372185038888),(1831,4685896367176086364208),(1832,101167351931016),(1833,136901479833736),(1834,9445872513899338244253),(1835,1148540514217820232),(1836,9408843893572164190248),(1837,314468809833471633322033012780),(1838,11474446833129337110590),(1839,30527664611780744414887977),(1840,571990141716308016),(1841,9150274191577006022788),(1842,5172640921854877449831331848855574),(1843,1387137825644027909),(1844,1080965075907518576),(1845,9445746397716005118097),(1846,2576175536713622981926657091674158),(1847,9445849982156702089420),(1848,945894393560868001294238335014),(1849,1842034377115516977),(1850,140754468741339),(1851,1144014920800567422),(1852,6752310066280509227158),(1853,1396198906136027189),(1854,762603104460553610464632094726),(1855,77380587633862830148174024),(1856,519972560624360835845645331322873953337388),(1857,8449622215535994978509),(1859,13134536697924534214661),(1860,122060220711091),(1861,8191322731717166416004),(1862,108211479504872670568833097),(1863,38388006967745190941876272),(1864,3800421132487614603289),(1865,810733705035440260),(1867,77380587588826834210005192),(1868,37783470270965980770877486),(1869,1035913686403563617),(1870,99516003090456),(1871,1387164214594281513),(1872,13208377720165559361615),(1873,69520245214845787398389897),(1874,14093884491596093415511),(1875,446468079699696563647250176208109058965570),(1876,38388006967746290587762729),(1877,13245217148622694719493),(1878,65894242622850079749456006),(1879,9187518992384888709252),(1880,1148557009308385505),(1881,139646432870424),(1882,855784546461073543),(1883,8781663603365007376519),(1884,123155571204192),(1885,12618036868861837647879),(1886,15237506057473787895815),(1887,124825649622825273462874167),(1889,1040435979809603719),(1892,628943061603883831368224251945),(1897,628924319010825077176956166184),(1899,16644276321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d2001c5bf19bd 0x1c343ca83390d8e 0x17c0e786890dae 0x13a4598401984a2) (w 0x226400c87cf040a 0x443088ad0ade 0x104c0ed859f0b42 0x94409a852b1146)) (q (w 0x62ac88a1034a 0x148428f84c5130d 0x338c449811d0002 0x664788c708003) (w 0x134c28d849b0001 0xc644308a8911be 0x6941288019115a 0x338c449857110ea))) (q (q (w 0x15ac45385591142 0x413188aa8003 0x69467c8a308003 0x15c443a40198b82) (w 0x1ef43ba80190067 0xc646a387c30dfa 0x19d4456867b1156 0x17e000867f114e)) (q (w 0x331c0f486c302cd 0x1e2417582f705ea 0x9442e08dc30fc2 0x228c0ce81a1193a) (w 0xc546a64085823a 0x2fd420a80978636 0x1efc23a85ef1a8e 0x15244fc87770f12)))) (q (q (q (w 0x14f444a88d3010a 0x21612888990b82 0x2cec09388cd065d 0x21444d810b0fda) (w 0x28b42b7857110ea 0x47429e805f1126 0x22b433f88a70a12 0x433d88ab0cea)) (q (w 0x42ac88a08003 0x17e6548b9e8003 0x3852042c9a7114d 0x13dc45640a78cea) (w 0x59e25e898681f3 0x259a0c6c1351389 0x1e744c88b1516d6 0x237c56080c90f52))) (q (q (w 0x224c51688ed031a 0x187c26980d9023a 0x72e07c8001113e 0x187c68b88df18dd) (w 0x3e42698001113e 0x21604280d50396 0x3e604286d91155 0x8b453c862d0f2d)) (q (w 0x59c000852103ce 0x3e404288ab0cf6 0x146c24d8a00810b 0x3fc3ce40f9810a) (w 0x35ac5de41678212 0xe1c1b288a10397 0x59e41d816708fe 0x4744d68b9b1459))))) (q (q (q (q (w 0x7b40c688de83b7 0x234c03d807f011e 0x22846b588db1346 0x19ec45581671136) (w 0x19fc4538675115a 0x227c06c808501f2 0x15e443a408f8002 0x49c4768893034a)) (q (w 0x2d9446981db011e 0x228446d8d6b1346 0x19ec45581671136 0x364042867f114e) (w 0x19d44568001113e 0x3646f8408581f2 0x1f3c3c78b72811f 0x21d403287b104a2))) (q (q (w 0xbdc2b3879d1582 0x166406c89c50192 0x22b433d88ab0c3e 0x444f80850cea) (w 0x49c07c867f114e 0x159444c4001811e 0x18640428001011f 0x365c2aa400181f2)) (q (w 0x22740af89c4810b 0xb5445640f98002 0x3ac413d41678632 0x14ac0b38319115a) (w 0x59e07c87f31156 0x39040b18c071139 0x310c40b81f5099a 0x20ec07c87f302b2)))) (q (q (q (w 0x22ac336862b0526 0x76e295853d1866 0x2282116c5650129 0x22ac29581db03e6) (w 0x141466e8e4483b7 0x16fc5ad8aad09fa 0x234c0d282510a72 0x22742b789ad1132)) (q (w 0x228441d80010c36 0x19b40ed889f0ab2 0x3a4401941f39156 0x15bc450889f1132) (w 0x227c2ac81f30fe6 0x1fbc13d41db83b6 0x15c466687f30586 0x7ce455866d0c36))) (q (q (w 0xb6c67e810f04fd 0x132425b86170f2e 0x15e42b38e7f1866 0x19b430d862b0586) (w 0x33340f984511156 0x185c2a6847c84c7 0x18ac131829f0542 0x1144455866d0c36)) (q (w 0x132473f426383e6 0x38dc27c87970286 0x11440f982631a06 0x7ce455866d0c56) (w 0x158423085f51515 0x22ac336864d1342 0x224c75a879c84c7 0x8e44ea81db01be)))))) (q (q (q (q (q (w 0x7cc44d85650bc2 0x115430a862b0c8e 0x26842fa88a704c6 0x38dc6758aad0c9a) (w 0x37da13fc8ab0cda 0x1fcc44980f102ce 0x159c1608e2b1142 0x112413f8899029a)) (q (w 0x7cc44d8cc504c6 0x33ac55685bf113e 0x59e455866d1c6e 0x19b471581db1125) (w 0x98e45581f31136 0x3e473280f10fe5 0xcac449427f9156 0x2284131887504fe))) (q (q (w 0x102c2ea85db114e 0x59c44f81f31136 0x33ac54b88ab19d6 0x15dc0a642639156) (w 0x224c0ed88a70aea 0x59c13185610646 0x226c455866d1076 0x15ac453414d83e6)) (q (w 0x5340f9889b03b6 0x33ac1958e3682cf 0x38dc28941db8cda 0x15842d983231a06) (w 0x59c44981db1342 0x19b4326883b029a 0x1894576414d9156 0x1c7438f86e309ae)))) (q (q (q (w 0x76e29f86dc82cf 0x1bf40d28bbf00bd 0x29202fcb9f0ef6 0x29644c88ab0cf6) (w 0x289c27d884508f9 0x9ea0f9c4510286 0x7ca052c7f3014a 0x35437541f3822e)) (q (w 0x29607c80a484c7 0x9fe18c81a51511 0x1fca16ac1630fe5 0x3a2a131c16304c6) (w 0x43e1c38115021e 0x216216dc00701c9 0xb0a197c6fd0eea 0x1e72205c105022e))) (q (q (w 0x359416181190222 0x2545c9889b15a6 0x40528393038a 0x14ac4558263113a) (w 0x144e33d864489af 0x22ac29fc3930aee 0x2942958263113a 0x329226bc4d710ea)) (q (w 0x8143e7854d84aa 0xfec26984b30a2e 0x226c25f856b114e 0x19ec052814d115a) (w 0x227400087f31156 0x53626b889f04c6 0x15c471c8cd70585 0x135c44f814d1726))))) (q (q (q (q (w 0x4455867b1076 0x144a0a6c263113a 0x534450855f0ab2 0x2941c98263113a) (w 0x139c10240a59156 0x1e5a0a6c51b0a42 0x53425a8dcd098a 0x13160ac8816829b)) (q (w 0x53426bc1610f9d 0x53600087f3098a 0x11444e48c150f2d 0x2c3a1bdc89906f6) (w 0x11fc3cb83830c32 0x147c378838388f6 0x56440b81171a56 0x9fc50388930826))) (q (q (w 0x29400087f31076 0x94445085e711b6 0x120c1c145e190ea 0x138c08b8d2b0a3e) (w 0xfb4449859f0826 0x1e3c00c85ef0be2 0x20ec3de87bf0eea 0x29428488a3112a)) (q (w 0x22842f388db08c6 0x662f0887504a2 0x10241568529183d 0x11fc0ab86151556) (w 0xc64449811708f6 0x1bf400c43838622 0x2941c18d470f86 0x43f984c51142)))) (q (q (q (w 0x1da41e089a28033 0x14943d487af13f2 0xf064bb850e8707 0x6160c287f900a9) (w 0x194c3e1832f0f79 0x59e0b38374865f 0x552271c9f91322 0x92c2f945298262)) (q (w 0x1786562889e8497 0x185a2face830f2d 0x2ec05f847b0922 0x32dc6de40bf88a2) (w 0x17d425886f104e6 0xe32248c4510c06 0x1202353cc591086 0x41459246a9822e))) (q (q (w 0x1abe4be896c8d5b 0x135a361c4b11139 0x43f986c3040a 0x1aba26bc8a9113a) (w 0x205a200c40107fa 0x35f426b815f0972 0x18dc1ea84d70a12 0x58c3f988a9014a)) (q (w 0x2c143ac44d789ae 0x142465184448d5f 0x114c1da83bb09ae 0x139c6a046c38bce) (w 0x396a363c3bb0d8b 0x1c8c4568dc307ea 0x226c1a6839d064a 0x225445486c71bca))))))) (q (q (q (q (q (q (w 0x14f424184131146 0x328c44c859f0b42 0x166444f86c3113a 0x226a36ac45309ae) (w 0x1b541b288d315ee 0x227c361889d1946 0x14f422984d70b32 0xce6c680328dab)) (q (w 0x234c1ce872b0f26 0x226436383631136 0x14f41da84130752 0x37941a68453196e) (w 0xcdc32043a989ae 0x1dac3c587b10be6 0x227c1a68be50ece 0xea444e86c308c2))) (q (q (w 0x135c20986d51152 0x35b461c433788a6 0x1ec42f985ed049a 0x2f943b3876b0f16) (w 0xd741a6889f0b32 0x227422284a108c2 0xeec26b8413112a 0x179c22983b50906)) (q (w 0x2f9412a89e68753 0x110444f87cf0b32 0x111626b84131946 0x22b46e183f5012d) (w 0xcc4c3851b0cea 0xe74391872b0f26 0x1b1c1b1889b11a6 0x104c44a84451132)))) (q (q (q (w 0x32dc29e83b50906 0x135c2298de5069a 0xce19b88a90752 0x17044fc89911299) (w 0xcde05288a8812f 0x37c46f40338066 0x11164c08d228753 0x2f4a361c07718f9)) (q (w 0xfe22eac5d509fe 0x19bc61e46d58636 0x24e10c80928dd7 0x86628f84d70a35) (w 0x135e13e81110551 0x1e2a386cccd1159 0x27842f6471d99e6 0x25d42ac85e08e3f))) (q (q (w 0x345c13f87bb1142 0x338c30d8893135a 0x134c31b88a70d06 0x22744258105144e) (w 0x1c3430f864d0002 0xaaa2f0c8a9014a 0x29b444987a917ee 0x157c2ba8c1f13b2)) (q (w 0xbdc4fb80a50c3e 0x1c342f089c5026a 0x33f4269889d1096 0x294513800108fa) (w 0x178622881051152 0x9ea386cd6b1345 0x5362f087f3029a 0x18dc0a684f10d05))))) (q (q (q (q (w 0xeca3cbc0a50c9a 0x114465b83630176 0x1fbc1ed89948fdf 0x11e45648a2718c2) (w 0x124430183930f2e 0x1a0c228883b06f6 0x19340528637029a 0x1c342b8889e86f7)) (q (w 0x114423c801906ca 0x18dc0a68683114e 0x228446d864d014a 0x1d9c5cc401986f6) (w 0x1eec44f834d0923 0x144447e85f508c2 0x6426984e709da 0x229c341837b1142))) (q (q (w 0x29431b864d08a2 0x19fc13d4019829a 0x17843f9814d0032 0x53606f81dc8033) (w 0x2b2451380bb068d 0x114461241dd9812 0xb6e00682da86f7 0x2f623080bd0931)) (q (w 0x2ca00cc0191151 0x18c424745e18132 0x6428188ac8beb 0x86c11d8a468e1b) (w 0x77211dc62b0cce 0x1c343cbc451196e 0x17ba386c83b0936 0x1fbe2e0871d8e3a)))) (q (q (q (w 0x1fe644782c11019 0x13844a283cf0dfd 0x30ec329863d0c7e 0x2a344c887b517ea) (w 0x8c241dc61f0dce 0x119a107c2d3041e 0x8c1f34231886e 0x8a629e82288047)) (q (w 0x18541b2898517d5 0xb4e08b847b08fe 0x36421aac01b06a9 0x119e65d843789d6) (w 0x12aa420c4c11081 0x1d6a1d6c4af075a 0x46c43344ab8266 0x4c427581508237))) (q (q (w 0x21fc69d8910895f 0x210e0838b548eb7 0x212e06580dd0955 0x16e02d8b71039d) (w 0x185423084cb05b5 0x218633a8d1c90b3 0x219e06480d90771 0x237e25884bd1b35)) (q (w 0x141a476c0cf1b1d 0x369a283c3b1076a 0x2c4434882990c0e 0x344433548f1974e) (w 0x18f24a6c61d0bfa 0x80e17a83390406 0xfbc2d383530739 0x25de2c486ff07ea)))))) (q (q (q (q (q (w 0x25dc1f78d990d19 0x11b4225844d13d2 0x30443c08c3b08e6 0x25bc36f83f90dba) (w 0x8ac61d43ef9322 0x12f43ea422b92ce 0x269453647818962 0x25de18c82f70672)) (q (w 0x46a0b9c1730235 0x13dc6da49818ada 0xc5e0858316930b 0x532356c4fb0d59) (w 0x36c476414d81c2 0x14de33d853691db 0x29a139c45704e5 0x13fc20040a789e6))) (q (q (w 0x115e25b8b868803 0x35ba207c505081d 0x16242e74995885e 0xcfe19f88d68b9f) (w 0x1f2246bc1131a3d 0x13d416e47c9878e 0x26864f58e9e85bb 0x2f52233c4670a31)) (q (w 0xf8a4d2c6770c62 0x162436d8b031cda 0xc8c5c643e38b9a 0x271e00584aa934f) (w 0x2d72096c131025a 0x34943c249f783d6 0x18fa500c3470692 0x376a501c621090a)))) (q (q (q (w 0x10ec4364a138cfe 0x2b1251ac52103ce 0xbf41434a438c3e 0x3fc084879a949f) (w 0x8c6046823094c7 0x29ae217843b1c79 0x33a253bc0db1131 0x30bc5944a8389de)) (q (w 0x72c45c4a8989e2 0x1462545c8c5118e 0x3652555c42f09da 0x131c0f3851b09d6) (w 0x19ec53c893d0cf6 0x131c33d8521127a 0xb9c4f64ab7927a 0xe2e1e5838a957b))) (q (q (w 0xd5e1d283570745 0x146c31883d51b21 0x257427b8a0515f6 0xe8e188831919b2) (w 0x24ca0bbc4eb02ed 0x24fc6b88ad38ab2 0x10ec4aa8b7d04fe 0x13dc6c8895d0872)) (q (w 0x9b428d81e709a6 0x2b5e0dc886684ff 0x5dc13f83d51b22 0x338c462886f0746) (w 0x22ac3d6811d0ff2 0x245213fc101057e 0x240a1d1cd3309e2 0x18140288af38af2))))) (q (q (q (q (w 0x13c448a80f10532 0x1f0c3de86fd0eea 0x159c4aa893f190a 0x2bde26983190aee) (w 0x1bec53084d3074d 0x22ac1d180f10632 0x100428f43a3901a 0x12f42588d91074f)) (q (w 0x13bc33a886f0f2e 0x146c1ea851e8803 0x222427085b887ab 0x1e243df8c0d07f6) (w 0x1de44fc87770e56 0x20344ae8e010b82 0x23ac4a581010fa6 0x240c1b589330a12))) (q (q (w 0x2c16080880c95ff 0x15dc49f8aff12a9 0x223c2bc85670ae2 0x11946fb4aff922a) (w 0x1b5432944658632 0x1efc16f85b90b1e 0x21943bc877714c2 0x52c0ff85711266)) (q (w 0xfec2708465118a 0x252c1b58ae70f12 0x170448a886f11d6 0x159c49f87d312ba) (w 0x1bf43df84448dab 0x111618c877b0eee 0x15dc4aa86d515e5 0x1b5657f888f0a12)))) (q (q (q (w 0x24cc29284651931 0x25742b888c50b82 0x15dc3e98e2b12aa 0x159c481893f06d6) (w 0x245444785090af2 0x20c2579c6d501ce 0x1d4c57fc15901be 0x11944628113021a)) (q (w 0x159c49f85c107f6 0x1cfc36a80e7111e 0x2bcc33a895d0a12 0x15e45828903122a) (w 0x11144d146d5911e 0x11ec23c80e706ca 0x10044ae85c115ee 0x1006228857712aa))) (q (q (w 0x24fc20088dd1189 0x1b542b889330ace 0x20c2200cb05111e 0x1e5c26086d582b2) (w 0x10043fc84f110de 0x2bde30c851a95e7 0x5644188b058982 0x245416082bd0746)) (q (w 0x1fe415b88c515e6 0x20c21d1c88f0802 0x2bce4ae81590442 0xe8e20087f90746) (w 0x157c4aa82511ae1 0xc641d186d3127e 0x9fc290440184da 0x12f406a81230c32)))))))) (q (q (q (q (q (q (q (w 0x13ac27a8d910202 0x31ec35c8868960f 0x257418c8b07101a 0x2c1e1d184d309ee) (w 0x402585c6750a35 0x3844184b0f857e 0x2cc64068b1182b2 0x2c441614b0f961e)) (q (w 0xa4c1d181c5023a 0x22ac3d68e5e9623 0x2c4440682bf01aa 0x2552588c3190746) (w 0x12f42e08d91085a 0x5dc28f851b0a92 0xdac6a186f90eee 0x24cc2ac893f034a))) (q (q (w 0xe8c3d686190802 0xafc4558319160e 0x2b4a200cb07160a 0x157c4aa82511622) (w 0x10044068e91127e 0x94469e44018746 0x157c344893312aa 0x34e449f86f90ab2)) (q (w 0x20344558e9100c2 0xe8c2008101161e 0x88413f44018632 0x48c638427f940a) (w 0x12f46c8427f84fe 0x2ca41fe8d909157 0x2b4e0bc86ad1512 0x40415c84011189)))) (q (q (q (w 0x9fc4ae8d931206 0x9fe0bb8ad3122a 0x147c27584f51155 0x40213fc27f0a42) (w 0x24ca13fc27f0c32 0x134c5ec48ab8ade 0x25cc18c86a3053a 0x2b4e07389c08d47)) (q (w 0x9fc1498b310585 0x3642582c3a3038a 0x183c59685750d8e 0x142439f89550abe) (w 0x2c3e2ba8902960f 0x24fc2e0805f1155 0xe8c2ba856512aa 0x22ae638895d0632))) (q (q (w 0x1a8e57186a30d99 0x56405288111381 0x240c03086cd1a7a 0x114413f880d0746) (w 0x34d425884349023 0x134c052826b0f2e 0x25cc4c18d310532 0x24fc2ac89331022)) (q (w 0x2b4c12886a3034a 0x100448a8451160e 0x257418c88ab1206 0x7144378b0518e2) (w 0x100613f880d0746 0xa6a02fc5c100bd 0x10ec21b44359c0e 0x1304290851b03ce))))) (q (q (q (q (w 0x5640b088310fce 0x245221bc27f101a 0x180416783331d02 0x357c145859b11ba) (w 0x27ac5d289911a16 0x60c69e86cf0d9a 0x100446288eb1296 0x94413f880d00c2)) (q (w 0x44c5aa42cf8746 0x38c2be87530d47 0x2941598277019e 0x10dc33a895d059e) (w 0xe8c48181c50bce 0xb3e20088c51266 0x1424167873f086d 0x134c5d687e6859f))) (q (q (w 0x10de1b583fb16c6 0x14646e184131625 0xfec21b84d30622 0x1d4c2ac893f0b82) (w 0x18436a84c1019a 0x240c1d182cf04a2 0x2314705827f101a 0x9fc4068af30802)) (q (w 0xe8e13f880d15fe 0x245221bc68706ad 0x100446283a311ba 0xede33a83b68747) (w 0xb3c1d1856b12a9 0x119c1188752859f 0x20c406684c101be 0x110413f880d02b2)))) (q (q (q (w 0x20340b087e7059e 0x12d424c427f84fe 0x12c465142cf8262 0x36042f643a388a6) (w 0x119e13e8adc8803 0x12d631884fd0ccd 0xaa227ec1091965 0x64456468784ee)) (q (w 0x1cfe21f8cd48dab 0x86235ac6e50d69 0x19dc66146e589ee 0xc54609877c9023) (w 0xe6c2c2477d85d6 0x17cc45485651132 0x1da43c788a10a66 0x1ebc3d881ed0dae))) (q (q (w 0x29cc0bf82f50f6a 0xaaa1cdc61f0b32 0x5140df85338c32 0xea40a0879d0292) (w 0xdc0d8414185ce 0x154571833f08da 0x1ed43d486d712de 0x2344498141179a)) (q (w 0x30444c38487108e 0x1f3c29085190952 0x36344678413078e 0x142409a88a1112a) (w 0x43f9849b019a 0x1c3444d89df1152 0x228c2e486dd0d96 0x1664128877d0736)))))) (q (q (q (q (q (w 0x3bc0d84037866e 0x5063658847067e 0x23c444b836d0361 0x2f340a0864f1cda) (w 0x25bc522805515c6 0x1e3437e86d712ea 0xdc3ca878b0f12 0x172436f86dd0d96)) (q (w 0x1df41cd88951146 0x226c19b859904a2 0x22a400087f30e1a 0x25d41998bcc806f) (w 0xdc6ac8a0d0f16 0x2284047833704a2 0x277c4f440379152 0x136c2b282451132))) (q (q (w 0x228c44e849d0942 0x226c456861f112a 0x13143f9408f8e1a 0x22840478001006e) (w 0x22b43be839b1152 0xde19b859904a2 0xcdc25189c505a9 0x5641108816811f)) (q (w 0x51600087f30283 0xdc0478149913a 0x51445440379152 0x23840278690811f) (w 0x371436f851909a6 0x1b5c4b7878f00aa 0x1ed43d487b10d7e 0x2d44521889b0826)))) (q (q (q (w 0x22b41cd877d0032 0x56440b84c1011e 0x225445180010fe6 0x22a412883370b32) (w 0x13e4e287f28033 0xdc00c82631139 0xde07c88a88033 0x2f7a047c3930af9)) (q (w 0x3e66b686df0e32 0x6c62e281a10a85 0x22b413186e51139 0xfc41c586fe848b) (w 0x354c61b89451056 0xe6c5de88db1a92 0x179c44a88a30c3e 0xcdc00c853d0b32))) (q (q (w 0x916122826384a2 0x35640bf85c501f1 0x25d43c48cad1b1a 0x16643b989f90ece) (w 0x61412280f984a2 0x149401b87f304a2 0x228c19b80190b32 0x91433a827a848b)) (q (w 0x228c07c8263115a 0xdc3f98251030a 0xcdc2cc80190a4a 0x166438d841681f3) (w 0x225445183f90292 0x8ca0a4c337115a 0x161404187cf009a 0x5fc17a820b02c2))))) (q (q (q (q (w 0x104c6b6814903fe 0x1b5c3c587b11b1a 0x1dbc3b3876b0b8a 0x3e45f2871d0fde) (w 0x1fcc00c85990bce 0x94419b8037038a 0x7142f3808f1152 0x6629580190a7a)) (q (w 0x166420c89e71899 0x23e3078986806f 0xcc6f28eaf1141 0x1464220843b040a) (w 0xce0a680070982 0x234c0e581411159 0x227c05280010fe6 0x159c2bc88a10ae2))) (q (q (w 0x134c01984c4814b 0x1fcc65283fb0f9e 0x29443a82510002 0x42b788988003) (w 0x21d44508019113e 0x5144564001814a 0x6444f85590002 0x23a000c0a510ea)) (q (w 0x86400088a70cfe 0x600088a70cfe 0x444d84f10431 0x6433a86d48033) (w 0x9ec000c0011136 0x444e815f009e 0x1d7c2ff89788003 0xce04586e88033)))) (q (q (q (w 0x13e312848514fd 0x259c10184df07c5 0x18ea047c5cb0c3e 0x296250850f0792) (w 0x1b8a07cc5a10495 0x8745a641418942 0x52627b8d5c828b 0x17d2068c0d1021d)) (q (w 0x90400f414d8776 0x600088a8803f 0x2a02021c4090085 0x13cc3c3417f8796) (w 0x7bc008418589d2 0x18c433341ef84e6 0x8162e98bb28407 0x82e06681130e79))) (q (q (w 0x86654c850510d9 0x87627584f510d9 0x8ce28084fb10d9 0x22e2122c1631231) (w 0x24d448c89090b76 0x87411980e70416 0x2340aa814f0432 0x26407080010276)) (q (w 0x55604380cd0e7a 0x246210cc21d0489 0x2b410c81630a32 0x354400813f011a) (w 0xd8c229872e815b 0x2464217844110da 0x1bf453087c306c2 0x262c48480b50df6))))))) (q (q (q (q (q (q (w 0x54407381150076 0x354400813b011a 0x1cf404c80e10002 0x24d41888087019a) (w 0x55419088b91b3a 0x2b6056808b10ae 0x8cc48c8ab51211 0x22e449a80ad043a)) (q (w 0x40aa83211b3a 0x215c06a80e11002 0x12aa056c08d0116 0x378c576413b9846) (w 0x359406484aa827f 0x8660848c2282ab 0x12aa10ecb370001 0x3342554233818e))) (q (q (w 0xd343fb424581be 0x98e0d284348497 0x98a139ca150cb5 0x13ac167426384da) (w 0xb3e2588c2a84f7 0x2c3216ac0e30001 0x12ac13e816b08b2 0x42c27e81971676)) (q (w 0x54c206814e82d7 0xbd61388d5a832f 0x126024803d0755 0xcce08c81110955) (w 0xaaa19bc37719fd 0x21b0c03d0076 0x841dc436d81b6 0xe6e25088508717)))) (q (q (q (w 0x55a1d4c11d0585 0x58c40643c9808e 0xfc633d8e3887c7 0x241a204c60118b5) (w 0x2492206c02f0cf6 0x13a4101441784fe 0x37c06681328407 0x13160b187f4886b)) (q (w 0x206227ecdff1cf9 0xea42ddc15901c2 0x8b446243a98ace 0x159c43b88c1196a) (w 0x22da2e9c5591172 0x1144611815502be 0x32d446280d51032 0x22d420588b91182))) (q (q (w 0x1fd451682bf0ba6 0x159c43b85590752 0x102e21d85208753 0x28022e9c4c70c95) (w 0x114461180d90192 0x278a2fac11b020a 0x22d404a88c5196a 0x21dc2ac88b90bea)) (q (w 0x13142b288c10ace 0x16ec000463b916e 0x159c43b88c1196a 0xea431d8b93118a) (w 0x1fd22ddc5591172 0x32d42dd864f93c6 0xea431d8b93118a 0x156445c88c110ee))))) (q (q (q (q (w 0x1a8c47643a98ace 0x16ee1d482b304ee 0x37f4465802b1cf9 0x1ed43d88a8d0f1e) (w 0xae46388891179a 0x32d417988870fe2 0x159c1d485bb0002 0x38722ddc599028e)) (q (w 0x6fc5aa803f0372 0x7ac59d80c90e7a 0xae46388e5306fe 0xea408185590752) (w 0x15642dd880101aa 0x102620482868b77 0xc24348802b0869 0x357c65a8879110e))) (q (q (w 0x9bc138828b0312 0x13f2184c2f3050e 0x1464220887d1bfa 0x1664179830909a6) (w 0x130465a8879110e 0x18ee11088908613 0x1f3446e887f0612 0x2a344c8878f02c2)) (q (w 0x1ed43d487b10d7e 0x2f3431d4309996a 0xc2665a82f30612 0x134c72783110a65) (w 0x82c6958b2f126a 0x33409981bf0442 0x1cbc65b836307a6 0xbcc2b284c104a2)))) (q (q (q (w 0x44c30c89fe8417 0x37c39e4533837e 0x13040668a350a66 0x82c0b084530fba) (w 0x159c2ac83091106 0x2105c5bb0752 0x82e105830981c2 0x14ce13b82b30d45)) (q (w 0x4ca31dc1610fb9 0xea4067853301c6 0x1a8e0ac88148a67 0x56436accb51049) (w 0x159c2ac86a30002 0x82e299820b0b76 0x144a299c43b1b35 0x82c13f85bb8aca))) (q (q (w 0x2a3432d420b8ab2 0x1304536882d0f6a 0x12a232dc2f30936 0x1614536804f17d2) (w 0x1a243b587b5175e 0x1bb4546896f1322 0x238c4ab828b0dce 0x112417981831286)) (q (w 0x184228891102b2 0x40c5aa8dfa809f 0x13a372c6150572 0x14f43728809076e) (w 0x1f8a027c60d0a12 0x20b41dbc15d1cd2 0x1ba615c86e581aa 0x2cc05b80990101)))))) (q (q (q (q (q (w 0x32dc1b183d307be 0x9046ab865b08c2 0x60c40486cf04ca 0xf4e44588ff125e) (w 0x196e0ac82211059 0x13c32d83d312ad 0x1594374880911fe 0x444585bb04fe)) (q (w 0x9fc17989a1125e 0x222c49780010b76 0xf4e0ac8808809f 0x13c070882d01b6) (w 0xea42b385590416 0x82e1948b3c809f 0x20222ddc1631241 0x1f8c734865b82c6))) (q (q (w 0x13c49086e982ca 0x4ee199813a8df7 0x1c3626680cd196e 0xccc09d827d1671) (w 0x1c6e0ac882c8e33 0x1bec15c85bb1011 0x203237dc04f0752 0x20043fe8cb5005e)) (q (w 0xae437d855902c6 0x2bd41d482b30002 0x1c761d482b90ace 0x3894386c4510e19) (w 0x1fc44008cb5101a 0xae437d85670ab2 0x1c741d482b30002 0xb9c2cb89ca8e3b)))) (q (q (q (w 0x1c760b1871c8ebf 0x4ec09981bf13fd 0x4cc22c87188267 0x33f4264800a8267) (w 0x4ce0998451196e 0x186c51385030d05 0x13c1d486b70266 0xea408b871d0df6)) (q (w 0xba418a8d708267 0x60c6e3413b84de 0x354410445984a2 0x2543fe845905e2) (w 0x1df665a891488b3 0x20343cec0d51585 0x1c740998459196a 0x58c37d85590ace))) (q (q (w 0x35441241338752 0x200438ec15f08b3 0x15942ac81630266 0x1f3e4fe8af48267) (w 0x3892099c5670266 0x4cc00080e101b6 0x1d9c4ba8a908267 0x35c11947f38b32)) (q (w 0x11aa40bc2771086 0x99436787f305ee 0xc1c56c426584a2 0x1ffc132817b150a) (w 0x82c48c811b102e 0x5ee163888104ee 0x5ee0bd86371a31 0x241c0bd822d1249))))) (q (q (q (q (w 0x1144071871882f7 0x32d420b417b82f6 0x22042fa8907012a 0x159448c817b0002) (w 0x15642b383a90df6 0x2202105c133009e 0xea40bd8001196a 0x4cc48c86fb0ace)) (q (w 0x2b62116c04f0ab2 0xbc48382658e1a 0x82c3ff822d124a 0x156437d83a902f6) (w 0x5ee2b3804f0266 0xbc48382650ffd 0x32d449282b90566 0x22040bd82b30002))) (q (q (w 0x13c37d81331232 0x13e2ac85670752 0x13a099c07b1ca5 0x16f465b404f8abe) (w 0x82e0b187fc82f7 0x1f62116c9d112cd 0x5843f4426582c2 0xc1e2638520858f)) (q (w 0xea6136818310a9 0x203a235c15b1065 0x16f649381631576 0x160a2fac5671121) (w 0x144c4ae45838502 0x139c0d18935196a 0x159443987970c06 0x42de855f12ae)))) (q (q (q (w 0x1a7222ec45d0b06 0x16f60e28935012a 0x159422e89170ab2 0x160c000855f12ae) (w 0x302222ec45f0bea 0x203a2c1c3810a02 0x2cdc2c6469d82b2 0x17d44ab85bd0002)) (q (w 0x16362af85590aca 0x249c3ab84bd03dd 0xb0c0b180cf01c6 0x245c2288293023a) (w 0x26f4611875683df 0x203c2fac0c901b2 0x186c650856703de 0x13c2c6891708a2))) (q (q (w 0x11442fa41ef88ba 0x1d5c066846a8b1b 0x774288892706f6 0x203c65081ef10e6) (w 0x11aa0f7c45d0b1a 0x163440781ef01be 0x12c425e8bc283df 0x32840f789270c06)) (q (w 0x22420f7c45d08a2 0x21bdc5670b7a 0x159c44880db0b7a 0x7bc48b85590aca) (w 0x117634e855f12ae 0x1174419837b0695 0x15642b2855f12ae 0xf020f7c1ef122e))))))))) (q (q (q (q (q (q (q (q (w 0x38921a5c49d0c42 0x1ff42288c25086a 0xf06612843486f7 0x22fa22ec503021d) (w 0x1bdc698446b9596 0x11f426980e70cae 0xb0a2c6c31908f2 0x12fc5c98559189e)) (q (w 0x13c149867b0aca 0x3a3c70b81ee8beb 0x13c07087eb05ee 0x200465a800104a2) (w 0x159c3f8855f1012 0x1f142798cf68d3b 0x2eec4bb815d03de 0x12c426084bd0fd6))) (q (q (w 0x944027869d0936 0x157c40485670fe2 0x3a3c17b8e9c8d3b 0x13c34e867503de) (w 0x200465a800104a2 0x159c3f8855f1012 0x159c2fa880d0ab2 0xc640f7469d8ffe)) (q (w 0x176c66746f7809e 0x366c65a886c8df7 0x340c20b83d51856 0x1bec59b800109ee) (w 0x19d4101855f0ab2 0x25448342038622 0x105c5d485650e1b 0x248448c8001196a)))) (q (q (q (w 0x22042af8559166e 0x1bdc10183110e33 0x7223f9c5670d3a 0x105c44082f3107e) (w 0x205e33989210cda 0x20ae0ae80d31045 0x1f6c06b8c830465 0x415f82339056)) (q (w 0x80c3f98673102e 0x80e34e85670dee 0x246465a82330001 0x105c2ac88811242) (w 0x33ba119c55f198a 0x261425d8b5b0bb6 0xb9c17882691046 0x1c64713821b1ae2))) (q (q (w 0x32d420b862b0cda 0x157c49082511232 0xafc000826d1102 0x8bc2ac804f0466) (w 0x8ce2b382030d3a 0x1a0c34e82f30439 0x1bde31b82330bce 0x94437b8e8f0391)) (q (w 0x7bc02785671102 0x9b40e341c98466 0x90c6b885a6838f 0x1bfc520877f03c2) (w 0x194c24283cf07ee 0x24820f0c63d1a2e 0x342a0e4c1c90abe 0x5743ed424384da))))) (q (q (q (q (w 0x34c16c882300ca 0x34e15f81271676 0x31c06980d714c5 0x1c34069c2430002) (w 0x2a342b285591232 0xb66440804f0f86 0x8244f48d811449 0x17f431285c90b8e)) (q (w 0x30431386550cae 0x339c67743f78526 0x2cec1c0860d0c32 0x2c941c3847f08f6) (w 0x24641fb84d3020a 0x1e3c2b2855911ea 0x247437a86f90ece 0x241c16c82e7009e))) (q (q (w 0x157c4908251052a 0x33c21c0c1ef1102 0x34c414c800104d6 0x62a1c3c0e714c6) (w 0x2a34069418b8412 0x171c6c0818b0ede 0x195c2fe86250b92 0x289c26986270caa)) (q (w 0x15942ac88f51232 0xe1c48e82930182 0x241c1c0804f05ce 0x24840f782d9052a) (w 0xdb2069c8810abe 0x27ac2ac89191baa 0x13c06983390e12 0x22042af892104a2)))) (q (q (q (w 0x159c11981c9082e 0x34e101869d045e 0x1f0c5368bcb03c1 0x30430f81c70f6a) (w 0x62e179826d0526 0x2162ed83fd0109 0x13dc28f83d5059e 0x1b9c4b98a59033a)) (q (w 0xbcc192892f1baa 0x62c0f7855f0cea 0x13c10189f1082e 0x156434e80d30a7a) (w 0x7242af888a8393 0x72634e836d0ace 0x25a206dc0db0d39 0x36c00081e185e6))) (q (q (w 0x27c420b804f0392 0x36e34e820301a6 0x14840f384e90a65 0x233c22742098a36) (w 0x368424d82090f9a 0x166459087950f6a 0x2cdc00085591106 0xa1a104c04f0cea)) (q (w 0x824106870913d6 0x2cdc000826d05e6 0x72406d81ef0cea 0x80c02789f1082e) (w 0x34e34e80d30ace 0x206dc105179d 0x15644008cb517e2 0x7262b387f101a6)))))) (q (q (q (q (q (w 0x7260e4855f1011 0x34a0c5c3190315 0x7242ac82038e3a 0x8ce2ac89088413) (w 0x1ba44fe8cb506d9 0x8240e480d30ace 0x2a342518212852b 0xbcc06a8287102a)) (q (w 0x34c2b38599196a 0x4027826d0412 0x8260e48295057e 0x2632109ca5318b5) (w 0x824069829581aa 0x7820e4c55f0392 0x18dc0c542098632 0x15641018bb88317))) (q (q (w 0x34c0e4879c8407 0xb66336823a859f 0x36406482190955 0x288a1c0c55f08a2) (w 0x14ac04a838781aa 0xb3c10180d30ace 0xdec06942cf8702 0x14ac04a855f1012)) (q (w 0x72440685670406 0x11da069c565059e 0x370415d41c980aa 0x25cc4c889750532) (w 0x30419c87070e12 0x80e18c861f0526 0x58415dc1590f8d 0x209417b8806859f)))) (q (q (q (w 0x1c444ba8a431106 0x348c38d87c30f76 0x16fc1bdc61f0632 0x10a460e8eac8703) (w 0x2c68d43f78866 0x113e0b180d287fb 0x3694447447795b2 0x169e0b1879a8a67)) (q (w 0x33c071855f0955 0x3840b18ad88c4f 0x11dc069469d81a6 0x16e344805a88ef) (w 0x94457182eb0391 0x2054412890f179a 0x30440f8829105a 0x3a40ac83190526))) (q (q (w 0x1c4437e86d712ea 0x3a618c87c30f76 0x3a468b84d315ed 0x4742fa841703de) (w 0x157c027850901a6 0x17d60ac80d28393 0x159c2ac80e10391 0x72600085650d3a)) (q (w 0x1ba64848a391221 0x34da37bc0e30955 0x156434e83b1014e 0x99c10f8632814f) (w 0x177421d83d907ae 0x25f4008828f051a 0x145c4df84611bca 0x19d42ac811b0ace))))) (q (q (q (q (w 0x157c06784ab014e 0x38c34e84f70d3a 0x29e00085650392 0x104437c842f00b5) (w 0x15540ce8041053a 0x211c32984d30b7e 0x187c08e831901d2 0x80a02dc0f1070a)) (q (w 0x137c270871b04a2 0x72637480f1108e 0xf0c73642038d46 0x4441688290b92) (w 0x211c02d82f70ca6 0xa4c060831901d2 0xbdc410405b8c3e 0x14cc02dc05b04cf))) (q (q (w 0x184422984510406 0x20b44148a9a8407 0xbac32984df09c2 0xc64074884705ee) (w 0x2d2c01481ff04ce 0xa4c06082e700b6 0x80c61281c90c3e 0x142420b81ef01c2)) (q (w 0x159c2af8b9318e2 0xed41e1804f01a6 0x80c23086a306c6 0x7bc07184ab01c2) (w 0x29c5c98c71082e 0x1a74284855f0ab2 0x159c069804f019e 0xe02014c5650002)))) (q (q (q (w 0xe1405084c10936 0x145425e84b10022 0x105c33a81ef0a22 0x34c2b384bf0a12) (w 0x33c37b855f009e 0x7ba02dc5590abe 0x13c2df85db06f6 0x1564284841701a6)) (q (w 0x25dc645882c814f 0x104c2178b710c76 0x13c0f786a31d6e 0x1564284841701a6) (w 0x542071c385014e 0x2f240428403008a 0x38c43d86fb0142 0x189c24d80a7070a))) (q (q (w 0x12f4258855f0ace 0x16c06784bf0982 0x21600889c680b7 0x12c42af80cf00b6) (w 0x58c483405b897a 0xa402d84768143 0x58c47a40298002 0x4070802880b7)) (q (w 0x21600a80848053 0x29e2058b331b9a 0x212071c01107f9 0x19b41348647091a) (w 0x16cc0c240e98c56 0x19ec427899f0476 0x1a341a78732830b 0x80e4f98d0a8393))))))) (q (q (q (q (q (q (w 0x13c14985630c35 0xa414080d3023a 0x12dc26480848477 0x5641e08822851f) (w 0x19ec206892108a2 0x34c08e844f0476 0x8ee2af80290502 0x105a1bdc28113b1)) (q (w 0x113c20b438182c6 0x187c3828d30870b 0xf5e4ba8bcc8783 0x305a1ecc4330109) (w 0x318425884bd0346 0x15946048a270f2e 0x1144301855f0236 0x160c0bd43fd89e2))) (q (q (w 0x1ed4109417b88a2 0xa143768a8d0ed6 0x5ec22e421385e6 0x80e03082028807) (w 0x273c206c7b7145d 0x13c0bd81dd09a6 0x7bc30f802905e6 0x100c11d841710a6)) (q (w 0x113c1fe88531046 0x159c43f417b8bea 0x157c48880290efa 0x5ec119817b0476) (w 0x34c2b2805a82f7 0x1134095868a80b7 0x18d40c08169067e 0x25bc36e86df0d82)))) (q (q (q (w 0x3c44b9829b033e 0x1564495412b84da 0x4ac1768a2e833f 0x1aec35c89eb1b56) (w 0x293a095c86904da 0x3c4030812b13e6 0x34c027819f04da 0x28f2095c02902f6)) (q (w 0x2f1c69983c10bd6 0x67e30f80f105e6 0x156409585671105 0x7be11081ee8257) (w 0x5640cf8881102a 0x34c027802902c6 0x212119c56702f6 0x102c28d81e709d2))) (q (q (w 0x4ac1018232867f 0x34c0bd80f104da 0x207a095c029009e 0x13c0ac819f03de) (w 0x4ac0bd802901a6 0xe14095805b0aca 0x159c445405b8476 0x24ba095c05b0abe)) (q (w 0x157c2ac812b0406 0x13c078802904da 0xa6069817b00b6 0x16c014855f11fd) (w 0x88440f40298aca 0xb8c3fd404f82b2 0x13e33a8579009e 0x129402dc01d0c51))))) (q (q (q (q (w 0x3a845f2852f093e 0x23dc53d85251486 0x1d9c47d88c90ae2 0x1ef43ba87bb12ea) (w 0x13c482861f15da 0x134c01488f911fe 0x4ae15e800081a7 0x14bc24f83f300b5)) (q (w 0x14945218bbd17ca 0x23ec46488f714f6 0x38f41e1857111fe 0x34c47984e709da) (w 0x1d9c4ba87750f1e 0x2bb43dd87bd0f7e 0x23fc482881f0c3e 0x134c027802911f2))) (q (q (w 0x34e4c98bcc80b7 0x15e402d417b91fa 0x15e447f405b84fe 0x7be2788908833f) (w 0x15c43dd83d711ed 0xa447c890511fa 0x9fc2bc84d3009e 0x29ec7044203833e)) (q (w 0x15c455287bb11ee 0x23e448288b311fa 0x134c02780290af2 0x80c179800105ce) (w 0xc22101c19f04fe 0x23e4101805b18c6 0x13c2bc89050052 0x23ca02dc19f04fe)))) (q (q (q (w 0x1f0c37e8d3309e2 0x1fec00083190cae 0xadc16082bd1166 0x23fc48285c11726) (w 0x134c027802911f2 0x3974699405b80b6 0x15e402d419f8632 0x8044a2405b8aee)) (q (w 0x351c65685ef0e42 0x26443b4878f06ea 0x1ea43d787b118aa 0x35ac2928a431336) (w 0x80e30f85990b82 0x23e4631857711fd 0x22cc15e80010052 0x8ce0278905056e))) (q (q (w 0x29ac11dc1610fad 0x19ec25f84b30a2e 0x16c2848233082e 0x8ce0ac881e80b7) (w 0x2a343dc40e181c2 0x1ed40c48201048e 0x2b040cd81ed06e6 0x23242b888f70396)) (q (w 0x187c01488f911f6 0x2374459420185e6 0x80463188f3057b 0xa447c80e10002) (w 0x2e4c13f857711fe 0x16e027890500b6 0x9344c8858f19a1 0x7b401c87a9048e)))))) (q (q (q (q (q (w 0xbcc0e58c5b13a6 0x29ec30f85c118c6 0x15c408088ff11ee 0x1fec1608a770aee) (w 0x23ec47c890500b6 0x15e402781c50052 0x16e2588de4809f 0x138a070c3731c59)) (q (w 0x2b144cd87a90836 0x187c29285c10b32 0x142c38f81668403 0x23f40f882010942) (w 0x17042cc861f0a4a 0x16740c38b1882cf 0x69410b4201849a 0x5c63288de842f))) (q (q (w 0x5e2f388810cea 0x222c26984f71da5 0x18b425b80bc85c7 0xdd608287f0817b) (w 0xe163e1877b12a1 0x30221e0c1a308c1 0x14a07dc02901f6 0x13a40a64053876a)) (q (w 0x167c2e8414d8052 0x132c65043d78b32 0x59c4c98a4287e7 0xff625b805282cf) (w 0xa3c201c1a31941 0x25b42038a468867 0x141472c440789fe 0x11764bf8000889f)))) (q (q (q (w 0x237a02bc0570241 0x11de28f852109e6 0x237c6cd84e90a35 0x11de3078477085a) (w 0xbd206dc37701b5 0xbcc18443778c46 0x2cda246c6370a66 0x2a9c00044b38cea)) (q (w 0xeec27c86a689c7 0x43398b368a0b 0x14563398ce08a23 0x55c1cc80990259) (w 0x12d2096c93902a6 0x63c00045338656 0xafe15f8000831f 0x2148c2910001))) (q (q (w 0x32c00042b38566 0x37606e80008197 0x2072c28101c9 0x33c00040c7818e) (w 0xa361468000819f 0x2157c2af0001 0xa04186427784ee 0x9e613c8000861b)) (q (w 0x2180c3010001 0xa0416541938326 0xb0e14082c28597 0x2162c2810589) (w 0xa040614555954a 0xb8617080008187 0x22acc9650001 0xb94000455f984e))))) (q (q (q (q (w 0x158e41c800085cb 0x206bc0d70001 0xa044ea45659a1e 0x160e6d980008acf) (w 0x3302039c28100e5 0x347400045c98502 0xbe140802e8bb7 0x22eec2811d25)) (q (w 0xa0442c45eb90c2 0x8e14080228beb 0x2313c8ed0001 0xa0416d46339096) (w 0xb6e34380008503 0xa2a000c4b30001 0x4343b144b382fa 0xc7c07646358226))) (q (q (w 0x1b32076c26d0536 0xc74076429b9bbe 0x8540c0817d14b2 0x1b9c37689730d12) (w 0x241c74b830681db 0x14ac0ac882102c6 0x318c48a83930bce 0x2e4c2b882c2842b)) (q (w 0x318c48a811d0526 0x241c10a89091226 0x245448389130cf6 0x2c543b1430798c6) (w 0x2c540eb81c2863b 0x1f920ebc1270552 0x574417431f82ba 0x10a41ec463b8fca)))) (q (q (q (w 0xbec0c3819a87b3 0x27ac4ba84088853 0x195e22889c88813 0x1a1e255857511d1) (w 0xdf44cb8b4f0021 0x265c37880148d17 0x1a1a05dc6570176 0x392343c49705aa)) (q (w 0x114405d8687196e 0xd14084868a8d0f 0x364064822f08c2 0x195e32b8451023a) (w 0x125c255843f03f5 0x195c34380cd01be 0xeac5f3838a892f 0xf6442284ed08be))) (q (q (w 0x12f4258811b010a 0x1e0205dc0bb092e 0x125c05d8575066e 0x4e609c83ac8177) (w 0xe9a068c4f101a1 0x5f46c1433789de 0x2cb471185208717 0x17e18c805e874f)) (q (w 0x19ec33f877d1221 0x125e0d28a0a88bf 0xbcc41085d31229 0x1fda2e9c2e705e2) (w 0x1a243b581cd0036 0xc66ea86ed0062 0x69467d85970ba6 0x73467188b4839b)))))))) (q (q (q (q (q (q (w 0x242c43f8c9108be 0x1f620e6c9090052 0x10243c588cf1992 0xc5c48a82f30b32) (w 0xb0402780d91706 0x245a22fc5771222 0x15dc4888c631c5e 0x117c45a80291216)) (q (w 0x24240e682c10202 0x316a080c36d1226 0xaac13b8311139a 0x35ac5b2819d0552) (w 0x7362cc85c10c3e 0x2a1a069c0d31a8d 0xc6419786010926 0x244448b85c108bf))) (q (q (w 0x22d40d2856b18e2 0x124e014890b19c6 0x1be41978777150d 0x174e18c8a690b82) (w 0x174c48b84bf0309 0x21fc0d2856b1222 0x1e1a0c2c0291216 0x88427b83d515ae)) (q (w 0x213c48b856b029a 0x28ac5c28a4887ab 0xbcc1ea83190c3e 0xafc1368185122a) (w 0x338c45a81a50926 0x61643f80291216 0xcbe0d28319065d 0x636179818d04cd)))) (q (q (q (w 0xa9c155827d0639 0xae40c687e10622 0x170419788b5062e 0x245c488861f04a2) (w 0x19ec33a867f122a 0xa4485887f030a 0x15c4489810101b2 0x1d8a080c9130202)) (q (w 0x1e46418d3f01b2 0x40448381650fb2 0x11d20c2c9130582 0xc4c112418d8b82) (w 0x1b9c4b989f914b2 0x69467d8dd50b4a 0x4041c3890684cf 0xc7676b8922862f))) (q (q (w 0x1b0c1d5837910cd 0xe1e1ae80c91302 0xf561c880471cf1 0x11c1ea82c5024d) (w 0x116c01185b70722 0x38c1c8804906da 0xeac2b7855b070e 0x184430a835d0ae6)) (q (w 0x2604361845108a6 0x15bc18e40238192 0x260401183f70093 0x8e06a80c908a6) (w 0x60430281b10f71 0xe1e145828702fa 0x12f460e8bb50109 0x1b4651835d0746))))) (q (q (q (q (w 0x8c06c80c90956 0x15b406a80490047 0x115422980e28093 0xd7601d82ac81c7) (w 0x19921c8c04717b5 0xd6c34043238646 0x21043c18149010a 0x1f941d184c107b2)) (q (w 0x5640b08923105e 0x124405856d02c6 0x69c0d082f88293 0x1dcc3da8549151a) (w 0x170430f86990c7e 0x17a458d42f985fa 0x11b21adc6410c7e 0xdc44b789f915ca))) (q (q (w 0x158a1d1c4d90b86 0x7d42648269061a 0x340c508844f03d6 0x9a61958837111a) (w 0x340c13486eb089d 0x9a6195888d0052 0x14621d5c60f1b35 0x5dc1d543d58826)) (q (w 0xfde0468c3e8757 0x1a8a22ac4070865 0x220441b87970982 0x114423d83750f9e) (w 0xdd63e7888109e2 0x2a3441d87b51595 0xdb43f8445b8c3e 0x144302829901e2)))) (q (q (q (w 0x1bf43ba856f10fa 0x34c3e187bd1106 0x21dc7268c631a46 0x187c326837510fe) (w 0x223401488850b82 0x1fc418486a28533 0x7c647449386da 0x27c21789390bde)) (q (w 0x3a943e683111a9a 0x574111858f0ca6 0x1ec438889910f1e 0xfa440a87b50f52) (w 0x126c46f84c10c7e 0x187c1ba887f10f2 0x223401488850b82 0x1e3c1ea85ec803f))) (q (q (w 0xc6c6a6863d0f62 0x163c3298ea509c2 0xdd443f887915da 0xa444285c10c3e) (w 0x7e14c801f111a 0x21f40288605050d 0x1dd45e688830ade 0x7c3dd87bd12ea)) (q (w 0x221c2e0849308b6 0x21fc014888510f2 0x146a00fc88d06ea 0x237a14cc88d0cfe) (w 0x222c33f8299164e 0x7e246888d003e 0x223400f8b0b1121 0x10bc0ae87cc8533)))))) (q (q (q (q (w 0x205414c88df0a3e 0x7c44886750442 0x19ec4fa401f911a 0x7e446801f04fe) (w 0xa662ba856b0129 0x1f3c44043d59116 0x15bc446401f803e 0x7c264844e8927)) (q (w 0x223433d85208ab7 0x19ec1fe83d9097e 0x223424987cf1102 0x395422745638bce) (w 0x2244315866d04d2 0x2234014888507f6 0x25443e801f09a6 0x9a61ba887f0ac6))) (q (q (w 0x2e4c29b8e33057d 0x177c1c28881151a 0xdac04a88911c9a 0xdd443f856310fa) (w 0x21dc4468029110a 0x16cc227426984d2 0x2234134855b133e 0x21fc2b18095003e)) (q (w 0xb8c610426986ea 0x158c43e82690fe2 0x223401488850bce 0xf5400f837510fe) (w 0x9a6446837510fe 0x2244726840d12cd 0x223c179801f09a6 0x15f2171c87704d2)))) (q (q (q (w 0xb8c23b888b002e 0x22040148ce3043a 0x224200bc88d0f9e 0x21dc00f84d3108e) (w 0x5c3f8837510fe 0x7c27b8269111e 0x7a00bc7cf1102 0xb8e3e7888109ee)) (q (w 0x5ec44584f50755 0x176c17982e31122 0xa44428883002e 0x2204447801f09a6) (w 0x5e44682690f9e 0xb8e00b856b1119 0x1dd42b78d6110f9 0x23f42e087bd0dc2))) (q (w 0xa444282e31116 0x7c269837510fe 0x5c4468269111e 0x220400f84f71122) (w 0x178f9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1148554809277882420),(1,1153061707440439407),(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,17181245480),(12,1589839394113216572),(15,14899544104),(17,1080989819751440537),(18,17047003262),(20,2040039),(23,1139537709519003701),(24,255046175683590621980342403108),(25,8892267487368790024334),(26,1612345298024325127),(27,37783101282035263670394928),(33,126457260597391),(36,15369576601),(37,7305658333200229924999),(39,136904298537032),(40,108203546837467422681391177),(41,9445872508401713119451),(42,10920927381589449711621),(43,1261048029516054533),(45,15101288644),(46,1117002668414541833),(47,4685981958111746252841),(57,9372085527150213128245),(62,1117003217700716560),(66,131956026753228),(71,34897589168445561679322718516925607900640960856126),(73,918838238302544004),(74,1139536063473451095),(75,15237582624166085443646),(80,123159664312345),(81,113260906021007),(82,114860939934234693262360653),(83,77380107905922524633079953),(86,1026907036435193956),(92,1932092072588951571),(93,15101255881),(94,76472749431397802812129414),(95,124259512541331),(96,1491011),(97,100067571884085),(99,10268860468),(101,10537295924),(103,1204276),(104,8523409190178344116377),(105,38388006967746293205024828),(107,10268745780),(109,118211393167513),(110,10537181236),(112,172882219891467661308025218158220500336679),(113,14161658060),(114,702645114552483893),(116,77078356174462170498187452),(118,420610109158903482080714641909616730226713),(124,13577366650331427348521),(125,9445854485756463734984),(128,123709420675158),(135,1040453574143000708),(141,1966243),(146,109961632555080),(149,136901614182452),(150,72543851211614501198807185),(151,950363987262095510),(153,1121506820416020625),(156,1567320846489067581),(157,4685927890723740713001),(159,115465624213973144219402310),(160,973058653721318497156032217154),(161,139102650998985),(162,130302598029444),(163,548888),(164,16644874441),(165,9187302802008508219542),(166,9445881520549575532763),(170,9335133488917089820806),(179,172884213875445638384442215364310881337410),(180,421967749017621098016838501415330152333316),(181,8855405539813737554073),(182,131406069620886),(183,163281503690788),(184,9445872508950931800237),(185,139103590449315),(186,702641815212294169),(187,17181712603),(188,123709488152729),(189,38388006967746293205286972),(191,1711436586065436741),(194,117659086823510),(197,38388006963242140734758953),(198,13577375657532225880105),(199,95119098552372),(201,125905692565556),(202,3800484180133484576809),(203,113812205420694),(204,31133049917338539434254358),(205,37783101291044111051563044),(207,314470925933343368480150691865),(209,125908712800453),(213,487341180580489076776048147448436835418128),(214,10846928735012546469894),(215,16644251799),(216,13208377720165357707305),(217,5030631864864080937448332884230327),(220,1013423726082072711),(222,1040432131183337622),(224,33249260523574189116170278),(225,1035923583082487942),(227,15975159623998408925225),(228,17614319690372887953074616392818409476),(229,4686036006804967432262),(230,455617248347862558440222941285),(233,126455716831369),(234,1387177408666705956),(235,69520023853916902682468502),(237,487302628465916385529830490323858858819628),(238,122060220416132),(240,4686036006802215591989),(241,13245334269153927553118),(243,140752589652175),(244,1769972931565568044),(246,38388006967746293205008432),(247,1026944425064693846),(248,14093884496543895789647),(249,1139528916715102370),(251,38387195256940211869229097),(252,10939768893),(253,123709488234653),(254,102266259734690),(256,4169459613248996679725),(257,2576175538829649066693219435855944),(258,9408924972110761935031),(260,572025879736541237),(261,117657945514070),(262,11806479219254102499369),(263,105016045478050),(264,123155571064928),(265,4612172462716038299684),(266,348484703152074058332302899361715660955673),(267,10920981455022487576612),(268,1040449725516685447),(269,77380587633858430155210914),(270,140754199715892),(272,140204444491933),(273,14094753694022032130095),(274,886396201694690895436865437737),(275,1612345298024652847),(276,487305287043602413890328299680920874065986),(277,1720444885033271343),(278,1445725307763671102),(279,1335320),(280,923348435066822791),(281,109961632350233),(285,109960827043865),(286,131957436235919),(287,7010555477762455486575),(289,1387164214258737193),(290,16107413638),(293,13134969046239419998249),(305,3800484172986658922518),(306,117657408552985),(307,37782732347132897281876009),(308,16979918888),(313,4686035998005518434333),(314,77078356138405333248000157),(315,12282388532),(316,12550823988),(317,1126023616599310493),(319,138555177050236),(320,85772108619829),(326,12685090868),(327,139104328851662),(328,846777896962129972),(330,131951663906913),(332,1139547611097006167),(333,735367516901874501899172282409),(337,7181353014),(343,101717107875892),(344,238048294379556),(345,136901614297140),(349,85771570847760),(350,1013428127080710198),(351,136901614051380),(353,833265997897203765),(354,1116994424628641845),(355,139647641436185),(357,1116994423688986677),(358,1396149423549374502),(359,10470162457),(360,130870721258093759498174490),(361,108207052178256423948238951),(362,1089588),(363,138003609215111),(364,9408979025201693687970),(365,828762947891413044),(366,72846082598948770449334408),(367,1540298698364862486),(368,140200014716980),(370,1121500773101920308),(378,15385134050510213914643),(380,172884213875445638384110052359498304397341),(383,38388006954235494054682697),(384,103916399468596),(385,16644276376),(386,1139514621251829917),(387,35559425033071745622833910847916908569),(388,1286196),(390,851282595698409525),(391,684627416702812257),(395,14362550358),(398,16644833436),(399,16644177949),(400,105015642783906),(401,77380661420844620061180066),(402,140204444491996),(407,4686022494356817502249),(409,1080982120351064196),(411,1153061707440644303),(413,80273342496835),(415,9445881515600766533777),(416,139103120875677),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,4612122919274396909628),(426,1459208065542299657),(427,99143871148959455724503044),(429,7708202052238864384415947920293948),(430,7010587004609114480775),(432,855785096552194183),(433,1026932878649892996),(436,13208377720165357969481),(438,1253428),(439,13208332681418627137543),(442,14429782056),(443,126035128822244115048996883),(445,47152793000966896681934901),(447,1040432681274671254),(448,138555176222745),(449,115154243088435036375621705),(451,59489200073339399239978221249753325574),(452,1035945575865450695),(453,10920963413135516311560),(454,1035941177416278150),(455,1035945575462789254),(456,896320791733747847),(459,10920936384940078211079),(460,1013431975707648145),(461,2576175538225075449395465035399212),(463,100066027905078),(464,196266852524068),(465,15237519568273341603919),(467,77380587624862778054598864),(468,3726683693039898501161),(470,1567320846489067548),(471,15053020595190753755202),(473,923326993851793540),(475,1080965075907248157),(476,932334193106534532),(478,12618144960200965808201),(479,986377388634980484),(480,1031445275578351822),(484,999908531435061383),(488,129661463572743782413180940),(489,131951596797981),(491,812186593374793230411010482246),(492,1080987620258488521),(496,130307229204685),(497,138548666663009),(498,139648245415964),(502,1657386791655301168),(503,309073252423276170384538187657179788771233073170071596),(504,1139547610023682263),(505,118211258908829),(506,15237582624165011775561),(507,8892267504962184126609),(508,1842030525603495980),(509,4685981958111276752969),(510,1153060608935755995),(511,5152328794134201801638031211503752),(512,61146779990768680132836224800051904558),(513,1031445275578392782),(515,9445881522746920943823),(516,1878069771338481717),(517,1153045214430601361),(519,1148536116372553878),(523,138555176222816),(527,8892253978219175354504),(529,13577312605487772336145),(531,2271892347914856037619194541916176),(532,4612194981816908029997),(533,1117025213370474697),(537,9335133491116314910926),(538,10537189489),(539,6652877960071084024494451570294788),(546,1616862092596797462),(554,633902378470248624474554032338),(555,140754468774107),(556,125354594041884),(557,51344007512731205387563696612996251701),(558,846777896961876020),(559,572017632728244262),(562,314470019238983161109105008662),(563,1121500773102067859),(564,139648446742553),(565,4237311749177297981555786200275051154778791982),(567,1540300897656692758),(568,126035128835757662777286697),(570,1657386792661942313),(580,572019282264440880),(581,124826092304153396034289690),(582,92367365840936),(583,77380661420845722727334094),(584,15385147569556507369540),(585,125907571638312),(586,68625127698899583332016240310006505542),(587,38388006922706995309355049),(596,262472305979671133941301526556),(597,131951194325124),(598,307041169708493860410606764060),(599,1013430323218923662),(601,1387141674136084521),(602,140754602909886),(609,3991987215781190081523141789265487285484634156),(610,100065759469622),(615,1148557009844174920),(616,1135030266232430748),(619,968375087236694163),(622,277331515939669825596911108140),(625,1121500773102043188),(626,311992929976338370547801489474),(638,419274401176634167214271959880496964812825),(642,1148544363515273416),(643,1144037465621446861),(648,1148554810351624244),(649,9335174029560946368712),(650,1148554810352066750),(659,936828446482432135),(660,999919526551462030),(662,1711436584522055740),(665,140754602909879),(667,1139547610292166844),(668,279807698139001512914401493030),(669,9371959419221404950654),(671,9335174022963674816585),(672,1837510434241421316),(674,3948067158065498464297),(677,7379269648765816537155),(678,38387564200843729929707537),(679,109961364119624),(680,16644251676),(681,34156213174254881468891177),(682,1121499673590530100),(684,828762948495392820),(687,8993013788),(688,1153061709319733421),(690,846777346602336308),(691,103915594154037),(703,16644243553),(705,684620814129266712),(706,1333121018059104264),(710,64987511328579828742283317),(711,210015244632123),(712,12101424440460393652249),(713,1153060607593316540),(714,1148541614467727558),(723,1008886589873487897),(724,1441220604396478512),(725,307042076661112988414421516332),(726,2150170653798176453410861072367660),(728,77380587593335930254500013),(732,4549872033103966266778950729439387015143039042),(733,131956428636185),(734,628942456107956358676828561449),(740,633901773121827541579377868853),(743,33854018585804027250196524),(744,99143871148963304418385990),(745,4685981958108659228710),(746,1148557009375387855),(747,1148557009912471759),(749,140754199961652),(750,702645114888028213),(751,4685981958111478079561),(752,936845489248239751),(753,628943060570866151695617171481),(754,1144045712428351662),(757,1148554809278128180),(762,7564047874164373119029),(764,11363649245956354228265),(769,1040455223410835663),(772,1612358493171146819),(775,140753663434957),(787,8993013784),(788,262470492037476336092465086468),(791,1000348642941862232041174974470),(793,131951932522548),(794,963870935705747542),(797,16644276368),(802,9445872508401713160392),(807,100059182432280),(808,7748194942240954539450896461873196),(812,208915598762037),(813,131951596798049),(814,932341889620869256),(834,76473708756679523212951740),(836,3481897),(838,1787965337157812228),(839,1148550411231920273),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,684620819028484120),(844,1878069770264739893),(845,1148550411231920335),(847,1143998426447847477),(848,4169450593402741030960),(852,999917328870719671),(853,77380587539285585618550941),(854,14698602649),(855,886468435086330460110831534102),(856,124826092160020613624643610),(858,17614096554156082120619024945135108102),(859,14698602646),(862,3514649),(863,3547417),(866,8486515704233505439944),(867,1035951624051941576),(869,3252519),(872,3449129),(873,255046176679795871702692831273),(874,68914527665196939723743260),(875,3547433),(876,16980517089),(877,14352044320389790793794),(878,1783483730447679532),(880,3449175),(881,14499618272979467206722),(882,131953744617584),(885,140204713058509),(888,123709756727446),(889,15053034108739421585474),(894,3547447),(895,14942340130748496445506),(896,1878068121400131634),(897,1153060606586691772),(904,3547457),(905,3219805),(907,3252549),(909,131951865233433),(915,1481746407194722384),(916,3481929),(917,3514697),(919,123709152592029),(920,3318109),(921,14610298737421724516418),(922,1013431976714641553),(923,1657456611449118793),(924,80273342496875),(925,1031446924644434117),(926,1026900988382969956),(927,140203907621065),(929,279805582297442758076450619465),(931,3137879),(933,1544804499565822014),(935,900800198816596040),(936,1992356458997280194564),(937,1134987379439861884),(938,12876304794493026664514),(939,1143994578694602878),(940,12618036865013211799574),(941,89469366052500624518725640),(943,1148557009911390269),(944,1661881595122647120),(945,963850593599782998),(947,3416421),(948,3449189),(949,3481957),(950,140204444623032),(952,255046176679795866753950859272),(954,3449191),(955,3481959),(960,136354543149262),(961,123709823770769),(962,819735405523927094),(967,3481969),(968,1035908187637710950),(971,122060556394658),(972,684627416702812184),(973,1008886589873487968),(974,138548733771873),(975,657604719426961424),(976,255046176163273525740431646761),(977,8855337958878606925848),(978,1153060609002791112),(979,126039962567322489535766569),(981,89464237222577360865640473),(982,138548934582325),(987,3137845),(988,6247244621162532862840330510188548),(996,307041169708493862060008423452),(997,6247244621162532862840330510475270),(999,11275083816),(1001,1148554806526181472),(1002,136354073264332),(1008,38388006967746290587762736),(1014,1035946125218201747),(1015,38387564223370526038982704),(1019,13134545706772720951337),(1020,9298280511169976664088),(1027,1441214007326769193),(1032,9408924968812025708745),(1038,1116993323170717828),(1050,4612235513113841639501),(1053,6267579042081335271672296522612780),(1054,125354795368545),(1055,4612194980714644938793),(1058,8043748802220925706402),(1059,4686035996358532849689),(1060,1540278906014343187),(1062,12618036865012607426579),(1070,14094316844858177626215),(1071,13208364209366475923529),(1073,169333179736117),(1074,13208364209366677250121),(1080,10846928735012546469897),(1085,1148541615004549255),(1092,15089828501747556081668),(1099,1477231810236194886),(1106,1711436585125765173),(1111,69521425950599287018160262),(1112,77380587633869427754893516),(1126,7932928714642126086279),(1131,68009087940328049276493959),(1134,15101255863),(1136,1540282755445891091),(1138,633901773896658357116427010258),(1140,136349240836228),(1150,14093884498193834369118),(1167,1657386792661942317),(1174,14905478176593219559468),(1180,1013423728363749521),(1186,1819524075560099884),(1188,8191282214715092287632),(1190,108208269694890482143649862),(1199,12618036868861838114889),(1200,269902968640626434001976442908),(1201,9335178537559155777589),(1203,1720444885033271358),(1205,126454038577249),(1207,3383639),(1208,125908847091913),(1209,3383607),(1210,3416445),(1213,2535605767862373051751216791896108),(1214,1153061708313116883),(1220,1540282755446104086),(1223,140202162667673),(1224,3383679),(1226,9335065931074389024913),(1228,3121521),(1230,981885336094474395),(1231,1148557009912430812),(1232,1878056573977665577),(1233,1612349146651205702),(1234,1148550411634614491),(1235,77380661380303427321823394),(1236,1148557009912299708),(1237,6247616059698610531864942471454761),(1238,101715093651496),(1239,1153045214564843677),(1240,33249260523596731722121289),(1241,5192923331756370241040753789149225),(1242,1148519072331514006),(1243,1148519072331612310),(1244,110511119958040),(1245,2629941),(1247,1026935627428962436),(1249,8377207150223629689048501349703702),(1257,38388006967746293205008422),(1259,833251703238492188),(1261,67102135280663800927461526),(1262,9335183030162929844424),(1263,4685981949314176983088),(1264,3023207),(1265,100065826226228),(1266,9445881507354093740240),(1268,262470492037476332793191841836),(1269,3416373),(1270,9445872508949925167261),(1271,118211594494087),(1273,169876224393224),(1275,138551150108828),(1276,3383655),(1277,15101288656),(1281,1711436584253612092),(1282,140754602959056),(1283,38388006967750141026107440),(1284,38387564232372776082063408),(1287,633902378470253114877692625053),(1288,77078356174462170967818414),(1289,1121528813467697297),(1291,209460992057394),(1292,1004420927826411592),(1293,1396163716931960851),(1294,1391681012522254396),(1295,4612235508163488948260),(1296,42540468476322859470383818767812706438),(1299,14899929238),(1300,3121463),(1302,1121498015665127448),(1303,169328817659957),(1304,1396185707164614694),(1305,85772108308504),(1307,34155880916661281571020838),(1309,76775054650753708889129102),(1311,37783433282875301464260644),(1313,14020097521898996146268),(1314,3449161),(1316,38387896201690914952200230),(1317,1013430876330508438),(1318,2150190453584585897409895756611588),(1319,1387177408264028189),(1320,11990861078954968186946),(1322,12618144956902162448454),(1323,139102919516317),(1325,7674768858908179153032),(1326,13134536697924198768681),(1327,3121495),(1328,3514711),(1329,8265109703064537825376),(1330,10920927384338698674214),(1331,886420685468218481171663208511),(1333,8302016732800453058632),(1334,1711437685778513980),(1335,824256599484973119),(1336,563008784071827497),(1338,24181209932205710035435528),(1340,140754468610253),(1342,99135717629532080812924953),(1345,1148541614467727495),(1347,1612356293946564646),(1348,140752589611213),(1349,628949710696143916159818317878),(1350,3547445),(1351,12101573072442572193860),(1353,9482747975546707083364),(1354,1157562001888608368),(1355,1148557009912447183),(1356,17114554525),(1358,32644723813294625893433412),(1359,10920981453922841731110),(1360,1008890439305035872),(1361,900799097895395409),(1364,1720444882952634419),(1365,1013430876867518609),(1366,1153061709319880894),(1367,10470162529),(1368,963856088674517017),(1369,77078245453459833969107097),(1371,1139537164662710374),(1372,1481753003056136245),(1374,9445872508949924913213),(1375,118211594215559),(1376,14020088513050473963580),(1377,138548935098465),(1379,15237582624166085640230),(1380,14899929223),(1381,14020088513050473570349),(1382,38388006967749042118574128),(1383,3210012724991399206937),(1384,123709823836368),(1386,1013430876867518663),(1388,123155772080153),(1389,123155772538976),(1390,1121500773102272665),(1391,1008890435613466677),(1392,124825391327875845084078121),(1393,10920801280799883444249),(1395,15237506057473788264470),(1396,12101573059248230899720),(1397,1085481871150817416),(1399,14130701413051953504329),(1400,1607853794636169276),(1404,14430027926),(1405,1153061709118447806),(1406,1062975421307985957),(1408,60150848751903525773131908),(1409,314470321470415540720478142508),(1412,8781474434586324025489),(1415,1135044011469275208),(1419,38388006967746293205270608),(1420,34156213174254881670037540),(1422,140752589529289),(1423,77380587588826834210095305),(1424,238052656472117),(1425,15237474527328594370598),(1427,1153054010859307215),(1428,140752589611216),(1429,1035942826683719814),(1430,1153054010859249871),(1434,7748727289405614060789395989651518),(1437,101165338640517),(1439,16644276249),(1441,9445872513900143747260),(1442,8855401035659521876039),(1443,38388006967746292735410224),(1448,38388006967749041380261936),(1450,8523224525002509566087),(1451,13208364209365737611302),(1452,67102135271651103778979985),(1455,77077507516117049700319382),(1456,9335178530961348853917),(1458,1612349146651205670),(1460,122060220588185),(1462,7748766889280406320438368174661726),(1463,13577375657532561612848),(1466,8892344050210917417096),(1467,13208332683068834390054),(1468,16644251745),(1469,8855121781692070961176),(1471,124258908258427),(1472,1657386790648406055),(1473,1139547610023387289),(1476,1720444885033402430),(1477,1135007172124975158),(1479,1135033560404377661),(1480,569514685130579030131716055190),(1481,139104932864184),(1482,1153061709319749822),(1483,1657456062096048176),(1484,13134644792563942072388),(1486,13577312605488041173069),(1488,1022615853111144877463259627542),(1491,1396163717401862163),(1493,169328817692725),(1496,13208332681418425950249),(1499,61147003104704680988997221355635703874),(1502,13208440776058035019846),(1504,15385147558008279416877),(1510,14020097521898996146236),(1512,1711436584052031547),(1518,122060220457095),(1520,1135029716073300092),(1521,1396220891536703526),(1523,122060220211335),(1526,210015244607582),(1527,63473212927221098099327446318045315116),(1529,12101424440460527869977),(1532,118207567093831),(1535,2271899778577775274351287710793772),(1536,1445725307562344510),(1537,968389382095954055),(1538,108207052178234428816678950),(1540,14899929286),(1541,76776087740493725991239843),(1542,12101519016052702519301),(1544,2576128491667288936085707345477676),(1548,314468810091802611547632033836),(1551,1035941177416278183),(1556,1013429776952729733),(1558,1711436586065633325),(1560,118211594543305),(1561,15436906723),(1562,1080995317645164735),(1563,115154353777909426801123369),(1564,279808000370424893023302664236),(1565,1720444885033402462),(1567,1085481871150817420),(1568,77380661434355418943291554),(1570,139104932995256),(1571,9372081033455855206584),(1572,792713258406576263),(1576,1396172513025081391),(1579,1117012568382750917),(1581,1711436586065690677),(1582,1076486768202145926),(1585,4686036006804967055413),(1588,38388006967749042118557776),(1589,1153045214430617801),(1592,140204444491960),(1593,314470925933311835585707646984),(1594,15101255833),(1595,999917328870596761),(1599,8486470663288422318214),(1600,465523892125557326400555437718122614956036),(1601,101165338599559),(1602,14093884491596093440062),(1603,968375085223182471),(1606,1121496924476006553),(1609,69520245219352135872135336),(1610,6004048859930054122425796314603556),(1612,33249260510085932839911446),(1613,1544791303614152742),(1615,1724940787072729168),(1616,14765711556),(1618,314470925933311835585707712529),(1619,314470925933311839435676106760),(1621,118210789040263),(1622,1603340847884836900),(1623,38387564200851427920691238),(1626,563012082606710825),(1627,14765670533),(1628,139105067081924),(1629,123709823770825),(1630,1148518522240155798),(1631,67103426629301357362954382),(1634,140204713124024),(1635,1657386792661884945),(1637,108202661339699891323461673),(1638,17114521753),(1640,262460819745340580137078677510),(1641,999917328065290393),(1642,140203907621072),(1644,1153045213558063254),(1645,1603336997177827369),(1649,140754199961753),(1650,34156213174253781957345348),(1652,122060220809351),(1654,61146779985817524438604509915531132972),(1655,1008926177124515936),(1661,3984960646211910934569),(1662,118211594543254),(1664,4501446951832616607794),(1665,1148557009912316094),(1666,31133566520765789206003734),(1668,122060220588179),(1670,1153060608667254963),(1673,136905372737720),(1674,945862663279975253389777682526),(1681,1720444884832075831),(1684,1396185707164614678),(1686,8892344050210917433480),(1687,119687567288493311217205314),(1689,11437553330685045284889),(1694,10920927384338698674184),(1695,101165338615944),(1696,1035949974515990728),(1698,945851176566060885467527635054),(1699,14093884498193834369086),(1700,38388006967746293205024816),(1701,1657386792527724561),(1702,309519165997544756919495245870),(1704,38387195256937462955900969),(1705,38388006967746293205286953),(1706,12101528030949210136644),(1710,123709957996701),(1713,139103322169540),(1714,139103322169477),(1715,8486484173537817460935),(1716,14093884496544566927407),(1717,13245334270803194994789),(1718,208915598770235),(1721,3800484176835083935785),(1722,2150190453584401461496005454520324),(1723,169328347815977),(1724,8486011239493997764656),(1727,76170591758966841065111705),(1728,279807395833728110513388732462),(1733,13208364209364596613161),(1734,1657386792527724585),(1742,140200551743650),(1744,1711436585126035509),(1745,1819512527668027438),(1748,1603338098971279396),(1749,11363757328498919055401),(1751,1612420065151197254),(1756,1441214007326769199),(1759,1008906931979452512),(1761,124826276857168573095288894),(1765,77380587521257991828602904),(1767,136351724003460),(1768,6752210975541687255068),(1771,1117016417277452433),(1772,3800421130838347137049),(1773,1153054010859290769),(1774,136354543165644),(1779,77380587593326032367927453),(1782,309519165702432890982991708228),(1783,13208377720165357772847),(1785,1130507972356915350),(1786,1148554259522642124),(1792,108203546837467422882717769),(1793,16644177945),(1794,77078245453459833969164438),(1795,1400675013006606377),(1799,9150670551779823460556),(1800,824256600089084054),(1805,89162190343223924555874370),(1807,13245334264205454065726),(1808,101553310987325458780586009),(1810,10470228065),(1812,38387564200843729929641992),(1818,1932095923027591238),(1819,1153061709319626942),(1821,819740898182479925),(1823,1144051208039678052),(1825,172882219891447854267765631997890252881964),(1827,9187302805307244429465),(1828,38387195238940657974698025),(1829,34156213174253778937184297),(1832,101167351931016),(1833,136901479833736),(1834,9445872513899338244253),(1835,1148540514217820232),(1840,571990141716308016),(1841,9150274191577006022788),(1843,1387137825644027909),(1845,9445746397716005118097),(1846,2576175536713622981926657091674158),(1847,9445849982156702089420),(1848,945894393560868001294238335014),(1849,1842034377115516977),(1850,140754468741339),(1851,1144014920800567422),(1853,1396198906136027189),(1859,13134536697924534214661),(1860,122060220711091),(1862,108211479504872670568833097),(1863,38388006967745190941876272),(1864,3800421132487614603289),(1867,77380587588826834210005192),(1868,37783470270965980770877486),(1869,1035913686403563617),(1872,13208377720165559361615),(1873,69520245214845787398389897),(1874,14093884491596093415511),(1875,446468079699696563647250176208109058965570),(1876,38388006967746290587762729),(1877,13245217148622694719493),(1881,139646432870424),(1884,123155571204192),(1885,12618036868861837647879),(1886,15237506057473787895815),(1887,124825649622825273462874167),(1889,1040435979809603719),(1892,628943061603883831368224251945),(1899,16644276321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc445848d02f5 0x220400b86751122 0x223c00f84d30f9e 0x2234014888504d2) (w 0x124c1fd887c84d3 0x224444582691106 0x220400b86750cfe 0x21fc00f84d30f9e)) (q (w 0x2234014888506ea 0xa1410385ee802f 0x334200fc2ef049a 0x64c2aa40398072) (w 0x9a620a85ec8327 0x130a142c0290d8d 0x13d473542e3844e 0xdd627387d485df))) (q (q (w 0x202a1c2c12b1725 0x2cfa1d5c38506da 0xe161d583850612 0x1efc209858f0801) (w 0x6a43bb87890a32 0x370c26984e109be 0xfec2e98e010b82 0x256c0398319127a)) (q (w 0x1b644a986450ce2 0xe4c28482930182 0x6a629f8931097e 0x145c10a84f7122d) (w 0x242c2bb89111d2e 0x244c3fe80290cf6 0x12fc0d48909030a 0x27720c2c3850726)))) (q (q (q (w 0x12fc2c986470e06 0x6a4161828c8353 0x254489867b1726 0x8560c283930526) (w 0xe4c10a80950201 0x11941fd4101830a 0x19220c2c0f10b82 0x375c04981450c5a)) (q (w 0x24e05a80af0876 0x6c2cd86950a81 0x2ef200dc5310a5e 0x19c474414583c6) (w 0x111a0f1c01700e2 0x12a210ac3bb076a 0x30b42e5865109b6 0x38421c2c61f10ca))) (q (q (w 0x39c20ddc1190376 0xeae2e089f91322 0xdba168c26f05a1 0x9c40c08387149a) (w 0xa1c145860504de 0xa844be847a86df 0xe1e33a8c7109de 0xe1c150816d1869)) (q (w 0x108a150c02918e2 0xe1e40487c516f6 0x244c4ad83fb1279 0x1d6c08f8444876b) (w 0xeac19786cd150e 0xa448589110b82 0x71418c83170ffa 0x15d408088f2823f))))) (q (q (q (q (w 0x284c3ec43ab8ad6 0x26843678d3d049e 0x12fc15981a905ce 0x242447980611726) (w 0x15dc00b856b0aea 0xc5c3fe83ab116a 0xc5c3fe80a10cf2 0x82e18b820a8757)) (q (w 0x2d642948c290c69 0x2740f5884f0a3a 0xd7404043bb864e 0x2c4059802703a6) (w 0x23421d8d0d07ce 0xeec27580850b66 0x15bc355809d064e 0xbbc1d58029109e))) (q (q (w 0x1f640ac8821098e 0x19ec18b87fd02c2 0x212013c20b120e 0xbbc01380530816) (w 0x5643ec8821098e 0x82c483867b02c2 0x9e1d583170ffa 0x245c42784f705b1)) (q (w 0xa448581a5023e 0x9c45a80170756 0x82c4834027897e 0x39541864027804e) (w 0x7ac0fa80e9010a 0x284471b8d03096a 0x14e336862b0052 0xc5c3fe8afb0141)))) (q (q (q (w 0x2e4a059c66d0c56 0x12fc10d40e9856e 0x2cc336884f065a 0xc5c3fe80a10c56) (w 0xc2455889068143 0x4ac18b87fd1726 0x327c32940b3804e 0xc1c07488b483a7)) (q (w 0x1ff41058907009e 0x28448b8027062e 0xa448583ab1222 0x10846a540278166) (w 0x2ce01389128143 0x31ca074c571002d 0x246c47a87db04a6 0x24620fac921124e))) (q (q (w 0x1ac00b420b8092 0x86e0d28a7480d7 0x3fe01480ff0fd9 0x842129c8e50c85) (w 0xc1e45b8e5306c2 0xc36027883f002d 0xcb63c287a10e79 0x5be0c1816f1a79)) (q (w 0xd7626484b70021 0xb9c179818f0ac9 0x140427d8cee831f 0x50c05e88448757) (w 0x351a05ec37d08a2 0x26444528acb05c6 0x1e2c3c4897513f2 0x31a42f684a1093a)))))) (q (q (q (q (q (w 0x107430f85990a4a 0x128463442e38b82 0xb942c143bb8b3e 0x57c170880b0656) (w 0x11744fb8c9285cb 0x17ac40543d584ee 0xb9617082e50ffe 0x26da200c27716bd)) (q (w 0x100613b8401055e 0x100419584e31245 0x36fa200c2e502c6 0x1a3a205c82301ba) (w 0x3743cf84ab0982 0x10042058113021a 0xb940b0816302b2 0x10342f5882e881b))) (q (q (w 0x58c0ac84010816 0xa459f42e585ca 0xb94014880b05ca 0x13dc10286328803) (w 0x81613b832b1d86 0xb92205ce2515b5 0x160a102c401040a 0x3743cd440d826a)) (q (w 0x3b0c20681630196 0x9dc20082050656 0x29aa065c2e105ca 0xf429340dd8882) (w 0x1f140b187da807b 0x5840b287fe840b 0x3774046852685c3 0xcc1908b5906c2)))) (q (q (q (w 0xce221886b0132 0x200c40482f71d51 0x64a172c80f0fd6 0x734754882505ce) (w 0x5644198827105a 0x5c33f827f05ca 0xaa40da861b1726 0x32c18883210606)) (q (w 0x9dc5aa800f0816 0x64e1b683090226 0x44c0c984e30605 0x189c0c9c36d0612) (w 0x2dc221882c839b 0x83c75480890042 0xf5417383110642 0x209c409827708ba))) (q (q (w 0x15640e1420f802e 0x9fa172c2770552 0xb946e88029041e 0x15c4412420f8052) (w 0x15dc1b5882d0396 0x2e4c13f820f009e 0x13e01488271042 0x63c41289d31059)) (q (w 0x9fc2b88577033a 0x2e4c16d82e50296 0x20cc413804f022e 0x7340ac82cf1026) (w 0x102c0c983030052 0x13e1b680cb0612 0x13c159836d0605 0x148c57e404f8612))))) (q (q (q (q (w 0x13e427f80848197 0xec41c685948297 0x15ac1b18c0b08a2 0xa4474418f8052) (w 0x5c3a78e9110b6 0x15d44354193868a 0x12ac3b18193039b 0x15ac4744193868a)) (q (w 0x19dc4f2420f8956 0x18dc0c788e8859f 0x63e25580bb068a 0x63c437867d0c1d) (w 0x12ac05d820f06c6 0x15dc435418f868a 0x64a172c095041f 0xd14255822f0aee))) (q (q (w 0x64e3c288e9031e 0x29f40fc89a10e49 0x8bc3c885db002e 0x21ac014867f0aee) (w 0x1d4c39e834d0326 0xd641af874f05ca 0x12ac1a2818f0ec6 0x12ac0e68344831f)) (q (w 0x21aa0c7c18f06c6 0x63c1a284ab0ad6 0x63e1a2822f0b4e 0x63c1178d630b4d) (w 0x1d8c0e680948327 0x64c0c781730956 0x83c25540958ea6 0x48c23e4095812a)))) (q (q (q (w 0x12ac47486790c36 0x1d4c04a8349068e 0x1f542bb82988247 0xee425581230ec6) (w 0x1d4c04a83b3077e 0xa642bb84aa8247 0xecc3a987d50956 0x25604a83b9077e)) (q (w 0x5ce23084cd01c9 0x358c3cd8123061d 0x2543b18753031e 0x48e21f83d8812b) (w 0x18d20a6c6750299 0x13c41d54193822e 0x7e61708204839b 0x3502102c0290fd9))) (q (q (w 0xa4247420f8052 0x3ee05d80fa8533 0x6ca170c58709b9 0x161c5ff41b38052) (w 0xd1619e862885cb 0x88a1d5c2f30811 0x6040b442238c3e 0xee605d851282d3)) (q (w 0x5a160c2c1002d 0x96c00b43d58aee 0xf662bc801684b7 0x5a200c55d002d) (w 0xadc00b44098ad2 0x97e12f8016856f 0x5a12bc257002d 0x1e400b41d983b2))))))) (q (q (q (q (q (q (w 0x1fe03f801680f3 0x5a03ac075002d 0x19c00b407180e2 0xad615a801680cf) (w 0x5a157c2af002d 0x64400b41b7836e 0x6d60da80168323 0x5a095c12b002d)) (q (w 0x7140e1401783be 0x77e0e282608387 0x1602130c1c50591 0x7142be42c9838a) (w 0x10860e2857a881b 0xb2a040c1c50101 0x71416142cb838a 0x7160e282c48587))) (q (q (w 0xb1647483d50955 0x1e1415c8d131afd 0x1e4431b818f03ee 0x8bc1df83b30692) (w 0x15ac39e811d0052 0xdb404a82f30956 0xcb20fbc8e9058a 0xa43c8836b19c6)) (q (w 0x25417985750e9e 0x19cc2b582c506da 0x23a425581f70eae 0xc5c2ca8d7e858b) (w 0xefc0fb8757058a 0x8bc1a483470766 0x25431b818f023a 0x39439785a683ef)))) (q (q (q (w 0x7dc3cc8451031e 0x7dc0ba8798845f 0x29343118d0082eb 0x1d144248c0d1aea) (w 0xdac3b885250e4a 0x1844d0816f0492 0x15ac1ea874f0e7a 0x1cbc3c884490aea)) (q (w 0x12ac39c833b0052 0x254179822f0ec6 0x63c0ba81f70f32 0x7dc187409591d2) (w 0x157a04ac0950f36 0x2540fb879902b2 0x21c12f8b7482eb 0x26406f84aa831f))) (q (q (w 0x103c4a440af815e 0xb1608b8cbd0656 0x22412d8071016d 0xc3e0da81748113) (w 0x4fa196c5cb1345 0xdd219dc7c10ef2 0x19bc507434789da 0x4400581748693)) (q (w 0x174574400b802a 0x2b9a00ac9010fca 0x7421b437581ce 0x213457181d1034e) (w 0x1841b586e10da2 0x9a21d9ca4514fa 0x8404042698b86 0x49c08381748043))))) (q (q (q (q (w 0xd840ba40819a7e 0x184c59a40818102 0x39c15582a90622 0x26444b781b71386) (w 0x6de1768baa820f 0x3140ba41e983d2 0x37c0668174818b 0x134c1b2813e877f)) (q (w 0x2be467e8b90827f 0x2334062440f88a2 0x31659d810b024e 0xa22211c3191ae5) (w 0x140c162428984e2 0xaac32f861a858b 0x31dc15c847d183e 0x10de67e80290216))) (q (q (w 0xa430d840d0581 0x197c5ee81c2889f 0xaa415380e90652 0xa408582b919c6) (w 0xa640b686628653 0x7720b6c503020a 0x214c281845d81be 0x392c2df832288cb)) (q (w 0x165c16182511232 0x267c1ec856f0612 0x18ac33684cd0ac2 0x248442984170fa6) (w 0x15bc48c43238aea 0x11f62ba892088ef 0xc1a0b4c31302d1 0x22dc19588b70572)))) (q (q (q (w 0x5a410b43079246 0x1a2414b8a1b18a2 0x9b437386ed12e6 0x85e5178169834a) (w 0x15ac4908ccd120e 0xc1c41182f1123a 0xa5e49180291236 0x2ec2183c45108a9)) (q (w 0x2a344fc87b50a5a 0x2f8c33543138dce 0x362c5d885bf0c0a 0x11560d2897313f2) (w 0xfca131c0f104c5 0x293c41181cd06be 0x67460243f384da 0x26445b68d4509a6))) (q (q (w 0x25a246c5c113f2 0x123e4c88c8517f2 0x5d20e7c6cd039d 0x2ef2249cb011956) (w 0x289c1b284d31c3e 0x38c5bf44b595f2 0xd941bc829f028a 0x8c404c804b1476)) (q (w 0x26441738d14853f 0xde636786cd1342 0x12de62282c307a9 0xa046f38d0d0375) (w 0x5cc1b183db07ba 0x15ac228800d000e 0x37c0ba41bb8cf2 0xf762288c7e87b7)))))) (q (q (q (q (q (w 0x11e023858d116d 0x31fc01fc03f15f1 0xfa261c02908a2 0x8d40e1403b8076) (w 0x44426b803f854e 0x2b1c0e7411184fa 0x9f401f82a8839f 0x1b403b879b01fa)) (q (w 0x84201fc2b90052 0x3ae407ec12700d6 0x9f418742118582 0x2a8211ac9b7136a) (w 0x33144928cb501ae 0x15d4490805f124e 0x246c2b789190422 0x40c45b40d78052))) (q (q (w 0x31a06bc12701ae 0x24944908919196a 0x9f666285750ade 0x249c1058d51018d) (w 0x1f6c0ba824f04fa 0xfc03d8077116e 0xa448d80d700da 0x90c105403f8422)) (q (w 0x9b451886f513d6 0xae445b81a5057e 0xa448d8211007e 0x1de65a847c80db) (w 0x15d44d581691241 0x1dc492862b0cda 0x1b449380491232 0xfc15c82bf116e)))) (q (q (q (w 0x844014891b123a 0x1dec36b8a64807f 0x1b4c66587a10662 0x1032036c36b034a) (w 0x22dc0148ce30ce6 0x84401f88f500da 0x1de014891b0a56 0x14ac03b85110819)) (q (w 0x1de01f82110052 0x246410880d5052d 0x253431f407780ee 0x1de03b836c818f) (w 0x174c48c856b1241 0xa448d81a500da 0x163c18d8e4281af 0x1e243df88070be2))) (q (q (w 0x1dec4fc87770e22 0x9442e083fb00a2 0x249c48e88d11242 0x90e1e284268417) (w 0x214c10581ff1c8d 0x35c45b80291236 0x23d403b892706da 0x18141358211007e)) (q (w 0x93e2e0845a8417 0x1efc32983cf011d 0x1c444ba83ab0d32 0x1dec3b987770622) (w 0x29342f3854715ba 0x9bc10581830302 0xa2c135860504e2 0x24744688d77050e))))) (q (q (q (q (w 0x22dc014891b06d6 0x84401f88f501ae 0xbcc03b89270c3e 0x4dc1c2408f86da) (w 0xb944a2826f0d62 0x26444fc836b07de 0xbcc53683cf0dfe 0x25bc1de861f18b6)) (q (w 0x5f41248c94826f 0x172c09b420b83fe 0x88c081820b1076 0x1a2439487090f6a) (w 0x27ac546824f1322 0xbcc04786e70dda 0x246c48e885311a2 0x35c45b82b90052))) (q (q (w 0x23d403b892706da 0x16aa047c211007e 0x17045b785f10832 0x27e45338096826f) (w 0x82c09b40978b82 0x40c04b86cd0f12 0x9441fd89df09be 0x19e420689210a56)) (q (w 0xae4047892519c6 0x249c1b680d7116e 0xfc47a836b00ee 0x2344014891b0422) (w 0x102a01fc92310a6 0x35a203bc03f01be 0x163c44483f905be 0x29843c487bf0b72)))) (q (q (q (w 0x8043bc89f90eee 0x13842e0836b1c02 0x36fc11a408f87f6 0x19c624409780ee) (w 0x2d640ba825b0116 0x1f6c20580d7819a 0xfec26981611b7e 0x23d403b8097124e)) (q (w 0x214c1ea83d91242 0xa448d803f0ffe 0xc6c2e68b8880ef 0x1de15b8076812f) (w 0x174a105c9f30515 0x89c2d64211834a 0x2c0c32989a31876 0x14ba113c61f0a4a))) (q (q (w 0x2bc413ec5a5030e 0x3aea14bc2fb0b4a 0x77c2fd42a789b6 0x269a0efc5e50b62) (w 0x2a0c457417182e2 0x2cb400542df89de 0x3202187ca8902ee 0x257c303844b1cce)) (q (w 0x5dc27a800a8663 0x48a1e2c60f070b 0xfbe28f851b0962 0xfbc27984e90015) (w 0x96c10f4427963a 0x2520c8c1910116 0x23ea035c06b00ea 0x46416d40758e6e)))))))) (q (q (q (q (q (q (q (w 0x241a04ac2af036a 0x39cc1d7421f807e 0xb5c62e8478855f 0xb6e33386690c1a) (w 0x2d4046809b0109 0x10bc042409b8bc2 0x2d5a04dc09b0876 0x27c00543af833a)) (q (w 0x24007817488f3 0xc75f40098026 0x18e467640038622 0x5c2007c49d0942) (w 0x9d400584f90976 0x4e33785d50692 0x5c60db82e10755 0x31a0c8c5b50321))) (q (q (w 0x1ffa063c97513f2 0x9e4148421f843e 0x22c12d80b684eb 0x18341b2845484f3) (w 0x70a148c47b08fe 0xe4433582ad0472 0xd2611b81c28473 0x381211cc6150471)) (q (w 0x2a22ac8070622 0x11ee30686310c06 0x42c63b823908fd 0x20659d80808473) (w 0x37cc020c0410691 0xd2608181571566 0x2f4223ec20d009d 0x4c41242ed85da)))) (q (q (q (w 0xbcc51f40139266 0x71e17981c68963 0x50c0a580bd1811 0x1c425540bd8236) (w 0x368c3dc411b80ce 0x307c02284808957 0x10c1e4838c808b 0x79417288a4871b)) (q (w 0xf2633b830e83cb 0xdba0fbc0d903ed 0x6dc20e80f9001e 0x3e63268be0801f) (w 0x11e620f84790169 0x10c4005448184be 0x10c612f841f08f2 0x2aa20c6c41d0319))) (q (q (w 0xab223cc26b14de 0x55c11b80431d12 0xb8211bc10b064e 0xb62170cdab0bf2) (w 0x1f9225dc0090a06 0x10ae215807d0902 0xf54240c0d50afd 0x135e15b82aa8993)) (q (w 0x203a26ec0d50cb5 0x1fd225dc1630976 0x12d4188831909ae 0x2afc1af8801022a) (w 0xd7e014880308a2 0xd7e1af80e906c5 0x12ec1ec80d502c6 0x328465b83bf09ba))))) (q (q (q (q (w 0x1204264845101aa 0x6d402544bb8936 0x12ec76b404b80ce 0x2c61980be8993) (w 0x33f40a18971017f 0x177414080e507ba 0x321c11744d788a2 0x135c16080c900d6)) (q (w 0x13240148451196e 0x202a25dc49b0976 0x120441744c981aa 0x12ec4ac84a30903) (w 0x76405a81f889bb 0x2be430d89bf0086 0x13ec08a86830346 0x91401d85030a02))) (q (q (w 0x1e5c014850901aa 0x246508451196e 0x68c0bd88248077 0x140c28084fb1066) (w 0xa401d8827105a 0xbcc3cb84d31942 0x126c1ec84a30012 0x186c07c86828077)) (q (w 0x1e5c01d81630ff2 0x12ec00485090936 0xee26e83d509ba 0x206406689ef045d) (w 0xe843fb40f988a2 0x1146f943a18306 0x14543338a210c1a 0x19cc014832b022e)))) (q (q (q (w 0x209c06a8802808b 0x116622c88008977 0x2d1a1f2c3e5101d 0x20243fd8251083a) (w 0x138e280873a89bb 0xd3425d83a108b2 0xa417987971942 0x128c24081630012)) (q (w 0xe8222cc03b0936 0x2de44054481869a 0x57c25d44a382c6 0x13ce014816309d3) (w 0xb643368e550295 0x3120a5c0090c56 0x13cc25140c58572 0x13e60af882689e7))) (q (q (w 0x4ec1008a4d0381 0xf8a27dc5c104a2 0x52c12944ff81aa 0x52e228862b0cda) (w 0x4d40a5816307c9 0x1446014840c8a03 0x300c07c451389c6 0x196c22882110a26)) (q (w 0x328465b80d5048a 0x140409a84510f2e 0x3e6004849b09fe 0x144c3cb44ff9586) (w 0x42457c837d1942 0x114465b80c9045e 0x32dc26b80090936 0x13fc24d802908a2)))))) (q (q (q (q (q (w 0x128c22c803b01f2 0x42c06240f989e6 0xca430a843686fb 0x2572194c56f0216) (w 0x27b430b82ad0cc2 0xe840ca82e704d6 0x10dc0098934886f 0x46455f8c3306c6)) (q (w 0x354117856b0586 0x3342ba861b069a 0x11443cb8ca1196e 0x4d42f38029152a) (w 0x264423c40138012 0x1fdc08c8abf0eca 0xd3411788c5032a 0x32dc066842309a6))) (q (q (w 0x2422887971942 0xefc0dd84b6832b 0x10de0dd83be845f 0x8be0048575045d) (w 0x3e424d8013032a 0x13cc01d84590946 0x138c650401381aa 0x2424d89330f2e)) (q (w 0x242ba8436832b 0x3e41178194886f 0x35400984590946 0x114465b84d68027) (w 0x15ac41e41958052 0x65624d8194845f 0x11663d684811941 0x65624d822f032a)))) (q (q (q (w 0xd341d48e3b0741 0x19e467185251942 0x4c117819508b2 0x13cc251803b0936) (w 0x140c022401381f2 0x11618789188077 0xd341b18abd0741 0x15d42288ca1196e)) (q (w 0x15ac02286790ad6 0x2adc48d40458cf2 0x3e402283d481f3 0x101465540458052) (w 0x103422b82c30866 0x24620cac0290c36 0xd8e33d822f89c6 0x11a1d4c3b91231))) (q (q (w 0x8044a284b50666 0x249c48e89210b82 0x52c27183b90752 0x1e5c6508cb7048a) (w 0x2401480f908a2 0x18dc1d68731008a 0x11609a80130936 0x118c117856b03dd)) (q (w 0x3e633f830e808f 0xd3402383a11236 0xbcc01487971942 0x8ba023c3d50012) (w 0x8ba0a5c91b0742 0x2484232892702f6 0x105c17980291236 0x1e5c65084f109a6))))) (q (q (q (q (w 0x11420b80470012 0x123a022c0130936 0x11e18c89731cf6 0x22da0bdc30b0321) (w 0x4420c8c21106fa 0x3532006c029001a 0x17045668a07082a 0x10bc21d800a8223)) (q (w 0x25c41ac80be83df 0x177407283dd19fa 0x11446508cb70502 0x11424d80bf8052) (w 0x2b7c014814a808b 0xb0407e40e5869a 0x328465b8a6301ca 0x39600484510f2e))) (q (q (w 0x3f641682111031 0x328405d81a30c89 0x52e33d81e707e2 0x126c0228c7501c9) (w 0x19f418740458026 0x2b4452b899481cb 0x202c24d81610fca 0x8be02280131246)) (q (w 0x10e421686c50fa9 0x248c05d853d03f6 0x43a140c0450026 0xa0449e84f1196e) (w 0x4c49184510936 0x380a087c009008a 0x19340878681014e 0x4c491880b0936)))) (q (q (q (w 0x912087c045045e 0x43c4ad8a830792 0x114009892308a2 0x26c0438174821f) (w 0x2a043c11b0cba 0x375c04380b7011a 0x19c0ba40878236 0xc140de823680cf)) (q (w 0x185416286810c92 0x240828c770c1a 0x218c4dd85a88137 0xc4409e8b6112b2) (w 0x10c1c682d702a2 0x26c06888c31656 0x10e41f0895304aa 0x48c6eb800b0fca))) (q (q (w 0x146c28c8ad50de2 0x242788179020a 0x146c21c83468137 0x43a05bc67d074e) (w 0x114491849b0136 0x114181809b8026 0x90404987e481a3 0x1c1c3c48339198e)) (q (w 0xc6402380430b82 0x864461847f127a 0x3594480810917ce 0x114405d815516d2) (w 0x2dc278895305e2 0x34404d849b105e 0x11e00980451246 0x11400984f11245))))))) (q (q (q (q (q (q (w 0x146422187e4816f 0x248c24d80b702ba 0x11404d882f0026 0x1a04278851a8137) (w 0x126c32680470136 0x4e00980451246 0x10e400589a50a09 0x11e167869b087e)) (q (w 0x3440098ccd12b5 0x6940764013808a 0x26e2e081d2808b 0x12ca05bc2e31001) (w 0x13b420140d185f6 0x33a412240ed89ce 0x43e07483b88213 0x13c4004849b0f2d))) (q (q (w 0x6f6004879682ab 0x28ba0e9cdef03b5 0x12e400541db943a 0x15fc49142198996) (w 0x33460183da845f 0x104156423788a2 0x10602186a90c2a 0x31020fec00903f9)) (q (w 0x2419042818012 0xb3e00489da858b 0x2d6216bc0091bcd 0x2416e42e38012) (w 0x77600481dc85bb 0x7ca17dc0091b39 0x2416c41f38012 0x35e00480d685b3)))) (q (q (q (w 0x124a182c00908b9 0x240dd430b8012 0x114407681088013 0x426181822f098e) (w 0x35946b189bf03f5 0x4260848303045e 0xe6423d827b0015 0x2aac34084ef05be)) (q (w 0x13040b087e5014e 0x8bc181810908a2 0x39411740a79016 0x237443188c28213) (w 0x256c53687b5151a 0x8bc00984c1008e 0xc0c084895905e6 0x11e11780bb014e))) (q (q (w 0x33f435b828f0781 0x1040ab40a788a2 0x94c203828e8083 0x6ee064806a8213) (w 0x8e20fdc48d0f11 0x140c195898f0c1a 0x17040fd85f08473 0xc7463a804683f7)) (q (w 0x1bc465f804084a7 0x334c0218d090216 0x94c08e84c88083 0x45c1ee4047808e) (w 0x37c1af846084a7 0x11c40483bf099a 0x58c4078a3308a2 0x203407480b6861f))))) (q (q (q (q (w 0x200c404880f061e 0xa40b18147100a 0x114408440b7808e 0x140c18241098c56) (w 0xc3e28483058816 0x19b418340b7816e 0x29a18ec505060f 0x200c10887f5022e)) (q (w 0x203a190c8090052 0x10340148321063a 0x1f8218ec1630052 0x94417984dd1832) (w 0x203c1dd8c690b42 0xa44018805028e 0xc744068809083a 0x4c05b830f02c6))) (q (q (w 0xc4420740b7808e 0xc7608b8029096a 0x103205bc0b70a9d 0x2ef2190c505060e) (w 0x12d41b280e7088a 0x170422883190b1a 0x22dc15b831c8667 0x246448d89270666)) (q (w 0x248401480e90772 0xc1c084431d821e 0xa418e85050cda 0x76a084c0b7008e) (w 0x3682183c2f30c3e 0x1ed462883691d32 0x2a342fe86f50ee6 0x9b443181db0d32)))) (q (q (q (w 0xc1c4a081db85e6 0x31a2199c029063b 0x17042cc8a430706 0xa4c060831c868f) (w 0x237445d431d8052 0xadc30d435f9236 0x2a2a1b4c683116e 0x134c604836511ba)) (q (w 0x29b43d4899111fa 0xdf446e88c686fb 0xc74179835f06d2 0xc7620b802901d2) (w 0x255c18388dd1181 0xc7620b831d1242 0xb7e16f8675066d 0x2fc2688503041d))) (q (q (w 0xb7c107c04708ca 0x42418e84510052 0x4260238013016e 0x80c16fc0e911ed) (w 0x23ec231810f1206 0x241447f802911f2 0x13bc33a80fa821f 0x4c08488f5021e)) (q (w 0x5ca07dc0b7008e 0xf74003819506c6 0x22dc08b8a27040a 0x246c49089270422) (w 0x1e29584510052 0x359425f80ed03b9 0x9144114007800e 0x1141f98a4f1592)))))) (q (q (q (q (q (w 0x246c48e88d104da 0x138c2fa40458052 0x289c1ee8391039a 0x1f8408b831115f2) (w 0x11445b825105e6 0xa448d8921124e 0x2a022c007082e 0x3b627680ed097a)) (q (w 0x304199830712ad 0x42602380130526 0x231c40c82f91175 0xdba087c0c11182) (w 0x1ed40be8609151a 0x1a6431f8a1f0ee6 0x237408741178c3e 0x13041b281090546))) (q (q (w 0xa1407681bd1812 0x118c0038417008a 0x11c01480b70026 0x2374161400781f6) (w 0x3ec003840c808b 0x105a003c0470052 0x12fc1b287eb05f2 0x3b40de8c090982)) (q (w 0x1ffc4048805028e 0x105a084c0291006 0x42440083b9068e 0x20243ff880f050a) (w 0x2dc00980071006 0x1e023802901f6 0x241447a82110579 0x1c01488f911fe)))) (q (q (q (w 0x1e02380fb016e 0x1c10780290641 0x2de02380b701f6 0xb6c30d82a10585) (w 0x2dc01484ef0cea 0x1e02380fb000e 0x3fc0358105024d 0x1ae02380070582)) (q (w 0xa405bc0d509f1 0x2f841898a2e81f7 0x2be451380a706ca 0x1a7c51b8105126a) (w 0x9b407d8211034a 0x2be409f8a268213 0x1e2408289f91322 0xa446388bb031a))) (q (q (w 0x10340538682821f 0x424087810b19c6 0xc4404040a78052 0xae42468707100e) (w 0x208c45b82f10216 0x246c49381910422 0x29e01480ff014e 0x359a084c4bf0295)) (q (w 0x43e0bc8b291512 0xbcc0e387b514d9 0x314020413f8632 0x106085802909e2) (w 0x1c0358c75014d 0x2482053c013008e 0x4fc13f40c5852a 0x255c03580130212))))) (q (q (q (q (w 0x1044604109808e 0x1c05380c50212 0x1032020c06b008e 0x102053c0290652) (w 0x1d3a020c007199a 0x3165518c831676 0x7ec0628c7511e9 0x844459810b0572)) (q (w 0xa447c80ff120a 0x240a062c8ff04a2 0x5b422a866d05e6 0x263c148860d0e0e) (w 0xa447c8a19020a 0x29c459864d11fe 0x1c0358041018a 0x59c45c4007808e))) (q (q (w 0x2fa020c2a30182 0x27bc6188435051e 0x11c003806b88a2 0x11c1ec8006814f) (w 0x1ae035880c817f 0x25aa062c0bb124d 0x35cc49740ff8422 0xc6407f81099276)) (q (w 0x28dc166829a81ff 0x381c0d2859d153e 0x255c085c9351d92 0x3fc0a5c26d1282) (w 0x2e4c65a827e81ff 0x84448d892902cf 0xc6407f81090052 0xa4c161856f0296)))) (q (q (q (w 0x217416940ff8052 0x4262e089f91322 0x58c4008cb500d5 0x7cc003406b8ade) (w 0x9cc11b882c8297 0x60c003814b12aa 0x1314035856f125e 0x11c00380bf01fe)) (q (w 0x56411b883280d7 0x3fc035880f118e 0x1ae0238007017e 0xb0c45b81671171) (w 0x1ea418881088297 0x187c4948a6d1d52 0x29c20b8cb505e6 0xa4009856f0296))) (q (q (w 0x11c00380bf01fe 0x2ec3ff40a780d6 0x42605d892081ff 0x3140358007014e) (w 0x2462035c00700d6 0x105c05d8921196a 0x29e2b78163017a 0x1ac053830f01fd)) (q (w 0x1ae0238007017e 0x246a053c0070092 0x2de0148c75016e 0x2fe13682110215) (w 0x231c02081431189 0xa405f84630726 0x31615c816a8083 0x36c356800b0082))))))))) (q (q (q (q (q (q (q (q (w 0x22da020c3d9016e 0xf6405b80bf0176 0x1ac05380410052 0x3140098047000e) (w 0x106023800700d6 0x1ac02082950211 0x2f449f4041800e 0xa449d8929196a)) (q (w 0x2a7c1798a92816f 0xa4438386cd08aa 0x263c281860d0532 0x1934014810501b6) (w 0x231206dc0b7034a 0x36c45c8cb5017a 0x892062c3d9018a 0x12c42d287730c46))) (q (q (w 0x2f44aa82f308e2 0xf640c1826d19f6 0x2f411c88c0817b 0x31449783d90052) (w 0xf640538041016e 0x11c009800700d6 0x12dc0048252800f 0x2602380070052)) (q (w 0x1c02384371045 0x1c25b815901ca 0x344c45b4041808e 0x2462053c2c300d7) (w 0x336c52640b791ba 0x16140ea82891d0e 0x2dc0c185250f56 0x2a343b4835f014e)))) (q (q (q (w 0x1ed43d782a30dae 0x105c1798a6d027e 0x4c23180610082 0x10600380470052) (w 0x10447a80451a25 0x11c00383d50ad6 0x3e4493404182c6 0x58c02380070082)) (q (w 0xbcc30f8a1e8083 0x60c4078009101a 0x15ac020880107aa 0x260238013000e) (w 0x186c1ea803b0585 0x11c00380090ce6 0x2600380470aea 0xf7c2b380b103bd))) (q (q (w 0x16bc53c84610c96 0x354014867906ba 0x218c18989408077 0x1eb4561839f06f6) (w 0x4406a803b1ca6 0x33f426983650086 0x289c57c83dd0986 0x4141ea802908a2)) (q (w 0x62c49f40118d5a 0x43a022c8bb0083 0x2c635680290cfe 0x287c2b58183016d) (w 0x105c1bd861f116e 0x734021803b01aa 0x130c56f8cfd09a6 0x11445138af907ba))))) (q (q (q (q (w 0xf5449381050052 0x15d466680110162 0x4c02380070012 0x260668086800f) (w 0x17044fc83af0929 0x1c9c44b401186d6 0x3392009c3cf078e 0x12b43e483cf0796)) (q (w 0x3af40d685428077 0x1b2c23587a913f2 0xf1c67240438e66 0x13840a240478796) (w 0x129a043c61f06e2 0x121427080b18eaa 0x177c1b583fb0026 0x244c4a388e71202))) (q (q (w 0xf3c02340b78b82 0x121426d80b0808f 0xec0af80b0817b 0x1c4c3a0403b808e) (w 0xce40b084250272 0xc6c1238b8102c6 0x1e3c1378b6519a2 0xdcc38887010eea)) (q (w 0x1f0c3dd87bd0f7e 0x18942438ea5028a 0x80405e819f0076 0x2c62e08525008e) (w 0x51419d85ff1c69 0x74205ec37109c2 0x1b5c3b382f50036 0x7043e187bb034e)))) (q (q (q (w 0x9440c186251d4a 0x149405e80b10076 0x2dc1c981491262 0x2564017893d0b82) (w 0x1c489894711ce 0x12a200dc95b1016 0x4c242803b82b2 0x17042ef836b07f6)) (q (w 0x244c4a388e7127a 0x4e40580071202 0xe742df83650365 0x9ec30584010bda) (w 0x230c1778dd701c6 0x58469985910fca 0x39bc37e8a450f1e 0x20bc3da87af0f62))) (q (q (w 0xf2c25283c718b6 0x248c01d83c3079e 0x251c473848509b6 0x1a0430f89530936) (w 0x2404489895b0c6e 0x58c01d40b1800e 0x2ac05480ae8077 0xc446eb811b0a52)) (q (w 0x5844b385910fca 0x3347378991148a 0x20bc3d487af1bba 0x12941e38c5b1246) (w 0xf0c1e783cb0942 0x2a6480861f0936 0x5843f281d90011 0x24c45e687a9020e)))))) (q (q (q (q (q (w 0x211c46189530802 0x8b4106400992b6 0x6fc08982ab0622 0x20bc00482cb048a) (w 0x120c24e849f1246 0x211c46180a90076 0xbcc4a388e70162 0x4c40580071226)) (q (w 0x256c00d86370d02 0x11c021400992a6 0x24f42e085251d4a 0x1c489894711ce) (w 0x1ea44c885990c3e 0x88c204895b179a 0x1c4437e89911a66 0x32d45e687b50f52))) (q (q (w 0x256c17981491262 0x202c00480071226 0xa1a004c9530036 0x24041b3846d0c0e) (w 0x24c40a480071226 0x1ef44ba86e11582 0x138422d8c3b0f76 0xbcc30f80090b8e)) (q (w 0x254c4a388e70036 0x26003891312b6 0x238434681890515 0x1ef454686e1054e) (w 0x2e72009c4db0f86 0x91200dc41b0ec2 0x5ec171403b8226 0x564417803b8076)))) (q (q (q (w 0x163c1578ca50fca 0x61446184d30b82 0x202c48083fb09c2 0x2564017893d12a6) (w 0x251c4ad80071226 0xec181404391ce 0x1ef452280150077 0x230c269836b0086)) (q (w 0x202c48083fb030a 0x2564017893d12a6 0x564ad80071226 0xe2c17183750d99) (w 0x4dc5b7830303fe 0x38a41d987e50f1a 0x1704473806104a2 0x230c27084d306d6))) (q (q (w 0x202c48083fb030a 0x244c4ac802f127a 0x256c4a98015000e 0x134c01d40159262) (w 0x1f941fd81851186 0xbc49e89010a9a 0x1c489880b12a6 0x11d41d9878c8077)) (q (w 0x106401d804384a2 0x17044738931002a 0x2564017893d1202 0x244c405895312b6) (w 0x3aac0474015800e 0x24041b5801510ca 0x1704405894711ce 0x244c4ac802f127a))))) (q (q (q (q (w 0x564ad8953000e 0x136c49184bf0e69 0x2e04317403b89a6 0x1b843c784251d76) (w 0x1ef43df8013151a 0xec6428caf0f86 0x1d044a281610fca 0x239c39986e30dfe)) (q (w 0x24c41008393128e 0x244c4ad85c10292 0xd040914013800e 0x134c26d89231aba) (w 0x28240b18e208077 0xbc4157882f0076 0x4c3a0894505d2 0x251c47386e30dfe))) (q (q (w 0x2f42e082010726 0x244c4ad81491262 0xec1814013800e 0x11046ee85188077) (w 0x248c25f81610fca 0xf0c405803b0036 0x202c00981491262 0xbc49e895b0b82)) (q (w 0x2400a80071226 0x36e2009c95312b2 0x564d08cd10636 0xd343428cb912c5) (w 0x32b46d484cd0b2e 0xb9c1788283105e 0x1c041b9826f002a 0x1494100814516ca)))) (q (q (q (w 0x1d9c3ba81491262 0x1eec3de89010e22 0x3a941fd819f0f86 0x4c31284df0896) (w 0x2564017893d0b82 0x256c4a9880b128e 0xd12009c0071226 0x2e646568835003a)) (q (w 0x24c42cc8525162e 0xe4c30f89470292 0x26443b488fd09c2 0x1c48987a90f5e) (w 0xabc6a68b50802b 0x20bc4d78413036e 0x1a044a388e702b2 0x26441118a8d0c6e))) (q (q (w 0x58c49187a907ea 0x29b43da87111202 0x1c48982f312a6 0x20c057401b92b6) (w 0x2d44498824107a2 0x20bc066811b0802 0x5843f287b302b2 0x167c4ad82f314da)) (q (w 0x363448089530832 0x254c00d859f0832 0x256c53687b10f1e 0x148200dc90105e6) (w 0x13d46eb802f8f02 0x18dc340801b09d6 0x5843f281631246 0xc440cb802e8037))))))) (q (q (q (q (q (q (w 0x375c4b3812901ce 0x137c225848b08de 0x58c491801b0906 0x25bc31b86810c3e) (w 0x5843f287a91322 0x244c4ad82f314da 0x37741f7401b800e 0x32d4204402f963a)) (q (w 0x334201dc1491262 0x2d5c30282cb003e 0x144008858f1d7a 0x240400d893d0b82) (w 0x27e45468953128e 0x264411187b10f1e 0x34cc46187110f52 0x2453687b50dfa))) (q (q (w 0x256c405801305e6 0x5200dc0071226 0x6c01d893d1d4a 0xbcc53687a91322) (w 0x244c4ad80090026 0xf9a004c953000e 0x3572009c0910b6e 0x13dc0b087e503de)) (q (w 0x241818a991246 0x1d62004c80b0afe 0x562258a0314be 0x76c1d58725112d) (w 0x3c400a84e50b3e 0x39ba00ac36b05e6 0x11ba00dc3b1085a 0xd043ea401f8e8e)))) (q (q (q (w 0x12fc00d860f1bba 0x244ac83030cfa 0x373c167401b845e 0x2b3a01dc27915d6) (w 0xfe2023c2f30632 0x6dc37982070446 0x1a641d589910e1e 0x1aec35c86bd13d6)) (q (w 0x20e17981210416 0x226171808901ad 0x11c461808301ce 0x244c4a388e709c2) (w 0xc0c269801b000e 0x5843f2822f0886 0x26ba047c0091016 0xea048c4430cee))) (q (q (w 0x11c02688c3031e 0x110c048895b011e 0x1c48981610fca 0x6c11780091016) (w 0x62a01dc30309a6 0x258431e408f9d22 0x2dd2054c61f14da 0x8612e808b0042)) (q (w 0x20c07382e30066 0x5843f2808f1186 0x251c47384e10606 0x1c00485e71226) (w 0x184269801b045e 0xec165880b1202 0x20e0488e028077 0x202c01d895b0606))))) (q (q (q (q (w 0xee269822f0012 0x4346e781e3031d 0x107c06681e28117 0x97c04580891bba) (w 0x230c0b087e50886 0x1c0048913108e 0xc0c01d801b1016 0x13dc0414089845e)) (q (w 0x202c044895b0107 0x226181822f0012 0xf3c115818302e1 0xeac4c880d10516) (w 0x1aec35c89eb0d32 0xfdc0e1408f85e6 0xb8c1bf82ab1bba 0x110c0198021058a))) (q (q (w 0x23e04781208043 0x5843f2802101ce 0x244c42388c30606 0x202c00380090bce) (w 0xb2c01d801b045e 0x20c40540218112 0x256c11780838012 0xb8a010c3030042)) (q (w 0x9e4045808989d6 0x211c46183030862 0xec00d80071226 0x110c4808061009a) (w 0x8bc405802100ba 0x37d44d7403b8012 0x256c33b8303083e 0x184221825f0076)))) (q (q (q (w 0x8bc010804d00ba 0x86004880b1202 0x136c491843f1ab9 0x8418184d31226) (w 0x204201dc0070012 0x256c2bf89230982 0x2426983030076 0x9e4044403b8042)) (q (w 0x22c3f2843f0856 0xefa02ec7e500fa 0x17416587e50066 0x244c4ad88471186) (w 0xec4058161000e 0xc0c2bf89230036 0xefa004c0090042 0x211c46180090226))) (q (q (w 0xec00389130606 0x26405801b12b6 0x15fc49180830605 0x170c52840098012) (w 0x6e2f985f107ae 0x1d7431e80a505c1 0x1d0a010c7a90dce 0x6620e850f0032)) (q (w 0x11f2019cb790011 0x7da01dc61f1802 0x1f604c805d8192 0x22037c06f1cc5) (w 0xc9c1ff408381aa 0x22e3378b948113 0x2d2048cc8300b9 0x375c22340ab80fa)))))) (q (q (q (q (q (w 0x12fc29081e714f2 0x2bc0f08958815f 0x248c18c895302ee 0xf345db40af8066) (w 0x14642098d550bda 0x137c27087230f12 0xed42e08dc309a6 0x404039852b127a)) (q (w 0x2bc3408637097e 0x244c4a988e71202 0xc640198923000e 0x26404940af92b6) (w 0x398412082550fca 0x1a0425f80d900ba 0x20bc1788953005e 0x256c01989230012))) (q (q (w 0x24057807f005f 0x375c18f407f9186 0xcc4918177140a 0x30c29a86168127) (w 0x18c4229849908c2 0x14640ae87e503de 0x2be019892309ee 0x2c63c081b900b9)) (q (w 0x1fc4178009015e 0x24b2057c0331246 0x1ed42f986911ada 0x1bbc546878b0172) (w 0x17443183ab0056 0x18c422984990252 0x13dc28c841303de 0x16641098189030e)))) (q (q (q (w 0x2c843da40b584da 0x1f9405a849b1b42 0x239c498859902ba 0x244c0048953128e) (w 0x20bc049867112b2 0x248c03f88c3000e 0x315a03fc0af0066 0x24e0bb852103ce)) (q (w 0x1fe00480d500fd 0x97c03c807d1a59 0x183c0bb8e0e80fb 0x1f92057c67719aa) (w 0x248c03f815d00fa 0x20ba03ec0090066 0x394203ec07d0106 0x1f403fc2b50376))) (q (q (w 0x2d60e2807d8012 0x49c064806f063d 0x242a880b50012 0x2de1b5821a816b) (w 0x2d600481af0169 0x1f448980730591 0x4ba05cc0070066 0x17423081bf0622)) (q (w 0x24c26983b50076 0x2e44ac86810a36 0xcc49180b500fa 0x254c4ad80070012) (w 0x1c4423e403b9202 0x29b466c87b50622 0x1e0425f89590d02 0x248c05a803b0936))))) (q (q (q (q (w 0x256c178807d0066 0x2d4004810312a6 0x267201dc0090aa2 0x17404c8ec3042a) (w 0x40c0a981570a32 0x13dc19583490162 0x248c004803b00fa 0x2406a80b50066)) (q (w 0x24e2fb80aa8077 0x110c6ed80c900de 0xcc49180090076 0x16fc5c4406f8c76) (w 0xe3c18889910822 0x13d449c809f0f52 0x126c3c08a6d0372 0x256417e810300de))) (q (q (w 0x20bc4ad80070db2 0x2d401d863b0886 0x1be00480331246 0xc4402e88d71d85) (w 0x24c44d087bb0caa 0x187c28c855709a6 0x2d401d844305fa 0x1f4039895912b6)) (q (w 0x1bc18f80071226 0x240198923105e 0x88c16885ce8157 0x26445c481ff0252) (w 0xc4416281510e22 0x24e404f87b50f52 0x1e0453683e909ea 0xc7c08180ab0936)))) (q (q (q (w 0x1cc4ac82fd0c3e 0x244c4ad806f0a7a 0xcc4918009000e 0x20bc01d85e7016a) (w 0xec0198923015e 0x24c201dc00901aa 0x35431d406f8046 0x235c15640738012)) (q (w 0x2a7c188819d00ba 0x1c24367881d0672 0xbc401789a11186 0x8c06c893104a2) (w 0x1cc01d807b00fa 0x254c00480331246 0x1e02011c083105e 0x2d4011810305ba))) (q (q (w 0x248c039803b00f6 0x1482017c0090066 0x1ec220802f0126 0x248c03980230076) (w 0x1ba011c0090066 0xe4c2678959196a 0xcc49180090076 0x2603e89530046)) (q (w 0xec004873f0045 0x207a004c0331246 0x20b441388330bbe 0xbe0c288b68047) (w 0x1ff2019cad9043d 0x203a01dc82102b6 0x3a6c40487fb0bbe 0x1c01d802302b6)))))))) (q (q (q (q (q (q (w 0x1c01980090052 0xc5c0af80228077 0xfc0048029000e 0x8e003803b062e) (w 0x25bc4fc8a450355 0x16fc54b828e8077 0x69417d85390ac2 0x113c160805304a2)) (q (w 0x209c40c861b06d6 0x3894671815f105a 0x1c01380230cda 0xcc09280090052) (w 0xb040484023800e 0x209c5578217007f 0x1fac17988290052 0x244557406f9062))) (q (q (w 0x1fac03788190572 0x57c410882d02c6 0xcc0118009000e 0xfc3f44023800e) (w 0x26445b6406f901e 0x124494407393f2 0xf64004407b9006 0x33ec3af8a3680fb)) (q (w 0x209403e81a5017e 0xa441388310092 0x20e13680090fd6 0x20c1ec80490da9) (w 0x1fac55781331032 0x240af882d02c6 0x8e00380330046 0x147c29084bd0709)))) (q (q (q (w 0x2812019c17703de 0x19d40a6804983de 0x24e18b87fc8107 0x146c2908a790709) (w 0x29e40f78446813f 0x12fc73a852103ce 0x27a055c0090cf6 0x2420b867b097e)) (q (w 0x5743ef409f8a12 0xa4401803f015f 0x318c0748a8a807f 0xfc1b586370c9a) (w 0x57402487c4807f 0x203c33a814d0163 0x31c40ae806e816b 0xfe01f80b50582))) (q (q (w 0x53450281ef015d 0x22ec10489410cea 0x186404840b98052 0x1fd40ae87d10066) (w 0xbc410b40bf98c6 0x12633a80488187 0x534024815d0fa1 0x2e405f80c3118e)) (q (w 0xfc01482511af2 0x24c0118009013e 0x1f5a01fc00702b2 0x53450280dd02ba) (w 0x27c63189050cea 0xa401f88f91166 0x172201fc0230012 0x105a024c45703ce))))) (q (q (q (q (w 0x27e00485090156 0x24014807f1005 0x1e603c8e508157 0x1fe0e5807f1001) (w 0x2b046b6897b1345 0x1d9c4ba89f904fa 0x28401b878b0f12 0x166403c87e904aa)) (q (w 0x1fc40789350a4a 0xadc0a380e918e2 0x24055803786d6 0x1e6003809305e2) (w 0x2403c830d05bd 0x194057407985e2 0xa44018e5300ba 0x1294608811080cb))) (q (q (w 0xc6c08b80d1093e 0xbc4754824f062a 0x35e405a807f84a2 0x24c12880090052) (w 0x1fa2050c147000e 0xae4638815d0122 0x1946bc807f0142 0xa40038093028e)) (q (w 0x27c03c82510012 0x119c081808080cb 0x2414754831100ff 0x23e43fd82b918e2) (w 0xfc04f807900ca 0xbc401180090052 0x5743f1403f82b2 0x241db86190066)))) (q (q (q (w 0x8c0ac803f1012 0xfe15c83b68067 0x19ec25f856f163d 0x8c284841700cb) (w 0x2203cc0330012 0x24d2032c02300ca 0xca040c8b918c6 0x19d4213409f80fa)) (q (w 0x56403d80810143 0x2060048029196a 0x24ec4608267125d 0x24014856f0102) (w 0x1e417e80330046 0x56403d4081813e 0x1fa03dccb50052 0xc442b788010572))) (q (q (w 0xbf40ac8e3f1d52 0xcc050807b196a 0x1e404080230012 0xfc1e94033813e) (w 0xce00480810066 0xadc40c80e90201 0xf6440f403f9726 0x142420b803f00f3)) (q (w 0x115c0f78520807f 0x19ec0b087c7081a 0x21ea03dc029097e 0x148428d883314f2) (w 0x209c5c1805d01fa 0x1ea03fc67b0052 0xfc03f87eb00ca 0x1c2848417097e)))))) (q (q (q (w 0xfe01980230012 0x28bc56780030dcd 0xbcc63188330cea 0xe014882706d6) (w 0x31c441281cb1065 0xa441382b701d2 0x1fac4eb8c7080cb 0x206463180031066)) (q (w 0x1c410836b00ca 0x1e40048029104e 0x20b4011803f0012 0x5a443140038066) (w 0x209c00388211032 0xfc00188290052 0x1960048033105a 0x1e64ef8ea50151))) (w 0xaec03c80831065 0xecc3d787bd02c2 0x944414881b0a12 0x1ee0148827105a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1148554809277882420),(1,131951864750120),(2,1769950938648330244),(3,1761333),(4,2031669),(5,14631420108),(6,9187446923794593243177),(7,33618529911249951626432171977823152676272196722729),(8,8377090783555639188407467368964169),(9,69219120677191388044304541),(10,94295812869169257294517059908871902180277888674603033),(11,6789194543930004275240),(12,2535581006038756245751482861297724),(13,33618195150983287096980117517615909743680362659888),(15,1724948482378883094),(16,4594123672353767642172445292335061995740315689),(17,131956428996661),(18,17047003262),(19,139104932773974),(20,2040039),(23,4543710399779838254232926241234969),(24,255046175683590621980342403108),(25,131951864750109),(26,1612345298024325127),(27,2776749061755917410324302941982272924825223192),(28,262464748901864310168371920935),(29,69959000168389451132620736381384327184),(30,936840541445914759),(31,131951865331765),(32,623991297720436953685980258345),(33,18777576760564212836885408214944129049),(34,623991299749646361289153749033),(35,4686035992508094652441),(36,77380587539285588705476661),(37,7305734894393895215144),(39,1499188),(40,108203546837467422681391177),(41,77078356174462170900709429),(42,10920927381589449711621),(43,1261048029516054533),(45,15101288644),(46,1253510),(47,4685981958111746252841),(50,131953610424373),(51,657605269384101928),(53,9187564017384837349430),(54,31133566489232894025179177),(55,9372067455023584575504),(56,79723788017704),(57,1022594089789610320757087068254),(58,1657456617690325089),(59,9187487455635644801064),(60,285881048315881405365907501480597611807558329298190364),(61,2776769485677008428910286527471263887072133145),(62,13489315880),(66,131956026753228),(67,38388006967746293205229647),(68,5152328794134201770112833819910280),(69,1148557009375445182),(71,2576175538526974664718821898764296),(72,12349284497),(73,14362001432),(74,968374534258720808),(75,1720444885033345071),(77,38387896287284599861149758),(80,140204444491977),(81,113260906021007),(82,114860939934234693262360653),(83,616566984060050601061359460393),(84,63140905975320217622819762066220875804),(86,1026907036435193956),(88,77380661308243632179093528),(89,16980295766),(91,255041945181172799619887079432),(93,15101255881),(94,4685981958111746515023),(96,1491011),(99,69294386546871570443854339943717978172),(101,1062975412785160229),(103,1204276),(105,38388006967746293205024828),(112,172882219891467661308025218158220500336679),(116,16711983144),(118,1031448024693031127),(125,136899466149985),(143,616566683009074722633301696550),(149,136901613223976),(150,72543851211614501198807185),(155,4103510000577356596779294784278745862937903148),(157,4685927890723740713001),(160,973058653721318497156032217154),(163,548888),(166,1148554810285105371),(170,15101255773),(180,765081100343942785382335553577),(183,3726512548007251353608),(186,9798992004),(187,17181712603),(191,1711436586065436741),(201,100615448461398),(204,31133049917338539434254358),(205,37783101291044111051563044),(209,125908712800453),(212,9445872501804441862332),(213,487341180580489076776048147448436835418128),(216,13208377720165357707305),(218,100616522227752),(224,33249260523574189116170278),(225,1035923583015108649),(228,17614319690372887953074616392818409476),(229,4686036006804967432262),(231,314470925933343347038734303240),(233,3991987216445864939026229294179097435582160940),(234,1387177408666705956),(235,69520023853916902682468502),(238,14899929220),(242,63140865378312755687914631901024313397),(244,118788325534494952593408044),(246,38388006967746293205008432),(247,123709689569425),(248,14093884496543895789647),(250,42207857213996080662117167804149211144),(252,15033630864),(254,12483674284),(256,4169459613248996679725),(262,11806479219254102499369),(264,4685981958108659228713),(265,4612172462716038299684),(268,14832746653),(270,140754199715892),(271,123159664394264),(272,140204444491933),(273,14094753694022233456687),(275,4259929638372809800673419578667973449609592876),(276,487305287043602413890328299680920874065986),(280,923348435066822791),(281,109961632350233),(282,9408668240538688847912),(285,109960827043865),(286,131957436235919),(287,7010555477762455486575),(289,2271892347914856037619194072154128),(290,16107413638),(293,13134969046239419998249),(299,97318524297256),(301,97318390079528),(304,1116994424628510761),(305,31133566489222998286213145),(306,117657408552985),(308,13577312604388663615561),(314,846779546632224820),(315,12282388532),(319,138555177050236),(320,9445881522748464226476),(322,1121520016971981000),(326,12685090868),(331,4612235513113841410093),(335,856071288939399738040929768851856085133891706184581019513273260482654),(344,238048294379556),(345,136901614297140),(347,136901614297128),(351,136901614051380),(353,833265996822650921),(354,12819292332),(355,139647641436185),(362,1089588),(363,9445872508950931685533),(364,1148557009912316124),(367,1121506265089507368),(369,8191178622027387027601),(370,277331515718263861816842534956),(374,1711436584052023349),(381,17114325164),(383,38388006954235494054682697),(384,103916399468596),(385,16644276376),(386,140202766688408),(388,1286196),(389,7932928714643803881604),(390,616562146253667680506291388469),(393,765084727010671615886188011561),(401,631424683932861605733523751008),(402,140204444491996),(406,13208440770560342483014),(407,4686022494356817502249),(408,31243031957005462884253126987209399862195376168985),(415,9445881515600766533777),(419,38388006967746293205270601),(421,4612122919274396909628),(426,1459208065542299657),(427,99143871148959455724503044),(429,7708202052238864384415947920293948),(432,855785096552194183),(438,1253428),(443,126035128822244115048996883),(444,49352721377518919802917836337361362985),(448,138555176222745),(450,140752589676748),(451,911196410071675537309932265496),(452,1035945575865450695),(453,10920963413135516311560),(459,10920936384940078211079),(461,2576175538225075449395465035399212),(463,100066027905078),(464,3800484180133954363433),(465,15237519568273341603919),(469,229256563884085),(473,8539149489011801589452036743962649),(478,12618144960200965808201),(479,1286278),(482,140753663434975),(490,16712081448),(491,812186593374793230411010482246),(492,16711753768),(493,10537287814),(497,138548666663009),(498,139646432673816),(502,1657386791655301168),(509,4685981958111276752969),(510,1153060608935755995),(517,15033663640),(518,1080990369708572713),(523,138555176222816),(528,1117024664420122665),(529,4685936921012873895977),(532,4612194981816908029997),(538,10537189489),(559,572017632728244262),(564,139648446742553),(568,126035128835757662777286697),(571,1121519466007265376),(580,572019282264440880),(584,15385147569556507369540),(587,38388006922706995309355049),(596,262472305979671133941301526556),(597,8194856082978444074245502141513732),(599,1013430323218923662),(600,4612235508163019161636),(605,126450682527768),(626,311992929976338370547801489474),(628,126450683093016),(637,21103786607845174016001107705754435588),(638,419274401176634167214271959880496964812825),(643,1144037465621446861),(648,1121528263913046057),(650,1148554810352066750),(659,936828446482432135),(665,140754602909879),(667,1139547610292166844),(668,279807698139001512914401493030),(669,9371959419221404950654),(674,3948067158065498464297),(677,7379269648765816537155),(681,34156213174254881468891177),(688,1153061709319733421),(711,210015244632123),(713,1153060607593316540),(733,131956428636185),(734,628942456107956358676828561449),(744,99143871148963304418385990),(747,1148557009912471759),(751,4685981958111478079561),(752,936845489248239751),(753,628943060570866151695617171481),(762,7564047874164373119029),(764,11363649245956354228265),(775,140753663434957),(802,9445872508401713160392),(807,100059182432280),(812,208915598762037),(838,1787965337157812228),(840,1823994134176776196),(841,3318039),(843,684620819028484120),(848,4169450593402741030960),(855,886468435086330460110831534102),(858,17614096554156082120619024945135108102),(863,3547417),(874,68914527665196939723743260),(875,3547433),(877,14352044320389790793794),(878,1783483730447679532),(882,131953744617584),(885,140204713058509),(894,3547447),(904,3547457),(907,3252549),(909,131951865233433),(916,3481929),(917,3514697),(921,14610298737421724516418),(933,1544804499565822014),(936,1992356458997280194564),(947,3416421),(948,3449189),(949,3481957),(950,140204444623032),(952,255046176679795866753950859272),(954,3449191),(955,3481959),(961,123709823770769),(967,3481969),(974,138548733771873),(977,8855337958878606925848),(978,1153060609002791112),(979,126039962567322489535766569),(987,3137845),(997,6247244621162532862840330510475270),(1015,38387564223370526038982704),(1019,13134545706772720951337),(1050,4612235513113841639501),(1059,4686035996358532849689),(1062,12618036865012607426579),(1071,13208364209366475923529),(1073,169333179736117),(1074,13208364209366677250121),(1080,10846928735012546469897),(1112,77380587633869427754893516),(1136,1540282755445891091),(1167,1657386792661942317),(1186,1819524075560099884),(1199,12618036868861838114889),(1203,1720444885033271358),(1207,3383639),(1210,3416445),(1220,1540282755446104086),(1224,3383679),(1228,3121521),(1231,1148557009912430812),(1232,1878056573977665577),(1233,1612349146651205702),(1236,1148557009912299708),(1238,101715093651496),(1240,33249260523596731722121289),(1241,5192923331756370241040753789149225),(1244,110511119958040),(1257,38388006967746293205008422),(1263,4685981949314176983088),(1264,3023207),(1265,100065826226228),(1268,262470492037476332793191841836),(1269,3416373),(1276,3383655),(1277,15101288656),(1281,1711436584253612092),(1283,38388006967750141026107440),(1291,209460992057394),(1300,3121463),(1302,1121498015665127448),(1303,169328817659957),(1304,1396185707164614694),(1305,85772108308504),(1314,3449161),(1316,38387896201690914952200230),(1317,1013430876330508438),(1320,11990861078954968186946),(1322,12618144956902162448454),(1325,7674768858908179153032),(1326,13134536697924198768681),(1328,3514711),(1334,1711437685778513980),(1336,563008784071827497),(1342,99135717629532080812924953),(1350,3547445),(1351,12101573072442572193860),(1354,1157562001888608368),(1358,32644723813294625893433412),(1366,1153061709319880894),(1372,1481753003056136245),(1392,124825391327875845084078121),(1395,15237506057473788264470),(1399,14130701413051953504329),(1412,8781474434586324025489),(1415,1135044011469275208),(1420,34156213174254881670037540),(1423,77380587588826834210095305),(1424,238052656472117),(1425,15237474527328594370598),(1427,1153054010859307215),(1439,16644276249),(1441,9445872513900143747260),(1442,8855401035659521876039),(1458,1612349146651205670),(1467,13208332683068834390054),(1477,1135007172124975158),(1479,1135033560404377661),(1481,139104932864184),(1483,1657456062096048176),(1484,13134644792563942072388),(1488,1022615853111144877463259627542),(1491,1396163717401862163),(1504,15385147558008279416877),(1510,14020097521898996146236),(1526,210015244607582),(1527,63473212927221098099327446318045315116),(1529,12101424440460527869977),(1542,12101519016052702519301),(1544,2576128491667288936085707345477676),(1561,15436906723),(1563,115154353777909426801123369),(1564,279808000370424893023302664236),(1565,1720444885033402462),(1567,1085481871150817420),(1571,9372081033455855206584),(1576,1396172513025081391),(1581,1711436586065690677),(1585,4686036006804967055413),(1589,1153045214430617801),(1592,140204444491960),(1594,15101255833),(1606,1121496924476006553),(1612,33249260510085932839911446),(1613,1544791303614152742),(1619,314470925933311839435676106760),(1622,1603340847884836900),(1626,563012082606710825),(1629,123709823770825),(1630,1148518522240155798),(1635,1657386792661884945),(1640,262460819745340580137078677510),(1649,140754199961753),(1666,31133566520765789206003734),(1673,136905372737720),(1681,1720444884832075831),(1684,1396185707164614678),(1687,119687567288493311217205314),(1689,11437553330685045284889),(1694,10920927384338698674184),(1699,14093884498193834369086),(1700,38388006967746293205024816),(1705,38388006967746293205286953),(1706,12101528030949210136644),(1710,123709957996701),(1717,13245334270803194994789),(1722,2150190453584401461496005454520324),(1723,169328347815977),(1724,8486011239493997764656),(1728,279807395833728110513388732462),(1734,1657386792527724585),(1744,1711436585126035509),(1751,1612420065151197254),(1761,124826276857168573095288894),(1765,77380587521257991828602904),(1772,3800421130838347137049),(1782,309519165702432890982991708228),(1792,108203546837467422882717769),(1805,89162190343223924555874370),(1828,38387195238940657974698025),(1832,101167351931016),(1835,1148540514217820232),(1846,2576175536713622981926657091674158),(1851,1144014920800567422),(1862,108211479504872670568833097),(1863,38388006967745190941876272),(1864,3800421132487614603289),(1872,13208377720165559361615),(1873,69520245214845787398389897),(1874,14093884491596093415511),(1875,446468079699696563647250176208109058965570),(1876,38388006967746290587762729),(1881,139646432870424),(1886,15237506057473787895815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc44728836100b9 0xae463888331d52 0x32d4179807b0fd6 0x1760148827105a) (w 0x19402e856f103d 0x8c36a80071042 0xcc4168003007e 0x9c48a40038012)) (q (w 0x246c0b184ba8047 0xba013c1350052 0x9c0b188f500ee 0x2ab46d78918805f) (w 0x1d2417d80530eee 0x22dc26980f108e6 0xdac33682d90ac2 0x58c47a892700ee))) (q (q (w 0xc01384cd005e 0xe0400380090046 0x2ab2017c07d0012 0x1e242f685bf05f6) (w 0x267c5d085610b2e 0x594037862b0cda 0x13341b585df083a 0xfe06a87fa8067)) (q (w 0x53a02ec02f0006 0xbec556823d027a 0x13342b089a90052 0x177c0b2806f0cda) (w 0x172019c03301ce 0x8c013803307b2 0xbc10f80090006 0x3544064027800e)))) (q (q (q (w 0xc01780270067 0x34f438b8356804f 0x1b34391873300ae 0x2b9c26f84190d72) (w 0x17041fd89df194e 0x2e5a017c06106d6 0x2e842cb82810f12 0x18ac336899f0ac2)) (q (w 0x3a4445b802f124e 0x246c48e88d106d6 0x7c752402f8052 0x70458c81a11b02) (w 0x17040c1813b017a 0xc8c2b789271232 0x474128802f11ea 0xa448d802311a2))) (q (q (w 0x2420b84cd000e 0x1e2469e8136803f 0x55c1888dc30d9a 0xb8c0ff84350132) (w 0x277c0fa84d309be 0x2344128864d07f6 0xbe03083931236 0x16fc48c85250aa5)) (q (w 0xcac2cb8aad00a6 0xbc493866d133e 0x1334014891b06d6 0x30441bc402f882e) (w 0x68402a85970b36 0x8040e084fb1632 0x24642e081830276 0x23d4191856f124e))))) (q (q (q (q (w 0x3c407588b7005e 0x105c266801f01ce 0x58c48d88d1123a 0x8c0018029023a) (w 0x9c1288009000e 0xbe01484ba803f 0x14e00181350012 0xe1a02bc13507c9)) (q (w 0x1d9c039878b053e 0xd5402687f70eca 0x1b741bc871703a2 0x6740d085970b36) (w 0x4ec10081c11632 0x1fd440081130306 0x12242e0864d01aa 0xfc2b78c33086a))) (q (q (w 0x8441288007043e 0x240148003099a 0x9c029821f09b6 0x7c00380090046) (w 0x35411881f880bb 0x15c315866d1162 0x17401f84350ade 0x2400f8003099a)) (q (w 0x1a446bb84aa80bb 0x5a429c80590b8a 0x69407a80b701e6 0x10741b5814704a2) (w 0x27e47468aac80b3 0x1a843c4831112de 0xb9c26985970be6 0x19b44d482d9133e)))) (q (q (q (w 0x1742ef841d00ae 0x8c00184cd00a6 0x87c01382510012 0x7c0198007003e) (w 0x8e2dd801f8006 0x8c013c0d51011 0x191200fc003003e 0x8e33d83d901d2)) (q (w 0xce33d84c70091 0x131c0198b1f0819 0x8c08e867b0052 0x24001801f04fe) (w 0xcc6e5840c8093 0x19ec014802301aa 0x2400f804904fe 0x5fc528401f8006))) (q (q (w 0x187c6aa85ed07ae 0x138426f836b0b82 0x1e2439187a907f6 0xce08981748047) (w 0x266403a4049846a 0x37c02440538cb2 0x2415b8003019a 0x443d480a88093)) (q (w 0x9a2008c4df09c2 0x218a02bcea113c2 0x542e18ae70dce 0x561b58c6301e2) (w 0xadc0088049124d 0xc09a8015116e 0xa448d801f05e6 0x241c48e88d10012)))))) (q (q (q (q (q (w 0x460b188f5000e 0x3c42398b210e99 0x12445b405d86d6 0x441fd892700ba) (w 0xa448d801f11ea 0x1c0b189070012 0x462dd800907b2 0x139420c859f1b19)) (q (w 0x1ef450183ed00f2 0x32d41d987af0f1a 0x234409a82f304a2 0x23d4014891b123a) (w 0x2a344b783308093 0x1cb439185c30b3e 0xdac5f980431b1a 0x32d412883b30f1a))) (q (q (w 0x29f4065885e80cb 0x1b5c394877703a2 0x165c2f4874d0e92 0x18842258c5b12be) (w 0x257a037c25100c2 0xd6c2ff877914c2 0x106403784a90c7e 0x24643d78065082a)) (q (w 0xbcc1288cb50766 0x4d447a836b0092 0xa448d891d11a2 0x12465a84768093) (w 0x440b18007120e 0x16ec0048003003e 0xbe09a802e8023 0x2f0462882ed13d1)))) (q (q (q (w 0x1cb439286fd12ea 0x135469787170ba2 0x126136836b09b2 0x36843d4803b0f5d) (w 0x10740a380490b3e 0xe942e288708077 0x29144328b770356 0x1ea43d7896f13f2)) (q (w 0xdac0b2850d1b42 0x1742024c599083a 0xbcc69787171572 0x21c401686ae80cb) (w 0x7a435286c900c6 0x17cc1a88247049a 0x29143c78a8f074a 0x1ec4546896f13f2))) (q (q (w 0x36843da87a90f5e 0x143401d80650b3e 0xb7c1b5841d02ca 0x386c024402d828e) (w 0xb42928ded069e 0xfc029836b028e 0x24c10f8009005e 0x7c0018011000e)) (q (w 0x3540748800805b 0x1d141bb8c388077 0x257c4d881870d1a 0x914224819b0056) (w 0xd341a9873308c2 0x14942cc8ded00ae 0x126c25080530076 0xd2c017801906d6))))) (q (q (q (q (w 0xfc1798147083a 0x7c04980030012 0xb40038011043e 0x662015c00907b2) (w 0x1c8a016c26d00b2 0x368201dc725018e 0x3a9c2cf8d8d1332 0x1074269850d0076)) (q (w 0xee65a82f306d6 0x1c543c483a30db5 0xdac20e85d10036 0x27e43c9800e8037) (w 0x1cb4391872b151a 0xd2c00c84a10036 0x10740a3832b0076 0x94417985df101e))) (q (q (w 0x201401687f5196a 0x7c00380930ff6 0x1c10f802f01aa 0xc004802b0022) (w 0xc06a89b8801f 0x3c015801f196a 0xc00880270022 0x318c1108916801f)) (q (w 0x2401480071216 0x4600f8003001e 0x13846998a290151 0xc944a0884709be) (w 0x142409a8029126e 0x6614980c105e6 0x1424192894f0029 0x6463182930182)))) (q (q (q (w 0x130400c805d0982 0x541928904802b 0x44260801918c6 0x7c0048003001e) (w 0xc6c18a80388023 0x10a40e580d313a6 0x31c44848917002b 0x242c45a82b701d2)) (q (w 0x240148007121a 0x88c27e401985e6 0x1c4435f8a8d1322 0x25045e687b50f52) (w 0xadc0748c711252 0x236449b88f91176 0x334200dc2f30052 0x152404b858f123e))) (q (q (w 0x27e44c88ebd0f1e 0xdac05480230f62 0xfec27084df0b82 0x8c074892a8047) (w 0x134c28c84130a96 0x142409a83fb0396 0x3a449a402386d6 0x3a415b88b88057)) (q (w 0xb1a015c02b18e2 0x2a741a6805b0a76 0x12c163402d8826 0xe2406f81751cee) (w 0x334014800709ea 0xb46ae8009118e 0xac2cc852506d6 0xbcc00c801b0046))))))) (q (q (q (q (q (q (w 0x3c00880030982 0x3c110801f0012 0x2412011c0090006 0x3a463888f7002a) (w 0xbcc47d88b3056e 0x4400c801b0046 0x56004800f003e 0x318c00cc221101d)) (q (w 0x1fd200dc0291006 0x200c3fd801b006e 0xbcc00a809301aa 0xc0048029000e) (w 0xab200ac00f003e 0x68c0ce80238bea 0x134c27581cf0016 0x111c0d180228057))) (q (q (w 0x4b428c81310146 0x292c015815302ae 0x47475483110326 0x23cc030825105e6) (w 0x130465a890901be 0x19d419f82648047 0x37c0ba8023122e 0x1304003890b116a)) (q (w 0xa40078003019a 0x5400f80110012 0xb1430c83608047 0x148404680130a4e) (w 0x12bc0f7800b0346 0x5843ef87830132 0x24a406f81750226 0xc06684c11176)))) (q (q (q (w 0x440048029001e 0xb600a801f196a 0x1464209854b0085 0xde2e083fb09a6) (w 0xe61618c71118d 0x17d42f08ea30a4d 0x7bc00581a3011a 0x26410684af0622)) (q (w 0x1e0c73b81750e16 0x23bc3f480df0766 0xdc128811d0b7a 0x8842608cb502c2) (w 0x33426080370072 0xe665a811d0052 0x7bc005804d14b5 0x26409684af0056))) (q (q (w 0xae26081131496 0x47475483110476 0x32d447b825105e6 0xec11089048077) (w 0xe445980df02ea 0x7c0088023005a 0x540078003019a 0x35400d40118012)) (q (w 0x13844ba80a88037 0x331c503878b09be 0xc4401587c50f46 0x142409a85c11d52) (w 0x200412882f3028e 0x37c0ba8019196a 0x35e400d80cd0fea 0x3543fd802904a2))))) (q (q (q (q (w 0x540088093005e 0x3c004801f000e 0x5603e80118006 0x110403480ad0a4d) (w 0x15bc65a81610fba 0x4421a801f002a 0x56001800f0012 0xc342b780d51001)) (q (w 0x441c9801505e6 0xc0078009003e 0x11c11089568023 0x12a00ac0d51012) (w 0xe2406f81750226 0x23040b087e30f06 0x130406a8809002a 0x1c4888029019a))) (q (q (w 0x24001800f0022 0xb147514015803e 0x17d400985e10a4e 0x2c0f781a3011a) (w 0x1f8c3c18099095e 0x474260811302c2 0x24bc49d8e911182 0xcb40e4401387b6)) (q (w 0x29f4606884d077a 0x1c943a28773034e 0x255c00989a10ee2 0x238c06680610442) (w 0xbcc014893b1286 0x2d1447f8015004e 0x24ec001800f003e 0x4448880090052)))) (q (q (q (w 0x27ec0054013800e 0x1f8c65d84410462 0x37c0ba84c102c2 0x440098027019a) (w 0x147a001c003001e 0x1f64007c443078a 0x58c483867f02c2 0x4600380030012)) (q (w 0x22a009c07100cd 0xa00ac3111cae 0x2a00cc00907aa 0x183c0bb8385164e) (w 0x246c5c980448037 0x47416180030bce 0x24014801902c6 0x3a440358002803f))) (q (q (w 0x641618163003e 0x7e0048011023a 0x8e014857511f1 0x2462013c0030012) (w 0x22dc47a84230ada 0x7c0b180271a26 0xc08e80190586 0x884413401f8012)) (q (w 0xa43b68940804f 0x29a015c0030012 0xb0c0b1802b1d22 0x4408e80030012) (w 0x8c00fc01f0032 0x24d2015c0090006 0x23da016c9050ada 0x22ca017c56b0aea)))))) (q (q (q (q (q (w 0xbc13180398aea 0x24001801f0022 0x6a00fc02b0032 0x58c48d802b8cfe) (w 0xee00480030052 0xfe001856b0011 0x16fc4d187a70ee5 0x326a021c2591612)) (q (w 0x181c1568a55033a 0x2fb2022c26b0c0a 0x11e2c4858b15de 0xb5a024c01b1231) (w 0x208c0fc84cd0086 0x67400d8159023a 0x19e401f80490ee2 0xdac004801f0006))) (q (q (w 0x6401d816300c2 0x90c5f940438022 0x2a43d78a4514fa 0x12e1b584df09c2) (w 0x257c0548607142d 0x1f2a029c2f3077a 0xeac3e0838b0446 0x298438886d7151a)) (q (w 0x15e179874d0e8a 0x172c14387b71875 0x15c4af80530c0e 0xbcc0b1806101de) (w 0x584025808f02b2 0x10c20b82f302b2 0x18400185e70012 0x4400c803b02c6)))) (q (q (q (w 0x1d9c52e88d48087 0xd0c53e87250ad6 0x640088003067a 0x15ac495404b8012) (w 0xdac02580430a8a 0x4400480190006 0x3c3eb40438076 0x19e42ba88f502c2)) (q (w 0x58c02180090006 0x89c2d18cac801f 0x27e44c8876903aa 0x1ed43d487af151a) (w 0xbcc26f84e10152 0x187c29282970306 0x251402a869080a7 0xe5c4708967066a))) (q (q (w 0x268436787450f76 0x44179815900a6 0x149400c82970306 0xec0018043005e) (w 0x58c00784170c3e 0x15d446440538012 0x154538805280ab 0x58c0078417005e)) (q (w 0x2400c80030086 0x10e2b58934801f 0x10c339856b0091 0x240b18003001e) (w 0x14e01589268093 0xf9c6ba85970425 0x5bc1a683530492 0x10f404682190742))))) (q (q (q (q (w 0x58400d87db1046 0x2c375841705e6 0x60c19585330a2a 0x14c33985450ee2) (w 0xdac0248159003e 0x3c03081630076 0x2400180110032 0x2412008c03b0096)) (q (w 0x19cc00d401f8aea 0x15d447a80030012 0xc0078011003e 0x8fa007c1630012) (w 0xdac6828c99033a 0x67458440118a4a 0x4c400587710bb2 0x2240a78507009a))) (q (q (w 0x27400880e705c6 0xb5c0f5832704b2 0x20040af87eb099a 0x14240018679007e) (w 0x5943e28e490fea 0x136c00480291006 0x4600780070126 0x1b9c24e899117dd)) (q (w 0x84c2fc84b10b46 0x3c04984db028e 0x60c30f82f3000e 0xe6c23887448037) (w 0x6c303826f14aa 0x24c0a38525052e 0x187c1798007001e 0xb9201dc5cb0b9a)))) (q (q (q (w 0x18f4052849d1aee 0x2a344ba875d0c7e 0x11cc3a6874512de 0x136c0a380030bce) (w 0xec2e5861f05e6 0x3c049836b05fe 0x5042584049800e 0x1d4407b81810d66)) (q (w 0x2940f2404b828e 0x2c8c3d4875d0042 0x2954226804b034e 0x51c00185e7077a) (w 0x187c1798e4909b6 0xbfc01d85cb0b9a 0x1c007809306d6 0xc544b3404b8092))) (q (q (w 0x25bc53080210f82 0x136c00185e70096 0xbfc2e6861f05e6 0x86003800f0126) (w 0x11452a83110e95 0x12407380210c0e 0x39243fa8011101a 0xa4401880506d6)) (q (w 0x24c26d80190012 0x13a2008c007001e 0x1160048029001e 0x3924025c0d5073d) (w 0x136003800f0126 0xae433c80910fcd 0x24001804d19c6 0x127435a404d82ca)))))))) (q (q (q (q (q (q (q (w 0x1d7453680a5006a 0x1d244b789750eee 0x9c42e58a550e8a 0x8417f86050c0e) (w 0x134179861f0092 0x1141b58e49008e 0x24c26d8019028e 0x460088007001e)) (q (w 0x338c463806d0085 0x24c00185e7152a 0x203c0148941000e 0x3a9a010c009001e) (w 0x1ca42508ae10a16 0x28bc37386ed0626 0x253c0a3806d006b 0x24014894106d6))) (q (q (w 0xbcc003800f0126 0x8600c80110042 0x5943f482b90121 0x444078021118e) (w 0x2002008c00f0012 0xc004806d0ad6 0x86003800f0126 0x14cc021c5d70015)) (q (w 0x1fd400186eb0ce6 0x11e00780090042 0x136411482b10ef5 0x24c0a385e709aa) (w 0xc3268007001e 0x26843a240498306 0x3c049836b08e6 0x92c1f3404d800e)))) (q (q (q (w 0x84c37685970ed6 0x14e17981830bf2 0x9ac65e803d0385 0x30fc02680e700a6) (w 0x1fac21e8219011a 0x1240b2815f0f8a 0x14cc28a800b0786 0xc33980290656)) (q (w 0x200401087f50012 0x11c40682f3007e 0x1e94021400b801e 0xd2010c6730dd6) (w 0x24ac010893305e6 0xdac1c981471172 0x338c003800f0126 0x114005856b0ce6))) (q (q (w 0xc00880090032 0x24c036804a8043 0x338c0108007001e 0x4400186730016) (w 0x2e02280190012 0x24c00184db003d 0x460048007001e 0xc00785750ff5)) (q (w 0x3ec00440218012 0x191c2668824806b 0x57c51782e71686 0x292437a861d13d6) (w 0x2c01683191462 0x19e400c81a504da 0x7a01ec0030012 0xd4001803d0846))))) (q (q (q (q (w 0x6400880210012 0x2c010879d0016 0x19e467180388023 0xc00580110042) (w 0xc0048b0f0012 0x1044a040118016 0xc2f380090052 0xb40c180308043)) (q (w 0xbcc01081a5092e 0x2622010c6370006 0xdcc349827101ee 0x7c401d89450036) (w 0xa5c1118c3b12ce 0x24c17984db0c3e 0x29c42928007001e 0x1c243a287bb003e))) (q (q (w 0xbcc011802f1342 0xc00480110042 0x26ca008c0190016 0x22cc31586eb002a) (w 0x240c1798030802b 0x60c45981a5002a 0x8c3fd88f70572 0x19cc2b585750c36)) (q (w 0x2c00480030022 0xa005c019001e 0x2c10f80090056 0x75a001c007001e) (w 0xae40148103191a 0x260598914800f 0xc22005c00306d9 0x2c1f1400f8006)))) (q (q (q (w 0xc0a008c959082e 0x660058015801e 0x14da00dc003009d 0x7e0018b93051a) (w 0x102a010c0e90031 0x2c001801f0612 0x202a008c0110032 0x1704197401f8016)) (q (w 0xb600182d48047 0x52017c003019d 0xc2440f4031823a 0x1a0c10e40358006) (w 0x6201cc003101e 0x8c404403b8ad6 0xdb401ec7f51006 0xa4008861f0076))) (q (q (w 0xfe001801901d2 0x18dc01c800b0609 0x6401f856b0022 0xa1407681dc8073) (w 0xb42b78039007f 0x208a01cc0190126 0x58c020c159001e 0x64016856f007e)) (q (w 0x5641108820807f 0x47c48b8163120e 0x22d401081a50076 0xa401c803f1216) (w 0x3a4411940398032 0x10e0ac8826807f 0x1b92022c56f0031 0xa401e8023057e)))))) (q (q (q (q (q (w 0x4430f80210032 0x200a023c0030076 0x64014804706da 0x11447f40478006) (w 0xa7437e87c31a8e 0x440788e91034a 0x56418488268023 0xc6400c80290022)) (q (w 0xe401d80470006 0xdb43fd40118042 0x2c51940478006 0x88400c4049801e) (w 0x12c05887ea8097 0x2c4078675029a 0x118c00c8049043e 0xee008803b0072))) (q (q (w 0x88401f404982c6 0x12402285e311ea 0x3a4400880190052 0xfe01080390076) (w 0x12448d8159004d 0xfc00889410076 0x193c008c0190052 0xac45b40278006)) (q (w 0x9c00c801102c6 0xfe0b180268077 0x13041108037118d 0x11445981591032) (w 0xec460803f116e 0x8400888bb004e 0xe400c80290a56 0x9d2008c003009e)))) (q (q (q (w 0xa32010c0030602 0xc13b40278006 0xe600189e2806f 0x3aca01dc0031459) (w 0xc159403f8006 0x60018000808b 0x4aa024c003057d 0xc4d6404b8006)) (q (w 0xe0018094809b 0x2562027c04b1725 0xb40ba4053882e 0xe0018055805e) (w 0x15615481b500a9 0x2c02bc00f0815 0xdc016830a80b3 0x11fc08a83be80b7))) (q (q (w 0x36006805a80bb 0x44400805f1005 0x17040d2845e80b7 0x136026880a80bf) (w 0x23da030c00b1005 0xdc02a406387b2 0x19605d840c80ab 0x20ba033c00f0e35)) (q (w 0x62034c2f7001e 0x2022015c0590056 0xae015800b00ce 0xb402a802f0065) (w 0x17c0154033808a 0x24c63a805880ab 0x24a2033c80b00bf 0x1ae00888b900aa))))) (q (q (q (q (w 0x94402a8b8f1d1d 0xe5424840558056 0x72c6a3809b0f76 0x1fec13f861f0b32) (w 0xc6402d83d9009e 0x17c40087f51006 0x16403380290056 0xdc003405f8022)) (q (w 0x46434b80d2800f 0x67415282a90622 0x200c2e08d6b16ca 0x2e4c13f80071002) (w 0x24c02f8037008a 0xac02c80670052 0x3c59f80078022 0x9fc032804e806f))) (q (q (w 0x164014802b0bce 0x564412404f8022 0x17e008800f000e 0xd44138155068d) (w 0x16400780290056 0x1c027805f02b2 0x24a201ac03707b2 0x4401588b90046)) (q (w 0x15600780548047 0xd9402e405f8c6e 0x5640e584f11032 0xd4011805f1176) (w 0x187c02c80290056 0x1e0038037009e 0x1c022800d0005 0x1e0048003806e)))) (q (q (q (w 0x1d9c0e983951731 0x9343dd82eb07d6 0x35246a380d30136 0x170429281cb1ad6) (w 0x166401b80291216 0x242401580070c3e 0x4418c8003121a 0xe00d8003116a)) (q (w 0x44498802900d5 0x18140288062800f 0x2c40080f11a52 0x1f0c3de86fd0eea) (w 0x12c5c9827f1a8e 0xa418c8929000e 0xac02c89311172 0x132003c0110006))) (q (q (w 0x2e4c00f40098096 0x52004c0590012 0x36004811d0096 0x3400acb930029) (w 0x2602c8009023a 0x14bc3a0801d0009 0x1d9c2128ba71732 0x1eec12a88350dfa)) (q (w 0x348c6a4809b0f86 0x187c02c85090632 0x14942e080870b32 0x72c1b98d6b1c02) (w 0x1fd2002c0030056 0x1c06080050072 0x164284800900a6 0x340148060801b))))))) (q (q (q (q (q (w 0x76018800d803e 0x142402980050085 0x384069400580b2 0x22ec4e981ed0396) (w 0x3c0028b8b117a 0x14c006801d0052 0xac02c85090012 0x1600380c10006)) (q (w 0xa4024805b0075 0x1a474740098056 0x187c005803c801b 0xa40048b9300a6) (w 0x1642f38509003e 0x212004c02b000a 0x6a42c9835918d6 0x98433d802707fa))) (q (q (w 0x16425f802b0bce 0x1402c80150022 0x14a004c009023a 0x164014850900aa) (w 0x6c40bf8e6c802b 0x1fbc6a981ed186e 0x22ec2e085251ad6 0x3040148015117a)) (q (w 0x14c00385990c3e 0xac12885090012 0xe02c80050006 0x14c001800d1185) (w 0x1c00282510012 0x6c01580590a12 0x28ca002c03f0007 0x31c400587ff001e)))) (q (q (q (w 0x1e00280190096 0x12c4ae8b9300ad 0xc003811d0032 0x361ea80188013) (w 0x311a00ac3d90031 0x6431b804b0a12 0xb427881dc8037 0x7f40108468803b)) (q (w 0x4c00b825704b6 0x5846ec87e9033a 0x249c00e891706d6 0x3400a89050036) (w 0x2504012802f0012 0x640258029118e 0x15a004c003000e 0x24003811d18e2))) (q (q (w 0x62003c0190096 0x1442003c0070066 0x2402004c0070022 0x3600380110a22) (w 0x14f42f380010841 0x202a000c011000e 0x11c00280010142 0x200a000c02b00b2)) (q (w 0x4005880b0052 0x402081630003 0x1e0188000800b 0xc0ac800f1065) (w 0x1400080070142 0x601585e7001a 0xe4c01585e70011 0x190002))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h116 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3932,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z191,Z4025,Z191,Z191⟩,Z1288,(R Z2222 u123 123),(R Z3312 u96 96)⟩,⟨⟨(R u79 Z543 79),(R Z4111 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1532,(R u79 Z2426 79),Z3593⟩,⟨Z897,Z1808,(R u116 Z2698 116),Z3817⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3951,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 Z1130 21),Z2030,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z344 79),Z4043,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1373,Z2343,Z3339⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4137,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u79 Z1591 79),(R (R Z2487 u80 80) u108 108),Z3649⟩,⟨Z943,(R Z1841 u52 52),Z2768,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2055,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4061,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1440,(R u106 Z2368 106),Z3447⟩,⟨⟨(R Z721 u80 80),Z4153,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨Z984,(R u101 (R Z1904 u69 69) 101),Z2811,Z3885⟩⟩,⟨⟨⟨Z161,Z4007,Z161,Z161⟩,(R Z1229 u96 96),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3253⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4094,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R u85 Z1490 85),Z2399,Z3525⟩,⟨(R u32 (R u16 Z794 16) 32),(R u106 Z1758 106),(R u116 Z2679 116),Z3762⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),Z2855,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z285,Z4029,Z285,Z285⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u37 Z2291 37),Z3318⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,Z1544,Z2435,Z3615⟩,⟨Z903,Z1812,(R u37 (R u21 Z2716 21) 37),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z2042,(R u57 Z3124 57)⟩,⟨⟨Z383,(R Z4047 u60 60),Z383,Z383⟩,(R Z1391 u123 123),(R Z2351 u42 42),Z3384⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,Z1597,Z2537,Z3656⟩,⟨Z954,(R u116 Z1856 116),Z2777,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1193 32),Z2064,(R Z3209 u122 122)⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4079,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,(R Z1445 u96 96),(R u106 Z2372 106),Z3500⟩,⟨⟨(R u79 Z766 79),(R Z4157 u60 60),(R u79 Z766 79),(R u79 Z766 79)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨(R Z1010 u28 28),(R u37 Z1908 37),Z2815,Z3898⟩⟩,⟨⟨⟨Z174,(R Z4011 u60 60),Z174,Z174⟩,(R Z1234 u96 96),Z2185,(R Z3262 u123 123)⟩,⟨⟨Z515,(R Z4098 u60 60),Z515,Z515⟩,(R u32 Z1501 32),Z2411,Z3564⟩,⟨Z830,Z1771,(R u116 Z2683 116),Z3778⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,Z2862,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2009,(R u121 Z2942 121)⟩,⟨⟨Z293,Z4033,Z293,Z293⟩,(R Z1336 u122 122),(R u101 Z2316 101),Z3325⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,Z1553,Z2464,Z3619⟩,⟨Z922,Z1817,(R u101 (R u85 Z2742 85) 101),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),Z2047,(R u121 Z3143 121)⟩,⟨⟨(R Z401 u80 80),Z4052,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1423,(R u106 Z2356 106),Z3408⟩,⟨⟨(R u79 Z648 79),(R Z4145 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u32 Z1608 32),(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨Z962,(R u101 Z1889 101),Z2794,Z3877⟩⟩,⟨⟨⟨Z150,Z3999,Z150,Z150⟩,(R u32 Z1200 32),(R u121 (R u106 Z2093 106) 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u74 Z496 74),Z4085,(R u74 Z496 74),(R u74 Z496 74)⟩,Z1470,Z2379,Z3510⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4161,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1725,(R u116 Z2627 116),Z3742⟩,⟨(R (R Z1015 u28 28) u52 52),Z1931,Z2830,Z3902⟩⟩,⟨⟨⟨Z179,Z4015,Z179,Z179⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3293⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,(R u32 Z1512 32),(R u79 Z2415 79),Z3570⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,(R u116 Z2688 116),Z3784⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),(R (R Z2884 u52 52) u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),Z2023,(R u116 Z3096 116)⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1364 u28 28) u59 59),Z2325,Z3331⟩,⟨⟨Z558,Z4133,Z558,Z558⟩,(R u32 Z1560 32),(R (R Z2483 u80 80) u108 108),Z3639⟩,⟨Z933,Z1825,Z2764,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2051,Z3178⟩,⟨⟨(R Z429 u10 10),Z4057,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1430,(R u106 Z2362 106),Z3432⟩,⟨⟨(R u16 Z687 16),Z4149,(R u16 Z687 16),(R u16 Z687 16)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u116 Z2583 116),Z3670⟩,⟨Z972,(R u101 Z1894 101),Z2799,Z3881⟩⟩,⟨⟨⟨Z157,Z4003,Z157,Z157⟩,Z1218,(R u121 Z2106 121),(R Z3237 u59 59)⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4089,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,(R u85 Z1482 85),Z2387,Z3517⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4165 u60 60),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,(R u106 Z1749 106),(R u116 Z2675 116),Z3752⟩,⟨(R u116 Z1033 116),(R u101 Z1935 101),Z2842,Z3908⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,(R u121 Z1268 121),(R (R Z2217 u108 108) u123 123),Z3301⟩,⟨⟨(R Z534 u15 15),Z4107,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1517,Z2420,Z3577⟩,⟨(R u85 (R u65 Z875 65) 85),Z1798,(R u116 Z2693 116),Z3791⟩,⟨(R u85 Z1069 85),(R u37 Z1974 37),(R u116 Z2904 116),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3933,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,Z1293,Z2276,(R Z3314 u96 96)⟩,⟨⟨(R u79 Z544 79),Z4112,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1533,(R u79 Z2427 79),Z3596⟩,⟨Z898,Z1809,(R u116 Z2699 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),Z2031,(R u57 Z3112 57)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1378,Z2345,Z3341⟩,⟨⟨(R u74 Z594 74),(R Z4138 u60 60),(R u74 Z594 74),(R u74 Z594 74)⟩,Z1592,Z2488,Z3652⟩,⟨Z944,(R (R Z1842 u44 44) u52 52),Z2770,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1187 32),Z2057,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z449 65),(R Z4062 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1441 u96 96),Z2369,Z3470⟩,⟨⟨(R u79 Z762 79),Z4154,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨Z985,Z1905,Z2812,Z3886⟩⟩,⟨⟨⟨Z162,Z4008,Z162,Z162⟩,(R Z1230 u96 96),Z2170,(R Z3258 u123 123)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4095,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R u85 Z1493 85),(R Z2404 u15 15),Z3534⟩,⟨(R u32 (R u16 Z796 16) 32),Z1761,(R u116 Z2680 116),Z3763⟩,⟨(R u21 Z1045 21),(R u101 Z1940 101),Z2856,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3937 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2299,Z3319⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,Z1546,Z2437,Z3616⟩,⟨Z906,Z1813,(R u37 (R u21 Z2719 21) 37),Z3827⟩⟩,⟨⟨⟨Z88,Z3956,Z88,Z88⟩,(R u21 Z1144 21),Z2043,(R u121 Z3132 121)⟩,⟨⟨Z389,Z4048,Z389,Z389⟩,(R Z1392 u123 123),(R Z2352 u42 42),Z3385⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4142,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u79 Z1598 79),Z2541,Z3658⟩,⟨Z956,(R Z1866 u108 108),Z2778,Z3874⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,Z1195,(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨⟨(R u74 Z491 74),Z4080,(R u74 Z491 74),(R u74 Z491 74)⟩,(R Z1446 u96 96),(R u106 Z2373 106),Z3501⟩,⟨⟨(R u79 Z769 79),Z4158,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2620 u59 59),Z3722⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1910 37),Z2823,Z3899⟩⟩,⟨⟨⟨Z175,(R Z4012 u60 60),Z175,Z175⟩,Z1235,Z2188,(R Z3263 u123 123)⟩,⟨⟨Z516,Z4099,Z516,Z516⟩,(R u32 Z1504 32),(R u79 Z2412 79),Z3566⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,(R u116 Z2684 116),Z3780⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),Z2863,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),Z2011,(R u121 Z2943 121)⟩,⟨⟨(R Z298 u69 69),Z4034,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1341,(R u101 Z2317 101),Z3326⟩,⟨⟨(R u79 Z555 79),(R Z4130 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1554 32),Z2469,Z3620⟩,⟨Z927,Z1818,(R u101 (R u85 Z2745 85) 101),Z3831⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1158 85),Z2048,(R u121 Z3144 121)⟩,⟨⟨(R Z403 u80 80),Z4053,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1424,Z2358,Z3424⟩,⟨⟨(R Z669 u69 69),Z4146,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 (R u16 Z1609 16) 32),(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨Z967,(R u101 Z1890 101),Z2796,Z3878⟩⟩,⟨⟨⟨Z151,Z4000,Z151,Z151⟩,Z1201,(R u121 (R u106 Z2096 106) 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u74 Z497 74),Z4086,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u85 Z1475 85),Z2382,Z3512⟩,⟨⟨(R (R u79 Z773 79) u80 80),(R Z4162 u60 60),(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1728,(R u116 Z2630 116),Z3743⟩,⟨Z1021,(R u101 Z1932 101),Z2837,Z3904⟩⟩,⟨⟨⟨Z180,Z4016,Z180,Z180⟩,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),Z3295⟩,⟨⟨Z528,Z4104,Z528,Z528⟩,(R u32 Z1513 32),Z2416,Z3572⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R u116 Z2689 116),Z3786⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),(R (R Z2885 u52 52) u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),Z2025,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3333⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,(R u32 Z1562 32),(R (R Z2484 u80 80) u108 108),Z3641⟩,⟨Z934,Z1831,Z2765,Z3839⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4058,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1434,Z2365,Z3433⟩,⟨⟨(R u74 Z702 74),Z4150,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1659,(R Z2592 u122 122),Z3677⟩,⟨Z979,(R u101 Z1895 101),Z2802,Z3882⟩⟩,⟨⟨⟨Z158,Z4004,Z158,Z158⟩,Z1220,(R u106 (R u74 Z2150 74) 106),Z3240⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4090,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,(R u85 Z1484 85),Z2388,Z3519⟩,⟨⟨(R u16 Z790 16),(R Z4166 u60 60),(R u16 Z790 16),(R u16 Z790 16)⟩,Z1750,(R u116 Z2676 116),Z3756⟩,⟨(R u116 Z1034 116),(R u101 Z1936 101),Z2849,Z3909⟩⟩,⟨⟨⟨Z185,Z4021,Z185,Z185⟩,(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3302⟩,⟨⟨(R u79 Z539 79),Z4108,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1518,(R u79 Z2421 79),Z3578⟩,⟨Z883,Z1799,(R u116 Z2695 116),Z3792⟩,⟨(R u85 Z1073 85),Z1983,Z2909,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3934,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R Z272 u5 5),Z4027,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),(R Z3315 u96 96)⟩,⟨⟨(R u79 Z545 79),Z4113,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1536,(R u79 Z2428 79),Z3603⟩,⟨Z899,Z1810,Z2700,Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3953,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1133 21),Z2033,(R u57 Z3117 57)⟩,⟨⟨(R u16 Z358 16),Z4045,(R u16 Z358 16),(R u16 Z358 16)⟩,(R Z1389 u123 123),Z2349,Z3352⟩,⟨⟨(R u74 Z605 74),Z4139,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u79 Z1595 79),(R u57 Z2490 57),Z3653⟩,⟨Z945,(R (R Z1843 u44 44) u52 52),Z2771,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,Z2058,(R Z3206 u122 122)⟩,⟨⟨(R u74 Z486 74),Z4063,(R u74 Z486 74),(R u74 Z486 74)⟩,(R Z1442 u96 96),Z2370,Z3488⟩,⟨⟨(R u79 Z763 79),Z4155,(R u79 Z763 79),(R u79 Z763 79)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2617 u52 52),Z3718⟩,⟨Z989,(R u37 Z1906 37),Z2813,Z3895⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,(R Z1232 u96 96),Z2181,(R Z3259 u123 123)⟩,⟨⟨(R u74 Z506 74),Z4096,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1496,(R Z2406 u15 15),Z3540⟩,⟨(R u32 (R u16 Z797 16) 32),Z1765,(R u116 Z2681 116),Z3775⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),Z2858,(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨Z288,(R Z4031 u60 60),Z288,Z288⟩,(R u74 Z1326 74),(R u101 Z2304 101),Z3321⟩,⟨⟨(R u79 Z550 79),Z4127,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1547 u96 96),(R u16 Z2439 16),Z3617⟩,⟨Z908,Z1814,(R u37 (R u21 Z2720 21) 37),Z3828⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3957,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1154,Z2045,(R u121 Z3137 121)⟩,⟨⟨Z395,Z4049,Z395,Z395⟩,(R Z1393 u123 123),(R Z2354 u42 42),Z3397⟩,⟨⟨(R u79 Z645 79),Z4143,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u79 Z1599 79),(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨Z957,(R u37 Z1875 37),Z2790,Z3875⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,(R u32 Z1197 32),(R u57 Z2080 57),Z3211⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4083,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R u21 Z1449 21),(R u106 Z2374 106),Z3508⟩,⟨⟨(R u79 Z770 79),Z4159,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1712,(R u116 Z2623 116),Z3724⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1911 37),Z2824,Z3900⟩⟩,⟨⟨⟨Z176,Z4013,Z176,Z176⟩,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),Z3291⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,Z1507,Z2413,Z3568⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,(R u116 Z2685 116),Z3782⟩,⟨(R u85 Z1061 85),(R u37 Z1960 37),(R (R Z2880 u52 52) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),Z2017,(R u121 Z2944 121)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4036,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1358,(R u101 Z2320 101),Z3327⟩,⟨⟨(R u79 Z556 79),Z4131,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1557 32),Z2475,Z3632⟩,⟨Z930,Z1819,(R u101 (R u85 Z2746 85) 101),Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2049,Z3155⟩,⟨⟨(R Z404 u80 80),Z4055,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1428,Z2359,Z3427⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,(R u32 (R u16 Z1614 16) 32),(R u116 Z2570 116),Z3666⟩,⟨Z970,(R u101 Z1891 101),Z2797,Z3879⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,(R u32 Z1202 32),(R u121 (R u106 Z2100 106) 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4087,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,(R u85 Z1478 85),Z2383,Z3514⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4163,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R Z1734 u42 42),(R Z2646 u123 123),Z3746⟩,⟨(R u116 Z1022 116),(R u101 Z1933 101),Z2840,Z3905⟩⟩,⟨⟨⟨Z181,Z4017,Z181,Z181⟩,(R u57 Z1251 57),(R Z2196 u59 59),Z3296⟩,⟨⟨Z532,Z4105,Z532,Z532⟩,(R u32 Z1515 32),(R u79 Z2417 79),Z3574⟩,⟨(R u85 (R u65 Z868 65) 85),Z1787,(R u116 Z2690 116),Z3787⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),(R u116 Z2886 116),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),Z2028,Z3105⟩,⟨⟨(R u79 Z334 79),Z4041,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3335⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,Z1566,(R Z2485 u80 80),Z3644⟩,⟨Z936,(R (R Z1839 u44 44) u52 52),Z2766,Z3840⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2053,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4059,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1435,(R u106 Z2366 106),Z3437⟩,⟨⟨(R u74 Z703 74),(R Z4151 u60 60),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3680⟩,⟨Z980,(R u101 Z1896 101),Z2803,Z3883⟩⟩,⟨⟨⟨Z159,Z4005,Z159,Z159⟩,Z1224,(R u106 (R u74 Z2152 74) 106),Z3241⟩,⟨⟨(R u74 Z502 74),Z4092,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u85 Z1487 85),Z2390,Z3521⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4167,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,(R u106 Z1752 106),(R u116 Z2677 116),Z3758⟩,⟨(R u116 Z1035 116),(R u101 Z1937 101),Z2850,Z3910⟩⟩,⟨⟨⟨Z186,Z4022,Z186,Z186⟩,(R u121 Z1277 121),(R (R Z2220 u108 108) u123 123),Z3304⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,Z1519,(R u79 Z2424 79),Z3579⟩,⟨Z894,Z1800,(R u116 Z2696 116),Z3810⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u57 Z2923 57),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3935,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u37 Z2281 37),Z3317⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,Z1543,Z2429,Z3614⟩,⟨Z901,Z1811,(R u37 (R u21 Z2710 21) 37),Z3825⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3954,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1140 21),Z2035,(R u57 Z3118 57)⟩,⟨⟨Z376,Z4046,Z376,Z376⟩,(R Z1390 u123 123),(R Z2350 u42 42),Z3372⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4140,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u79 Z1596 79),(R u121 Z2516 121),Z3654⟩,⟨Z946,(R (R Z1844 u44 44) u52 52),Z2776,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1191 32),Z2060,(R Z3207 u122 122)⟩,⟨⟨(R u74 Z488 74),Z4064,(R u74 Z488 74),(R u74 Z488 74)⟩,(R Z1443 u96 96),Z2371,Z3491⟩,⟨⟨(R u79 Z764 79),(R Z4156 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨Z990,(R u37 Z1907 37),Z2814,Z3896⟩⟩,⟨⟨⟨Z173,Z4010,Z173,Z173⟩,(R Z1233 u96 96),Z2183,(R Z3260 u123 123)⟩,⟨⟨Z512,(R Z4097 u60 60),Z512,Z512⟩,Z1500,Z2409,Z3563⟩,⟨(R u16 (R Z799 u15 15) 16),Z1770,(R u116 Z2682 116),Z3776⟩,⟨(R u21 Z1053 21),Z1957,Z2859,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z289,Z4032,Z289,Z289⟩,(R u74 Z1328 74),(R u101 Z2311 101),Z3322⟩,⟨⟨(R u79 Z551 79),Z4128,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1550 u96 96),(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨Z920,Z1815,(R u101 (R u85 Z2736 85) 101),Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3958 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),Z2046,(R u121 Z3138 121)⟩,⟨⟨(R Z400 u80 80),Z4051,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1422,(R Z2355 u42 42),Z3401⟩,⟨⟨(R u79 Z647 79),Z4144,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1601 u96 96),(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),Z2793,Z3876⟩⟩,⟨⟨⟨Z149,Z3998,Z149,Z149⟩,(R u32 Z1199 32),(R u57 Z2083 57),Z3231⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4084,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R u21 Z1452 21),Z2375,Z3509⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4160,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1724,(R u116 Z2626 116),Z3733⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1913 37),Z2829,Z3901⟩⟩,⟨⟨⟨Z178,Z4014,Z178,Z178⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z3292⟩,⟨⟨Z521,Z4101,Z521,Z521⟩,(R u32 Z1511 32),Z2414,Z3569⟩,⟨(R u21 (R u1 Z847 1) 21),Z1775,(R u116 Z2687 116),Z3783⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R (R Z2881 u52 52) u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),Z2019,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4037,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2322 101),Z3328⟩,⟨⟨(R u79 Z557 79),Z4132,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1558 32),(R Z2482 u108 108),Z3635⟩,⟨Z932,Z1822,Z2753,Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2050,Z3158⟩,⟨⟨(R Z405 u80 80),Z4056,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1429,(R u106 Z2361 106),Z3428⟩,⟨⟨(R u16 Z675 16),Z4148,(R u16 Z675 16),(R u16 Z675 16)⟩,(R u32 (R u16 Z1620 16) 32),(R u116 Z2579 116),Z3668⟩,⟨Z971,(R u101 Z1892 101),Z2798,Z3880⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,Z1214,(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u74 Z499 74),Z4088,(R u74 Z499 74),(R u74 Z499 74)⟩,(R u85 Z1481 85),Z2385,Z3515⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4164,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R Z1737 u42 42),(R u116 Z2674 116),Z3747⟩,⟨(R u116 Z1025 116),(R u101 Z1934 101),Z2841,Z3906⟩⟩,⟨⟨⟨Z182,Z4018,Z182,Z182⟩,(R u121 Z1265 121),Z2211,Z3298⟩,⟨⟨(R Z533 u15 15),Z4106,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u32 Z1516 32),(R u79 Z2418 79),Z3575⟩,⟨(R u85 (R u65 Z873 65) 85),Z1796,(R u116 Z2691 116),Z3789⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),(R u116 Z2903 116),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3949,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,Z2029,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z335 79),Z4042,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1368,Z2339,Z3337⟩,⟨⟨(R u16 Z570 16),Z4136,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1571,(R (R Z2486 u80 80) u108 108),Z3645⟩,⟨Z941,(R Z1840 u44 44),Z2767,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,Z2054,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4060,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1436,(R u106 Z2367 106),Z3439⟩,⟨⟨(R u74 Z715 74),Z4152,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2613,Z3689⟩,⟨Z982,(R u101 Z1898 101),Z2806,Z3884⟩⟩,⟨⟨⟨Z160,Z4006,Z160,Z160⟩,Z1227,(R u106 (R u74 Z2161 74) 106),Z3247⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4093,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R u85 Z1488 85),Z2394,Z3524⟩,⟨(R u32 (R u16 Z793 16) 32),(R u106 Z1755 106),(R u116 Z2678 116),Z3759⟩,⟨Z1036,(R u101 Z1938 101),Z2851,Z3911⟩⟩,⟨⟨⟨Z187,Z4024,Z187,Z187⟩,Z1282,(R (R Z2221 u108 108) u123 123),Z3307⟩,⟨⟨Z542,Z4110,Z542,Z542⟩,Z1525,Z2425,Z3589⟩,⟨Z896,Z1801,(R u116 Z2697 116),Z3816⟩,⟨Z1076,(R u101 Z1986 101),(R u57 Z2924 57),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
