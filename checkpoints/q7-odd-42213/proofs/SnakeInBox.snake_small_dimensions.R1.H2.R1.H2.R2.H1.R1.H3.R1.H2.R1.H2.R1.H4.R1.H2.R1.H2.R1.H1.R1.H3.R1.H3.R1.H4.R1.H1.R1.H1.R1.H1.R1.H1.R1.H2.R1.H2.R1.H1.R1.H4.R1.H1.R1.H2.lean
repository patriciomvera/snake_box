import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2738362 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719399) (lf 16846119067) (lf 3277079)) (node (lf 95117487743109) (lf 34638307680295) (lf 60480052314150) (lf 3244399)) (node (lf 51129505521691) (lf 1630403) (lf 132507192058063) (lf 15435874339)) (node (lf 100617059377319) (lf 5436465223) (lf 16980598971) (lf 1925315))) (node (node (lf 1597587) (lf 1450033) (lf 53332690034775) (lf 3244331)) (node (lf 7674566190327676371080) (lf 12416639157) (lf 128108541542568) (lf 100065222246416)) (node (lf 53328528777233) (lf 56630687899719) (lf 62129789829200) (lf 11274879016)) (node (lf 26940786647049) (lf 16040845519) (lf 1153060609606910172) (lf 786518))) (node (node (lf 7231862348606289805445) (lf 132503030849681) (lf 53332622934096) (lf 3293509)) (node (lf 1243022085866012676) (lf 139100906021045) (lf 68727060930637) (lf 12080021532)) (node (lf 24741763391493) (lf 630851) (lf 9445818464106941382832) (lf 125356405981236)) (node (lf 368675) (lf 101553901350691461298487312) (lf 9445881521099734106302) (lf 15301697636))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 55531914428452) (lf 3178845)) (node (lf 1499287) (lf 12819292335) (lf 8855504637150434525356) (lf 12080021539)) (node (lf 99517413499013) (lf 6241787981) (lf 1859795) (lf 131953610063926)) (node (lf 1053944579064430754) (lf 52232641470487) (lf 3318163) (lf 138554572243056)))) (node (node (node (lf 286727) (lf 7449468967) (lf 53332555816989) (lf 3178785)) (node (lf 1171471) (lf 34088551858214) (lf 131407143297191) (lf 3342703)) (node (lf 414348759850500108) (lf 55530505183301) (lf 132507191861423) (lf 1335403)) (node (lf 127005875314855) (lf 7449731143) (lf 2072701) (lf 16913031292))) (node (node (lf 2483101701) (lf 7583703087) (lf 69825498701903) (lf 3211569)) (node (lf 1204243) (lf 1531963) (lf 893035) (lf 9664380944)) (node (lf 1319057) (lf 56630687883271) (lf 62129655382064) (lf 126455112319016)) (node (lf 26391030824968) (lf 62127843434569) (lf 1153060608667254972) (lf 1925206))) (node (node (lf 4764803079) (lf 132503030800529) (lf 53332488618016) (lf 3342663)) (node (lf 12147925125) (lf 1564735) (lf 110016382146554406048989228) (lf 589852)) (node (lf 55528088969221) (lf 745539) (lf 1007667) (lf 131953475846196)) (node (lf 483375) (lf 1728595) (lf 9408965512754617893054) (lf 139653278580836))) (node (node (lf 40134925950981) (lf 3557179412) (lf 1062977070778040516) (lf 3342685)) (node (lf 1237129) (lf 1144019321196298414) (lf 62129856897103) (lf 548899)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 17114783975) (lf 1597512)) (node (lf 7315234853) (lf 51682885648406) (lf 3211529) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 12819243183) (lf 68725987057693) (lf 3227941)) (node (lf 13892722831) (lf 101717107859607) (lf 9076843046387410583718) (lf 3219847)) (node (lf 14966513807) (lf 11953940561512599404548) (lf 8855513644349823500462) (lf 16912449571)) (node (lf 127005875298439) (lf 4058707078566841466894) (lf 8389492828) (lf 786504))) (node (node (lf 4630814725) (lf 7583703085) (lf 12913288357382577635406) (lf 3211583)) (node (lf 3422740499) (lf 12819341499) (lf 1941739) (lf 9664552976)) (node (lf 417827) (lf 40136939708425) (lf 132507192074417) (lf 138549740404776)) (node (lf 128104447385737) (lf 62127843418185) (lf 69826438225983) (lf 15301640288))) (node (node (lf 9597689991) (lf 3959857203) (lf 15504023779) (lf 3260747)) (node (lf 1237015) (lf 8523341879) (lf 132507057823949) (lf 15435874332)) (node (lf 88253503491431971867082756) (lf 1695939) (lf 67076786634802) (lf 13087719478)) (node (lf 1433773) (lf 1794259) (lf 17249042672) (lf 138553901154406))) (node (node (lf 9731907719) (lf 103916265447589) (lf 1062977070777794724) (lf 3318163)) (node (lf 828750302433935496) (lf 4161142816) (lf 69826438291535) (lf 589859)) (node (lf 30239321546759) (lf 14832771277) (lf 8523849851) (lf 1597536)) (node (lf 15906250925) (lf 6376104027) (lf 3178765) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 16980353243) (lf 3309863)) (node (lf 927837190414786694) (lf 9076626847213796245654) (lf 128108608659625) (lf 9663963152)) (node (lf 999903581619536014) (lf 1026932878448541828) (lf 62129856946257) (lf 98967321215016)) (node (lf 1384489) (lf 14027448463) (lf 141304224653533) (lf 1925192))) (node (node (lf 11074117765) (lf 7583703057) (lf 53332690051153) (lf 3350935)) (node (lf 29139004465171) (lf 16845889723) (lf 1941613) (lf 139647641436176)) (node (lf 1466531) (lf 40136872591368) (lf 9445818464107210014928) (lf 13087703092)) (node (lf 8560118005452542083208) (lf 53331750363153) (lf 69826371108926) (lf 16107044960))) (node (node (lf 13355835527) (lf 92484965266054652776169490) (lf 55531981545509) (lf 3211601)) (node (lf 1252047976952643590) (lf 11732696719070832541742) (lf 139104127590605) (lf 16912449564)) (node (lf 125905692598437) (lf 1925339) (lf 2023603) (lf 125356540198966)) (node (lf 1532079) (lf 1810629) (lf 3227907) (lf 16912449643))) (node (node (lf 11342520453) (lf 828761849185206420) (lf 61029808136231) (lf 3195245)) (node (lf 14698111123) (lf 581699) (lf 110620845065368920025317422) (lf 786467)) (node (lf 56628540137479) (lf 15906611405) (lf 8523833403) (lf 15436636262)) (node (lf 12684992653) (lf 8255168603) (lf 3293461) (lf 12684992653))))) (node (node (node (node (lf 286725) (lf 4228259887) (lf 9224371956933029675162) (lf 3293463)) (node (lf 112709673787525) (lf 34638307680279) (lf 495452590436827174) (lf 3260783)) (node (lf 18143888187405) (lf 1728707) (lf 132507192058031) (lf 15436374118)) (node (lf 96218610196615) (lf 6376005711) (lf 17114816731) (lf 16107044931))) (node (node (lf 873787397950718084) (lf 3288719401) (lf 69825498701915) (lf 3260715)) (node (lf 7674638256168252850316) (lf 12416639145) (lf 131957033582760) (lf 9664225296)) (node (lf 6509830173) (lf 47833655336967) (lf 62129789829168) (lf 11274993704)) (node (lf 26391030841380) (lf 16040714383) (lf 1153060609606910140) (lf 15301640278))) (node (node (lf 1105927) (lf 97318390276241) (lf 53332622934048) (lf 3342661)) (node (lf 12147925139) (lf 139100905971885) (lf 68727060930605) (lf 12214255644)) (node (lf 55528357437477) (lf 745549) (lf 9445818463007429755056) (lf 126455917625396)) (node (lf 483373) (lf 132505178595473) (lf 9445881521099733975230) (lf 15772450916))) (node (node (lf 1122313) (lf 12282388627) (lf 59380406452260) (lf 3195229)) (node (lf 12282159239) (lf 140200551833775) (lf 9298240007368015970476) (lf 12080930868)) (node (lf 125906229502117) (lf 7315529805) (lf 1859763) (lf 138550679928886)) (node (lf 1417261) (lf 47834326425623) (lf 3326211) (lf 139654083887216)))) (node (node (node (lf 548871) (lf 7449600047) (lf 68725718605853) (lf 3211553)) (node (lf 1215997189231337478) (lf 34088551858198) (lf 9076870068535266394310) (lf 3252619)) (node (lf 14966595739) (lf 42336097181701) (lf 140203773452495) (lf 1925283)) (node (lf 127004935774343) (lf 5302181903) (lf 68727664902236) (lf 17046683715))) (node (node (lf 4630585349) (lf 3288703017) (lf 69825364451415) (lf 3244337)) (node (lf 1543675923) (lf 4228341811) (lf 909419) (lf 9664462864)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 132507192107241) (lf 11275165736)) (node (lf 92919941079177) (lf 62128917192783) (lf 2089087) (lf 16107044950))) (node (node (lf 2617434119) (lf 1080961229026328744) (lf 1859683) (lf 3162443)) (node (lf 1220741) (lf 4228341815) (lf 110016824881924623630434348) (lf 704540)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 811091) (lf 138550545711156)) (node (lf 876591) (lf 6107619411) (lf 141304359002353) (lf 15435915366))) (node (node (lf 40134926016521) (lf 29140413874196) (lf 1062977070778040484) (lf 3211615)) (node (lf 1515671) (lf 4228259873) (lf 62129856897071) (lf 1597475)) (node (lf 1368103) (lf 7315496973) (lf 17114783927) (lf 704579)) (node (lf 11879686309) (lf 47834259308566) (lf 3227913) (lf 11879686309)))) (node (node (node (lf 1204357) (lf 16040468655) (lf 68725718491165) (lf 3309861)) (node (lf 11745222791) (lf 7010591510958326464662) (lf 9076870068535266164902) (lf 3277179)) (node (lf 855771900466610318) (lf 15369609413) (lf 9372026984762365821102) (lf 16912769148)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 141304224768221) (lf 15301640264))) (node (node (lf 2508919334607006007301) (lf 3288670225) (lf 17114587355) (lf 3277119)) (node (lf 14161240211) (lf 12685107355) (lf 1958123) (lf 15771762704)) (node (lf 811043) (lf 44535120453641) (lf 141303419347177) (lf 139649252048936)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 69827176546398) (lf 15435874400))) (node (node (lf 11208302727) (lf 3557187603) (lf 8634112179769926238370) (lf 3293515)) (node (lf 47832446984211) (lf 8523341871) (lf 132507057823917) (lf 876572)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 2056439) (lf 12214403126)) (node (lf 1417379) (lf 1728659) (lf 3162371) (lf 139653412798566))) (node (node (lf 92918464454791) (lf 103915996881045) (lf 1892455) (lf 3309923)) (node (lf 1269787) (lf 393248) (lf 69826438291503) (lf 1335368)) (node (lf 56628540153895) (lf 14027432077) (lf 8389615707) (lf 15301640259)) (node (lf 12684992677) (lf 6241869907) (lf 3211535) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 16980353229) (lf 3326247)) (node (lf 44533509398541) (lf 9076653869361651826838) (lf 132506789404841) (lf 10939924496)) (node (lf 999903581216882830) (lf 1630279) (lf 62129856946225) (lf 100066832859176)) (node (lf 26940786663461) (lf 14966972615) (lf 141304224653501) (lf 16107044936))) (node (node (lf 13221601413) (lf 91882494582086001678942224) (lf 53332690051105) (lf 3178821)) (node (lf 29139004465157) (lf 12550824091) (lf 68727060930661) (lf 286748)) (node (lf 1859747) (lf 43985364631560) (lf 9445818464107210014896) (lf 12080185396)) (node (lf 8560118009301034123400) (lf 62127843385361) (lf 141304358887647) (lf 16912449632))) (node (node (lf 11208417415) (lf 12282405043) (lf 59930162274341) (lf 3260753)) (node (lf 1237139) (lf 12819325111) (lf 139104127590573) (lf 17046683676)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 2056419) (lf 126456051843126)) (node (lf 1925295) (lf 14832672917) (lf 3252619) (lf 16913358972))) (node (node (lf 11342585993) (lf 846776247694688404) (lf 60480052543558) (lf 3309933)) (node (lf 14698373275) (lf 680003) (lf 110621361578709332567638062) (lf 1335392)) (node (lf 88858040197222780681601030) (lf 14832738445) (lf 114248139091603012690067514) (lf 876611)) (node (lf 15906349229) (lf 14967087323) (lf 3326229) (lf 15906349229))))) (node (node (node (node (lf 548869) (lf 7449485359) (lf 1810525) (lf 3326231)) (node (lf 112711552868493) (lf 30239992635415) (lf 135805726957799) (lf 3285391)) (node (lf 51129505521685) (lf 1859779) (lf 140203907735759) (lf 876579)) (node (lf 127005338443943) (lf 7449747535) (lf 17114816699) (lf 16107724912))) (node (node (lf 1089541) (lf 62125695688745) (lf 53332690001999) (lf 3309867)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 131957033566376) (lf 13087408144)) (node (lf 6509830161) (lf 56629748359175) (lf 508967238280806448) (lf 11275075624)) (node (lf 22542538801160) (lf 1712209) (lf 1153060609606779068) (lf 15435874390))) (node (node (lf 1543577607) (lf 132503030833321) (lf 436900847076114464) (lf 3227975)) (node (lf 1220755) (lf 103916332548268) (lf 68726792429645) (lf 548892)) (node (lf 29139809902597) (lf 647235) (lf 1007715) (lf 12080472116)) (node (lf 876589) (lf 132505178579089) (lf 9445881521099197104318) (lf 131956697071716))) (node (node (lf 40134925950983) (lf 1482805) (lf 130307766132933) (lf 3277149)) (node (lf 12282159251) (lf 17114325175) (lf 1957999) (lf 12214255651)) (node (lf 125906229436549) (lf 6241755205) (lf 1728691) (lf 139650191573046)) (node (lf 3288703013) (lf 52232641372183) (lf 3350935) (lf 139654889193596)))) (node (node (node (lf 548883) (lf 4058562945784431820814) (lf 68725987057741) (lf 3178789)) (node (lf 9731956871) (lf 30239925518358) (lf 9076870068535266394278) (lf 3162491)) (node (lf 14966595735) (lf 55530236715013) (lf 140203773452463) (lf 16107044899)) (node (lf 127005875364007) (lf 7449862223) (lf 8389607532) (lf 17047249022))) (node (node (lf 2483200005) (lf 62125695672361) (lf 69825364418639) (lf 3326257)) (node (lf 3422724115) (lf 8254906427) (lf 876643) (lf 125353990062096)) (node (lf 303139) (lf 113263053914246) (lf 141303419363565) (lf 15771959336)) (node (lf 128104447402149) (lf 53331750412305) (lf 69827243663455) (lf 16912449622))) (node (node (lf 4764917767) (lf 1466419) (lf 6913040483) (lf 3195211)) (node (lf 1482901) (lf 8523341883) (lf 110016824868412175078228012) (lf 786460)) (node (lf 55528894341157) (lf 1695949) (lf 811059) (lf 139650057355316)) (node (lf 876603) (lf 5839151123) (lf 17249059068) (lf 15772467302))) (node (node (lf 9740061023700435124228) (lf 3557064724) (lf 1044961022799544484) (lf 3244383)) (node (lf 1515681) (lf 507952) (lf 69826572574799) (lf 1335363)) (node (lf 30239724216359) (lf 3984911095072614285324) (lf 16577781943) (lf 1597526)) (node (lf 12685025453) (lf 51682885550102) (lf 3293449) (lf 12685025453)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 12839366271999406604316) (lf 3211559)) (node (lf 13892706439) (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 3342715)) (node (lf 999887088542466190) (lf 13758931077) (lf 9372022478413690945710) (lf 17046683683)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 141304224768189) (lf 15435874376))) (node (node (lf 9463472261) (lf 7583703081) (lf 17114587343) (lf 3309887)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 1925347) (lf 131951059927056)) (node (lf 1351843) (lf 44535120437257) (lf 141303419314385) (lf 100067638165556)) (node (lf 8560118009301034123428) (lf 53331750395921) (lf 69827176546366) (lf 876640))) (node (node (lf 13355786375) (lf 3959873587) (lf 1876069) (lf 3342667)) (node (lf 47832446984199) (lf 69823216705591) (lf 139104396091597) (lf 1925148)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 2023651) (lf 12214517814)) (node (lf 1532077) (lf 1810643) (lf 3187075) (lf 16107044971))) (node (node (lf 11342520455) (lf 846777897163571364) (lf 61029808365639) (lf 3342691)) (node (lf 1270064574820999186) (lf 1597507) (lf 110621361578709332567834702) (lf 704547)) (node (lf 56627600613383) (lf 15906480325) (lf 8389615675) (lf 15302418532)) (node (lf 11611185293) (lf 8255152219) (lf 3178773) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 16040452239) (lf 138553297944780) (lf 3162411)) (node (lf 114910844559503) (lf 9076653868811560468630) (lf 132506789388457) (lf 92368640737296)) (node (lf 1318945) (lf 47834058006599) (lf 62129856716849) (lf 11274838056)) (node (lf 22542605918217) (lf 16040714439) (lf 141304224522429) (lf 16912449608))) (node (node (lf 11074183301) (lf 97318524493969) (lf 53332689952801) (lf 3227973)) (node (lf 1243008891726479364) (lf 16845856923) (lf 62129722662989) (lf 1335324)) (node (lf 1351717) (lf 43985364615176) (lf 8892402629997261095088) (lf 12080300084)) (node (lf 8560118009301034107016) (lf 62128917192721) (lf 140204578824383) (lf 17046683744))) (node (node (lf 13355901063) (lf 12550840499) (lf 59380406698052) (lf 3293521)) (node (lf 12282159251) (lf 140200551866551) (lf 130307497500845) (lf 11274616867)) (node (lf 125906229469349) (lf 1679437) (lf 2056403) (lf 12214689846)) (node (lf 1532067) (lf 120960373522580) (lf 3260675) (lf 17046683755))) (node (node (lf 24740957921293) (lf 846777897163456660) (lf 60480052543526) (lf 3342701)) (node (lf 119859250946194) (lf 811075) (lf 110621361574202983892762670) (lf 15301640227)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 17114833147) (lf 1925187)) (node (lf 15906218125) (lf 14832853147) (lf 3211543) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 4228243495) (lf 68725987057755) (lf 3326235)) (node (lf 112161729912964) (lf 34638307581975) (lf 128108608413863) (lf 3309935)) (node (lf 144131132739452940) (lf 1613893) (lf 140203907735727) (lf 1925155)) (node (lf 100616656707719) (lf 6375989319) (lf 9372081034554964132026) (lf 16912449603))) (node (node (lf 1409359877) (lf 3288719377) (lf 69825498701911) (lf 3326251)) (node (lf 7674638256168252833928) (lf 101717040857256) (lf 1925227) (lf 9664266256)) (node (lf 1297089471455658000) (lf 56630687948871) (lf 62129789599792) (lf 125355600674856)) (node (lf 26391030841352) (lf 53331750412361) (lf 1139548160517701820) (lf 876630))) (node (node (lf 2617319431) (lf 132503030833297) (lf 53332622835744) (lf 3293511)) (node (lf 12147925139) (lf 138551150198956) (lf 68726792429613) (lf 1597468)) (node (lf 55528894308389) (lf 745551) (lf 1007699) (lf 15772057652)) (node (lf 385059) (lf 131955422773452) (lf 9445881518900173848766) (lf 138553766936676))) (node (node (lf 40133315338245) (lf 3557179428) (lf 128108474179749) (lf 3293533)) (node (lf 12282159239) (lf 17114325167) (lf 69826572574823) (lf 12215148598)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 1126035161941164210) (lf 589891)) (node (lf 7315267629) (lf 51682885648454) (lf 3178761) (lf 7315267629)))) (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 53332555702301) (lf 3195173)) (node (lf 11745239183) (lf 34088551759894) (lf 8781695141208057757862) (lf 3187075)) (node (lf 14966546575) (lf 11953832472922519257092) (lf 140203773255855) (lf 16107462768)) (node (lf 127005338427527) (lf 7449731087) (lf 8389607516) (lf 704584))) (node (node (lf 4630683653) (lf 3288702993) (lf 12913288357932669026382) (lf 3309875)) (node (lf 5570207763) (lf 549473243359494170) (lf 1007723) (lf 126453501706256)) (node (lf 319523) (lf 44535120453701) (lf 141303419363561) (lf 131952670539816)) (node (lf 101716705222823) (lf 53331750395977) (lf 69827243532351) (lf 17046683734))) (node (node (lf 4765048839) (lf 3691421747) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 12147925125) (lf 4228309039) (lf 139104396091621) (lf 15301640220)) (node (lf 55528894275589) (lf 1679555) (lf 679987) (lf 12214362166)) (node (lf 10994736881380318609442) (lf 12470404365078690807826) (lf 17249059056) (lf 131956831289446))) (node (node (lf 9740205138888510980100) (lf 103915996995749) (lf 1062975421309026468) (lf 3293535)) (node (lf 1515657) (lf 507936) (lf 69826572574767) (lf 1597603)) (node (lf 56628003282983) (lf 14027432133) (lf 2056315) (lf 786499)) (node (lf 11879686285) (lf 1794139) (lf 3326217) (lf 11879686285)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 12839492372788972978204) (lf 3227943)) (node (lf 13892968591) (lf 9076653869361651925142) (lf 132506789404901) (lf 9663905808)) (node (lf 999903581619568790) (lf 15369543813) (lf 1974385) (lf 17046986878)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 139105067049149) (lf 876616))) (node (node (lf 11074084997) (lf 62125695639569) (lf 139652943790286) (lf 3326271)) (node (lf 1220629) (lf 12819325083) (lf 2056427) (lf 138548129792016)) (node (lf 1368227) (lf 43985364631620) (lf 141303419314353) (lf 12080144436)) (node (lf 8560081976655523119240) (lf 62128917192777) (lf 69827176415294) (lf 1925216))) (node (node (lf 11208351879) (lf 3691405331) (lf 59930162520101) (lf 3178833)) (node (lf 1252030384766599174) (lf 69823216672815) (lf 139104396091565) (lf 16107044892)) (node (lf 99517413531813) (lf 1794243) (lf 2023635) (lf 12214599734)) (node (lf 1925293) (lf 14161584277) (lf 3195139) (lf 16108052592))) (node (node (lf 9731907717) (lf 846777897163571348) (lf 61029808365607) (lf 3178861)) (node (lf 12550627475) (lf 565315) (lf 110621361578709332567834670) (lf 1335382)) (node (lf 56628540203047) (lf 13758931085) (lf 8523833435) (lf 15435874371)) (node (lf 15906218149) (lf 6376087635) (lf 3277077) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 8781505959783715618958) (lf 1826911) (lf 3195179)) (node (lf 6493974569610265067656) (lf 101717107974313) (lf 131957033582820) (lf 98965710602256)) (node (lf 2214830097) (lf 56630151028807) (lf 62129722499121) (lf 13087604776)) (node (lf 26940786663433) (lf 13893165199) (lf 139104127525053) (lf 17046683720))) (node (node (lf 13221798021) (lf 132503030849705) (lf 53332555735073) (lf 3260741)) (node (lf 1243022086335799314) (lf 9224227824150620029082) (lf 62129722662957) (lf 11274616860)) (node (lf 29140078370853) (lf 647245) (lf 9445818464107209818288) (lf 12080382004)) (node (lf 385069) (lf 101553901283135817486237712) (lf 9445881521099734106334) (lf 126459138850916))) (node (node (lf 13356032135) (lf 12148170899) (lf 59380406698020) (lf 3277139)) (node (lf 1237127) (lf 17114325179) (lf 139104127393965) (lf 11275624488)) (node (lf 125905424130181) (lf 5436448837) (lf 2056371) (lf 15772074038)) (node (lf 1925307) (lf 52232641470535) (lf 3293443) (lf 17047576702))) (node (node (lf 9887797121270329483268) (lf 1499191) (lf 56631426072614) (lf 3211631)) (node (lf 18143888236565) (lf 1614019) (lf 140203907735783) (lf 15302156388)) (node (lf 88859811120685952352403462) (lf 1695823) (lf 16980599003) (lf 1597547)) (node (lf 1433647) (lf 14967070875) (lf 3227927) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a2bdc4af0af5 0x156414d47e78642 0x96c14b42938526 0x1fa62b885b68537) (w 0xfb23f5c5470b6d 0x5b414447ed8642 0x18840a981cf05ae 0x17642ea85db0c1a)) (q (w 0x12323f7c00f0ba6 0x16d23f8c5590ac6 0x152414547f389ce 0x1fde2a783e88feb) (w 0x16823fcc24f0515 0x37c01147fb8afa 0x98407e47fd81b6 0x113423d47ff84c6))) (q (q (w 0x1c9c26787fa9003 0x200e39787330e62 0x1692402c6910c99 0xb9c0f048078afa) (w 0x202e17282929013 0x20362b582e5052d 0xf9c407c5470b65 0x204e2be85a29023)) (q (w 0x35a40ac2d10b6d 0x33436048178bfa 0x206e2fe80d89033 0xb62135c24f04d5) (w 0x20762a482510b66 0x1cea40fc0cd0e31 0x107c2224821819a 0x208e0668734888b)))) (q (q (q (w 0x180a412c4cf0b51 0x5ac14445e18bc2 0x209e066874c8c07 0x194a414c0cd0e91) (w 0x73c1a586250ce2 0x31c12f82769057 0xe2c1c78810905b 0x73c2f286268717)) (q (w 0x189e2b58296871f 0xa4a417c7eb07cd 0x15342304831830e 0x17fe34585fe9067) (w 0x20d638c82a30e69 0x20d415282a10e35 0x20de15186c2906b 0x179430248398d7e))) (q (q (w 0x7ac0f0460581ae 0x1cac151875c9077 0x20fe0c08292907b 0x6e2420c2dd03c1) (w 0x16da421c135026e 0x159414c48458aee 0x15ac14c48478aae 0x189631281ce9093)) (q (w 0x1ff2425c7eb07d1 0x8a3fec6f70eda 0x1e343b280e301ba 0x213e1278268909b) (w 0x1642428c4110b1d 0x15c42c748538976 0x215e168828890ab 0x10da42cc14704cd))))) (q (q (q (q (w 0x464089839b07fe 0x2176347861c90b7 0x217e05e81cf0bea 0x8e4430c12505e5) (w 0x73c42e85f090c7 0x2dc136407f80fe 0x21762a4858e8be3 0x111a432c42707cd)) (q (w 0x48c2138867876e 0xd2c402867e90d3 0x68a435c4f9100b 0xc1c19b486d827a) (w 0x21c62a4881490df 0xa22439c125088d 0x15f42df4875849e 0x188434585d890ef))) (q (q (w 0xb0c0f04879801e 0x15942ce83dc90f7 0x68a43ec27904fa 0x10141ee487f828e) (w 0x21ee160887a9103 0x1722441c0310349 0x104422448858abe 0x222607e811a910f)) (q (w 0x14a2445c16b0519 0x93c133488d8976 0x2246345864e911f 0x9e2449c54508bd) (w 0x8d4294489584b6 0x22660a38460912f 0x46408a82b705d1 0x178e2f285e29137)))) (q (q (q (w 0x7822f2c25f0169 0x9e413b82db03e6 0x159a44ec25b0536 0x9840f0489f84c2) (w 0x228e16888749143 0x64a452c3b70891 0x7820d7c20f035e 0x8d40d348a78b0a)) (q (w 0x22ae1db833a9153 0x1632456c24f0519 0x88417948af8986 0x22ce28d858c9163) (w 0x111a45ac23505e5 0xe9422448b7877a 0x176c2ec800e9173 0x1e4c25d879a8bb3))) (q (q (w 0x22ee1c786888bb7 0xa5a45ec3670b15 0x22fe09b818d1142 0x782460c25b04e9) (w 0xb242da48c3830a 0x21e643c81ce918b 0xcda463c3b90891 0x18840e748c9876e)) (q (w 0x232e2a2845c8c43 0x21fa327c64f0695 0x7cc13b48cd846a 0x234626d846a919f) (w 0x215c469c5490b6d 0x17542e9800e91ab 0x175606883ec8ba7 0x1722453c4b7114d)))))) (q (q (q (q (q (w 0x23662c188d78866 0x6ba46dc57d0b81 0xb2414741af826e 0x237e0fd82c491bb) (w 0x82c27c82cd1175 0xa32470c5b30b6e 0x23961f588e38a9e 0xfaa473c31708d9)) (q (w 0x22c429e48e98a9e 0x23b617285c891d7 0xbba477c1470349 0x217413448f18592) (w 0x23d6213844091e7 0x11222eac31b0ba9 0x15c442848f7880a 0x23ee213844291f3))) (q (q (w 0x1cca439c3b910e5 0x159a47ec723084e 0x172247fc3d304c6 0x1ec052490185be) (w 0x28c03b80869207 0x241e0948905814a 0xaee15e82bb0acd 0xfaa15ec23305e5)) (q (w 0x1614480490981a2 0x242e10b80989203 0x2032486c54707cd 0x243e07082e5110a) (w 0x240a488c1f3058d 0x12e429149038492 0x24562a6845e9227 0xfac48bc54b08f5)))) (q (q (q (w 0x246e04780a49233 0x78248ec4e70b65 0xf4407e491f8a1a 0x248e183846e9243) (w 0x9d2492c44d08f9 0x7560ea825d02d2 0x249e02e805f0531 0x20aa289c39d0a25)) (q (w 0x11fa494c4f109e6 0x1144246492b8a96 0x24be0b98480925b 0x9e2498c4e50901) (w 0x15c42d94933819a 0x24de25d858c926b 0x244249cc31b0929 0x244613c82770562))) (q (q (w 0xfaa49dc08f043d 0xc1c230493d9256 0x250626785a2927f 0x24d241dc2111075) (w 0x158c13a494389ce 0x251e2b48490928b 0x3a4a4c56304f1 0x15a424645e38bc6)) (q (w 0x25362b8858a9297 0xa624a7c06b0679 0xc8424049518322 0x2106171884092a7) (w 0x9e24aac1d9058d 0x86414a495782ca 0x15ac2be82e30b82 0xa6c10a829885c7))))) (q (q (q (q (w 0x233c13c495984b6 0x256e2738522919f 0x257611a82330d69 0x11fa4afc3bb0a51) (w 0x258e1908961889a 0x22724b2c1eb0495 0xb8c43d489d92b2 0x15c42da496784b6)) (q (w 0xd2c448863c92d3 0x96c070880c9123 0x16842ad846e92d7 0x78416f85c292db) (w 0x154c2e3496f914e 0x7d40b445c58b8a 0x15c48545c78072 0x171e09a85c69217))) (q (q (w 0x14522c3c4b70b0d 0x12cc28845158966 0x114e18284528a23 0xc62196c3010659) (w 0x4dc0c9431985fe 0x65e09b81968327 0x13820cac1370329 0x12c427144e18962)) (q (w 0x5a609a816889c7 0x25aa0b3c13502cd 0x4d441d496b8542 0x144e25985129077) (w 0x132a266c4a90999 0x12a426444cb8952 0x5ee097817a8993 0x5f20bfc12f02fd)))) (q (q (q (w 0x4c412c417d825e 0xf3e17d83ce84b3 0xcaa188c2f70621 0x4b40a8432b85f2) (w 0x13ee25584fa82a3 0x13f2187c2f7061d 0x12ac27a44fd8956 0x13de25584f689eb)) (q (w 0x113a27cc4ab09f1 0x4b40a9444f895a 0x556096815482a7 0x22fa426c7171099) (w 0x7740ea48bf8ada 0xe2e216838a83ab 0x2072494c4ab1251 0x4b43f7481d849e))) (q (q (w 0x177e2ef800e8fdf 0x3a2ebc5d7001d 0x18740e7400f8bba 0x187630f81ce8bbb) (w 0x9620e7c623039d 0x192c1a542598c5e 0x188e326834a8c3f 0xd2a317c6510695)) (q (w 0x19541a5464b8ca6 0xf3e32f83ce8697 0x113a326c675089d 0x1a4c2bd444f8ce6) (w 0x194e34a857a8ca3 0x17722bdc68d0af5 0x1a3c30f45dd8d1e 0x15ee347857a8c3f))))))) (q (q (q (q (q (q (w 0x198a307c6910c1d 0x1a4433c46558d22 0x175e34885d68cbf 0x188a30ec6910c39) (w 0x1a2c2f546238d22 0x184634586108bd7 0x18f230bc68b0c2d 0x1a2c322463d8d16)) (q (w 0x198e34286828c8b 0x196a31fc6850c7d 0x1a14007465b8d0a 0x73e34281ce801f) (w 0x17b2317c6850c5d 0x19c42fc45ed8ce2 0x190633886408bf3 0x1972323c6710c8d))) (q (q (w 0x19c4333465d8ce2 0x19be338866e8ccf 0x192a2efc6710bbd 0x18e431b464b8ce2) (w 0x181e31c86068c6f 0x17ba30dc6390c35 0x18e42fd45ef8c72 0x18b631c862c8bf7)) (q (w 0x8a31cc7810045 0xc0c011435186a2 0xbfe17f80228607 0x8a338c6eb0045) (w 0xbd401146738efe 0xc06180802285eb 0x8a182c3050045 0xd5c011434f869e)))) (q (q (q (w 0x19d638f802286af 0x8a33cc7750045 0x1e2401146838ed2 0x1a2e3c680228d0b) (w 0x8a346c7850045 0x1d44011468f8eda 0x1a4e3bc80228d23 0x8a34ac7710045)) (q (w 0x1a9401146eb8e72 0x8e36380228d4b 0xd6a010c02106b5 0x5c1ad46c78dde) (w 0x7600e835a802f 0x18e21adc70b0d8d 0x4ec22946398e16 0x19c6095867088a7))) (q (q (w 0xbd2339c7090ce5 0x4ec18242f58dda 0x1936099864c860b 0x19d2227c133089d) (w 0x1bfc33c46758dbe 0x1a0e37986828cf3 0x1a2a342c7130d09 0x1c3c346468b8e2e)) (q (w 0x1a3e37b868e8d1b 0x1a4a348c6e70d21 0x1bec34a46938e06 0x1b1e37186ea8d2b) (w 0x8a34dc69b0d49 0x22fc14940238d7a 0x51c41982668d4b 0x94c12888788dd7))))) (q (q (q (q (w 0x9b413481450ddf 0x233c01b81688e3f 0x2454133473984f2 0x1da62b684908ea3) (w 0x914162476d8312 0x16a42d085430b02 0xb1a3b8c49d099e 0x9e4235825d09a6)) (q (w 0x12740ae894904fa 0x1de60fd85a48eeb 0xb1c13b477f89c2 0x1e062af8585119e) (w 0x1e160ae825f04f1 0x19d23c4c8410c4d 0x257a3c6c0c50196 0x176245fc2390976))) (q (q (w 0xfa41f683cd0646 0x25ce0ad827892e3 0x61c181497584b6 0x1dfc2d04847908e) (w 0x25de183845c8eff 0x25e627f81890919 0x21624bdc30707b9 0x9d24bec9370a92)) (q (w 0x75412e803d807a 0x25fe1db833c83ab 0x21e60b7817510f1 0x68a4c0c57d0b85) (w 0x75413b498382d6 0x5cc23e41d584ba 0x21124c2c44d09ce 0xecc1a548458846)))) (q (q (q (w 0x12f429049878756 0x262e0b989249313 0x263625484ab0a45 0x263e097812d0345) (w 0x2646325867b0999 0x110a4c9c2570515 0x11642a849958846 0x265e2a7828a88b3)) (q (w 0x28a4ccc5810b49 0x10244ca499b8122 0x26761bb8086932b 0x11ea4cfc17308fd) (w 0xa224d0c44d09ce 0x5c414649a38a92 0x5c00e868a934b 0x12e429049a78fbe))) (q (q (w 0x12a425585209353 0x26b605b88809357 0x12a4257858d0fb1 0x26c62b88936935f) (w 0x11224d9c4af0b15 0x9542a849b58a3e 0x26e62ba858e936f 0x26ee10182050b69)) (q (w 0x26f610182050b71 0x26fe30f86770995 0x270625481e706c6 0x79c4dfc4a9137d) (w 0x271609e81a49387 0x80c10089a31375 0x195e30f86569347 0x79c26549c7877e)))))) (q (q (q (q (q (w 0xc3c2f186428997 0x24ea4e4c2f7005e 0xb944c0493b85c2 0x2736256845e9397) (w 0x4dc259821910f5 0x15e427c85b4939f 0x274e2a6847e93a3 0x27561018201051d)) (q (w 0x6924d9c4a91365 0x162a4ebc12f025a 0x2766262835f1196 0x24924edc04d08fd) (w 0x117a4eec2050402 0xe3423d49df889a 0x276a4f1c38713c3 0xbc23049db8096))) (q (q (w 0xc3e1af830e93cb 0x193a4f3c44d08b9 0xd0c1df49e9874e 0xda42314343868e) (w 0xe3c33e49eb86ca 0x16ca265c4a90996 0x16da4f6c4af0956 0x27c616689ef8af2)) (q (w 0x276a4f9c36908b9 0x12e42d049f5889a 0x111c1c285b293ef 0x12a44e649f98852) (w 0x27ee263858c939b 0x16324fec2cd05dd 0xfc17f49ff9196 0x131c44989fa9403)))) (q (q (q (w 0x281601681a49407 0x5c010801d0cf1 0x28260f38590940f 0x170c2e484ff0ba1) (w 0x283627f85c89417 0x13e2500c1351401 0x91c29f4a0f8d02 0x12a4256845c9423)) (q (w 0x15e62bc85b49427 0x285616184d71025 0x28a508c4e51421 0x231250bc0910786) (w 0x172c40348c589ca 0x28660b5829c900f 0x286e325867b0991 0xf7250ec68909f1))) (q (q (w 0x13fc246497792ee 0x88c1158624943f 0x140c0c6848c9443 0x28562e58a149447) (w 0x8400b801d0d1d 0x13142c84a258f52 0x28a631982d8944f 0x1722515c2cb05dd)) (q (w 0x27c44154a2d8ab6 0x21c6438828a945f 0x162a518c44d08c1 0xe2423f4a3386c6) (w 0x28d60b9844d1316 0x1fa251bc5810b45 0x135c2d14a3985a2 0x110a51dc1e110f6))))) (q (q (q (q (w 0x10442214a3d880a 0x290600b8318947f 0x290e21484230c95 0x111a522c54910ad) (w 0xfc42184a47874e 0x1f7c01089a69493 0x292e1ce85c8934f 0x1122526c393078d)) (q (w 0x4d413a4a4f876a 0x157c13c4a518272 0x8400e868c94a7 0x15cc2c54a558fae) (w 0x21c6168887094af 0x9da229c4b508a5 0x5cc0d1403d807a 0x135420d87fa94b3))) (q (q (w 0x90404780a294b7 0x141c17385c094bb 0x2986046809e94bf 0x9ea531c8510d95) (w 0x22943c743db87b6 0x27764ee82f0914b 0x11724f0c31f13c1 0x5f2532c309098a)) (q (w 0xe1c19b4a678c2e 0x278e4f1844694d3 0xa22535c6410cf5 0xa32536c2cf02ee) (w 0xe0423d4a6f82f2 0x278e4f18a71870a 0x29ce17b82fd08b9 0x1d9a53ac67f09f5)))) (q (q (q (w 0x29de17c82f7066e 0x29e605280350145 0x25e253dc22f05e5 0x151c2c749798936) (w 0x29fe28885c094fb 0x236a540c4bb0a45 0x107c1f34a838ad6 0x2a1e26785a0950b)) (q (w 0x27fa4a8c56d12a1 0xc7c23d49ff8976 0x119c0b4431f89d2 0x25242364467807e) (w 0x2a2e46781689513 0xf72546c4db0b4d 0x24ac3f34a8f87a2 0x344149816b1523))) (q (q (w 0x1fa4549c7ed0592 0x13944804a958642 0x134c0b1846a952f 0x2a6e228846a9533) (w 0x64c047820f013d 0x2a7e50083dc953b 0xa4a550c3a50a7d 0xe2c1c84aa382d6)) (q (w 0x2a96276831d0717 0xbca553c4210885 0x4c41444aa99412 0x11442b34aab825e) (w 0x2abe168878a955b 0x1542459c8b30b69 0x2ac617e82fb049e 0x462559c5070b89)))))))) (q (q (q (q (q (q (q (w 0x232255ac5c5043a 0x1d9c55bc2f705f2 0x7940e786509573 0xbcc16782d10596) (w 0x1ba409182ef04ce 0x2aee12783490ef6 0x16842e58aaf05dd 0x133c22e8772955f)) (q (w 0x2af617e82f70972 0x2aba55fc1230d89 0x1e0c55f8aaf957a 0x1e1c1fe84011572) (w 0x2b0e53987729583 0x2b063a78ac10edd 0xb3c03fc09b00fd 0x26e455482ef05e6))) (q (q (w 0x1b1420884490212 0x1ba4560876f157e 0x1d3c1a080050ef6 0x1fc179409b81e6) (w 0x48c22481091552 0x143bd86e90822 0x15a4506407f8682 0x1e0c27d84830eee)) (q (w 0x1e2c17e834505f2 0x3cc03f86c48213 0x1e0a03fc2cb059e 0x17141a0c5cb1572) (w 0xbec17c89088907 0x30403e81069213 0x15ec32885f5039e 0xfac14185511576)))) (q (q (q (w 0x1dec37482fb05f2 0xd2417e800d000a 0xb2c16882cf01e6 0x8bc45d810880fb) (w 0x3ce3bd86e90472 0x41e55c8aaf0f05 0x1f603f807d0d89 0x1df4010841b020d)) (q (w 0x4262e58782820f 0xacc20d83410b49 0x41c17a80fd002e 0x1a8c09481190122) (w 0x15f4164877d00fa 0x1e1c48482d10f16 0x2a14362812300fe 0x9f203ec2fb05f2))) (q (q (w 0x16fa03fc2a502ba 0x2192083c56909fe 0xbba1a0c2fb05f2 0x1d3c04d8abf00fa) (w 0x2824100885e80fb 0x9a42ba81230876 0x21d42a882ef05da 0x1dec37482fb049e)) (q (w 0x26e17e800d000a 0x29cc38e807f0ee5 0x169c3c184b9046a 0x1daa1a4c57d100e) (w 0xfaa03ec76f00fa 0xce22bdc2fb05f2 0x5c17a45bf80c6 0xbe419c46518042))))) (q (q (q (q (w 0xbdc44c485f85ee 0x1ac42f48bb85fa 0xbf417c899e9413 0x29ce21a85c4941b) (w 0x15bc2a84a858a0a 0x4a403d80f0955f 0x2b061a0878a957f 0x1a8a562c5030a79)) (q (w 0x1dc563c767118e 0x2b2409286a29593 0x18a411d4ac980ee 0x1ddc506871c9597) (w 0x2b3e11982f0959b 0xf9a568c4e508f5 0xcda569c2fb05f2 0x109c51c4ad5874a))) (q (q (w 0x2b5e05b82689473 0x2940f782b71011 0x4a404680a10232 0xe941dc80630d46) (w 0x1bb417c8a770672 0x107c3b382f70efa 0xbe41a0878b07ce 0x1f43b580df05f6)) (q (w 0x8e408f82f080fb 0x1f603e876e9013 0x2b3624b849d1599 0xbca328c01d0ca1) (w 0x133c51b4ad9823e 0x19463be8650946f 0xbb256dc45108d9 0xe5c2e24add85a2)))) (q (q (q (w 0xb441454adf872a 0xeec2934ae1849e 0x7ec2714ae38472 0x2b9e11a852695cb) (w 0x1b12574c2c9022d 0x2aec3624aeb8822 0x2bb6566874e9577 0x14fa577c12305e5)) (q (w 0x14141d2843d1162 0x12e43c58a770b96 0x1dcc22e886507ce 0xbdc17d82f915da) (w 0x14e2458c76f05fa 0x1e2c1d285cb0a0a 0xbe455e8865066e 0x22c43b782f705f6))) (q (q (w 0xbba458c7670f06 0x2bb61648abd8246 0x1dbc3b58ab91161 0x194620d84190ca2) (w 0x1daa04dc2c90135 0x22c617d82f907ce 0x26e3a7809b0edd 0x45c08e8129158d)) (q (w 0x1dac2bd80d10136 0x1dbc03e88b1083e 0x2ae63288787080a 0x15bc167828701e5) (w 0x163c57682ef05e6 0x4a435186c51372 0x1dbc432857b023a 0x3ce3a782fb05f2)))))) (q (q (q (q (q (w 0x1a8c1528a090e39 0x146028808d01e2 0x20438e8a090d45 0x5840788041054a) (w 0x179402882f51592 0x45417382df03c2 0x3cc3c580d1022e 0x1d9c3b588650af6)) (q (w 0x22c420f83d507b2 0xbe455c8737019a 0x1f417d877d0dda 0x19443c384050ede) (w 0x1d403c82f487ab 0x1b1656f853e8ca3 0x5740de87850ca1 0x64c2464651854a))) (q (q (w 0x15a427f808f00a2 0x3443c5841f022a 0x1dac2bd886507ce 0x2834094877708a2) (w 0x33403e82fb0e3a 0x1a8c55b8783159a 0xbdc3a783370772 0x1463b7876705f2)) (q (w 0x1a8c02882490ca1 0x1e0c56683370772 0xbe40668767156e 0x1463b7874f05ee) (w 0x29dc167843d05dd 0x18342c785750bba 0x1dec374819902a2 0x131c2308265000a)))) (q (q (q (w 0x1dcc17b82fd08ba 0x1dbc3a788b100a2 0x34457482f0800b 0x10f4079857b0342) (w 0x1d9c53b876b10be 0x22c420f80050e3a 0xbf43b7846100fa 0x2bac028877305ee)) (q (w 0x45a002c7870ede 0x34420f81290136 0xee42bd83e70d46 0xbe453b87670ed6) (w 0x1439b807d05f6 0x2ac2002c76f0f0e 0x142c4874f1576 0xef429240518ede))) (q (q (w 0x201c1a484b90f06 0x139410e887b0b4e 0x1df437680cd0906 0xf54002857d0ede) (w 0x46c08b81290d46 0x136c561407d80fa 0x21ec0f085a70972 0x107c03e82e705be)) (q (w 0x1df437682f907ce 0x14439b83d505f6 0x2b0448480050afa 0xa72002c76b0ede) (w 0xb24176405185ca 0x1d9c55b876e80fb 0x133c2e585a08137 0x82427d40f38afa))))) (q (q (q (q (w 0x198c23f847b0237 0xfac06b8601156e 0x2c17d834505f2 0x1413f82fd001a) (w 0xbe43b7876b10ca 0x13fc487415185f6 0x15b420f84270f16 0xbde3bb83e7000a)) (q (w 0xbda1a2c1890531 0xbe43b7876b02a2 0x26c3c1876705f6 0x26e451082f28137) (w 0x35c21c843d0bc2 0x1dbc3b5857b07ce 0x26c151871d14ee 0x1dec37482fb05f2))) (q (q (w 0x1413f800d0016 0x260455b81088017 0x107c3c5856b05ca 0xbec17c83e710ca) (w 0x1dbc3b58767000a 0x9e2005c00b0f0e 0x236a006c15d0186 0x23b204dc56b09ca)) (q (w 0x15ac02841098ad6 0x54614f827680a3 0xbde14f815d1129 0x5ac272888500a1) (w 0xa3217dc47f08f6 0x97413a43498fee 0x8fc0dd43d582ba 0x15b414a4483830a)))) (q (q (q (w 0x15ee2b4848a8a4b 0x19461b483f10695 0x124a331c56d113d 0x20aa351c4ff0ad2) (w 0x59a16bc2d505ae 0x11a40f9874f807e 0x5ea3bdc46b0eef 0x1e1623d847f0412)) (q (w 0x28a42fc4510ed9 0x1792442c1f103fa 0x78244fc3d3018e 0xb8416d887b151a) (w 0xade15b80fc9163 0x782484c8411505 0x16942d081fb0562 0x1f5c00b8a54921f))) (q (q (w 0xb42f186509413 0x99c2c782690b1a 0x283607082928ca3 0xd601c80350365) (w 0x452377c6ef04d1 0x137423742b7856e 0x217e24c885e89bb 0x184406a89a502a5)) (q (w 0x295631286210bbe 0x16421fcc3f90ca5 0xe8c288465383d2 0x194c1334a77843a) (w 0xa3402783ea8ca7 0xe041954a8381aa 0xb44213884a951b 0x2ac611a898e9097))))))) (q (q (q (q (q (q (w 0xc8423f4ab78e1a 0x2aee09480f09573 0x2b06383812b1139 0x8d434c807b0db9) (w 0xc6c1f64ac38472 0x4cc0978ab8958f 0xf7420288549573 0x33c4b94ac9819a)) (q (w 0x28fe0918a3e92e7 0x1bd2448c891061d 0x2b3637887011572 0x2ba614f80c912e9) (w 0x2bae07180dd0ce1 0x2bc637a8ab90de1 0x2baa566c56d1599 0x2bae14f825b12e6))) (q (q (w 0x2b0614f8acd1582 0x19c606180c90ce1 0x2bac14c81871582 0x2b0614f825b159a) (w 0x2bae0c082e10525 0xfa249fc93f07b9 0x24b2579c5c9083e 0x1914340492d831a)) (q (w 0x3c408e82ee95eb 0x18c14d82c9019a 0x1b74096812f034a 0x38456682a11582) (w 0x2b3640783e89583 0xa3257bc56504f1 0x215a57cc131025e 0x2aaa57dc12f0262)))) (q (q (q (w 0x58c4684afd8592 0x2b0416886e495ff 0x2c0656086e51556 0x2c0e27f856911b5) (w 0x8cc34485ef00dd 0xc9c0d2898f09f6 0x2ae655c847d08fe 0x2ac43868b030e02)) (q (w 0x215c16487150dea 0x4bc15286dd1556 0x4b400480030262 0x2b0437281c70266) (w 0xc0978ab8960b 0x71c099812d0012 0x1c0457e8b028007 0x2b04372871515e2))) (q (q (w 0x71e55b80099602 0x1aec09189b505e5 0x117c25c85a1080a 0x243868133025a) (w 0x2c0438a857d0df2 0x60c3388abe936b 0x2b0c11c81b30d32 0x1aec09182f30442)) (q (w 0x1be4383812b10f6 0x344004870d160a 0x574098812f051a 0x71c36e89b50dfa) (w 0x1fa004cac10dca 0x71c36e8009019a 0x2afa004c9b50dfa 0x1b7457c80d1019a))))) (q (q (q (q (w 0x1b9443186991562 0x242e5870d1582 0x2ac436e82a50df2 0x2600485cb0e1a) (w 0x260048b010e29 0x1712095c367066d 0x19c627281c7883e 0x1bf62b884270b65)) (q (w 0x1aec383c3b9110d 0x1a640928abf0d32 0xa3406882a5157e 0x2b0437280090e22) (w 0x172234cc131025e 0x4c420f83e1155e 0x13242c646bb8266 0xf9c230867b0a8e))) (q (q (w 0xccc19a84070c96 0x111c22183a7075e 0x1c0417584ff0d76 0xc4eb898f0e1a) (w 0x33434c86dd1562 0x1ba40e08133025a 0x1c54098828d0e0a 0x1c4455582c915f6)) (q (w 0x2b04372812f0012 0xa9455f40098de2 0x1c045588002825f 0x2bec38a80090ad2) (w 0x1bc2001cac10dca 0x33400186dd0d32 0x13ea001c6f50df2 0xe741964009900a)))) (q (q (q (w 0x7063b68133891a 0xf7219ac6370695 0x4b413346998aba 0xe09880030dc2) (w 0xf4c096c0f70169 0x1aee11e891a8263 0x219236ec361082d 0x1b864fc83810a8e)) (q (w 0xcf2372c56d1259 0xd9c19e46e980c6 0x1bd605b826a8de3 0x1932227c2fd089d) (w 0x172c58142fd85fa 0x1be614f89748c9b 0x120a380c56912f1 0xa9400644838936))) (q (q (w 0x1c162be8780801b 0x2642386c51f1381 0x79450147118952 0x1e062168aa48e2b) (w 0x124a443c5691415 0x32247c48f0aaa 0xd844ec400d84be 0x1e061d487808927)) (q (w 0x223a44cc44d1131 0x91c2a1492d828e 0x5cc146497589ae 0x263e0b9896292f3) (w 0x11ea4c8c56b1395 0x262c39249b58642 0x26d24e0c7570f66 0xf244bd49cb889a)))))) (q (q (q (q (q (w 0x281a4ebc3e7066e 0x15ac2b349d98f86 0xb0c2d44a038afa 0x11c0bd4a0789ae) (w 0x1d8c4b587e49417 0x19ac2174aa58e96 0xc841f5466b8c46 0xc2425e845c9557)) (q (w 0x95c1464aaf8a96 0x82427e4ab181a6 0x2ae61c1833a956f 0x24ca560c1e502a9) (w 0x1122545c0cd1516 0x48620883b90242 0x3c2561c50d0b91 0x37434a4af181be))) (q (q (w 0x12ec449893695f3 0x37c06d869495f7 0x1254259891e95fb 0xee43cd491f8ad2) (w 0x8242934b01877a 0x79c3884b038402 0xf3a582c5210a4e 0x96c0a843cf87ee)) (q (w 0xa2402580d882a3 0x10ac2d943f78516 0x1fd42da4b078aee 0x1926324832a9613) (w 0xc215842d1055 0x15862b083dc9617 0x2c3622383610885 0x24a2470c00311c1)))) (q (q (q (w 0xc38f49298006 0x21e600188788e3f 0x3a2e9c0030ba5 0xc2eb400f8006) (w 0x178e00185e28baf 0x177a2ecc0030bb1 0xc31245df8006 0xe3e001838e8c4b)) (q (w 0x1772310c0030c41 0xc30e45dd8006 0x73e00181ce8c3b 0x28ba4b8c00312e1) (w 0xc4154a2f8006 0x28860018a209057 0x132a4e4c0031391 0xc16b44cb8006))) (q (q (w 0x1bbe00186ee85af 0x2952328c0030ca1 0xe942a140038006 0xe9c41545438442) (w 0x177c30c817c94ab 0x2c463178664961f 0x177c3124b138dba 0x177c30c817a962b)) (q (w 0x1a0258bc0ab13b6 0xc8c27c8b198bb2 0x2c6e3f388650712 0x271c58ec22f1055) (w 0x2c863f88298963f 0x11440c484990919 0x1e741dc86b69647 0x7dc0f5853c964b))))) (q (q (q (q (w 0x179e2e985e6964f 0x2ca60a985df0c25 0x2cae310861702f5 0x1a52596c3b70a4d) (w 0x1edc0108017003a 0x2cc62f1834a965f 0xbbc17982cb1441 0xe9c18e83369667)) (q (w 0xa342a6847c966b 0x15cc262882a966f 0x2ce62c785910aea 0x230a59dc55f0b41) (w 0xa844ac48c3826e 0x2ce0598920967b 0x105630f86610829 0x99c134802d1651))) (q (q (w 0x2ca618e83e69243 0x175c40b4b3f885a 0x7440ec82c4902f 0x28a60e78a289683) (w 0x23025a1c14d04cd 0x10843274b45853e 0x81427c4b47884a 0x1e240c088a09693)) (q (w 0xa844ab48a18526 0x15b41a24b4b8192 0x2d3614f8972868b 0x1fca067c0cf07b9) (w 0x62424a4b4f8ae2 0x2c8e2b68b2296a3 0xcb25a9c4270fd1 0x1bd40784b5580aa)))) (q (q (q (w 0xa2c43a80d1033a 0x123237ac063049e 0x17c2454b57892e 0x2d6625a84b3091a) (w 0x12cc0c889270929 0x19141954b5b896a 0x5cc14446458c9e 0x38c31c4b5d849e)) (q (w 0x5cc0d34b5f81ba 0x248e09e892296c3 0x22b25b1c4c31055 0x1fb43cc4b6582e6) (w 0x2da6190833696cf 0x19225b5c5690b81 0x175414e46498bc6 0x2db62b684950bab))) (q (q (w 0x2dbe235874f08d1 0x11ba5b8c3cd0aa1 0x34c1f44b73862e 0x30c064863896eb) (w 0x16c02b888896ef 0x30c07e405b8032 0x12dc20f88ec81fb 0xa8449948ed8966)) (q (w 0xa845454b7984b6 0x48c36a4a8b84b6 0x1f7c2b485c896f7 0x12cc25b82c905a2) (w 0x12cc2b68b5096fb 0x2d0c5954b51896a 0x2e061518a0c96ff 0x20aa5c1c13d04cd))))))))) (q (q (q (q (q (q (q (q (w 0x2dec1794b85859e 0xa3a5c4c221170f 0x82c4154b8b87ca 0x2e3e1728b80971b) (w 0x21e25c8c7eb0fcd 0x99a5c9c25104a6 0x274c42b4b95828a 0x175c40d49d382e6)) (q (w 0x2e5e0a281a89037 0x1ba548c3211521 0x35449e45e78bce 0x28fc36a493d8652) (w 0x2e6e17285c09733 0x18825cec1731521 0x2e243db4b9f8c22 0x2e862a783e69713))) (q (q (w 0xb444e98b8b11a9 0xe3c3444b8b82e6 0xf7e1ef85509747 0x29625d2c5710b19) (w 0x101c4944a59846a 0x2ea609e826c974f 0x26d25d5c3211341 0x23d25d6c7e70a96)) (q (w 0x153c3f348f5876e 0x5241868460975f 0x28361648a0c9763 0x2ece25f84bd1055) (w 0x2a525dac23505d9 0x9441334a95884e 0x2ee612a8288976f 0x2eee21484f10b65)))) (q (q (q (w 0xf9a5dec9f50bbd 0x2efe19083cb0856 0x6a233bc5dd0ced 0xf025e0c1430456) (w 0xca44b046578cae 0xd94224432982ea 0x11224b0c3af067a 0x27ce1d7830913e6)) (q (w 0x15e25e1c5d70c51 0x66c4ef4579859a 0x5c42ec4bc5924a 0xfc42c54bc78c42) (w 0x15d42c64bc98ae6 0x1f3418d8b509797 0x2f3e02e832c979b 0xd540c48b510526))) (q (q (w 0x12cc25b8b9a96a3 0xcda5cdc7df0ad6 0xd7c4154bd18612 0x2f5616882ee97a7) (w 0x109c3ef856b11d9 0x2f5e114882a91db 0xecc224840f0da9 0x2f6e30e861497b3)) (q (w 0x13042c583610a41 0x29a61c18a688b17 0x2f6c0be4bdd860e 0xb4c166862497b7) (w 0x2ddc097819497bf 0x4642b6805b1216 0x77c0ed829b0526 0x384150835906aa))))) (q (q (q (q (w 0x35401485d880b7 0xa3c55881a3034e 0x19fc27c8b490412 0x1df4253864f0c46) (w 0x3c403a80988537 0xa941aa81db025e 0xd6444d811701fa 0x2660ed81df05d2)) (q (w 0x105207ec56d0539 0x2d345af42e9820a 0x248c3e1489b84b6 0xc844b181a50672) (w 0x2d5424a87cd02e6 0x12c41aa84b30f32 0x99a485c063096a 0x4a402d492383ca))) (q (q (w 0x22dc17886b30592 0x2b743af8b7b0f6e 0x10dc3db87df046a 0x1f7c213835906aa) (w 0x1ce407848b78f6e 0x2d6c24b8b770e73 0xc6c3e6856d0916 0xb243f588650fce)) (q (w 0x12d425980e100b6 0x109c1ac8355086e 0x96c15087b70fbe 0x111c1dc86b2969b) (w 0x1e645a6811d0252 0x1f5c3db87df084e 0x2c325a6c72d116e 0x21941c4829b16f6)))) (q (q (q (w 0xb443f585b9108a 0x109c5a6875f1716 0x1cb445b87b70fbe 0x1fac3f38798916f) (w 0xd143e6805b0592 0x22dc44d82a504b6 0xd641aa8437084e 0x1e6202dc7b70fbe)) (q (w 0x111c359889b8772 0x109c02d811d0252 0x1aca02dc7b70fbe 0xe2458682f1163a) (w 0x824432811d0252 0x1fac2dc88450132 0x21c416880d111aa 0x129c4f8805b0ebe))) (q (q (w 0xd641aa84370efa 0x22dc3db87df084e 0x8d45c387b680b7 0x1eda1acc72d0133) (w 0x1f9c47048b796f6 0x8ac41585770796 0x111c58683a705e6 0x1df425382d3116e)) (q (w 0x1e643db842713e2 0x2c763ef872d06b2 0x23bc0a3833108c1 0x125424b816b0f86) (w 0xc6c3e6856d0916 0x16dc43287e70a8a 0x109c25a84b30fd6 0x1f7c3cc8b1d0f6e)))))) (q (q (q (q (q (w 0x1f5c396805b0e8e 0xaf4359433186b2 0xcf2477c11d0252 0xa6c58d83af0616) (w 0xd6443283890f32 0x1fac2dc88450dea 0x228c16880d302da 0x1d7c1538b8b10e2)) (q (w 0x1df439688ef0662 0x1d1c3db87df084e 0x151423e429b80b6 0x1bd6273891d0663) (w 0x2d440b58a910f99 0x2f32477c2a31702 0xb243f588650fce 0x1edc213879911de))) (q (q (w 0x175c0a5826691df 0x11e40be86150c3a 0x1fac2dc88650412 0x228c16880d301aa) (w 0x1df4253824f10e2 0x52e3db842713e2 0x6640a588ef0ebd 0x16c3a387df0536)) (q (w 0xc0b98ab080b7 0x34c4b8414b8f9a 0x1f7e57787b68537 0x2e843fb8323102d) (w 0x1bac133830d04a6 0x23b413f877d028e 0x2e5440b48ef8f6e 0x2a440ba854f079a)))) (q (q (q (w 0x9fc3be87e70fda 0xcb258ec7b711da 0x125c5a6c48b16b2 0x23bc3e18b1d0f9a) (w 0x1cb41ac87d70f32 0x15ac4b58747096a 0xd6602d83550966 0x218c3598ad7157d)) (q (w 0x159c1e988468f87 0x1c2c25b8ae916be 0xa8c02d856b096a 0x1f0a423c35904b6) (w 0xa8c070880d049a 0x1f5c423874706b2 0x1edc2d58b9b0b96 0x5ac5c747c380b6))) (q (q (w 0x1c043e687991522 0x12d41ac87c30ba2 0x16c2d58b9b11da 0x48c22443598f6e) (w 0x16841d284050daa 0x1f5c380c5cb0a7e 0x12c425984b70132 0x2663db805b1712)) (q (w 0x5ac1438ac7123d 0x12d40ef870b03ae 0x211e5cc87b68f87 0x164401481e91629) (w 0xbac21d8b610346 0xb2c3db877d094e 0x2df43e68173059e 0xd8c2c848ed883e))))) (q (q (q (q (w 0x23be325840d0892 0x24f455888ed1666 0x10845be87cd02e6 0x129c423841f084a) (w 0x1edc1ac875f0efa 0x23b629a80a4908f 0x1234485832d00b2 0x1c2c25981d7123e)) (q (w 0x2e2425a835503be 0x16c2b483590ebe 0x2d6402b88ec80b3 0x15a402c819300a6) (w 0xd6402d8b8903b6 0x2a443cc40538e5a 0x47402987cd02e6 0xbb411986b305de))) (q (q (w 0x1cb41ac875f108e 0x67c01985de80a7 0x2a0c06980bf0336 0xd9c1b585f90512) (w 0x288441585490fea 0x26e453e858f0b22 0x129c21284210876 0x8ac04c87db0efa)) (q (w 0xbbc09182ed0446 0xce3db83590ebe 0x15a424a82550c05 0xc8418e87cd1056) (w 0x103420389d70636 0xe942208799080a 0x88c01980530a7e 0x12cc42382ed0456)))) (q (q (q (w 0x1df425a84b1094e 0xd643af805b1712 0x1cb404c87db019a 0x1b52019c7470f6e) (w 0x110c1d5882b0812 0x2f643be84a7088e 0x108441540538f6e 0xb2c029842500af)) (q (w 0xbcc17782030462 0x1d7c5ec877d094e 0x1f5c45b87b706b2 0x12cc25b870080a7) (w 0x1663db8b890962 0x6f40d9849b032d 0x37c31c815b0133 0x76c03d812f01b6))) (q (q (w 0x111a05fc2a51712 0x293a0ebc7b71136 0xb2c41541db881a 0xbcc1778203045e) (w 0xd643af877d094e 0x75c212842103b6 0x33445b80bf0d66 0x14c01980590fb6)) (q (w 0x1d1c1ac805b0f6e 0xc14d87988067 0x4fc16582cf0c42 0x99c1768145028e) (w 0x1d7c127877d094e 0x71a02cc03306b2 0x3542ec40bf8592 0x75e5588349038f))))))) (q (q (q (q (q (q (w 0x21d40efc2cb0c41 0x4fc111819b03ae 0x129c1338059028a 0xd643af824f0efa) (w 0x52a02cc72d0066 0x129c16582cf16fa 0x66c43a414b8efa 0x51c09f814b05da)) (q (w 0x107c1278267028a 0xd643af872d00b2 0x2d9c3e640598066 0x1d7c02d82870f86) (w 0x1f7c05e414b86b2 0x18842e982310bea 0x2ac41a481d701aa 0x129c16582cf0296))) (q (q (w 0x9a4133802d0efa 0xcc1ac875f049e 0x174c2fa80bc8297 0x48c06a80d303af) (w 0x1df40a582ef0516 0x1edc1348267005a 0xcc1ac875f049e 0x126c2b48b4c8297)) (q (w 0xa6e25a83550966 0x18a40f281250475 0xa1c2eb82ed05de 0x2a440bc87ed01a6) (w 0x1e6414d87cd14da 0x99c016814b0fae 0x93c02d877d04d2 0x66401983590ebe)))) (q (q (q (w 0x24f20a5c7b700b2 0x2ce40a9429b82f2 0x20ac310840d0c22 0xd263db877d094e) (w 0x794329843b05e5 0x17142e587db0692 0x12cc16482cb059e 0xd263db841f049e)) (q (w 0x3540698bc30475 0xa2c10081e5024a 0xd2417682ef10ea 0x99c01680530a2e) (w 0x93c02d877d04d2 0x66401983590ebe 0x52c210842500b2 0x82c23e40338f6e))) (q (q (w 0x93450c4053840e 0xce01987a880b3 0x21d402dc19b04cd 0x18020a5c24f05da) (w 0x2b3a1a4c3f7001e 0x50c3124355824a 0x13c0d343598c96 0x149a1b5c32b0092)) (q (w 0x178a1fbc38d0706 0xfd42a844a781aa 0xf9c1c489348963 0xb9432644b3885a) (w 0x12de02781a4896b 0x169c301c56f0b65 0x18e629087d48c53 0x2a1c359c57d0db5))))) (q (q (q (q (w 0x69456081a68dab 0x1c2e0a3826c8e03 0x9b212cc5df04b1 0x25ac3a9472d829a) (w 0x1d7e4b587568e8f 0x1d823bec2351319 0x9c502479992d6 0x9c01681a88f53)) (q (w 0x1f0e15087628f6f 0x6a23e6c13f04d9 0x4fc3f747d783ce 0x1823edc147049e) (w 0x11442bd4061811a 0x13323efc49709fe 0x83431044cd86d2 0x83612a8283050a))) (q (q (w 0x1d043a580f30e91 0x172c3dc42838e9a 0x211e1288a208fdf 0x226e2678ba912d9) (w 0x69225bc049096d 0x12dc1f5804b008a 0x22de12985e2896f 0x2d5a476c0d307d5)) (q (w 0x242e2b4845109fe 0x24f619180650671 0x1a12502c0e30d29 0x156c2344a1981c6) (w 0x2b0624b8468949f 0x264a563c451099e 0xac0d2499381a6 0x2b3e55885e30062)))) (q (q (q (w 0x2b0258ec10505dd 0xcc0f04ac188a2 0x1a9601986a483c3 0x20ea44ec0331139) (w 0xcc420483b8066 0x21ee019887a9083 0x259a4b7c03312dd 0xcc3c449678066)) (q (w 0x5e01980168f13 0x8200ec0330039 0xcc51d40218066 0x29060198a409477) (w 0x243a458c0331161 0xcc484490f8066 0x230e01988c29213 0x13f2019c0331141))) (q (q (w 0x22862908529040a 0x28120aac1e902a9 0x2ac40b4a0581ba 0x242c3814b398016) (w 0x4dc37f87170e1e 0x13f41128528969b 0x36c34242258a42 0x26de2ba89b696a3)) (q (w 0x1ef2551caa30349 0x1b1a3afc73f0ebe 0x25ac36d4b57802e 0xa8413b4b598d86) (w 0x68a5adc75704b6 0xb3c3124b5f850e 0x15ee27f857a96cf 0x1a4216bc2d70cd5)))))) (q (q (q (q (q (w 0x24ea5bbc0170042 0x84342493b8a06 0x8400e869296f7 0x93c5414b7d802e) (w 0x57424e8a88970f 0x8400e8b569513 0x564269847096af 0x11419d4b89893a)) (q (w 0xce1728032971f 0x157c2e14b9581c2 0x15ac07082e5101a 0x5c01086749733) (w 0x2e8652f896e9737 0x21ec559c2e71565 0x2e842ac82771753 0x7825d0c57d142a))) (q (q (w 0xadc08c4bc385ce 0x1e1204ac0df012a 0x1241f542b793b6 0x2f662a48266979b) (w 0x2dea56dc49915b5 0xbb25bdc017003a 0x2f86133892103ca 0x2e825f1cbd90b1d)) (q (w 0xc8c1f54be58b96 0x2e865d087b897cf 0x2fa609c813504f1 0xb9c4c04ba19742) (w 0x2fb653b811897d7 0x7842b482df0b8a 0xb9c55a4bef92de 0x2fc617385c4956b)))) (q (q (q (w 0x2b0a5f9c96b0e65 0x1712561c56905ce 0x2ad45f74bf589ca 0x2f9e06a8be6956b) (w 0x201a5f7c1290d2d 0x20c25d4c5cb1752 0x9140f0483181c6 0xd4c4444bf7847e)) (q (w 0x54a288ca770a22 0xb6c0f04bf98c1a 0x11343c24bfb85c2 0x2ff642f87d28f0b) (w 0x21ec5fb85070a7d 0x16842d183710582 0x8a26ac57d09aa 0x2ffe00b8021003a))) (q (q (w 0x62453fc43514fd 0x20344058b990abe 0x1ec2600c56b05ca 0x1b9a17bc73f05ee) (w 0x212609c81371092 0x1e4356800d0d35 0x2cba34dc07500f6 0x30162198c03886a)) (q (w 0x1fbc3dc8ba109aa 0x28643b144d58df6 0x1ee43f78a869433 0xb3c43a4ba18afa) (w 0x2e6a603c4fd156e 0x745bb4b9b803a 0xb3c11482f096ef 0xd142b1876c9813))))) (q (q (q (q (w 0x264c103817c8edb 0x1d45784c0b9562 0x60c03a81b295e3 0x30362b68b3c8307) (w 0xce2607c4ef0b69 0x304619183eb008a 0x2fea609cbfb1701 0x1fca5a2cb4502ae)) (q (w 0x21ec5a24c158a8a 0xbde17b8756968b 0xbb260bc1e904cd 0xbb260cc5b51692) (w 0x13bc2914c1b9376 0x1db624d876c983b 0x2a1c24e84cf149d 0x307e0f48528949f))) (q (q (w 0xcda610c1f703c1 0x4cc248436186c2 0x3096289848c9847 0x309e013802f12fd) (w 0x2342614cb550375 0x140c2464c2b82b2 0x231e09288c68a07 0x11aa616c363066d)) (q (w 0x782617c4cf093a 0x21ec1ea894511a2 0xf560dc81bd041e 0x9e443d855917d5) (w 0x36c34848d184fa 0x23465f488d0928b 0x2fae2da84e50919 0xf560ae884307a9)))) (q (q (q (w 0x9f412e815703c1 0x5dc23e484384ee 0x2d8a619c4eb1863 0x2c0c5874b638982) (w 0x14a41c28522986b 0x30e628785c8986f 0x30bc03c80750609 0x574006849d07aa)) (q (w 0xe745fb8c289877 0xd143b682610fe2 0xb4c60d476d8312 0x30761148c1c9837) (w 0x2d42614c0d5161d 0x13942474b5181be 0x30fe285832c987b 0x1a2a4a2c0df1289))) (q (q (w 0xefa620c0df01b6 0x24040f04c43824a 0x249e4938300988b 0x13225c2c2cb1709) (w 0x74460046778cee 0xa72600c2a30066 0x37414c4c4785c2 0x37407186829893)) (q (w 0x31360a6882a9897 0x2c52627c617168d 0xc6c61e4c5182f2 0x56412181b2987b) (w 0x54a629c07b1826 0xb3c58a4b9f973e 0xcb424a4c558596 0x2d9e1658b6698af)))))))) (q (q (q (q (q (q (q (w 0x15a428682e711b5 0x98428181e098b3 0x15b45fd829d0ac6 0x30060708c0098b7) (w 0x3176219843516ed 0x317e09a8c2f0e1d 0x253a3edc1450fb5 0xe844c04c618772)) (q (w 0x1c7a631c57d0b82 0x7d40514c658f9a 0x319e286848c83eb 0x1242634c2130dc9) (w 0x743414c25984a 0x319a635c021002e 0x230e2b481e11186 0x319e27f8501134d))) (q (q (w 0x14ea636c2df03c1 0x246a637c4d703da 0x15b4590491b8482 0x1be092806e9643) (w 0x7ae5b781eb08d5 0x2f0a5b7c16b1879 0x125c54d4bc385be 0x180e30185a49537)) (q (w 0x1a9261ec41f1321 0x10d450446a597f6 0x2642638c9910866 0x10d46354c73980a) (w 0x1f6c1334c758866 0x31e60268b3898ef 0xb1263dc43316f9 0x63462342b18562)))) (q (q (q (w 0x31f628686e4988f 0xb940708bed0211 0x31fe09f826697db 0x69a623c56d188d) (w 0x87462b4c8180ca 0x2672049c0970126 0x96c5a5403b8076 0x26761518830843b)) (q (w 0x27224a2c0e11289 0x4ec62f4b4b86ca 0x288e2b68a2298bf 0x179a265c1e70995) (w 0x2c40b45e78016 0x192617c8648902f 0x30ea5cac2a31729 0x29444214c3b854a))) (q (q (w 0x29465f4889c9087 0x25217cc2f90c89 0xa8c62940958032 0x2d8e2548b628c8b) (w 0x24a5d9c4a91765 0x1c6054093842e 0x1db624d876c842f 0x252470c9ed11c1)) (q (w 0xb7c51d409586a6 0x15f437f82e71817 0x320e0b58a9098a7 0xa72642c2c916b9) (w 0x2f3a643c5530abe 0x2c8c42f876d073a 0x322602e8032979f 0x322e27684e70c91))))) (q (q (q (q (w 0x193257acaf509f1 0x172c2be8c591816 0x323e07d82be991b 0x9d440981d51841) (w 0x75615082e312ce 0x75213acba309f9 0xedc36b41d584b6 0x10d41738c3885c7)) (q (w 0x96c070873892cf 0x12c40b47398542 0x17125d1c9190902 0x8a41c742118422) (w 0x21ec4214c218462 0x23545b785b89087 0xb445b7c42710ca 0x15542b182969873))) (q (q (w 0x11443bb8a9a9923 0x3ee07d84028eef 0x139414e82c90b71 0x344248848f0ac6) (w 0x15b443283e90636 0xa8c3b64c93884e 0x325e0268816992b 0x109c61c886507d2)) (q (w 0x3841518c909933 0x9fc574884c9923 0x21ec4cc81e0909b 0x1c5c27f894a9333) (w 0x16924a5c1370276 0x9844614c9b8ab6 0x62442085250ac6 0x327e5e088e0993b)))) (q (q (q (w 0x1cb4136814f0ddd 0x2a341f983e68ddf 0x5fa546c6470c96 0x3444b84ca1808e) (w 0x106420d8b9a9947 0x30f661e87e2994b 0x1de62be87790ff5 0x111a49dc18d1275)) (q (w 0x322c5664ca78dc2 0x1de2645c42707da 0x41c420841f147a 0x2e32654c57d0c9a) (w 0x2b341e587eb0712 0x27c458683e907da 0x6340f04b8d884e 0x12e428c86289957))) (q (q (w 0x32be25b8816995b 0x303a658c5cb0f79 0xe1c3244c0f85a6 0x153c12987f707d6) (w 0x32ce0a285de8c93 0x11ba65ac0910231 0x14a265bc4d90626 0x70265cc1e903ca)) (q (w 0x2ffa0e0c1890ada 0x2d5a65dc4190836 0x8c45ef4cbd8866 0x321c462848c997f) (w 0x135c2d3855b0ade 0x239a462c56d18b6 0x175262dc45102be 0xb24272848f0fe2)))))) (q (q (q (q (q (w 0x324c2a387eb0b66 0x1bba2eac56d084e 0x32fc1794c9385a6 0xec41b64cbf85de) (w 0x1821b6c4bd0612 0x944134407380e6 0x1492661c82b1983 0x139416484950ac6)) (q (w 0xfb456687eb0636 0xf9a662c56d07d2 0x16e43f584e51272 0x9b40f282f2998f) (w 0x1fac24d8c389993 0x16ac16884270b9e 0x109c3f58b6e9997 0xa3402783ec96df))) (q (q (w 0x15bc5f5404f81aa 0x20425f5c5530ab6 0x217c591831b09ca 0x1d460a387509023) (w 0xbfa591c2330351 0xc4c1ad801d0042 0xc0c1ee4ccd862e 0x7400b8a410042)) (q (w 0x6242ea4a4186b6 0x283a668c49b199f 0xfb456689710712 0x334e18b82fe941f) (w 0x1faa66ac63b0621 0x283c56683e90416 0x51c09f8002941f 0x1b0c66786cc959b)))) (q (q (q (w 0x141278acc999f 0x82c4894acd84fe 0x23c173821e9227 0x13940844cd7847a) (w 0x10d420d8b5699b3 0x41c52f890f0866 0x15f437185cb0c9a 0xacc1624a5f8ad2)) (q (w 0x8d41148b0e99b7 0x2b8456e88a301aa 0x337e1e583e899bb 0xf2c5078c7907cd) (w 0x5f263cc00b0856 0xbb413389a30336 0x93c00585d70c2a 0x75a670c8a305a2))) (q (q (w 0xb413341d78016 0x2ce46454ce383ae 0x33962a782669917 0x27a25bac3cd16e9) (w 0x27a65868447132a 0x1941f6804b1151 0xf341f448a98646 0x2bbc673c1d71672)) (q (w 0x8d43db84271152 0x2bbe11a8aee99d3 0x80c165840f1055 0x11240f284250842) (w 0x99c43382f305de 0x33ae1db824f0246 0x9a412680e10689 0x15246074ced8546))))) (q (q (q (q (w 0x33b4392826918ca 0x1ef43dc86950086 0x314065800b0f6a 0x8e434e4c0f816e) (w 0xb244044ced846a 0xa8c55f8b810d56 0x1942ef48098312 0x68c0d38bdf028a)) (q (w 0x3dc0f0816b03c6 0x98c05a8c47053a 0xb242b680a907a6 0x23442d806099df) (w 0x237a030c19100e2 0xa742d285a104c2 0x2e42ef485b990e 0x1945ef8c6511bf))) (q (q (w 0xb4c0d181a7027e 0x2cbc048811299e3 0x216c20c841b0ffe 0x94678816b053a) (w 0x1aac67780610d2a 0xbb408e811f0592 0x2024392823505e6 0x1ee42e780e10d9a)) (q (w 0x2c3da86fb0f7a 0x1863c88c0f0ada 0x1ffe06280cb0d29 0x282404c0610e7d) (w 0x213c3b0485b811a 0x33be05b884e981f 0x34c42780bb19b9 0x2c23986cd15c2)))) (q (q (q (w 0x269266ec7bd0f72 0x33743ab49a581aa 0x782404c8090e7e 0x245442c4cdd988e) (w 0x1bac05b897a99e3 0x12dc598497b8e16 0xbc1848c79167e 0x1bac136854f04a6)) (q (w 0x2cc6005814710b2 0x1ea436688df1441 0x1ed4462816b0346 0x24f412887770df6) (w 0x4f4183826d04ce 0x133c54d849708d2 0x11cc59887b108a2 0x9fc3da85170016))) (q (q (w 0x38464a87250f22 0x2b1c3d848c58df6 0x1e4446283d91662 0x9fc3da851708e6) (w 0x1bec0708c950e4a 0x12dc40b8648918b 0x9b42a78253005e 0x51c42c86eb1662)) (q (w 0x237e1c78a1c8c93 0x338250ec1891701 0x93c4278267005a 0xb44570899301aa) (w 0x2316462875708e6 0x1ef2563c4cf1535 0x202639f8809118a 0x16642c805910fd))))))) (q (q (q (q (q (q (w 0x5ac0d380451799 0x3194126854f053a 0x160466e48c584d2 0x16a42d284db0abe) (w 0x101447a86c89663 0x1af40708b31179b 0x23d426688969663 0xe3c364867d076e)) (q (w 0x322a47ac455027e 0x94c67487b7008e 0x99c13681a90346 0x94c4e44c65846a) (w 0x3844054c7984da 0x33762b58c5c9917 0x4ec24a839b0659 0x1dda670c01b026e))) (q (q (w 0xf9a674c4cf092e 0xf0c29f4cf38a96 0xee43ca4cf58d72 0x152c49f4cf78d5e) (w 0xc3c222493f8792 0x2b3c27286430b8a 0x117414d898b12c6 0x140b989df0292)) (q (w 0x11ba222c44d04fe 0xb7c54243db87b6 0xd6c1e88566959f 0x280a67cc1390276) (w 0x7b429f4cfb84c2 0x33fe1ca8cfd89ae 0x34062be82e7121d 0x2a1c527857f1999)))) (q (q (q (w 0x222e4458490949f 0x226a681cc850f65 0x31ca44dc3dd016e 0x34043264d0594b6) (w 0x242467f88769a0f 0x1eca43bc5050ad6 0x1e4437d898f191a 0x141c67fc9090eae)) (q (w 0x342650a86fb10f6 0x1bec50a850519fd 0x106459787250f62 0x1c946848a5b100e) (w 0x10d45594cff8f62 0x342e1e186aa9a13 0x343611082330a7e 0x25da687c3cb0fcd))) (q (q (w 0x1ecc597844d07a2 0x33bc680864d150a 0x1fec25c8a5b0df6 0x1ec439f8d050eae) (w 0x33415284d492ef 0x25de28b89771a23 0x19fc27d89cb0f21 0x1ecc0bc81770bae)) (q (w 0x10d4164810710ea 0x213c05d80b9150a 0xdfc2be876f0a2e 0x1cfc68287570f7a) (w 0x1b345978d110f7a 0x1ec428b89770832 0x2cba0bcc7bd14b6 0x293c4bbc4190836))))) (q (q (q (q (w 0x100e66d8402949f 0x29ca66dc6170d01 0x155c1ee4d0589ca 0x344e1ad83029a23) (w 0x1cfa68aca071331 0x344446d4cff99fe 0x167c22e8d01060e 0xac456f4d118972)) (q (w 0x34443fd8539194a 0x994637884f016e 0x34246364d178dbe 0x135c6528c6d950a) (w 0x139468b88130b4a 0x24b439086df1396 0x19c268bc57d089a 0x2d744978a910592))) (q (q (w 0x1e4c393832102e6 0x19c623984a11a2e 0x19fc0b789e109f5 0x175c4b189cb0fce) (w 0x153c056802f1392 0x277c1b3885904da 0x51c19488991176 0x272a056c44d0b56)) (q (w 0x1c6c04dc2e50136 0x2b628b80ad0e42 0x10d445dc43313b1 0x2b43ac89911393) (w 0x1ca2056ca5b0ce2 0x21645cd467190b2 0x19c408384350866 0x41a5cdca5b0afa)))) (q (q (q (w 0x93c5cd87bf1392 0x204a4e4ca5b0afa 0xf4425c8b7d10ee 0x9342a68a0308be) (w 0x1c0c338875b028e 0x19c652d84530e52 0xbc51084b70bbd 0x9b42a7825104a6)) (q (w 0x51c4e688590dd6 0x2e6c25a871a9737 0x107c1648ad305da 0x15f433881070c9a) (w 0x1b3a25ac0ad1392 0x1d6465486718246 0x12d43d886ff0f7e 0x343a056c0ad1392))) (q (q (w 0x13ec33f86230842 0x1afc09189e313e6 0x1cac4b189cb02ee 0x113413f80050e42) (w 0x17145598c0a896b 0x1cec63a84e51393 0x12d44c7898b0de6 0x296c2be85ab0a2e)) (q (w 0x31ee21a8c7a896b 0x106451d8acf16f9 0x1d0c63d8ba91566 0x2b3e52d857d0e06) (w 0x13fc6708c8d14bd 0x31ee5678569020e 0x2ea225ac57d096a 0x2a144ec84190866)))))) (q (q (q (q (q (w 0x12d437f874118a6 0x26c39a44b594b6 0x31744e4409b8e76 0x272650a857d1212) (w 0x1d4c13082dd191d 0x272c51d887b18d6 0x272427285070a0a 0x10d467c49c98afa)) (q (w 0x2724373856b1322 0x12d452d857d0136 0x15f463d80ad19fe 0x7543a0409b815a) (w 0x12d404d86ff0eb2 0x1faa04dc0ad19fe 0x2a443f687e7050e 0x1c94390873311fa))) (q (q (w 0x20243d940ad925a 0x1f9c2a78858896b 0xd2c45b88589393 0x216439948b78856) (w 0x82446f4a3b849e 0x1fac2dc88650712 0x27b416888a313e2 0x2b45a18a3b084e)) (q (w 0xffc08c40ad849e 0xf144d38bfb0226 0x4a41e18247013a 0x6a403586b901c2) (w 0x12e429d85390442 0x51c4e589df09ca 0x1ccc38b879f0eca 0x27d42a78b7e813b)))) (q (q (q (w 0x272c3f687e709e6 0x27c44f6872112c6 0x48c5cd82f287ff 0xffc4e486c90a73) (w 0x128404e84270682 0x14e436d409d88e6 0x20721ffc7330f16 0x18cc33f8b4309f2)) (q (w 0xe9c31786231056 0x2c344ca82ef137a 0x27b409182f3088e 0x145c39086bf13e2) (w 0x288229dc341084e 0x1922319c3a70c96 0x14ec21389ed0a2e 0x145c056809d07fe))) (q (q (w 0x2e6c176409d8136 0x1ecc4e489cb0b62 0x1c943c887bd1012 0x99404d809d0ede) (w 0x2c344ca8632813b 0x1b3c09182f3088e 0x1c9c3e4842713e2 0x1ec43e087730f26)) (q (w 0x27604d809d015b 0x7441ffc2411209 0x8245d88b1a8a77 0x1fac2dc88d50a8a) (w 0x109c168881516ea 0x1f9c1048a668c67 0x1fac2dc88d513d2 0x21c4168812301aa))))) (q (q (q (q (w 0x1cac39988fd0d7e 0x228e3258b328c93 0x110c58683a70812 0x11224dec123088e) (w 0x28ee1d789f5881e 0x26f421284211146 0x18cc3ee86db0246 0x18ce00585170c92)) (q (w 0x21941c48b0d05f1 0x21143f585b90246 0x21c416886c901aa 0x1c843cf8b8b084e) (w 0xbca17cc6330f2e 0x18ce4ca864b1442 0xf2c2bb87e711c1 0xe9c31986c09147))) (q (q (w 0x27c43a28447161a 0x1b024dec737084e 0x1d344de8a678246 0x152c43249bd8e32) (w 0x794231845f065e 0x7fc41582f30996 0xe9c2028a071332 0x265451d84470886)) (q (w 0x23f435f89f10246 0x1c7436f872b0e66 0x1f4a58dc5170b12 0x90427d89cb1276) (w 0x281c33f899903fe 0x101420486230d72 0x111c22183a70772 0x1c5c3ee800b0a2e)))) (q (q (q (w 0x1ae24ccc1231476 0x88411987d31276 0x7fc27d82f31396 0x4a439c493b8a2e) (w 0xee435c8b7f819a 0x24ec68a84050892 0x109421086230cfe 0x1d940918a3b1332)) (q (w 0x2c3ee87170db6 0x2dfc34b493b9636 0xee431989998d86 0x2c5868447074e) (w 0x33439c4c53884e 0x314c08e81230d86 0x24ec21389ed13e2 0x27417c89bd1636))) (q (q (w 0x1b8431942f98136 0x48c5868739888e 0x1e7c21389f10d92 0xbe43b387970e42) (w 0x1a45e042f98136 0x13e433f85d70c3a 0x16e446a8b3f0412 0xb445ba80d50fd6)) (q (w 0x24ee4f8898f10e2 0x4f44dec06b1645 0xa845bf89330d56 0x1d5c58dc25b0e4a) (w 0x1ed43b7893b1647 0x288456e4c538e4a 0xcf438681a898bb 0x177c0a4806908c6)))))))))) (q (q (q (q (q (w 0x1c363258309127a 0x1a1c62e81c913a1 0x263c16889930e1a 0x10ac21687b50ede) (w 0x1ef46298b230393 0xbe439287910e7e 0x27404d85170b12 0x33c204dc09b015a)) (q (w 0x2760a387fb0972 0x2b636d89910d85 0xbe665d86db086a 0x34543fd85071a21) (w 0x342460549d1900e 0x32ec591c57d150a 0x32f44c84c0b8d7a 0x1b8e371873510ee))) (q (q (w 0x317609182bd138d 0x31741af836308b9 0x2bd41954c5d889a 0x219423c82090712) (w 0x1fac2dc88d30512 0x109c42582d101aa 0x277c4f18c4c8657 0x48c35f48d3889a)) (q (w 0x31363db8ce695eb 0x1bfc59188bb1751 0x2dd416a8c769177 0x1f6a63bc24f134a) (w 0x31dc13389a513de 0x1f6e4f6824f16ea 0x27be05181f91209 0xac463bc2b30225)))) (q (q (q (w 0x28442d94c7b858a 0x250451b856f03c2 0x3440b58c869423 0x1fb454882c90e36) (w 0x1ca439085b7102a 0x321e2b7880311fa 0x2a443f3819d19c9 0x24411080a4991b)) (q (w 0x323421e82f30252 0xce435c83a500c6 0x1e7c1908c61066e 0x88429f4c8d8fa6) (w 0x323e22382f3074a 0xe641ca89450231 0x32a64a2829c8733 0x4741cc8cfd0589))) (q (q (w 0x205416484e5191e 0x323421385b70b66 0xc1c18b8ccd190e 0x16241328ce91136) (w 0x133c07984550a2e 0x15fc2c0856f0aba 0xf72643c825150e 0x33d2139c96d04e6)) (q (w 0x142417982210466 0x1b540918273199a 0x200c3a687171a2a 0x133c22a85170b12) (w 0x2a1c2bf855d01e6 0x299c64746d5904a 0x15bc26785b309ca 0x321c36a8427150e))))) (q (q (q (w 0x251459e8d149007 0x323c09186c30d7a 0x109c2d9881509ca 0x1b544018273062e) (w 0x154c2ae856f190e 0x1b562678a87104a 0x1afc09188f11509 0x2dda401c733194a)) (q (w 0x170c190856b125e 0x25b64d38b7d18d6 0x1ae4533c12913dd 0x13944b685050746) (w 0xb2420f83a50a7e 0x110c22482210466 0x2a124b6c2f305de 0x32ec36882f9190a))) (q (q (w 0x48c4b64b3d8db6 0x165c6748803167a 0x99420d8419099e 0x11ba2cbc6d5080a) (w 0x3234183812903ea 0x244280850903c2 0x8cc1d286b90a7e 0x48c17984490442)) (w 0x1ccc38b86db134e 0x250451b88130ab6 0x106c20c84cf0b2e 0xfac6d5080a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1491011),(4,2555860942180513008015369606545454),(5,67),(6,125906229469331),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80273342496796),(25,77075810226505036154028182),(26,6789194545579405975685),(29,13221855373),(30,846777897163571333),(39,423386197420032007),(40,1148518522240155798),(41,56631426015279),(43,17614238573116594006839822205619388460),(44,609123930057022716586863493161),(45,238718271330000935),(48,628950013370541392455956955189),(55,79792683087193140900184068),(57,7305671852795540676743),(62,1564720),(63,1031427680908943508),(73,1108012517094187151),(74,122059683528839),(76,4888516331427128422211278550925446),(77,9445872508951468507223),(78,77380661434345517834739753),(86,9445872498499262005276),(89,14161494171),(95,1153061708312076351),(103,990907379897245829),(121,1148557009375502556),(125,9224371956933029675195),(126,8523251546600273920150),(131,9445881521099398504670),(132,1148555359906676919),(141,13503584177088541343783),(144,563003284634443793),(149,490936345016475718),(150,7748474781954932375699),(151,815244451354149009),(152,842270996920696979),(153,74357498236005667568926854),(165,34088551882793),(168,846777347407683732),(169,10773348923201055662084),(170,10773389486384832880644),(179,810742502202318980),(180,1026915284316102788),(188,633901773564562883203885170775),(189,10846928735012546469894),(190,10847144907794660253702),(191,10847144912193109417990),(193,6789194548878142374023),(201,819750800968704134),(202,1035923583082487942),(203,1035927981531652230),(215,833265998501306502),(224,8560329705972250779782),(227,119989097627488584571437060),(228,21104009729205490008553709455664406569),(231,1806001728584532012),(234,633902378470194555987774734498),(235,126112335646474244),(237,563003284902903825),(239,14610298722576773791788),(240,102266259734690),(245,71335183677961894102442152),(250,5192923329040936028190775177830453),(262,8032106581893267862889342724923406),(264,9445881514501053227183),(267,10847144930335655264275),(270,125906363785349),(274,906210194089666827543739220009),(300,163425616602537183589726994436),(309,30240126828564),(313,5192923327529778987905855465693365),(314,311994441502579288907440308268),(321,66497561474192870334038068),(329,855785096552431766),(333,56630687752199),(344,105016045502636),(347,88859848212345678522023959),(349,1108009767241474203),(350,2751725585),(363,17614218290707897049534109230584750124),(369,1080917242319282204),(372,2150173130585465929247142105587733),(378,80273342496835),(379,6235666084640703561780),(380,9445872497949506191388),(381,5172623582532897940802930366758982),(382,224307217989731),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(391,1459210814321369092),(392,1459221259950268420),(396,125358017388676),(399,508963389319012425),(404,463926292795170823),(405,4685977451212644614199),(406,13826056326),(408,67627347927078),(410,11769500150070453567554),(416,69825498636355),(417,12396716470724299653136),(418,8523224525002509721750),(420,212945636320753039272520499204),(421,15053020595190753755202),(423,923326993851793540),(424,932334193106534532),(426,53330475032593),(427,986377388634980484),(428,17614319690372888063741565640026431525),(429,119860593524899),(432,418877101442646084),(437,98531217785703672605704233),(438,4169419074803425943564),(453,38387453479846891496267846),(455,1842030525603495980),(460,7711671372397801406518),(487,1801492083522560018),(490,76473118411300978417803400),(493,584376917884796147473245946020),(495,4501446958981254275122),(507,62128782958640),(508,15053110685878018891834),(511,596749970605233059795488088206),(513,619037123143232545580761120940),(522,262472305979671133941301526556),(546,2854842504997534774524427991686109974837403680),(551,222108194734179),(553,15436906723),(556,4501460462632102674469),(563,1049447026616762533),(577,8892371076208741654664),(583,1071984270166769830),(585,68726255394893),(595,123615875086332472095555588),(600,441403896880578610),(601,572025877991931983),(602,9372085499113069346903),(603,391858250309730311),(612,13429734148748914294828),(613,37480832969660160073408558),(614,13429788191944442880044),(618,631425891382851629070188150880),(622,8449626711987856973988),(624,1080994217999302828),(625,1135039063399170220),(634,13503584177088541540430),(635,13503584177088541540398),(636,13503521126143398363182),(637,13503584177088541343790),(638,13503584176538181550126),(641,74357830281905344559308966),(648,4868370109736605151514842136494226),(649,1144046262788087982),(650,1144045712428351662),(658,8523251547150365376678),(668,30528956005469141336399901),(669,72845455396146612939137166),(673,9445818463007428714545),(688,124809335308436),(700,8523726907),(701,9408924972660920434886),(707,1144052860663316666),(709,563017031214809165),(735,75321446023236),(738,1153061708313116862),(739,125355601207437),(745,1751936540138848260),(746,70126220757660545743331415),(747,1769950938648330244),(748,1787965337157812228),(749,1080989263283986504),(750,1751958533056086060),(751,1823994134176776196),(752,3318039),(753,1842008532686258180),(754,7748447747163028619411),(755,2656412220204165152772),(757,3252489),(758,3318025),(759,3350793),(760,9999654948),(764,3318037),(765,3350805),(767,3252503),(769,77380587498732844852559966),(770,1842001935952134150),(771,3350811),(775,3219749),(776,3252517),(779,3252519),(781,3350823),(782,1769972931565568044),(783,14352044320389790793794),(784,1783483730447679532),(785,14499618272979467206722),(786,1819512527466643500),(787,9408695262688423854230),(788,76473265944723366846775390),(790,3350833),(791,14794766178158820032578),(793,21103644608687471038461502757770887197),(795,3350847),(796,1080924390957080656),(798,3252549),(799,3285317),(800,3318085),(802,8449433037410657386641),(803,3318087),(804,628924318420457197677931061288),(805,14942340130748496445506),(806,1148557009375518910),(807,14610298737421724516418),(808,20771662150582959212619514817561116678),(809,563000534513369133),(810,3219805),(811,2271892347914856037619194541916176),(813,3285329),(814,3318097),(815,3219821),(817,9224412492627606724791),(819,3318109),(821,311992929976338370547801489474),(823,3318111),(824,125351037247521),(825,80273342496875),(826,756685010740740136),(827,277331515939669825596911108140),(828,1026900988382969956),(833,80273342496840),(834,1134987379439861884),(837,1143994578694602878),(838,1080944183911415920),(839,80273342496854),(840,819735405523927094),(841,1035908187637710950),(842,80273342496864),(844,138003474841748),(845,815244450481340432),(849,9408924972660920205478),(850,8523224525002107011222),(857,139105066270748),(861,7674633757517434462344),(866,633902378027517763353822347440),(867,810728206269186100),(874,633901773564567414843877630039),(878,12839492372788973019164),(880,4685909891720273322016),(881,5192928284428313512577758099062836),(882,8781695141208258961583),(884,75321915809860),(885,55529901039657),(887,32040260759357278010900486),(888,490936345016475656),(890,572019281996005414),(892,824258248953725061),(894,572025879535558743),(896,88255274414892394825711620),(898,1148555906038276244),(899,4612122907725564977169),(901,55528894308372),(902,551278039596040486085750610921726539014162),(904,307042076661112988414421516332),(906,68726255132717),(911,262463237560086321248075939846),(918,55528894341140),(924,172881056634407380153248737620303773171741),(931,140199879835702),(935,887308094182588581),(936,59380406329385),(943,69275675443252),(948,8560329705973257527462),(950,72846303856306409681731734),(952,633901773564567414846562664617),(954,76171218997790647896055956),(955,596758434119240263244606505128),(956,1153061709319733421),(957,71335183677961894706446504),(958,7584178217),(959,77380587633869427754893516),(960,572019280922140745),(962,88859848225856477404135430),(964,77075810226508334890238102),(966,92368977051688),(972,1148549858522431542),(980,22542538678277),(987,26391030702085),(993,1135008823070654518),(998,29140078370836),(1003,490917101146767368),(1005,38386863152499788848996393),(1007,1148550411634647238),(1011,463922444504809545),(1012,69827377741886),(1013,69825297276990),(1014,463922444504735766),(1015,1157565308946219104),(1016,1071984270166614182),(1017,572024230469492798),(1018,67624126308374),(1019,51682885394454),(1020,34088551882774),(1021,1153061709319864540),(1022,10134519894),(1023,10000318560),(1024,60480052568134),(1026,13540387581146570522690),(1027,1148557009375428796),(1028,9372085527155850346583),(1029,1148519072331514006),(1030,1148519072331612310),(1031,69826371108947),(1032,69823915515782242878865495),(1033,1153061709319864508),(1034,69827176415287),(1035,243207025469734916),(1036,9999646748),(1037,3173137230899041058820),(1038,96113661366432238636785710),(1039,92368976379944),(1040,9999810612),(1041,100065557790772),(1042,9445872508951536042172),(1043,139647976980532),(1044,131951395471412),(1045,262470492037476332793191841836),(1046,103366442524819),(1047,572008835561603134),(1048,855785096552456327),(1049,55529901023268),(1050,101708449873960),(1051,101716167409692),(1052,101708449775644),(1053,105015844151461),(1054,101712006660136),(1055,7010591510958125162646),(1056,1148522920622260386),(1057,76471347307691621823561876),(1058,69825498669118),(1059,14905446622258300067881),(1060,1148519070989205558),(1061,572010484828921878),(1062,9371770247693405970558),(1063,3691421716),(1064,68727664812061),(1065,68727060865116),(1066,8523849820),(1067,69822679760934),(1068,55528894382121),(1069,7674566190327542120583),(1070,8389361715),(1071,1040457421293019305),(1072,6509953041),(1073,7584096273),(1074,572010484829143110),(1075,508960090515644448),(1076,4685981954812271992861),(1077,2271904730338006202848682145497134),(1078,90712930852902),(1079,108307264643142),(1080,69825297047574),(1081,53332622778385),(1082,34088551882790),(1083,633902378470253115977607078050),(1084,2150190453584585897409895756611588),(1085,1139514621721690274),(1086,77682818845547915690410132),(1087,454892702644117542),(1088,115461875466333),(1089,310770916827136005),(1090,8744693534779314937998),(1091,9408974522152426127550),(1092,67103426624814250410000526),(1093,609136625549358428167443202070),(1094,563012082606932016),(1095,3691421732),(1096,2150158271677774314972788686340100),(1097,67627213692964),(1098,828762948898160788),(1099,62129655382057),(1100,463926291520200745),(1101,633901773564567414846697013301),(1102,74355727132377067843403924),(1103,99516138307731),(1104,110621361583211282659147854),(1105,314470623369833560698746642476),(1106,508960090381533216),(1107,1148555905367113890),(1108,4169387546856986583047),(1109,508960089106333704),(1110,30240126844950),(1111,68727664943149),(1112,626473226191728016115015000226),(1113,4686036011753440526385),(1114,7583637536),(1115,1416241616613699538518080078588580170685267972),(1116,114905475416096),(1117,5192928284428313620681193197838436),(1118,563017029805252677),(1119,563012082606874641),(1120,846777897297813668),(1121,631419546256495266526410383522),(1122,2743250304427259587131208755761746565124136980),(1123,53332488560657),(1124,508960089106333764),(1125,67627213692996),(1126,508962286787174438),(1127,828761849185280148),(1128,633902378470167534939766292628),(1129,1204384537560087336839769196413368320047562784),(1130,572008833883758630),(1131,9408965512754617868478),(1132,1148553160883396798),(1133,9445881522749001547966),(1134,105007051751446),(1135,277332120402588641210264829996),(1136,38387896282777701094899756),(1137,45633423851542),(1138,391851654179504150),(1139,1044961022799282309),(1140,47833453846550),(1141,8892402629997261094944),(1142,391858252256043027),(1143,1002769214664167622103538352160),(1144,1564704),(1145,68725651185684),(1146,20919158450417486199761271151875751809210351132700),(1147,121502545084448),(1148,69827377766429),(1149,572010485164728352),(1150,1144006670839177256),(1151,1126035161940942995),(1152,1148553160883421371),(1153,8892267485169968095374),(1154,62871669684270893737582734),(1155,7674764365755724210318),(1156,77380661434355418943291554),(1157,1148550411634647206),(1158,67626274054214),(1159,77380587633858430155210914),(1160,9298019301845659697300),(1161,1067415238322028591),(1162,59380406312996),(1163,60480052420678),(1164,495452589698629654),(1165,8892267488468502978696),(1166,572024230469492830),(1167,631419243840446821342454792354),(1168,247607957088679772347728805894),(1169,29140413980717),(1170,60480052568102),(1171,609126650177158998776142250116),(1172,314470321470415540720478142508),(1173,56630419439654),(1174,55529028624425),(1175,495452588557656105),(1176,131398552305702),(1177,101167217918116),(1178,69827377872990),(1179,68727664943205),(1180,9076870067985174544455),(1181,21103766325434965643261046000951156777),(1182,391853304319385607),(1183,990873288660639780),(1184,9445872513900143747260),(1185,572025879736934494),(1186,10134519862),(1187,9408884439714182512806),(1188,1022418282630906004),(1189,1085495069048594558),(1190,69827377856604),(1191,360328106927792145),(1192,8523224525002509566087),(1193,495452589698654246),(1194,138551150108844),(1195,8449437547608159715461),(1196,9076626847213997645974),(1197,572019282331623472),(1198,131951059410985),(1199,508966136420106257),(1200,436891499951816712),(1201,463926292795432998),(1202,1080961229026295973),(1203,1148555360443424943),(1204,69827377872958),(1205,17114259637),(1207,77380661402821424854696098),(1208,119989355976491107170304004),(1209,828761849185247365),(1210,77380587593332631719485585),(1211,139103053660256),(1212,463901001544704022),(1213,990907373520855081),(1214,563012082606710825),(1215,508960089106317320),(1216,9445881522749001416894),(1217,91812442480676),(1218,4685981958111746252841),(1219,123314603042287727034376258),(1220,508967237811044429),(1221,495452590638030889),(1222,7584178224),(1223,3800484190580187258921),(1224,1153061709319749815),(1225,47832917008403),(1226,572010485097168925),(1227,45633893752854),(1228,8412530541506710437904),(1229,7674777876553801015436),(1230,104465886945415),(1231,463924642386993193),(1232,572019281996062790),(1233,69822679752751),(1234,391843407506776071),(1235,1144034165945630846),(1236,130299712094288),(1237,7584178256),(1238,115461875015701),(1239,2064491),(1240,69827377897573),(1241,8389484636),(1242,495452590436966473),(1243,563003834994483255),(1244,8389361723),(1245,69827176046639),(1246,40134926172177),(1247,307042983687519092713074475052),(1248,8486322021404934709344),(1249,307042983687519092713074475057),(1250,90712461066248),(1251,2271892346101135253292025345753104),(1252,31133566520765789206126633),(1253,495452590638293065),(1254,7181475876),(1255,1139542110049312935),(1256,42540468506036744885296766019913424994),(1257,572013782222954537),(1258,30239858483222),(1259,66496380738436621734060102),(1260,1026940575633997924),(1261,56631425687559),(1262,463926291117498400),(1263,59380540940324),(1264,463924644064911433),(1265,463924644199129120),(1266,454917440850272261),(1267,59380540940356),(1268,8032148671856153285989410246230045),(1269,55531578957860),(1270,8523702366),(1271,62871669742819887916654734),(1272,8523595835),(1273,3726683708984293662752),(1274,436893149487693853),(1275,1153060609606778989),(1276,572024229395554336),(1277,68727664844845),(1278,8523309088),(1279,68727060865092),(1280,108312969494662),(1281,9408979012556504359090),(1282,100615448461408),(1283,9445872508950931742893),(1284,1080983771162443888),(1285,10846928735012546469897),(1286,101167352037439),(1287,2576143349063638848935083852873732),(1288,2854839791215024340568058411532564205455532126),(1289,7181475908),(1290,1148557009375109293),(1291,8892262985418631422092),(1292,9297839136966555172918),(1293,2271899778577775274351287710793772),(1294,127006345191593),(1295,77078097884011944036024486),(1296,1819512527466668073),(1297,8892375605650314944687),(1298,119860593524822),(1299,68726255485005),(1300,38085074311363111413989420),(1301,3959873568),(1302,9408947493957323702462),(1303,2576128491365168170659189658861612),(1304,56631627382820),(1305,563017029805285453),(1306,463926292258414633),(1307,9445872508951535780027),(1308,572025878663061559),(1309,436891499951816733),(1310,121502545199136),(1311,68725987065885),(1312,8412706209390170570900),(1313,122408425186410819356295234),(1314,69827243204646),(1315,436900846203641888),(1316,12913288357382778961998),(1317,77078245480477032680317118),(1318,131955422757063),(1319,77380587593330982317793376),(1320,9076626847213997441172),(1321,1130504673687797908),(1322,17614238560735380151456110419145769004),(1323,68726725247067),(1324,508963386433019940),(1325,1153061709319905485),(1326,8892267488468502978700),(1327,9408979020804250828852),(1328,6493974569610130817159),(1329,68727664812118),(1330,563005485335814217),(1331,7674764372902818226318),(1332,52232104517700),(1333,2990405),(1334,56628540227631),(1335,463901001544548359),(1336,56631426162767),(1337,1153061708312993982),(1338,14462814868921438027822),(1339,131957436235919),(1340,7674638256168252850309),(1341,3020161041),(1342,8389361747),(1343,5192928283521803777459652774052014),(1344,563012083211083824),(1345,391858251249369095),(1346,1153061708514320574),(1347,9445872513900143747292),(1348,72846230123373860933148820),(1349,1026921332502495364),(1350,4516045199375589387113056489969447148821430278),(1351,120960977502356),(1352,463922444504735782),(1353,455617246613719975830416310335),(1354,455617247499303311754627047497),(1355,1148553159809392751),(1356,8892375604550803300525),(1357,1085497268072390820),(1358,450660955346235410771977764998),(1359,8117513239073593114758),(1360,9445818464107209556049),(1361,57430765657755208846180360),(1362,1134976383651856436),(1363,436899747497435168),(1364,68725651120160),(1365,463918595878494230),(1366,9224480049372071608498),(1367,508962288800735305),(1368,47832447107091),(1369,1153061708514443439),(1370,633902377990552182424973082774),(1371,13503584176538181550119),(1372,427885400209014792),(1373,828744804741554312),(1374,6510067741),(1375,828755250236260497),(1376,1085497268072390852),(1377,1148555359436914863),(1378,72846488539946319787458735),(1379,1139543212379906212),(1380,945863686035071101),(1381,118478862613607843522478096),(1382,17614035657403322253988199937570127876),(1383,77380661434357071364276276),(1384,131398552535110),(1385,6308945987),(1386,114903864623172),(1387,9999654962),(1388,3221463057),(1389,1040457421158686884),(1390,8523276336),(1391,1153061706366836926),(1392,69822679785494),(1393,62129789542417),(1394,1135039063399170237),(1395,62129789599785),(1396,100617462030469),(1397,828762948495548566),(1398,12818587677),(1399,62128916865053),(1400,828755250907349127),(1401,631424986976139899957829845014),(1402,92365486620705),(1403,950360688592978068),(1404,824241753930367072),(1405,68727060865060),(1406,10134519904),(1407,9335097462319832539309),(1408,131947905556497),(1409,62127776063527),(1410,2515298598550835422096582739853378),(1411,69826371084375),(1412,572017629976780822),(1413,2576128491667288936085707345477676),(1414,53332622811168),(1415,252559716987521837668862312452),(1416,12876304794493026664514),(1417,2515281262251981717995589676318748),(1418,262463237744553761983627837444),(1419,17115798285296357108853676720672382980),(1420,1652857348336697348),(1421,8412539555860441727049),(1422,51131451678741),(1423,152464114477142015958780081212700852887598),(1424,71939646596753318401589398),(1425,77380661434357069821419682),(1426,1134986279256858705),(1427,8892402627796626940069),(1428,423386199232208969),(1429,262460819745340580137078677510),(1430,508967237542551600),(1431,119860593524832),(1432,348491185248211336358770355243961360769052),(1433,1819512527265275936),(1434,436896997912944708),(1435,495452587550883862),(1436,243207025671061508),(1437,1153060608667254963),(1439,572004986935435337),(1440,12685050031),(1441,55528894382125),(1442,76471605571119701638324386),(1443,119687567288493311217205314),(1444,13503521126143398363185),(1445,3431418694817707868166),(1446,734156016010969188),(1447,572025879736934462),(1448,138548599619708),(1449,572025878663061566),(1450,13826056329),(1451,981897982156111924),(1452,99514258472988),(1453,846776245680865334),(1454,463904850171043881),(1455,2324537477657939705879),(1456,463901001410486280),(1457,309519165997544756919495245870),(1458,463901001746030614),(1459,1819512527802261548),(1460,463918595744276548),(1461,9445881521099197178046),(1462,4827785482278566801817606686490711),(1463,70126220505421030774784055),(1464,549493036447842323),(1465,1062975421308764293),(1466,51682885427219),(1468,12282405028),(1469,1135026966690889852),(1471,1026921332502495377),(1472,104465886945446),(1473,11073396786),(1474,262470492037476332793527459884),(1475,391858251249393671),(1476,1085493417432424617),(1477,572013783363805225),(1478,314468810091766577251578282006),(1479,360328107061862407),(1480,4685936917166730846270),(1481,2150190453584401461496005454520324),(1482,1148518521837527202),(1483,238717171281231877),(1484,1153061707239063735),(1485,3726634152344351547433),(1486,3800452665382795665449),(1487,262473513614020486333089488900),(1488,9408979014206442307680),(1489,33249260460533140584284164),(1490,8523849836),(1491,21104030009139818081447655068085469228),(1492,77078356138423477673042082),(1493,4685981958111746515017),(1494,495452590168531017),(1495,463922444504735795),(1496,454917443333464069),(1497,279807395833728110513388732462),(1498,7583809577),(1499,3959857188),(1500,34088820334630),(1501,572024229798355023),(1502,122407539720160235898421252),(1503,572013783632502857),(1504,55528357437448),(1505,140200551743650),(1506,4058770141607484596265),(1507,17613609726801645310645872814238875652),(1508,68726725271643),(1509,8389492795),(1510,8154032899861215109148),(1511,72846304058968943608799394),(1512,454907547997511750),(1513,2150158271677774283444292021501996),(1514,8523276320),(1515,2292174755704676234238832587186220),(1516,8254824484),(1517,262474118076930293647676858374),(1518,108308271325257),(1519,1819524075560099884),(1520,247607957420734679771917729798),(1521,68725651185700),(1522,631425893485965109306351435924),(1523,391858252457369607),(1524,101167217795220),(1525,9261310487120478986302),(1526,77078245453459833969107104),(1527,10804756496),(1528,1153061708313116847),(1529,824258248886435880),(1530,1153061707239112815),(1531,1085469776657326242),(1532,14315123785353289572356),(1533,105015642783906),(1534,76775239046128054444212326),(1535,119860593524764),(1536,9445881515597947543714),(1537,1148540515157377120),(1538,140202699489376),(1539,110621361574200783258705973),(1540,62126098341920),(1541,77380661434357070760943644),(1542,1040432131384664214),(1543,1080963973643673620),(1544,391858252457476103),(1545,824253301151547554),(1546,572019281996046398),(1547,59926940893229),(1548,110621398517234025747824702),(1549,8523825199),(1550,69826572550191),(1551,508950741579571237),(1552,1842034377115516977),(1553,9076843046387410321542),(1554,628947897750361596845895303334),(1555,508960089105932293),(1556,16949421679317904687820941075666845700),(1557,9335097462319832473769),(1558,490934695480574020),(1559,9335137994716478775460),(1560,495452590436704303),(1561,508963389318815791),(1562,2292164849161604518157858751168516),(1563,62129655373872),(1564,70126220505421030774947895),(1565,1139543212245295273),(1566,77380587588802088553807967),(1567,1148549312122773638),(1568,139648111247486),(1569,831929559901757939104627621921),(1570,77078097870495643770126498),(1571,1040432131183337622),(1572,9076626847213796245651),(1573,100615448461384),(1574,232759023514692665150198161414),(1575,89162190343223924555874370),(1576,17614360195764928077432756408097587204),(1577,37886669411994604057291361369046310985),(1578,262463237929061735117369688068),(1579,74357719596934552553308294),(1580,1153061709319823535),(1581,1044962122512277637),(1582,1248986027957148583122840817480156673137254429),(1583,1139536611148849264),(1584,436889300593090577),(1585,9445881522749001294014),(1586,314470925711950896256168304676),(1587,8892407130847169839230),(1588,8560329707621518287023),(1589,119860593524808),(1590,9445881516149313994914),(1591,77380587593335931865112749),(1592,77380661434356519864295536),(1593,9445881522746182525024),(1594,140202699489352),(1595,7010614031154278482062),(1596,22972247214602083264397318),(1597,6973680002363875836046),(1598,9408884439714383716527),(1599,29140413947945),(1600,328789163828887559),(1601,752157768928649289),(1604,631409570884295840426261495943),(1605,140200082071718),(1607,77380144857966255381659680),(1608,124807321936041),(1609,314468810239245952600416354310),(1610,8892371075658583130262),(1611,319785261900906500),(1612,574473998380409084108372852740),(1613,1153060608063275196),(1614,631419546256306113692793381026),(1615,2576168110887034316544274585690120),(1616,10847144912193109417993),(1617,119991458936848404502298628),(1618,1139532215585407016),(1619,4685909895568966672416),(1620,74355948493304303358869558),(1621,8523233532201361793186),(1622,626464157735029014700755763281),(1623,215426351807391295068635807748),(1624,1157564208629399648),(1625,122406174444912256321994758),(1626,8191286718314249896081),(1627,1139536614974398628),(1628,62127776047141),(1629,139103053660188),(1631,1819524076030214176),(1632,3959857172),(1633,2150158270771006118239078789251092),(1634,571983915489803958286568579094),(1635,609136323133165828765366542398),(1636,29140078297108),(1637,77682007067180140811968567),(1638,125908712800453),(1639,70126220694588707798695964),(1640,72846303851795110653861975),(1641,1031432627436011654),(1642,1747451636101980164),(1643,9408911430521795690641),(1644,1148555358832615535),(1645,3006759),(1646,1148553709632454710),(1647,51683154124822),(1649,1955580067189153218566),(1651,28412966737622385517707268),(1652,76473450461726243993059496),(1653,2292174757820628446446961331445789),(1654,92368641335345),(1655,9999671349),(1657,54432134520902),(1659,1035907085978312785),(1660,1126035160598937763),(1661,9408979012556504391863),(1664,9445881522747256332450),(1665,8486362514215471063081),(1666,1153061706232479855),(1667,77380661434357071432351906),(1668,1153061708514320559),(1669,1085482423053713424),(1670,633898146676459624559829983273),(1671,463922444773285961),(1672,42540468506035838818157382351176114274),(1673,65894242622850078675615876),(1674,77380587593326032837787810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2738362,get4 s2738362 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2738362 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1415880e118ed 0x27bc3ed82470d86 0x24429d8a1104ca 0x1afc35e8cbb0d2e) (w 0xe9408e8123024a 0x109c1a084410886 0x106c20284cf03ea 0xb2436241f58daa)) (q (w 0x141417982ef0442 0x165e267874d16ae 0x141c17780bf191d 0x133c4d3835b10f6) (w 0x141438b887a817f 0x22e429f435b8a12 0xd6c283c2f30442 0x10142678597017e))) (q (q (w 0x1b540fa841b0832 0x1b6c60586c0817f 0x1424283435b8246 0x1d341ed816303c2) (w 0x156c2af8717134e 0x2fc4a08a371026 0x106420284cf06b6 0x2fe0fa86d50836)) (q (w 0x25c1e1824113dd 0x1af465d869710f6 0x47409181250d82 0x141e20d840511f6) (w 0x2440b1853b03c1 0x32ec34b83db0786 0x48c09286c10d7a 0x156c2af88fb023a)))) (q (q (q (w 0x2fc2838941146e 0x1b54202841b03ea 0x2c8a05fc09b099e 0x340c54241f58df6) (w 0x1d5c0fa873f19d2 0x2e84409897710ee 0x1bec04d84cf0a2e 0x7820fac0bf0e4a)) (q (w 0x2940f682418482 0x1ac35580910252 0xcdc19c83a500c6 0xc1c66687910642) (w 0x99467487b31136 0x157405f87250df6 0x26c543857f0b02 0xe6452e86aa8a0f))) (q (q (w 0xbb408e811f0592 0x142468682f315ba 0x1b3401d8317199a 0x1cfc503887b04e6) (w 0x2a1c2ae857f0a0e 0x1c9437d809b099e 0x9ce05f81f50f7a 0x1aac1cb83a314cd)) (q (w 0xbcc11082331a1a 0x27bc0f68c7a8733 0x1aac1e1809101c2 0x1d5c1cc811d023e) (w 0x133c67487b31716 0x14ea1ccc6cd0e4a 0x47408f86ab0786 0x1424686809705e6))))) (q (q (q (q (w 0x25dc366839910f6 0x26c26782730836 0x7d43de87250df6 0x153402d4273817e) (w 0x1e4419089b50902 0x343427285010f66 0xb4c5e9439985e6 0x2c1c19d8339059a)) (q (w 0x139403183210b6a 0x14fc05287910f66 0x78c4ba8247092e 0xf0c048853b03c2) (w 0xe6408e811f0d56 0x1bec3da876f099e 0xa721ccc37f0d9a 0xb241688757140a))) (q (q (w 0x1aac1e183fe8747 0xe8c178811d023e 0x34340d1816b012e 0x5940b181e10a12) (w 0xe6439f83db027a 0x15bc20d89770d9a 0x20942a9855b0abe 0x1ef41398941146e)) (q (w 0x2fc37d872503ea 0x1d3204bc09b099e 0x26e3e4873312f6 0x32ba05fc50f0b89) (w 0x153c12987f7005e 0x1bac0a3885904da 0x219c39041f58fb6 0x1d221ccc72f04e7)))) (q (q (q (w 0x8d43c187c51736 0x192c5b3871a8747 0x1dfc2e1835d0ad6 0x15f420f84250842) (w 0x1cbc39983990462 0xbcc1d1871d0e56 0x1421ccc2ef0592 0x23c4e780a3021a)) (q (w 0x1c6c12d89091322 0x1dfc325837d16ce 0xeac2be87fb0812 0x1afc43d823119da) (w 0x1b7c395872f0e66 0xe9416182210e3a 0x2dd41d3870c8147 0x7543b0879b1666))) (q (q (w 0x1c3c3ea87830b12 0x102417982350f8a 0x28c11a87e30dae 0xbbc2218447161a) (w 0x28e04b839905e6 0x1dfc38d835d1709 0x1ccc118857d1322 0x43638e872b0e5e)) (q (w 0x12e42728bc50f9d 0x21ec3fd85c518b2 0x8d438787c50fc6 0x107c2128421021a) (w 0xbbc16483990146 0x1f8a051c09705e6 0x4363e28749013a 0x225c0eac3b70d91)))))) (q (q (q (q (q (w 0x26a086c10d0972 0x4343fd85a10aba 0x1b444c786c88137 0x1af40f08c5916b2) (w 0xb0c16086cf0db6 0x28c09186bf0136 0xb2c38d409b812e 0x8c41d989911056)) (q (w 0x1c74395872f0e66 0x2fc43d40a38406 0xe8c38787e31412 0x109421080a3046a) (w 0x110c22482c9083e 0x1b4205fc2f305de 0x17142b484e51316 0x8d417682c918c6))) (q (q (w 0x1b6c36b8435015a 0x48c65d86bf0d9e 0x101420c841b017e 0x192a04dc0970136) (w 0xbcc65f851d160e 0x1cbc31986d6815b 0x111c58686e1015a 0x109c4f889ed0682)) (q (w 0x19c205fcaf5015b 0xd04213873b03ea 0x1b3c0fa86c0821b 0x1b5c11a8add1332) (w 0x2b40918125017e 0x25c04d84270682 0x192c5b382ee8137 0x10841d9871b017f)))) (q (q (q (w 0x10d422184491322 0x1afc1bf81e30246 0xde42028ca509c2 0x1c742be88130b4a) (w 0x21921a0c72f0e56 0x20ac54683cb009a 0x7840f18b8d17be 0x1ca438d8b6d031a)) (q (w 0x247440a82c909ca 0x15bc2c085b70b66 0x169464d8c1d0abe 0x219c2028cad0dc2) (w 0x1c742218447161a 0xdf64f8872b0dbe 0xd0439988fd15ea 0x15a43e743418e5e))) (q (q (w 0x1d8447885c3088a 0x1014221841f187a 0x15f440985a50972 0x22d41a087c50fc6) (w 0xe9444243998682 0x32ec44b84e10122 0x169425c83790d2e 0x1b5c36d857d1026)) (q (w 0xe6408e8123024a 0x2b605683998682 0x20541db89990219 0x169425c856f112e) (w 0x49409184270b52 0x2b409186d7179a 0x25c04d83410732 0x2b65ba81d68137))))) (q (q (q (q (w 0x27da086c1ed0495 0x151c3f343418ade 0x32cc1334399923a 0x2d9c5ba824f009e) (w 0xe8c63887608747 0x1e0c179822b05de 0xffe3fd84d90faa 0xe9c3258b330f31)) (q (w 0x110c2238b0d0812 0xffc3a486d70f36 0x1cbc3ea87830136 0x2ad21ffca3d012e) (w 0x2cdc4ae80d10252 0x13943e7817305e6 0x34042e185c50ad2 0x15f4397870f0ef2))) (q (q (w 0x2e405d8acc888b 0xbbc60782670596 0x1f5412782f30446 0x2fc2283c6d70ec2) (w 0x1d24287c87b0a1e 0x106420d8a090a0e 0x107c61e8761088a 0x1f8c397870f07fe)) (q (w 0x48c36b43ff812e 0xffe04b83ff088b 0x197432588a3077d 0x111c5868bdf0dc2) (w 0xbcc115823305de 0x1cbc3ea8783084e 0x25c1ff8445077f 0x10144d487fa87ff)))) (q (q (q (w 0x171405184e50892 0x9cc20f84250842 0x1ccc17982ef0592 0x9ca051c3ff012e) (w 0x22d40518427116a 0x93c63f40a387fe 0x236a1d1c3a30a0f 0x148c27285c519ba)) (q (w 0x1b6c3fd84b909b2 0x2c1d182f9046a 0x8d417682c9131a 0x171436d43a38d82) (w 0x107c21e8ae709ca 0xbb416481230746 0xedc60f43a3846a 0xa42ec85e70c42))) (q (q (w 0x2d8414d81a31562 0x316416586d102e6 0x1af40f08b5903fe 0xe8c16182c10db6) (w 0xbb400581250246 0x23d21d1c235131a 0x16246328235131a 0xb4c56e842713e2)) (q (w 0x8d4176809b0746 0xffc05181230d7e 0x14ee05181230d82 0xa4c368816b0de9) (w 0x96c15080e1188e 0x14ec35e86c310f6 0x2b7421382ed0592 0x1afc11a809b0746))))))) (q (q (q (q (q (q (w 0x28e1ff80a30246 0x8844ae8091120d 0xffe1d7879a8747 0x1b5c09183a305e5) (w 0x136c3978449074a 0x136420c8a09080a 0x169436b81231026 0x28c1df87e30afa)) (q (w 0x25c22280970136 0x92c10982108747 0x11241d289070423 0x1afc09184350122) (w 0x13642028ca50d3a 0x204c2d2886309b6 0x28a21dfc7330afa 0x1acc2d244458416))) (q (q (w 0x225c1d289048a77 0x10d425c84db0422 0x1a5c36d80911026 0x49429d841b1976) (w 0xefc45a811d0246 0xe8c051809b012e 0x2bd4213837c8423 0x1d4c59886d086fb)) (q (w 0x139c44b8815076e 0x169430184b90ade 0x22d409184270b52 0xdf445a8123179a) (w 0x26c05183a30422 0x28e06683dc8137 0x148c27288db0aae 0x1fec39f83750972)))) (q (q (q (w 0x1ec42be809d0efe 0x270204ec7b9046a 0x318c2b585691a0a 0xbb4164809d12ee) (w 0x1ee439287b1046a 0x2b3204ec0970136 0xbb41338211859e 0x213c15480b90176)) (q (w 0x1ed439f82c5049e 0x28401d846c86fb 0x18c09e844b074a 0x2d840d1847f112e) (w 0x1ecc251832102e6 0x21ec0478c590f22 0x1aac639875706fa 0xbcc08e86fb023e))) (q (q (w 0x25c39287b9046a 0x1fec26c84b90ef2 0x1b3404d87bd013a 0x1f456f409d8136) (w 0x8d45a0810d13de 0x10d428787250f72 0x1b3408f86ab0122 0x47404e841b12ee)) (q (w 0x1bec3de823505e6 0x25c04d87b90e4a 0x24741a0895a80fb 0x2ec0ba85e2813b) (w 0x4fc3e681a30172 0x149c1b1834b0e22 0x5d6273895b160e 0x1621a0c9530f21))))) (q (q (q (q (w 0x2dfc39f897b0aae 0xbb43ab82c901c2 0xbcc08f86ab15ba 0xdf639282350f62) (w 0x162404e842d02e9 0x27403087b2813b 0x1dbc39f8add0eae 0x1c9411a85ab0f6a)) (q (w 0x1ee403e837d08aa 0x1eca030c09b012e 0x1e44606841f0732 0x23c04ec0e10232) (w 0xb2408e811f0d56 0x2b7417682f30eae 0x1f437d806110f6 0x1c9404b87b9046a))) (q (q (w 0x18604d86cd0136 0x2d041ca810d13dd 0xb240708b7f0232 0x24456e82ed0eae) (w 0xbcc08e811f0d56 0x1b3439287b9046a 0x1cfc0ba84b48733 0x16ac3da876f0b12)) (q (w 0x1b3439287b9046a 0x25dc1cc845506fe 0x26c03e80610836 0x24404e4399812e) (w 0xb2408e811f0d56 0x2b7417682f30eae 0x25dc366839910f6 0x1bec03e823500c2)))) (q (q (q (w 0x25c04d87b90e4a 0x1f61648a7280c3 0x8d429182ed09ca 0x12e404b87b90e4a) (w 0x15f42d289771026 0x27604d80610f7a 0x47408f899b0d55 0x1f603e82ec8733)) (q (w 0x94c01788790969 0x1bac13684bf04a2 0x1ed43b7875110b2 0xe8e0a3887f04ca) (w 0x156c2a984a50919 0x16ac04d8808877f 0x16ac1d1450f813a 0x1c943dc8235013a))) (q (q (w 0x2721d1c0970136 0x1b3404b87b906fa 0xe941cc437d8136 0x138444b81f103fa) (w 0xefa29dc7b90972 0x4f427281a302d6 0x157c2b7827b0b6a 0x1ecc066853b0b46)) (q (w 0x8d4168898505e2 0x1b343d887250f72 0x7dc15088c0877f 0x38444e44e189c2) (w 0x154c2cbc0cd0542 0xefc3ab84e10b46 0x1cfc1be841b12ee 0x18437d87b10746)))))) (q (q (q (q (q (w 0xdf604d8097013a 0x16ac25c895b0969 0x1c943dc8235013a 0xe8e04b809b04ca) (w 0xdfc28781750f65 0x9941d185a912ee 0x1843da876f0b12 0x25c3dc8235013a)) (q (w 0xdf422a809b0e4a 0xdf61688bb482eb 0xdf41d1c0cd16b5 0x27403081750e7e) (w 0x26c39280970f72 0x1c82030c09b0d9a 0x25e395871d19d6 0xf1a04dc12304e5))) (q (q (w 0x25fc03180a706de 0x1cbc1ee8721060e 0x169c16280b303f2 0x148441584b90552) (w 0x1e3439083b71476 0x46408b850b011a 0x139409480e117da 0x107c21284210b92)) (q (w 0x25c38d856b0136 0x88411482310592 0x1c7438c82f305de 0x218c34e81230e56) (w 0x15f403085cb0e5e 0xbbc1188b66812f 0x276325809b85e6 0x219c51d84250842)))) (q (q (q (w 0x1cac38e872102eb 0x2fcc38d42738246 0x172c397809704e6 0x2d0a04bc0610e66) (w 0x132c5ef814d122a 0xdbe17982ef0406 0x16ac38e86490655 0xf742ab859686fb)) (q (w 0x96c5458933007e 0x1b7c38c881f106a 0x192c1be836f0e36 0x2c3422385170dc2) (w 0x109c4ca85cf13e2 0x1842c480970b56 0x48c393872b0e3a 0x1cbc1db8720812f))) (q (q (w 0x110c22488fd0b96 0x48c0308097080a 0xdf648985a6812f 0x2d0a1dfc3b313e9) (w 0xcbc470814d1066 0x25e04b86be896b 0x27ac270cb11082d 0x168e082826c8a1f)) (q (w 0x51c42c8c790dd5 0x180e12888588b53 0x25fa319c07101e1 0x129a34ec069061a) (w 0x13a253cad316ea 0x2b4c2f184a70fee 0x5240d144a796ea 0x13a419388008d67))))) (q (q (q (q (w 0x272c08d89628d8b 0x48c599411b98ba 0x946518a508dab 0x1d9454582a10ada) (w 0x2c29c874d0daa 0x46c3e9879f0fba 0x188c325864f0cfe 0x111c2218409161a)) (q (w 0x1b863ee800b0246 0x209c37083a70f3d 0x48c223800b0a72 0x1bd64f887388dc3) (w 0x1c360918b0d13da 0x1c3403085cb0dc1 0x1e62370c0970016 0x192c29c87490daa))) (q (q (w 0x1f5400584430812 0x1e6a36ac123161a 0x1b842e786d5074e 0x48c223809700c2) (w 0x1b5604b8123116a 0x21fc0d480471899 0x1b02370c1470e16 0x2884370870b9332)) (q (w 0x271c36d89f11276 0x192c2218441024a 0x2c04b858909c2 0x1842e585170daa) (w 0x1c662e586da8e1b 0x1a240d1861b1941 0x238427c81431782 0x52412c4727902a)))) (q (q (q (w 0x11e42a881a30162 0xbac0fa8727089a 0x20541f483e7009a 0xccc64f41f585a6) (w 0x7d422386c90fce 0x27c42bb8845160e 0x1c341e583e70e32 0x1b54005809700c2)) (q (w 0x27b43ee41f58a2e 0x151422688e084b3 0xd9422e84798286 0x118a386c36913d6) (w 0xd8c1af845d08f2 0x7d438c870d0882 0x96428b86d5012e 0x20620fac0610b96))) (q (q (w 0xc7449d89d70dc2 0x199c51086c90016 0x16242208405082e 0xcfc12c8517012e) (w 0x172c36d89f1068e 0x11e60fa86d500c2 0xe041c2880f10c9 0x172c0fa86db08f2)) (q (w 0x68a0fac6d500c2 0xaac0bf855108ae 0x1a2430e861b094e 0x1a7419084fd0cfe) (w 0x82c1f383e9009a 0x225c17686c9097e 0xfd436b823515ce 0x2c2c484e10796)))))))) (q (q (q (q (q (q (q (w 0x1f520bfc4410b56 0x225c36b42ab8efa 0xaac220817f06d2 0x7560ea86d682ff) (w 0x7d403085cf02fe 0x178a0bfc0970daa 0x22a434e83e7079a 0x1b5c57386c90712)) (q (w 0x162422084170cd2 0x11e61a3833f0016 0x5fc23c83ab0dad 0x5fe04b86d503ea) (w 0x442ab8a9f04f1 0x165c150825b0026 0x192c59987651516 0x48c0058405081e))) (q (q (w 0x165a009c7170fba 0x1d943e981f58ada 0x192c33f8b330236 0x1c5c3ee81230c46) (w 0x46e00585390e9a 0x112408d83af0f3d 0x172c413874d0026 0x109421380610a2e)) (q (w 0x14e4091817f0842 0x1d22009c0970016 0x2ccc45a811b8f32 0x2c224840f0c96) (w 0x192a23cc2ab0246 0x48c08d8b3307fe 0x22d4155800b0a72 0x14e400985cf08f2)))) (q (q (q (w 0x2c04b80610246 0x4e0bf8421084a 0x2eca1ffc4270e31 0x225c4668b030c06) (w 0x192c5b382ec88f3 0x225c25f84790e16 0x112409286d7046a 0x1094005858909c2)) (q (w 0x4c1ff82ab0842 0x11e604b806102fe 0x11e436b84bd112d 0x25c0bf801307fe) (w 0xffc0ea447980c2 0x5fc23c80610026 0x5fe1e683ea8027 0x1bd20eac4270db5))) (q (q (w 0x25c23cc123084e 0x172c3e487730f82 0x4c367801300c2 0x14e611582f2897f) (w 0x1b3c21381231619 0x1842e587c9097e 0x2bbc3e244bf8026 0x1b3c25f80970026)) (q (w 0x139429e40138026 0x114467481eb0c52 0x13e204bc4cf092e 0x151c3f585b30416) (w 0xcdc034831083d7 0x1c4225fc3b71156 0xc8411284fd037e 0x188c31d867f097e))))) (q (q (q (q (w 0xedc58284ab0c3e 0xb8c22341bf8016 0x11c422884a2844b 0xc1c25c813d08de) (w 0x1ac4a785290352 0x2a5c0f04237846e 0x15a425c84db0a42 0x13ea171c57d1586)) (q (w 0x2a442a5847b02de 0x2a6a25fc7e70642 0x10c17f4603827a 0xf744b88b39062e) (w 0x9a41e480b70176 0x288440e82ad0aa2 0xbcc47f82ef0446 0x15a4599811b0ec2))) (q (q (w 0x1f3c22784f508a2 0x193c31a8687097e 0x1cbc38787d50c96 0x11542d5857d01e6) (w 0x219c51d800b0026 0x111c1d384430812 0x152c15b83ec8087 0x25a227c7e70642)) (q (w 0x1c6c227872903ea 0x2c36f86490e66 0x169c2bf8c66812f 0x1d3c1898777164e) (w 0x15b454d84690b2e 0x1d943e9849708a2 0x11e459984bf0e2e 0x192c30c8687012e)))) (q (q (q (w 0x10c2e78259099e 0x219c20483a5074e 0x4c0308443088e 0x1c6a021ca3b0016) (w 0x2c14272810904e6 0x11542c4872f076e 0x4c079857d0016 0xf7418b868c812f)) (q (w 0x23405980b711fe 0x46408b826908a2 0x4a4154825117da 0x3842b5895d1442) (w 0x46c3b082f311e2 0x6fc155864b1666 0x16242be80f3012e 0x28ec005801308aa))) (q (q (w 0x10842128427083e 0x16c24040978086 0x88c51084fb04a2 0x120202dc68705e6) (w 0xa4c0ff816b09f6 0x154c13b88b110f6 0x1d342cb825b0542 0x1f74190805b104e)) (q (w 0x16e07086870e2e 0xa0c179884704cd 0x15b454d8597027a 0x2ccc3b2805b0fa6) (w 0x1c5c28b84cf0c96 0x25c2e788fd0fba 0x10c21384250842 0x4c22a80610b12)))))) (q (q (q (q (q (w 0x462021ca3b0016 0x1d8402dc8f101c2 0x192c04881291666 0x1cbc3ea8a090d6a) (w 0x1d9204bc00b0b96 0x2440948b3300b6 0x1f744d386b90c96 0x109c210809711fa)) (q (w 0xedc1dc83a7083e 0x106420d84490886 0x18451d8043080a 0x102422140438016) (w 0x172c3cf405b8842 0x2c3445a879b08f2 0x2bbc3cd40978f2e 0x25c213879f0b96))) (q (q (w 0x2c03080430e42 0x1842e586d68087 0x14e447040978086 0xfd43f386bf0db6) (w 0x16241d38b130796 0x96458680430016 0x10c36484470886 0x10c04b81d5012e)) (q (w 0x10c43386c8812f 0x225c35f41d5812e 0x12ac58241f586d2 0xedc22481f509c2) (w 0x1084364800b0b12 0x115404b81d5084a 0x3ea021c0430026 0x2bd4021409787a2)))) (q (q (q (w 0xf3403285d281f7 0x19841f3833b0056 0x138420b831d166a 0x17540c8802280cb) (w 0x326436183170152 0x11441f18c3908d2 0x1b6c3688a0f092e 0x1a40eac3210016)) (q (w 0x1941b28337067a 0x2c09185890882 0x4c26780fb0086 0x7d603085cb04b2) (w 0xccc36886030351 0x276c06b42738642 0x152c1e681eb102a 0x9cc1f383ed0a8e))) (q (q (w 0x96436d89f11442 0x192c31786010d0e 0x48c0fa83a7075e 0x133c07d80430016) (w 0x1842e582590026 0xbac0a081a883eb 0x7542db88e100d2 0xf9c1a381230db6)) (q (w 0x15dc26783cb0fce 0x48c00981f50db6 0x1842e580fb0086 0x1b5c02181230d92) (w 0xb620a0c0430246 0x13340e181e916be 0x19fc344865f0c6e 0x82c1f487e709fa))))) (q (q (q (q (w 0x19417683470796 0x2cb4220889706d2 0x2c0918589076e 0x48c3644065846a) (w 0x173c2d5806503ab 0x5043be80610a2e 0x4c22a804301f6 0x17240b588dc80cb)) (q (w 0x1b442288569092a 0x1b0c18d83e50642 0x13941b38109066e 0x1b5c5738897037e) (w 0x109c20f84550d7e 0x15f42c48421084a 0x19421e83ff0b9e 0x18400980430246))) (q (q (w 0x4e02181230d92 0xf2c4da84ab0011 0x2a443f381770a96 0x196082884e8087) (w 0x111c2218409130d 0x1d6466887be81f7 0x72c11d82f28283 0x17641a5862b038a)) (q (w 0xe9c5868b75094e 0x93c02784470772 0x213a0bbc4430812 0x5de0bb81bf8176) (w 0x1b6c35e8d070da1 0x5dc671884e838b 0x4c0cc824f009e 0x72e5ba85170016)))) (q (q (q (w 0x316452f894b1a29 0x1aea0facacf0936 0x345403d82738252 0x7d43a687170d72) (w 0xe9c1dc80430396 0x2c3428b800b0026 0x110c2028447074a 0x248450986248397)) (q (w 0x80c0f282cb0bbe 0xbcc1778b4b005a 0x13c127884f04ce 0x2c0098199049e) (w 0x2ea2141c44316ea 0xaae39d86f318ea 0x72c141879f14b6 0x210a0e5c443080a))) (q (q (w 0x1d344138333854a 0x4a435d86db02ee 0x6641dc86b900f6 0x111c1d2800b0026) (w 0x72c2e585170e2e 0x72e0e585cb0f3e 0x99c016812303ad 0x72c5ba824f109e)) (q (w 0x1b6a1a3c24f009e 0xe9c02143e38246 0x7d419089d7075e 0xf8c091835b1032) (w 0x72c28b800b0026 0x172c1f14043868e 0x10e0e5804307ff 0x1e7c52d835b0555))))))) (q (q (q (q (q (q (w 0x72c02183ff068e 0x13842bb88148087 0x13e20e5c00b0b12 0x1f9c59f817d19b6) (w 0x16e43f580d50412 0x664168887111aa 0xaae02185170026 0x10e28b80430656)) (q (w 0xf3430c85e101ad 0x1f9c22787ed0096 0x195436e43479522 0x1f9c22783cb0c2a) (w 0xb643ae833487ff 0xb140ee82a9172a 0x2c2be87790b4a 0x1db422787d2866b))) (q (q (w 0x193c15180e10c2e 0xcd412c87650e2e 0x16c17982ef0406 0x99400580130332) (w 0x101422383a7161a 0x193436843358886 0xffc36d82ef0592 0x4c0cc8589066a)) (q (w 0xcd622184470086 0x23406580c50d15 0x3840948903157e 0x172c3b286b90546) (w 0x111c1d283b9066a 0x1b0a19ac0430026 0x25140284417972a 0x4e400a81370dce)))) (q (q (q (w 0xbe420bc779082e 0x48c1f182f98b96 0x10c009833508f3 0x2fa44e888ba866b) (w 0x1f9c371854b019a 0x15f452d81f50b4a 0x4ba0fac199106a 0x1ae43a68827109a)) (q (w 0xee40fa84bf8eca 0x172c25f41f5880a 0x111c22183b903ea 0x172c1ad841683eb) (w 0xcd40fa812307c6 0x5020fac0430026 0x192c30b836f089e 0x145c0cc899513d2))) (q (q (w 0x2c3465389f113da 0x50425a83e6866b 0x2c4c1ff83cb0aee 0x111c2218b0d066a) (w 0x27b428b8199194e 0x185c5dd864e866b 0x1f9c22785470796 0x279459c435b93da)) (q (w 0x2d0c396814d0a9a 0xfa41f388e1009a 0x232a1b7c3cb0aee 0x324c39685b7137e) (w 0x13419780d70156 0x19fc0f583e907ce 0x138431186010882 0x27b4005836f0c5e))))) (q (q (q (q (w 0x11440b432f8246 0xfb419d830d079a 0xe9c18e8b35167e 0x6641ad8141065e) (w 0xcbe00583350a2e 0x11740a6854511c1 0xcdc190814113d6 0xebc220836906ca)) (q (w 0x50628b832f067e 0x1cd43508823025d 0x1abc066812e865f 0x3441978cd10e86) (w 0x188c33f81eb07d2 0x27b428b800b132a 0x33da0f5cb0d194e 0x34455f832f19a2))) (q (q (w 0x206458983cb07d2 0x2c341dc835b03d6 0x2c65384470886 0x7ae0cc883513da) (w 0x2afc1978cd10d5d 0x283a197c199106a 0xcbc0688945004a 0x20641a385170016)) (q (w 0x5040f58123024a 0x4c0cc858903ea 0x1e5c46941418086 0x19343ad41eb8016) (w 0x53c44841f58eca 0x7ac4ef845d039a 0x2c22689e31386 0x172c3bc41cd8a2e)))) (q (q (q (w 0x1bfc3ac87c9172a 0x172c3bc803283d7 0x38409b81890fa6 0x7340fa82a31702) (w 0xbbc10182c903d6 0x4c2c4805b05e6 0x2c3422380430282 0xc3a019c443080a)) (q (w 0x187c4e68a13029e 0x199431f844d13c6 0x1b6a0e6c6dd0cc2 0x1d4c15188f10c4e) (w 0xfa42a880d1049a 0x11340e683cb07ea 0x110c00580130b12 0x7120e6c447161a))) (q (q (w 0x110c36d84050b96 0x101401981eb039a 0x10c0a080130886 0xce021801308f2) (w 0xcc3cf87470e75 0x2c7a019c1410086 0x265417982ef0406 0x196c53d8342838b)) (q (w 0x7362fe86010c3a 0x33242a8847511c1 0x73406b80ab0162 0xfa41f382d3009a) (w 0xf2c2bb8845160e 0x2c4f881c509c2 0x111c65389ed0a2e 0xbca06bcb0d0886)))))) (q (q (q (q (q (w 0x2fa442181ff163e 0x2c4ca873b019a 0x2c3465389ed0a2e 0x27c40cc8835088e) (w 0x10c0a0858901ae 0x20fa0e2c0330026 0xfa416486c301a2 0xf2c4228be91086)) (q (w 0x71440c84e10d82 0x110c58680d7106a 0x4c0cc8589194e 0x27b40a080430016) (w 0xce0a081d50066 0x1c3c3a488290665 0x10c0bb86d68087 0x1ad403d81290d76))) (q (q (w 0x4c0cc88670772 0x111c1d280330016 0xcca0a0c28301af 0x1a9c39d807b0d76) (w 0x1d1404e41778de6 0xeac1de8177019a 0x7161d2800b0f36 0xeac1de86b10139)) (q (w 0x16c0e281290f36 0x2c34223800b0026 0xef45f78176838b 0x5040e288190dae) (w 0xe94019801301ae 0x7f459d40d7888e 0xb941a280a70b9e 0x2e0407081290486)))) (q (q (q (w 0x113c3e781891826 0x1b5c02d864f0c2e 0x1d8435a82a300f6 0xe9c1dc870f0faa) (w 0x2c009819910ce 0x111c1d28b0d0066 0x50606b8443080a 0xa8c0bbc0e1157d)) (q (w 0x1d720e6c7530d4e 0x3443ee883d101a 0x9443fb85b31056 0x2dc134824d0a92) (w 0x80c118851d039a 0x2c0cc82f305de 0x7ac41081cc83d7 0x16c3cd83ab077a))) (q (q (w 0x2c3406b81410d92 0x35e0198013088e 0x21a0a0cc2703ad 0x27c0528373006a) (w 0x23c11e818500f6 0x210c34b86d103a2 0x213c36082a517d2 0x275c19083230282)) (q (w 0x11042028b75023a 0xcc09186d7076e 0xce06b81250026 0xcc05b884f1031) (w 0x4a019c0d70246 0x5dc34b4035906e 0xd409281778d86 0x20bc36d40358026))))) (q (q (q (q (w 0x1cc40582c90636 0x1a5c0c3899d01c6 0x31401186c31072 0x48c09280350196) (w 0x35c00981990066 0xcc0ea80d68067 0x1aec04885148067 0x14f4094807b1206)) (q (w 0x1d341248ccb006b 0xd2c25381bf0d3e 0x30ec079877104b2 0x1ce005849d099e) (w 0x129c35d81bf0085 0x1ad41a5807b0252 0x101420480730faa 0x219c1d283a70772))) (q (q (w 0x4c2238443161a 0x1ce09180330016 0x3cc12c81cb0db5 0xe9c0198b0d00e6) (w 0x1b5c2218405088e 0x1b6a06bc07310ce 0x172c2a041cb81e6 0x1b6c1e185050492)) (q (w 0x12740e58cbb0d2e 0x1b5c0a0884e8397 0xaac5ba824f009e 0x12641ea414180e6) (w 0x1b04368807b054a 0x7d619081eb8d2e 0xedc220840513ae 0x4940a088190dae)))) (q (q (q (w 0x4c03980d70556 0x2f3c3a140738066 0x35e0cc88350e6a 0x2d2411d881d1245) (w 0x35c17982ef0406 0x186c316867f089e 0x9641a586230c6e 0xee4202840901e6)) (q (w 0x111c2218b0d074e 0x317c61d800b0332 0xcc00981230a2e 0x32243f140d780e6) (w 0x204442f81c11856 0x113c3e784510932 0x1f54151834b0c36 0xe9c204876118be))) (q (q (w 0x111c2218b0d10ce 0x35c091800b0332 0x35e03980330026 0x5063b28c950fa5) (w 0x50458384e511d5 0x13841e583e901a2 0xffc20280f304b2 0x110c58683a5074e)) (q (w 0x2c0cc8589088e 0x145c62f84cf093a 0x191464186d08383 0x12743618697199e) (w 0x4940e5851718be 0x1cc01980130382 0x2ff43b241c181ae 0x3140c380228397))))))))) (q (q (q (q (q (q (q (w 0x1a5c0bb86450196 0x66436186bd1072 0x70411281250487 0xcc009807301ae) (w 0x3cc195879e80e7 0x6fc25340d78a2e 0x35c3cd81c501f6 0x2c22184050f2e)) (q (w 0x1b2409180730066 0x23c44ce40d780e6 0x31606580c50d06 0x3cc3258bdf0f3d) (w 0x73458083ad045e 0x102406282f305de 0x1d4c3cb8b0d0016 0x111c221840501ae))) (q (q (w 0x1b24009803300e6 0xce03981d500e6 0x71a01ac2490069 0x155c201407381a6) (w 0x2dc54289811482 0x1de4177884f0592 0x15f42e58a5b100e 0x28ec05f40cb84ca)) (q (w 0x1f245a186db017f 0x109c20f80cb0fba 0xcc1278421084a 0x272c3e540d78016) (w 0x2a144ec80fb8956 0x1f742be85cb020e 0xb3c16581e51056 0xbcc17782670592)))) (q (q (q (w 0x106420d8449075e 0x107c00580d7080a 0xcc2108425084e 0xb2c5ed40d7849e) (w 0x7063fc828d059e 0x113419b8c1107ca 0x13844f983090a96 0x10842128b43017e)) (q (w 0x1b3a0e2c449049e 0x16240e287c519d6 0xcc00580130332 0x12ac31c41c581ae) (w 0x35c0e281c78952 0x2d0c05f86d6838b 0x7141db87c50faa 0xcc21084250016))) (q (q (w 0xcca06bc0d7049e 0x22ec3a041c5819a 0x17142728acf1396 0x15f408382ef0592) (w 0x29d2112c5cb14b6 0x258c12cc6230412 0x1d02141c0fb1396 0x2b3c14186ff038a)) (q (w 0x101422483af1566 0x15f42e58107044a 0x1ae20e2c5170016 0x1f4c117848300f6) (w 0xbcc17789cb16ce 0x188c325867f09f6 0x210c36d81ff1476 0x209c3e48717054a))))) (q (q (q (q (w 0x145c0e287dd0e9a 0x109c20f800b0026 0x35c0198421084a 0x89651d809c838b) (w 0x1b5c3e78a3b0505 0x15f400580431586 0xa2c2f68b668557 0x2f9c1f2823100da)) (q (w 0xa42a683370a52 0x27cc1848369155e 0x89428784e112c2 0x1084212800b0b12) (w 0x218c4d583b70892 0x107c0cc82ab076e 0x108406b81c5084e 0x35e0098033084a))) (q (q (w 0x1f043e282250d9d 0x1084212800b01ae 0x1b6a06bc1c50066 0xaae3ee87e3044a) (w 0x109c00581c501ae 0x35e0198421084a 0x1014224854305e5 0x71626780f30b96)) (q (w 0x93c1798923017d 0x7143ee86db017f 0x109c0058013093a 0x35c0198421084a) (w 0xcdc0158310861f 0x2adc146432b8676 0x2c1419583e50642 0x2d1c311863d0cfe)))) (q (q (q (w 0xedc2108425084e 0x114424c8946865f 0xc8414687cf02d6 0xd9419b831b07ca) (w 0x10943ea80bf09c2 0xcce224824f0842 0x1fe433f82cb0c39 0x8c41f2832109fa)) (q (w 0x148429483370452 0x109c197836906ca 0x26ac197c24f084a 0xcce22a84490666) (w 0xedc3ea80bf0dad 0x109400585890666 0xcc06b830f0842 0xcbc22440bf8026))) (q (q (w 0x2fc3ee87e3076e 0x109c0058589061e 0x2fe06b84550066 0x127461d81c50e99) (w 0x21f4190886e861f 0xa9456188d10f9e 0x1d24414804302ba 0x7d419b432f8afa)) (q (w 0x162411284e106ca 0x218c4d584490016 0x35c05f830f065e 0x1094210841f084e) (w 0x9ca0fac0130066 0x1d2402186b50d36 0x10e1d283b70772 0xc3c02181f50555)))))) (q (q (q (q (q (w 0x4c06b8455017e 0x108421284270016 0x28ec36140438066 0x26443ac875b0506) (w 0x15f428b85cb020e 0x27cc6278a0a817f 0x258c22684eb0676 0x35e1db83211396)) (q (w 0x13940c489cb0f9d 0x1f1417281091702 0x4a45f641f58ec2 0x3ec06b875b0d5e) (w 0xcda07dc41f0016 0x99c22d845707be 0x20ac29082ad04a2 0x8a411882ef09fa))) (q (q (w 0x896311867f05e6 0x12f42908cd90d85 0x8941db857d1476 0x2c009819901ae) (w 0x10842128427083e 0xedc4d580430066 0x2e040c48bec844b 0x1d6435682e50252)) (q (w 0x2fc0fa8863044a 0x109c20f800b0026 0x10c0198421084a 0x208c42140bf8afa) (w 0x264455986e70e6a 0x7d60cc88350b96 0x13940c48ae301f5 0x1d0417281091702)))) (q (q (q (w 0x46c20f81990e6a 0x2b0c06b875a81f7 0x25ac42187590eba 0x2c07d80cd17d2) (w 0x46c0cc88350afa 0x107c02180bf03ea 0x27ca05fc0130066 0x1db40a08283089a)) (q (w 0xa8c38b800b0a2e 0x157c48740fb8eca 0x1a941a28b8103a2 0x11243e984050312) (w 0x1f8c2e783b701ae 0x1c5c15180e101f6 0x2fc3ee87650f92 0x109c00580130332))) (q (q (w 0x10c0198421084a 0x35e24e81c4817f 0x3ee195863d168d 0x334a08dc33706ca) (w 0x2674648846f11fe 0xb942b5815909b6 0x15f462f8761172a 0x139451d8b04838b)) (q (w 0x15a424586c303eb 0x16243ad84510932 0x8961db84550016 0x89408481f50485) (w 0x26ac08d831b0642 0x2c2c488630892 0x15f422a8421084a 0x107c06b81c5076e))))) (q (q (q (q (w 0x4c02180bf0066 0x46e08d8448838b 0xe941dc80350d71 0x2f3c0a083210236) (w 0x1154005849d099e 0x38415187170fba 0x72a01ac4270eca 0x1f8a0a0c31b0642)) (q (w 0x2c01a811b076e 0x109c0a087dd08aa 0x4c02180bf038a 0x2f4414140358066) (w 0x48c36840438642 0x2fc0218670817f 0x2c28b85cb020e 0x10842128427083e))) (q (q (w 0x15f40198035087a 0x1764039817e8237 0xcdc1868309168e 0x188a0a0c3210536) (w 0x172430a84e51312 0xa2c10382c902fa 0x107c1f28323051a 0x2d9c3fc417d9356)) (q (w 0xc245a3864b00e6 0x15a40be8337061a 0x1b5c4d581410da2 0x4c0cc81231686) (w 0x10f421084250016 0x93c2be8033006a 0x46e01a86710236 0x172c0838043159d)))) (q (q (q (w 0x1182021c57d0a2e 0x1534186833d0052 0x85c191817d0bb2 0x11c471417d8c2e) (w 0xc34036807317ce 0x17ac0be83370676 0x12f4450417d8016 0x15a40be8681168e)) (q (w 0x1b5c4d581410da2 0x107c00581990086 0x10f42108425084e 0x49400980330afa) (w 0x1b3c08d80350246 0x23b2021c0350246 0xa6c0eb811b879a 0x46c2eb41418642))) (q (q (w 0x222a08dc06d0bd2 0x9a20bec31b07ca 0xcdc19d802b0282 0x2fa0bfc24f0642) (w 0x2fe2be85cb020e 0x11a409a82e30dad 0x5f419b830715b6 0x1b4422884990ad2)) (q (w 0x93c091817f017e 0xd421e841f0026 0x46a05fc0430066 0xa6c19b833b0056) (w 0x7ac08dc00b0642 0x10c05f8123024a 0xd421e80130332 0xf8c01a40438066))))))) (q (q (q (q (q (q (w 0x10e01984270086 0x2d1c27586171415 0x1d6418489cb12c6 0xc845f683370676) (w 0x2fe20f800b08e6 0x1b0c0bec2e51439 0x1b5c4d580bf0da2 0x474213819905f2)) (q (w 0x90c091857d087a 0xcc0098123024a 0x109c1f18043006a 0xe3a01ac0350066) (w 0xd2c16782cb03ca 0xbcc20782ef04ce 0x186c10b4043849e 0x301c33f86890bae))) (q (q (w 0x53c2a5844d170e 0xd941b4850f08ba 0xda429086cf09c2 0x71c02186d709c2) (w 0x4c0cc85890196 0x1094213841f0016 0x112420280330842 0x71c02186c8817f)) (q (w 0x4c22480bf01ae 0xcc21084250016 0x2a146354043806a 0x172c52d82ef0592) (w 0x4c06b80cb0832 0x2fe01a8033083e 0x2c7c30e83b51595 0x1e5c41540cb8faa)))) (q (q (q (w 0xb2c0f280cb0766 0xbcc1778267059e 0x10c05f824f0016 0x108421280130332) (w 0x1b22021c0350066 0x10e0218123006a 0x1cec41082a517c9 0xefc04e40bf8de6)) (q (w 0x2c3cb879b0d92 0x109420f8013017e 0x10c01a80330842 0x109c3cf803503aa) (w 0x732021c0350066 0x172c3cd80c510c6 0xd402187531322 0x7540098033083e))) (q (q (w 0x109c01a879f006a 0xac23140138066 0x17c42b040338052 0xd62348471027a) (w 0x1e4419089d31961 0x1ecc03087250eae 0x10b445b40438026 0x1dbc3c889c9061a)) (q (w 0x277c1b383290f6a 0x2fe0098899028e 0x1f9c3f683cd102d 0x2340548694818b) (w 0xb242d881191746 0x24c429e40a9883e 0x2a41768221033e 0x1a403586ab018a))))) (q (q (q (q (w 0x24f419b8339074a 0x1e441908307062e 0x2fc3d884cf006a 0xacc08b40358026) (w 0x7e40478bfb03c2 0x107c054c0a7014a 0x1a403580c50d56 0x9fc49e833900c6)) (q (w 0x205a065c3210df6 0xf344ed8267028a 0x1f9c3f6854f0a96 0xc441198b9681af) (w 0x193c32c863d0782 0x5fe19d835f0c46 0x18c03580a90d55 0x14dc29a80cb02fe))) (q (q (w 0x1ed43b78517006a 0x38419080bf0df6 0x35c215842d083e 0x4c658827f0f22) (w 0xbcc11986aa8153 0x4c054811d0252 0x7840428b2e8153 0x29c052808f0122)) (q (w 0x1bec031806b0d56 0x5fe0bf83388197 0xd429b85350195 0x5fc03586ab0252) (w 0x145c06b842d0856 0xc8405f87b50ede 0x15fc0098cb10f22 0x9fc05485a70b02)))) (q (q (q (w 0x1c9405f87b1099e 0x18439f8cb101c2 0x91c5fd40358026 0xf0c04880a50232) (w 0x18c03586ab0252 0x35c20f842b02fe 0x38401a897706fe 0x1ed43b7827f0a2e)) (q (w 0xc8439280bf0df6 0x184658873f0f22 0x2b5429e40358026 0x83c10c830708ce) (w 0x167443d829307ba 0x9dc267855717f6 0x38458d8597119e 0x1bec15080cd1266))) (q (q (w 0xc84009806104b6 0x1ecc01a80130f22 0x2b3201ac0430026 0x68c16782cb00d2) (w 0x5cc5ae8b611562 0x47420f8bec8087 0x1d5c2be82f301ae 0x1ecc3dc82350086)) (q (w 0x1e4439f80130f6a 0x4c03085cf0e4a 0x107c0844043806a 0x96c50183c90fce) (w 0x263c4e5875709ca 0x15f43d984530f62 0xfbc0488ccc8153 0x344164841f0232)))))) (q (q (q (q (q (w 0x1f9c2368129085e 0x1aac336828d0512 0x15342a5844b027a 0x13a403580690bb2) (w 0xa6c558847f0346 0x1dbc0b9892f16c2 0x4c3af82350642 0x16ac02180a904ca)) (q (w 0x1c943dc87910b9e 0x128c00987b300c2 0x39c14e4035806a 0x16b41f085508087) (w 0x2a622689cb1722 0xb44570824f0f22 0x154c14c40bf8026 0xb8426b890f1676))) (q (q (w 0x258c0b58b811826 0x3843c882a30df6 0x47c68540cb8026 0x135c12282ef0a7e) (w 0x5ac1498c130592 0x1bec4e5896309ca 0x25dc36687910546 0x2fc3ab80e10196)) (q (w 0x265c55540bf8026 0x32c14280a88197 0x1d5c16880a992c6 0x1e444b1816b1826) (w 0x334152884303a2 0x4c37d80bf0e7e 0x2fe00987b102f2 0x32c416880a90f21)))) (q (q (q (w 0xd8c4df40a98026 0x3d206bc9e7066e 0xbbc157800701fe 0x181c128826902f6) (w 0x192c1a589290c32 0x10ac2d680d70612 0x304c16481e31722 0x824278816b1702)) (q (w 0x66419089cb12c6 0x1e443ab86fb0f6a 0x32c405485170b12 0x35e00987b1017e) (w 0x1cfc0668aeb1085 0x1d5c15180e101ae 0x2fc3d886fb0152 0x34442d240a98026))) (q (q (w 0x46a05fc57d0b42 0x39e11c80d78a3a 0x1f605f807d12ed 0x2fe00986fb19de) (w 0x2fc39f80cd00f9 0x1e444e584e501ce 0x1ee422686fb0332 0x1ec401a800b0152)) (q (w 0xf94584407d8026 0x139c4d082d10b72 0x2a43dc807d0f7a 0x4c3d880350016) (w 0x1d5c37d8c0080fb 0x2eac3c840bf8026 0x1ee403e80bf0f7a 0x1ec401a800b0152))))) (q (q (q (q (w 0x2abc1a5407d8026 0xb2c555838f0796 0x258c07382ed050e 0x1b143da800b1396) (w 0x2d0c22687b91866 0x1e4400987b1049e 0x4c00580a90332 0xf2c557866a817f)) (q (w 0x3d614387ed1556 0x34408f812f0d55 0x39c07a80cb05e2 0x2c0cc89cb12c6) (w 0x1b343c886c50f6a 0x1ee405f873f019a 0x2a42e785ab0f62 0x1fb205fc00b0026))) (q (q (w 0x172406880e7883e 0x5ac172856b0526 0x1e444e5896309ca 0xa8c009857d0f62) (w 0x1f42e780bf0eae 0xd400580130152 0x177c0398a6e80fb 0x2a61658b670c42)) (q (w 0x1a5441f80c71085 0xa7c5748831140a 0xb845a240bf8df6 0x293a05fc6fb017e) (w 0x3d665887bd150a 0x204c2828c6f0561 0x32c43de8a4f01ea 0x3d6132849d099e)))) (q (w 0xc841d883110671 0x14a408f806d0f22 0x7a42f4863b0136 0x175c2e985df0462) (w 0x213c13380b90152 0x2c22a8199037e 0xa6c12782cf0f6a 0x36c0130d9a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1491011),(4,2555860942180513008015369606545454),(5,67),(6,125906229469331),(7,1805979735667294212),(9,16979337303),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80273342496796),(25,59380405968901),(26,139103657328727),(29,13221855373),(30,846777897163571333),(33,9076653868811560468615),(39,423386197420032007),(40,1148518522240155798),(41,56631426015279),(43,17614238573116594006839822205619388460),(44,609123930057022716586863493161),(45,436899197472735261),(48,140754468274263),(50,418865005472260125),(54,5132016657343150628221893967536181),(55,79792683087193140900184068),(57,14647106643980540108804),(62,1139537164863594583),(63,1031427680908943508),(73,1108012517094187151),(74,122059683528839),(75,1126021967399051451),(76,4888516331427128422211278550925446),(77,1819516378978639904),(78,279806488733480985624857468960),(81,120960373522613),(84,144296839149656701945826493130459018575876),(86,28412966742125985145077764),(89,14161494171),(95,1139511323186765920),(98,31133308234815862023962628),(101,3800421132488084480022),(103,990907379897245829),(107,2292187139034410029665606368034832),(115,1004359347591520278),(121,1148557009375502556),(122,76473450452686055160938549),(125,17614299425299583302691257629165535298),(126,8523251546600273920150),(131,9445881521099398504670),(132,1148555359906676919),(134,1080967826297438376),(141,31133049948873632766033936),(144,563003284634443793),(149,490936345016475718),(150,7748474781954932375699),(151,815244451354149009),(152,842270996920696979),(153,74357498236005667568926854),(160,31133049917338537957695492),(165,34088551882793),(168,846777347407683732),(169,10773348923201055662084),(170,10773389486384832880644),(179,810742502202318980),(180,1026915284316102788),(186,2292174757820628446446961331273757),(187,6789163008829625171984),(188,633901773564562883203885170775),(190,140203236188329),(193,6789194548878142374023),(201,819750800968704134),(202,1035923583082487942),(203,1035927981531652230),(215,833265998501306502),(223,30240126771205),(224,2150187974379776882291625731211270),(227,16107003984),(228,21104009729205490008553709455664406569),(231,1806001728584532012),(235,126112335646474244),(237,563003284902903825),(239,14610298722576773791788),(240,102266259734690),(262,8032106581893267862889342724923406),(264,17614035669783629415025215150672199684),(270,125906363785349),(283,594280436058770428981498159121),(288,8892168410377017901201),(300,2555860942180513008015369606545447),(309,30240126828564),(314,311994441502579288907440308268),(321,313080715180081920597080500675855549800514),(329,855785096552431766),(333,56630687752199),(347,88859848212345678522023959),(349,1108009767241474203),(350,2751725585),(363,17614218290707897049534109230584750124),(372,2150173130585465929247142105587733),(378,80273342496835),(379,6235666084640703561780),(381,5172623582532897940802930366758982),(382,224307217989731),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(392,1459221259950268420),(396,125358017388676),(399,508963389319012425),(404,463926292795170823),(405,11953940563712092479558),(406,13826056326),(408,67627347927078),(416,495452590302748710),(420,212945636320753039272520499204),(421,15053020595190753755202),(423,923326993851793540),(424,932334193106534532),(426,53330475032593),(427,986377388634980484),(428,17614319690372888063741565640026431525),(432,418877101442646084),(437,98531217785703672605704233),(438,4169419074803425943564),(446,626473225859542464711159578671),(453,38387453479846891496267846),(455,1842030525603495980),(460,62871780364717739512963101),(465,103366240501814),(479,508960089374457885),(487,1801492083522560018),(490,76473118411300978417803400),(493,584376917884796147473245946020),(507,62128782958640),(508,15053110685878018891834),(522,262472305979671133941301526556),(546,38085258972461381534007340),(553,15436906723),(556,4501460462632102674469),(583,1071984270166769830),(585,68726255394893),(600,441403896880578610),(601,572025877991931983),(603,391858250309730311),(612,13429734148748914294828),(613,37480832969660160073408558),(618,631425891382851629070188150880),(622,8449626711987856973988),(624,307041169708493860410606764060),(625,1135039063399170220),(635,13503584177088541540398),(637,13503584177088541343790),(638,13503584176538181550126),(641,74357830281905344559308966),(643,30240126902313),(648,4868370109736605151514842136494226),(649,1144046262788087982),(658,8523251547150365376678),(668,3020234784),(669,4868365157371431760865124499595293),(688,124809335308436),(700,8523726907),(701,9408924972660920434886),(707,1144052860663316666),(709,563017031214809165),(715,135252212621474),(721,418863904819781661),(724,3726584616046985289734),(735,75321446023236),(738,1153061708313116862),(739,125355601207437),(745,1751936540138848260),(746,70126220757660545743331415),(747,1769950938648330244),(748,1787965337157812228),(749,1080989263283986504),(750,1751958533056086060),(751,1823994134176776196),(753,1842008532686258180),(754,7748447747163028619411),(755,2656412220204165152772),(759,3350793),(764,3318037),(765,3350805),(767,3252503),(770,1842001935952134150),(775,3219749),(776,3252517),(781,3350823),(782,1769972931565568044),(783,14352044320389790793794),(784,1783483730447679532),(785,14499618272979467206722),(786,1819512527466643500),(787,9408695262688423854230),(793,6789122477538799657095),(798,3252549),(800,3318085),(802,8449433037410657386641),(803,3318087),(805,14942340130748496445506),(806,1148557009375518910),(807,14610298737421724516418),(808,20771662150582959212619514817561116678),(809,563000534513369133),(811,2271892347914856037619194541916176),(814,3318097),(817,9224412492627606724791),(821,311992929976338370547801489474),(823,3318111),(825,80273342496875),(826,756685010740740136),(827,277331515939669825596911108140),(828,1026900988382969956),(833,80273342496840),(834,1134987379439861884),(837,1143994578694602878),(838,1080944183911415920),(839,80273342496854),(840,819735405523927094),(841,1035908187637710950),(842,80273342496864),(844,138003474841748),(849,9408924972660920205478),(857,454889953395261445),(866,508963389520404559),(867,810728206269186100),(882,8781695141208258961583),(884,75321915809860),(885,55529901039657),(887,32040260759357278010900486),(888,490936345016475656),(892,824258248953725061),(894,572025879535558743),(896,88255274414892394825711620),(898,1148555906038276244),(899,4612122907725564977169),(906,68726255132717),(911,262463237560086321248075939846),(943,69275675443252),(948,8560329705973257527462),(954,76171218997790647896055956),(956,1153061709319733421),(957,71335183677961894706446504),(958,7584178217),(960,572019280922140745),(962,88859848225856477404135430),(964,77075810226508334890238102),(980,22542538678277),(987,26391030702085),(993,1135008823070654518),(998,29140078370836),(1003,490917101146767368),(1007,1148550411634647238),(1011,463922444504809545),(1012,69827377741886),(1014,463922444504735766),(1015,1157565308946219104),(1016,1071984270166614182),(1017,572024230469492798),(1018,67624126308374),(1019,51682885394454),(1020,34088551882774),(1022,10134519894),(1023,10000318560),(1024,60480052568134),(1026,13540387581146570522690),(1028,9372085527155850346583),(1029,1148519072331514006),(1030,1148519072331612310),(1034,69827176415287),(1036,9999646748),(1037,3173137230899041058820),(1043,139647976980532),(1045,262470492037476332793191841836),(1046,103366442524819),(1050,101708449873960),(1053,105015844151461),(1055,7010591510958125162646),(1056,1148522920622260386),(1057,76471347307691621823561876),(1060,1148519070989205558),(1061,572010484828921878),(1063,3691421716),(1064,68727664812061),(1065,68727060865116),(1066,8523849820),(1067,69822679760934),(1068,55528894382121),(1069,7674566190327542120583),(1070,8389361715),(1072,6509953041),(1073,7584096273),(1074,572010484829143110),(1075,508960090515644448),(1076,4685981954812271992861),(1077,2271904730338006202848682145497134),(1078,90712930852902),(1081,53332622778385),(1082,34088551882790),(1085,1139514621721690274),(1087,454892702644117542),(1088,115461875466333),(1089,310770916827136005),(1091,9408974522152426127550),(1092,67103426624814250410000526),(1094,563012082606932016),(1095,3691421732),(1097,67627213692964),(1098,828762948898160788),(1099,62129655382057),(1100,463926291520200745),(1103,99516138307731),(1106,508960090381533216),(1107,1148555905367113890),(1110,30240126844950),(1111,68727664943149),(1113,4686036011753440526385),(1114,7583637536),(1118,563017029805252677),(1119,563012082606874641),(1120,846777897297813668),(1121,631419546256495266526410383522),(1122,2743250304427259587131208755761746565124136980),(1123,53332488560657),(1124,508960089106333764),(1127,828761849185280148),(1131,9408965512754617868478),(1132,1148553160883396798),(1133,9445881522749001547966),(1135,277332120402588641210264829996),(1136,38387896282777701094899756),(1138,391851654179504150),(1139,1044961022799282309),(1140,47833453846550),(1143,1002769214664167622103538352160),(1144,1564704),(1145,68725651185684),(1147,121502545084448),(1148,69827377766429),(1151,1126035161940942995),(1152,1148553160883421371),(1154,62871669684270893737582734),(1157,1148550411634647206),(1158,67626274054214),(1160,9298019301845659697300),(1163,60480052420678),(1164,495452589698629654),(1165,8892267488468502978696),(1167,631419243840446821342454792354),(1168,247607957088679772347728805894),(1170,60480052568102),(1171,609126650177158998776142250116),(1172,314470321470415540720478142508),(1173,56630419439654),(1174,55529028624425),(1175,495452588557656105),(1177,101167217918116),(1178,69827377872990),(1179,68727664943205),(1180,9076870067985174544455),(1182,391853304319385607),(1183,990873288660639780),(1184,9445872513900143747260),(1185,572025879736934494),(1186,10134519862),(1188,1022418282630906004),(1190,69827377856604),(1192,8523224525002509566087),(1193,495452589698654246),(1194,138551150108844),(1195,8449437547608159715461),(1196,9076626847213997645974),(1199,508966136420106257),(1201,463926292795432998),(1202,1080961229026295973),(1203,1148555360443424943),(1204,69827377872958),(1205,17114259637),(1207,77380661402821424854696098),(1208,119989355976491107170304004),(1209,828761849185247365),(1211,139103053660256),(1212,463901001544704022),(1214,563012082606710825),(1215,508960089106317320),(1216,9445881522749001416894),(1217,91812442480676),(1219,123314603042287727034376258),(1221,495452590638030889),(1223,3800484190580187258921),(1225,47832917008403),(1226,572010485097168925),(1230,104465886945415),(1231,463924642386993193),(1233,69822679752751),(1234,391843407506776071),(1238,115461875015701),(1239,2064491),(1240,69827377897573),(1241,8389484636),(1242,495452590436966473),(1243,563003834994483255),(1244,8389361723),(1245,69827176046639),(1246,40134926172177),(1250,90712461066248),(1253,495452590638293065),(1257,572013782222954537),(1258,30239858483222),(1259,66496380738436621734060102),(1260,1026940575633997924),(1261,56631425687559),(1262,463926291117498400),(1263,59380540940324),(1264,463924644064911433),(1265,463924644199129120),(1267,59380540940356),(1272,8523595835),(1276,572024229395554336),(1277,68727664844845),(1278,8523309088),(1279,68727060865092),(1280,108312969494662),(1282,100615448461408),(1285,10846928735012546469897),(1286,101167352037439),(1290,1148557009375109293),(1291,8892262985418631422092),(1292,9297839136966555172918),(1293,2271899778577775274351287710793772),(1295,77078097884011944036024486),(1296,1819512527466668073),(1297,8892375605650314944687),(1298,119860593524822),(1299,68726255485005),(1300,38085074311363111413989420),(1301,3959873568),(1302,9408947493957323702462),(1303,2576128491365168170659189658861612),(1304,56631627382820),(1305,563017029805285453),(1306,463926292258414633),(1308,572025878663061559),(1309,436891499951816733),(1311,68725987065885),(1312,8412706209390170570900),(1313,122408425186410819356295234),(1314,69827243204646),(1315,436900846203641888),(1316,12913288357382778961998),(1317,77078245480477032680317118),(1318,131955422757063),(1320,9076626847213997441172),(1321,1130504673687797908),(1322,17614238560735380151456110419145769004),(1323,68726725247067),(1324,508963386433019940),(1325,1153061709319905485),(1328,6493974569610130817159),(1329,68727664812118),(1330,563005485335814217),(1332,52232104517700),(1333,2990405),(1334,56628540227631),(1335,463901001544548359),(1336,56631426162767),(1338,14462814868921438027822),(1339,131957436235919),(1340,7674638256168252850309),(1341,3020161041),(1342,8389361747),(1343,5192928283521803777459652774052014),(1344,563012083211083824),(1345,391858251249369095),(1348,72846230123373860933148820),(1351,120960977502356),(1352,463922444504735782),(1353,455617246613719975830416310335),(1354,455617247499303311754627047497),(1356,8892375604550803300525),(1357,1085497268072390820),(1358,450660955346235410771977764998),(1360,9445818464107209556049),(1361,57430765657755208846180360),(1362,1134976383651856436),(1363,436899747497435168),(1364,68725651120160),(1365,463918595878494230),(1366,9224480049372071608498),(1367,508962288800735305),(1368,47832447107091),(1370,633902377990552182424973082774),(1371,13503584176538181550119),(1372,427885400209014792),(1373,828744804741554312),(1374,6510067741),(1375,828755250236260497),(1376,1085497268072390852),(1377,1148555359436914863),(1378,72846488539946319787458735),(1379,1139543212379906212),(1380,945863686035071101),(1384,131398552535110),(1385,6308945987),(1387,9999654962),(1388,3221463057),(1390,8523276336),(1393,62129789542417),(1394,1135039063399170237),(1395,62129789599785),(1398,12818587677),(1399,62128916865053),(1400,828755250907349127),(1401,631424986976139899957829845014),(1403,950360688592978068),(1404,824241753930367072),(1405,68727060865060),(1406,10134519904),(1407,9335097462319832539309),(1413,2576128491667288936085707345477676),(1414,53332622811168),(1415,252559716987521837668862312452),(1418,262463237744553761983627837444),(1419,17115798285296357108853676720672382980),(1420,1652857348336697348),(1422,51131451678741),(1424,71939646596753318401589398),(1426,1134986279256858705),(1428,423386199232208969),(1429,262460819745340580137078677510),(1430,508967237542551600),(1431,119860593524832),(1433,1819512527265275936),(1434,436896997912944708),(1436,243207025671061508),(1440,12685050031),(1441,55528894382125),(1443,119687567288493311217205314),(1446,734156016010969188),(1447,572025879736934462),(1448,138548599619708),(1449,572025878663061566),(1450,13826056329),(1456,463901001410486280),(1457,309519165997544756919495245870),(1458,463901001746030614),(1459,1819512527802261548),(1460,463918595744276548),(1461,9445881521099197178046),(1463,70126220505421030774784055),(1464,549493036447842323),(1465,1062975421308764293),(1466,51682885427219),(1468,12282405028),(1469,1135026966690889852),(1473,11073396786),(1474,262470492037476332793527459884),(1475,391858251249393671),(1476,1085493417432424617),(1477,572013783363805225),(1479,360328107061862407),(1480,4685936917166730846270),(1481,2150190453584401461496005454520324),(1482,1148518521837527202),(1484,1153061707239063735),(1485,3726634152344351547433),(1486,3800452665382795665449),(1487,262473513614020486333089488900),(1490,8523849836),(1491,21104030009139818081447655068085469228),(1492,77078356138423477673042082),(1494,495452590168531017),(1495,463922444504735795),(1496,454917443333464069),(1498,7583809577),(1499,3959857188),(1500,34088820334630),(1502,122407539720160235898421252),(1503,572013783632502857),(1504,55528357437448),(1505,140200551743650),(1507,17613609726801645310645872814238875652),(1508,68726725271643),(1509,8389492795),(1514,8523276320),(1515,2292174755704676234238832587186220),(1516,8254824484),(1517,262474118076930293647676858374),(1518,108308271325257),(1519,1819524075560099884),(1520,247607957420734679771917729798),(1521,68725651185700),(1522,631425893485965109306351435924),(1523,391858252457369607),(1525,9261310487120478986302),(1527,10804756496),(1530,1153061707239112815),(1531,1085469776657326242),(1532,14315123785353289572356),(1533,105015642783906),(1535,119860593524764),(1537,1148540515157377120),(1538,140202699489376),(1540,62126098341920),(1546,572019281996046398),(1547,59926940893229),(1548,110621398517234025747824702),(1549,8523825199),(1552,1842034377115516977),(1553,9076843046387410321542),(1554,628947897750361596845895303334),(1556,16949421679317904687820941075666845700),(1557,9335097462319832473769),(1558,490934695480574020),(1559,9335137994716478775460),(1560,495452590436704303),(1562,2292164849161604518157858751168516),(1563,62129655373872),(1565,1139543212245295273),(1567,1148549312122773638),(1568,139648111247486),(1569,831929559901757939104627621921),(1570,77078097870495643770126498),(1572,9076626847213796245651),(1573,100615448461384),(1576,17614360195764928077432756408097587204),(1577,37886669411994604057291361369046310985),(1578,262463237929061735117369688068),(1579,74357719596934552553308294),(1581,1044962122512277637),(1584,436889300593090577),(1585,9445881522749001294014),(1588,8560329707621518287023),(1590,9445881516149313994914),(1598,9408884439714383716527),(1599,29140413947945),(1600,328789163828887559),(1605,140200082071718),(1608,124807321936041),(1611,319785261900906500),(1614,631419546256306113692793381026),(1620,74355948493304303358869558),(1621,8523233532201361793186),(1624,1157564208629399648),(1626,8191286718314249896081),(1627,1139536614974398628),(1628,62127776047141),(1632,3959857172),(1633,2150158270771006118239078789251092),(1634,571983915489803958286568579094),(1635,609136323133165828765366542398),(1636,29140078297108),(1638,125908712800453),(1642,1747451636101980164),(1643,9408911430521795690641),(1647,51683154124822),(1651,28412966737622385517707268),(1655,9999671349),(1657,54432134520902),(1660,1126035160598937763),(1661,9408979012556504391863),(1668,1153061708514320559),(1669,1085482423053713424),(1671,463922444773285961),(1673,65894242622850078675615876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2738362 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc07fc3170d29 0x32440ac84db11fe 0x15ac2be86fb172a 0x1b43ab817b933a) (w 0x2f82036c0130592 0x66412789930536 0xb940bd417f88aa 0x1ef4036817f0eae)) (q (w 0x4c07a800b0f72 0x1202036c03500fa 0x26d207ac919050e 0x984098417b8a8a) (w 0x30ac23481e11402 0x324441f87ff185e 0xa8c0708131933a 0x1bec16482d10eae))) (q (q (w 0x5fc267849d0026 0x127437d813082ff 0x6f2098c2a3099e 0x2e240ac83070b7e) (w 0x4c416d8bfb17ee 0x5fc3ab82a301c2 0x4c19086fb093a 0x191416887568263)) (q (w 0x1aac2a2816b0fe6 0x139c57189b50902 0x1e4419081310f72 0x1f401a80130df6) (w 0x60a036c06d0016 0xc5c2e486950426 0x25dc59783dd0866 0x26d2098c2e712ce)))) (q (q (q (w 0x1ef427382d1182a 0x15642af85650262 0x32dc17b82791086 0xa943c887b91292) (w 0x3461d815d019a 0x1b422a86fb0e7e 0xd6009803500fa 0x1eca036c0bf0ead)) (q (w 0x1ec201ac0350026 0xd6203ec013125a 0xfb41e5893f063a 0x50c62a40bf95e6) (w 0x35414381a30292 0x2dd4520835d017e 0x259c165841f0866 0x7fc561850d05ce))) (q (q (w 0x1dbc2ce887b05da 0x15f43d886fb0f6a 0x1fbc11a80350ad2 0x4c3c8872500c2) (w 0x123402f832c817f 0x29041ba85610916 0x4c62b484350866 0x14ec2b18b550915)) (q (w 0x137c178827b014e 0xb240fb81f103fa 0x2b0c48085c903c2 0x139435581290262) (w 0x225c291895f074a 0x15f437d85a70972 0x1fbc11a80350ad2 0x129406687250f7a))))) (q (q (q (q (w 0x4c3c880611962 0x171c4b283988263 0x1fc4247827b149a 0xbc408e80950326) (w 0x10d44b385c90592 0x4c420d89770a16 0x129413f80350ad2 0x3343f78235017e)) (q (w 0x32c42be807d0e7e 0x4c3de872500c2 0x16203ec0130d9a 0x8d43d882e501c2) (w 0x15a403e875f0eae 0x1843de87ef006a 0xd202cc0130e4a 0x1f62d580131012))) (q (q (w 0x1c943d881c918a5 0x173c28b85890f22 0x16403e80610b56 0x16ac404407d8026) (w 0xd40098059017f 0x1f43ab856d0b2e 0x16600986fb006a 0x1f62cd8ac510f5)) (q (w 0x188420f807312e1 0xb2416582cf1302 0xa2c1148c288263 0x1ee4098887505da) (w 0x1ed43b7847302f2 0x1ef42b480590332 0x1cfc1278b43006a 0xb5a098c0130f62)))) (q (q (q (w 0x25c45c383f70796 0x18842ef836d00e6 0xb3c5b380650206 0x6fc17682f30596) (w 0x213c05c824f1686 0x11c55c882a80cb 0x25c414683cb155e 0x188406a8b870646)) (q (w 0xbbc04d82cb0bbe 0xa2a081c24f1686 0x40c17588751852 0x4c43f780650452) (w 0x1ed43b7803508e6 0x1ef43d880590332 0x213c05c81bf049e 0x1e42032c0130e7e))) (q (q (w 0x1d5a032c0650026 0xd402c806502fa 0x4c36680130f7a 0x1960098035017e) (w 0x2fe08f8cd70d55 0x8e410f808f0d55 0x135417382f30442 0x210c0c2850d017e)) (q (w 0x4c37d80cd054a 0x1ef40328059006a 0x56c34a40bf8026 0x4bc11e81b301b6) (w 0x47c57886ab00f6 0x210c0c28bd5023a 0x1bec01a80cd054a 0x16405f806d0026)))))) (q (q (q (q (q (w 0x4c36680650026 0x10e0c8804280b3 0x2e413382cb0421 0x1edc366824f05da) (w 0x196009884f0f6a 0xafa036c59b0ef5 0x24041308905021e 0x78412583a509ca)) (q (w 0x136426d85290a46 0x31f403685a70972 0x172c2b4857d08a2 0xf9c64b8af280db) (w 0x45c1e4841f0b76 0x2fe2b482b30cc6 0xc5c17f807114c1 0xb140f981f908de))) (q (q (w 0x2d042cd810d017e 0x16422888ff0b96 0x4c404857d0ad2 0x42205fc03501c2) (w 0xf7427283d11806 0x12e426c84650a46 0x1aac03680bf0b4e 0x2e408e811f0592)) (q (w 0x1bec02c82f305da 0x1edc03287570afa 0xd440487ef046a 0x4c392873f00c2) (w 0x40e05581d680db 0x1b6009806d0d99 0x38405f837d1189 0x94c16481450d56)))) (q (q (q (w 0xbb4136811d023e 0x1ed43b782f304d2 0x8d42b4857d0df6 0x18401a88090fde) (w 0x4c3ab87250e7e 0x19403680bf8d9a 0x1cfc03087ef046a 0xd400988090e4a)) (q (w 0xb2421a85c880cb 0x15f44bb850b05da 0x33bc05f406d8ad2 0x8d40368065016e) (w 0xd439f88090fde 0x196009872500c2 0x23c1d286e9013d 0x2a72036c87b00fa))) (q (q (w 0x9dc0f0818f01de 0x169c2af858117d6 0x8cc355812900da 0x32c439286fb0442) (w 0x11a4183803b05da 0x125c26782d115fe 0xd402c84511962 0x9fc009806500c2)) (q (w 0xc0c06f81128077 0xf740b283d30166 0x10cc5978ccd196e 0x259c5618093023a) (w 0xb0443d82f305ce 0x19437d805908a2 0xd42b4857d0026 0x30145618c4480db))))) (q (q (q (q (w 0x136426d852309ca 0x15a403685a70972 0x1ee42e782350afa 0x1bec02c80350076) (w 0x4c3c8872500c2 0x256407183028077 0x165443d856711fe 0x8742b6825b0542)) (q (w 0x1bec22887570746 0x184032803b00db 0xee009803500b2 0x8841198d0b0a79) (w 0x32c424b850115ba 0x25412f80fe80fb 0x58c08e83db08de 0x240416481e105e2))) (q (q (w 0x142c60289670b92 0x1ee42e782350ad2 0x16642ce859300fa 0x1b401d841b12ee) (w 0x1bec01a805908a2 0x4c392806500c2 0x2cba01dc065019a 0x17242cc850b012e)) (q (w 0x32dc2358c0512de 0x15a42be86fb08a2 0x93c5c182df03b2 0x1860098059006a) (w 0x1843ab82a31939 0x1bec39f88091186 0x114424c8c2b0026 0x1a52030c03500b2)))) (q (q (q (w 0xa9400683d500ea 0xec24c8c5b00c2 0x4e01a80590026 0x2dca01ac9390671) (w 0x53c133403b82ca 0x264c14580d5161e 0x71a02cc24f10ea 0x11ea030c7d5076e)) (q (w 0x1e5a032c4ad0956 0x12ac23e406180c2 0xa40d1406d895a 0x25e0b68bc680fb) (w 0x2e7a059c4b90b19 0xd9c26440bf805a 0x29c41c18cf281ff 0x122c02f8192821b))) (q (q (w 0x4dc655410f891a 0x242a089c451092a 0x339a08bc7df00be 0x3dc16340ad815a) (w 0x5b606d889f0263 0x10520bcc4070695 0x10ac21682af0202 0x5f63f48b0b1472)) (q (w 0x2d8a0bfc3bb046d 0x1cf20c7c5750ae6 0xb442da41bf8026 0x71e009868e838b) (w 0x4ec09b801b1845 0xb445b786fa8393 0x15a42b687170d22 0x5438186f70392))))))) (q (q (q (q (q (q (w 0x1bea0e4c01f0036 0x1c4c3f481cb884e 0x29945a641cd8026 0xa24100882b16c6) (w 0xbb40f381090d22 0x15142b985c90592 0x163c2c885490ade 0x1c4c38486ed1372)) (q (w 0x7c34585690026 0x75638180150036 0x7ae1e583f107cd 0x2f5a0f8c36506c1) (w 0x126c33c870f0e2a 0x7c51086df0932 0x1bb4325801b002a 0x147c19541f58e12))) (q (q (w 0x20644eb41fd8976 0x2e6c091843b087e 0x2d3424d86750df6 0x7d45e581fd0d1a) (w 0x18f420282ed05de 0x7ac37681f10c9e 0x1a2c2b484950636 0x1c4c09b813b0e06)) (q (w 0x5400f801b0026 0x38402841ff8e12 0x4e400f82cb0d22 0x84609b801b002a) (w 0x3441f6843b0cd5 0x1bb40ee801f1112 0xbcc1bf83530e12 0x7fc164821103ea)))) (q (q (q (w 0xe7c0ea81eb03e2 0x15a424a831b0736 0x1c0c09d81370d16 0x7c00d80130e26) (w 0x3f20eac37f002a 0xb241688691128a 0x4dc09c81d5039a 0x7c0e486830e06)) (q (w 0x5f207ec01b002a 0x79c1b481f504aa 0x10b421582ef1346 0x20541688add0b1a) (w 0x1c5c348857110aa 0xcb424a85690ada 0x1bdc009871301fa 0x1c24376813b026e))) (q (q (w 0x7c00d80150e06 0x126437f40fd8392 0x2b9c29086df0976 0xc4c2c18cf882fb) (w 0x148c25c846f199a 0x7c24c8675046a 0x4ec09a801b002a 0x2f2c2b981f4839b)) (q (w 0x19e425d89370a46 0x5f41d883a9039a 0x7c27f850b0e1e 0x1214272801b002a) (w 0xb44654869082fb 0x5f438b89690592 0x121437b80130e26 0x1a0c0e480fd09ca))))) (q (q (q (q (w 0x5400f81370272 0x2a0207ec7030036 0x4d4235417d846a 0x72c51741c98276) (w 0x272c26384f309e2 0xda425c81c90cf2 0x15c442a858d03d6 0x1c4c19087090dda)) (q (w 0x5400f801b0026 0x67c0db86de8397 0x14f41d2833b00c6 0x73609b81350442) (w 0xb644f082870fd9 0x1874344863109f6 0x7341768211071e 0x12e425d84c70d1a))) (q (q (w 0x72c34583210e12 0x258c10484e5089a 0x6c00987131396 0xada0e6c015003e) (w 0x193c30c814300e6 0xf9c1c6864b1056 0xc342a385731556 0x279c2c68bcb08be)) (q (w 0x258c5328209039a 0x1c24376844d1396 0x73600987130642 0x145c4da825908fd) (w 0x15142b981f114e2 0x16342c8833709c6 0x11b425c83070626 0x72c0e686ff0392)))) (q (q (q (w 0x1bb409d813503a6 0x4c38983210e12 0xcac1db866a8393 0x187c343863b09f6) (w 0xf9c104838d0c96 0x15cc0f889b508fe 0x16442a285470ae2 0xc8438486ed0b1a)) (q (w 0x1a2a0e5c0130e26 0x3142d8894500a2 0x67c034869105da 0x1a3424e867502e6) (w 0x72409b81390a32 0xc1c19c8047066e 0x4d40e584b908de 0x3f419086ff0276))) (q (q (w 0x7c00d80150d06 0x4de21c86fa818b 0x15142a5858f07ce 0x11bc183833708f6) (w 0x4ec09a81cb0972 0xc8400987130dfe 0x7ac21c8656833f 0x19d42c783e700d6)) (q (w 0x11fc24e85450a96 0x67c28c80c50d1a 0xcdc19c8363021a 0x72c25c846f060e) (w 0x1bb409d81350dfe 0x4c38983210e12 0x7c07e86830392 0x163a062c01b002a)))))) (q (q (q (q (q (w 0x4de0098713026e 0x11cc2b885730505 0x131c51782828277 0x163c2c6813703d6) (w 0x1c24376810d0276 0x1134532832108e6 0x1c4c4e589630412 0xa9449941378026)) (q (w 0x189209cc1350272 0x116c0a685df1796 0xac0a0888f0172 0x4e436386ef066e) (w 0x4dc19d80470942 0x11cc22a849f0a2e 0x1bb438483210392 0x3144e589630412))) (q (q (w 0x4c38980fd0d06 0x4ee00d8015003e 0x18541f583cd0bad 0x1bbc09d8a0b162e) (w 0xac02381390d8e 0x145c09b833b066e 0x128424f82090332 0x115422689cb12c6)) (q (w 0x1a0c19081c9018a 0x5400f87090dda 0x31607e84730036 0x1a3a07ec12317a9) (w 0x6e00d8015003e 0x4de2be85cb1281 0x6a09cc3871055 0xc741f6401b818a)))) (q (q (q (w 0x12e4666846e818b 0x5062038a568277 0x15c416888b315b9 0x22bc0a68bd8833f) (w 0xf2c5e483e68393 0xedc21084408397 0x4c2c78684839b 0xd5c1a78351144a)) (q (w 0x10445ff41d38036 0x2894009868503a6 0x6c1ab834f06a2 0xd5c1a78351165e) (w 0x2e0c23741d38036 0x164425c84bb13b2 0x4c34282ff060a 0xd5c1a78351144a))) (q (q (w 0x7560e985490036 0x1b1c066841d07b9 0x4c18182ff03aa 0xd5c1a78351144a) (w 0xc0c44081d58036 0x1b1c56b801b05fe 0x15240ea84050146 0x6c17f830303a6)) (q (w 0x7562a383ea83a7 0x77644f83d30575 0x7d61fb84ed1269 0x7fe06e80e30d1d) (w 0x84603a80790d1d 0x85e226805313b9 0xaf2112c85d10b1 0x10943254231824a))))) (q (q (q (q (w 0xebc2068448846f 0x90e11a81a2847b 0x96604883c30141 0xfb2139c4d108d1) (w 0x79c17942ab884a 0xaf622887688563 0x1a2a15fcb1909f5 0x55c0ad815102da)) (q (w 0x1ebc009874d104e 0x28a4158858c82a3 0x54413382510a92 0xbcc101813d0fba) (w 0xbbc1648765133a 0x5463d780130fca 0x1e7c35c87070f79 0x209c0ad8c41025e))) (q (q (w 0x1f9409e888f0e9a 0x5460a887af0026 0x28fc4dc83831055 0x10442248a3b00b6) (w 0xbcc111822b0f7a 0x1f740a887330f3e 0x1ebc00987e50f16 0x48c3de41518db6)) (q (w 0xc420a8c1510db6 0x95404b416d86be 0x8b611685288583 0x122c246805f035d) (w 0x159c200858680bf 0x45c19641af8576 0x18f419542d78fbe 0xb6e4ed8a6e85b3)))) (q (q (q (w 0xb7e2d3852d0b49 0xe9c2d98389066d 0x1c442d42e18852 0xbae2e58a5a85c7) (w 0x16d217bc535014d 0xb441aa42f980a6 0x17242af8294861f 0xe0408643238ad6)) (q (w 0x22bc2a48c7e821b 0xcce25c8ba4865f 0x116c07f8a6b02d9 0xa0a07fc03103d2) (w 0xe6c525428388e6 0x48c36c4335865a 0x9dc14885e4867b 0x86c14e429184b6))) (q (q (w 0x15b40c686e50437 0x4ce09987688687 0xd162b684510032 0xad41a280c70521) (w 0x15b41e985670576 0x9ea148c25b08a2 0x58c23581fb018e 0x96c228818d03c2)) (q (w 0x9ea00fc291003e 0xa460b1846b03f6 0x15b400c801f0265 0x9cc00e401988a2) (w 0xae42b383d1199a 0x1224196805d053a 0x288c54c81e104b6 0x14042b6801b08a2)))))))) (q (q (q (q (q (q (q (w 0x11b447382fe803f 0x133c56486848267 0xc0c27f81511402 0x12440c8813302ca) (w 0x6c2288019003e 0x4cc50084690ada 0x114400f84910322 0x7e2b6801b0032)) (q (w 0x64418081650265 0x64228848d0916 0x1a32139c56d0036 0x4cc0b282b583a6) (w 0xa441eb846c8267 0x16f4420856702c6 0x1741a1829d0a26 0x114409981910ed2))) (q (q (w 0x15b400d801904b6 0x66139801f04e6 0x8741508c49124d 0x3440ea401f84b6) (w 0x121c2b6801e8267 0x86a00fc0190036 0x15b40f08113031a 0x7e00f801b04b6)) (q (w 0x77400f82a1119d 0x11442b680c704b6 0x15b4021401f81ca 0x31e0b184dc8087) (w 0x96c15080e312a1 0x39410e82b481cb 0x6600f8019092e 0x21aa00fcccd08d1)))) (q (q (q (w 0x81428d838d07e2 0x26bc17685b70b6a 0x15c42c683690b12 0x98441d40e590aa) (w 0x6361198ad88227 0x164410183631055 0x2aa44dc82f305de 0x12402388e48323)) (q (w 0x30641b4880483bb 0xfc42b888550b1a 0x1fa41c685710b1e 0x37c319421b92d2) (w 0x9dc12f81d284e7 0x2f9a0e9c27d02ca 0x101c52a42778a9e 0xa465868443088e))) (q (q (w 0x15bc2a28ad10b91 0x25341858c2c8573 0x24a431281f10bbe 0x79c2c642bb89e6) (w 0x11dc144430b85da 0xaec1f08255136e 0x1fa44c980cb0856 0xc8413f80050956)) (q (w 0xf2c15d40cb8536 0xb542d88b750fce 0x12ac190829b0196 0xcda065c27f000a) (w 0x1e041c284c9061a 0x4aa15dc4ab0c96 0x4ae0f8894d06c6 0xaec1c28b8f0bb1))))) (q (q (q (q (w 0xf9c1e583cd1056 0x2c2c33e893507da 0xaee312838f0c42 0xb563f4820b1269) (w 0x2ad21a1c4ab11bd 0xc7415543458036 0xd1e56989708557 0x5fa0c8c9b30321)) (q (w 0x12a42c6417f8332 0xd5600d884086a7 0x156c453820f0919 0x7444aa420f8ad2) (w 0x15cc1f8858e86b3 0xd7e0f2845e86b7 0xd861c283831269 0xdb6103820b0901))) (q (q (w 0x5b619d816d0671 0xfe214ac9830529 0x23dc547436f855a 0xe941e287bb16f6) (w 0x1adc09480a7142e 0x88411a82330fc2 0x1cc401f803905e6 0x1eea01fc74b0192)) (q (w 0x27a01fc03f067a 0x247c08881ed03f2 0xb243e88335110e 0xa34145897902d6) (w 0x1564126855f04ba 0x1eb442587e51266 0x1adc09480f101a2 0xfc4a4827d0462)))) (q (q (q (w 0x99400887310e26 0x8c435b403f8192 0x1cc401f80770223 0x2a653680a8807f) (w 0x7e62c184330b85 0xcf637c80dd1431 0x1124210840f0139 0x1f641558aa510ce)) (q (w 0xaae09183b70f0e 0x29420bac12302e9 0x3440ba87630ad6 0x1e1c3ec87bb0556) (w 0x1e743f082a504ca 0x21a43f241758b56 0x1f843ce87bb02ea 0xaae19e876282eb))) (q (q (w 0x9741ac8bf70131 0x1e40ad897304fa 0xaac13f8b5101be 0x1b640ba82a50e26) (w 0x1f4447888868133 0x10943f282830e0a 0x103c223841f084e 0x1eec59284490812)) (q (w 0x1f1c3ce85170f0e 0x47c15281750eea 0x1b6404c812f0d6e 0xacc1ac81e08133) (w 0x97c2f2882d119e 0x1c4088412f87a6 0x26409787310d0a 0x1140ee41118e26)))))) (q (q (q (q (q (w 0xfc42078236825f 0x1b620bac449088e 0xaae3dd81dd957a 0x1874034822b16c1) (w 0x145c27d867f0bae 0x13941c685c50ba2 0xa6c07a8a911562 0x1f4407ac32102e6)) (q (w 0xb3c16587e50ad2 0x1f6415582c905a2 0x1e743e187ad0f0e 0x3d219ec2a50e62) (w 0xb2c16782d10592 0x318404886b681eb 0xd661ae830916f6 0x2dd42ef82870d65))) (q (q (w 0xf2c2108be707d2 0xe9c18e839086fb 0xd641be882b084a 0x13fc08784970f8e) (w 0x1cc43c387e109ee 0x1a243e880890fca 0x2fd2044c7d9071e 0x22428b8b2d0ba2)) (q (w 0x160c2ad82cb059e 0x221c45381e316ce 0xb443f282c90fa2 0x315a044c7d90e26) (w 0x23404884ff0326 0x8cc11a86b70fc2 0x221c2ad80930112 0x4643f280f50fa2)))) (q (q (q (w 0x1e1c3ec82c905a2 0x774398879d0f5a 0x3b407582a1067a 0x22615287bb0f86) (w 0x110c1d384091055 0x48c59981750a72 0x10cc5bd835d0db2 0xb3c16587e5086a)) (q (w 0x22420f82ab05a2 0x1f643e182a50e62 0x1eb43ce87bb0f0e 0x5d40948b248113) (w 0x2d440888b3301e2 0x2640918731007e 0x3343c387d90db2 0xfe3dd80890f5a))) (q (q (w 0xfc3b187130b2d 0x109c5498b908127 0x15b43e880998642 0x1eb43ce87e50126) (w 0x1eec044803f0ec6 0x2242d58aa48113 0x188201fc03f04ca 0x4a41394089868e)) (q (w 0x3b62638ba48127 0x2b6207ac42705a9 0x5044c3410f8472 0x23a414541118976) (w 0x776123824082eb 0x291a120c54d133d 0x15f42e842ab884a 0x2a9c1d3819085ab))))) (q (q (q (q (w 0x1044091873b0892 0x6fc3a5873d0e6e 0x4341a541bf8d82 0x10440c88448867b) (w 0x6fe0df873e8323 0x110217dc56b05f5 0x17721a3c40d1466 0xc40d44359859e)) (q (w 0x130c116435d8056 0xeac2128440845b 0xdfe091819086fb 0xdcc1e383950129) (w 0x23403880a5013e 0xfec20d8a24812b 0xe461b288bc8713 0xb440b98a450b69))) (q (q (w 0x114424b8a98872b 0x9de13b89a48733 0xab42d7838f06dd 0x264c16781de855b) (w 0x184c30885f9017a 0x2b20efc02d02a6 0x4c3c7404f809e 0xdbe38281be815b)) (q (w 0x3142160c2570581 0x93c3fc828d040e 0xe8e00987e0873f 0x6fa1d2c25316e1) (w 0x7a413643a98b2e 0xeb600987a483d3 0x1e8a1dac0130f41 0x10345d343b98026)))) (q (q (q (w 0xe5e1cb83c68777 0xe5a1e0c5490b19 0xf04134437386e6 0xf0651f86c2872f) (w 0xf1e470831d0575 0x337a0c8c35b0321 0x80402c43d58842 0x35401685de87af)) (q (w 0x99c1348b4316ce 0x1443a828d1562 0x9d21edc24f04fe 0xa3a13ac2d1059e) (w 0x9fc002828b0582 0xb8e09482e28583 0x6fa1efc89f037d 0x224c2c640cd819a))) (q (q (w 0xf8e20881d687c3 0x21a1f2c0171a25 0x21e05280a103de 0x2d8a0f7c01d07c9) (w 0x187c66a43e589da 0xfbe60b858c87db 0x29e21acc2cb06b1 0x131432743f583ba)) (q (w 0x2ec54185d91242 0x16442a385730172 0x93c329858f109e 0x163c1c0890c87f3) (w 0xf40df438187f2 0xfee21a8cb4807b 0x6fa1ffcbd90b19 0x3324661425f84be))))))) (q (q (q (q (q (q (w 0x100617782f30406 0xfba201c4070885 0xb940fc43ef8a9e 0x103e00987d88813) (w 0xbcc2c681e517b1 0x5840df44178562 0x55e0ab81be82c3 0x6fa13cc279037d)) (q (w 0x9f40df427b84f6 0x30e06181be84fb 0x6fa064c0c9037d 0x56c0df42a5854a) (w 0xa7e14f81be82b7 0x6fa150c2a1037d 0x994162425b84b6 0x9be13781be858b))) (q (q (w 0x6fa12ec25d037d 0x58c0df415d82ba 0x5960b281be82c7 0x59a153c265054d) (w 0x9c40df416784ca 0x9c616181be84cb 0x6fa161c8c1037d 0x25ac0df442994a2)) (q (w 0x10be46781be8857 0x6fa21fc911037d 0x255c0df444f90f6 0x116e4a481be88af) (w 0x6fa22eca15037d 0x24cc0df407f80fe 0x11962f281be88c7 0x6fa233c895037d)))) (q (q (q (w 0x33c0df400d801a 0x87610e81be819f 0x6fa23acba9037d 0x2a240df447797ca) (w 0xee01d81be88f3 0x6fa051c0a3037d 0x640df447b905a 0x31e06381be8033)) (q (w 0x6fa240ca99037d 0xfc0df41d383a6 0x120e52981be807f 0x6fa242caf7037d) (w 0xe640df448796f2 0xe662b0846e837f 0xb542e24489999a 0xfe216ac5690b92))) (q (q (w 0xe0422043f98822 0x163c25783f9084a 0xe0613f80050822 0xfe62c2825d0acd) (w 0x82c1c284931055 0xe1625d817d112e 0x9bc1ee837908dd 0x177a137c3130aca)) (q (w 0xa221bcc0971902 0x79c1af42418482 0xd7e2ac827883cf 0x1f5a120c1730481) (w 0x48c365413f827e 0x124e1b484c88917 0xa4224fc58f0b1a 0xd645fc42919486))))) (q (q (q (q (w 0x82410588748943 0x15d425d8b9e8947 0x12962c786530b22 0x1ff42028317019d) (w 0x8441db80f10892 0x574006878f090a 0x33409188b50e46 0x342422742118d96)) (q (w 0x129e37b85cb026e 0x289425388a50f55 0x48c20284190836 0x8443d544a78d96) (w 0x1aa2108c4a701e6 0x1a3c049878f137a 0x9f423d813d02ca 0x142421b44a7819a))) (q (q (w 0x23c10f81190422 0xb240f082c70f56 0x3e4110823502d6 0x6a40d28abd0566) (w 0x18c36583d308ca 0x4a413980f10d1e 0x1ff43d082310d52 0x1bdc09e81f302ca)) (q (w 0x1e8207cc4a7019a 0x1aa4119816590c2 0xb1a0d4c68f0126 0xec06781fb0b3e) (w 0x97412f81a9062e 0x3e422d848504f2 0x138a07cc0cd094e 0x33c23c81fb0b3e)))) (q (q (q (w 0x9bc24283170076 0x33e0ae845b04f2 0x1eb41108183089d 0x1e84365812102ca) (w 0x1ff43478abf0d52 0x1fc006878f019e 0x1bdc07c872302ba 0x95c06c400d819a)) (q (w 0x90442b828f009a 0x18841a185ff02e6 0x51c249407f85a2 0x33e0e18bb71796) (w 0x1afc22184250321 0x7ba07cc7230e4a 0x1b32090c3d307a2 0x14b446b4165831a))) (q (q (w 0x1554516418383f2 0x64600d8bc2831b 0x2d1a0d4c8410b81 0x7be2ec844703b6) (w 0xf9a0f9c4b90731 0x10942748327122e 0x1c7407c87308423 0x104439286bf0246)) (q (w 0x15c41e340f98e62 0x4c07c86be843f 0x108c20140f98e4a 0xdfc1c18a3e84af) (w 0x10442c785730892 0x3e607c872284df 0xcc2139c99317c1 0x25a2198c9bb0402)))))) (q (q (q (q (q (w 0xd0e5ef862509e6 0x12e43a804b0ff1 0x2af21bfc5490ca5 0xde4312438397be) (w 0x7021bcc27f000a 0x1e12780070156 0x2a414383cd1555 0x8ea054c27f000a)) (q (w 0x75c315811f01ae 0xbbc176899300e6 0xc844e580a902ea 0x9fc0028a6d0536) (w 0xb3c165837881af 0x256094809482eb 0x162c2bc82d31615 0x22bc2738b4f1286))) (q (q (w 0x195c16c41c18ae2 0x10b41c5423b8c9e 0x2f8a169c36109e2 0xb3c4dc88f3017e) (w 0x2fe127865310ea 0xb662468c3f0921 0xde600682a10ea9 0x3e21c5c1291969)) (q (w 0x57407c41bd837a 0x30c12f827882bb 0x102c209866a8733 0x15142a5858f07ce) (w 0xc84497847f09d2 0xd844eb43d182e6 0x1d407c4361885a 0x6e60dc80f880eb)))) (q (q (q (w 0x1f7c54d83330f79 0x4f418d83210f66 0x21d2199c1470f62 0x5b40ce81a102ea) (w 0x34c2e984238c76 0x5140a3833307d6 0x26943da827f000a 0x108a216c24f18fe)) (q (w 0x10b41e685d30666 0x31fc4478145028e 0x1ed413f8005134a 0xf5c43a4333849e) (w 0xf860a383e087af 0x12c081c02d0205 0x2fec55144238ff2 0x96c233842f027a))) (q (q (w 0xa8400d8063085b 0xa840788abf01f2 0x384366811f0d56 0x3e221bc0cd023a) (w 0x6c13f8177085a 0x3c403181250246 0x38421b80cd023a 0x4b416341778542)) (q (w 0x10b600986ca825b 0x1d521b0c31d06c1 0xc8410f44378026 0xbfa10fc9f10576) (w 0xd6c20142bb8036 0x27e412b8a2e85ff 0x71e0e3868484af 0xd4a201c56b0811))))) (q (q (q (q (w 0x12bc1564353895e 0x5600a83f4855b 0x19da0d4c56b0351 0x160c0c143f58952) (w 0x1026255886a8307 0x9d223cc4a91435 0x81419842758956 0xf9627783e48663)) (q (w 0x306a16cc56905b1 0xc9c169447f8ae2 0x7f626081fc85a7 0x1e22248c00b1035) (w 0x3e2249c27f1092 0x55c07c4245848a 0x127624e80f882af 0x3e224cc49901f1))) (q (q (w 0x92407c449b8936 0x8fe11f80f88493 0x3e203dc07b01f1 0x56c07c407980f2) (w 0xa8e15180f882b7 0x3e214fc29f01f1 0x61407c41818302 0x62e0c580f8830b)) (q (w 0x3e20c4c18901f1 0x57c07c415982b2 0x6c60d880f882bf 0x3e20d5c1ab01f1) (w 0x61c07c41ad835a 0xa9615280f8830f 0x3e20dac1b501f1 0x6ec07c41b38366)))) (q (q (q (w 0x3e60db80f88377 0x6520c9c1990325 0x6640b441958332 0x59e0cc816682d3) (w 0xa9a0dbc1990495 0x145c0bf41998332 0x4fe09f8ba482ff 0x8e34588f90045)) (q (w 0x59a125c15d08d9 0x59e234846d03ee 0x5420fbc4f305f1 0x127423642a78ad6) (w 0x1a0c4b1868e85f3 0x28a253c16b0cf2 0x162444780a3883a 0xc0c09e82bb038e))) (q (q (w 0x107609a8357069e 0x92c254c4b907fd 0x62434984a7003e 0xc140e3841d0d22) (w 0x6b41a88357027a 0x99a09ac2bb026a 0x131c34789631726 0xbd40a38bb113be)) (q (w 0x113434181c70ce6 0x258c0b58c8a835b 0x1a0c0d682a30d1e 0x17644dc8620835b) (w 0x53408180ab0822 0x92e447884f029e 0x29f2208caab0d1d 0x1042057c0af07c6))))))))) (q (q (q (q (q (q (q (q (w 0x2bc33982f50496 0xb6c427888f029e 0x92e0e3844d049e 0x1a4412584a31861) (w 0x113434a8683035a 0xc0c2c482bb0146 0x6b60e38357069e 0x151455884250ca1)) (q (w 0xc844cf8173173a 0xa4a16dc24f0536 0x12e41aa858d0266 0xa8c00f813502b2) (w 0xaec15a849d05f2 0x9b2099c1c7060a 0x6a209acbe3135a 0x14ac269858d0ade))) (q (q (w 0x4f423784b90a66 0xc840998167026a 0x6b433c86830d1e 0x71c18282bb056a) (w 0x6c1a883570606 0x12a2099c1c70046 0x127417c8469027a 0x71c18282bb056a)) (q (w 0x6b42bd8692826b 0x6a61808305056a 0x1a441518a950d1d 0x1a2c2b881f70496) (w 0x71c349844d035a 0x8a0d6c1350cf2 0xad40d6849b0352 0x1a540e381350cf2)))) (q (q (q (w 0x1a52011c01b0d06 0x94c01784b707c6 0x1bac112826d0a9e 0x4d60e3814710b2) (w 0xbd409982db0d21 0x59c24b86930ce6 0xad434183050576 0x1a5434781c70046)) (q (w 0x59e10a81928267 0x4cc33c81350d1d 0xd5c05140238046 0x8c00d8303069e) (w 0x8e0e385890576 0x28e0c4849b143d 0x99c2d4854f096d 0x4d62698a9a8267))) (q (q (w 0x6a6173850d05a9 0x6b6122823f03c1 0xa3443a804d18a9 0x13441898470838f) (w 0x92e24283dc83ef 0x2e9442a840b16c5 0xaee0718022856b 0xb56190892b1555)) (q (w 0xa641648563198d 0x62466280d10526 0xb40a942db8ada 0x9445db826905cf) (w 0x1ee217ac60f0c3a 0x8a17cc7b113fe 0x8a071c0e301ba 0x249a06dc0df01b6))))) (q (q (q (q (w 0x56c24340df81ba 0xc0e06484568603 0xc16064815b04f9 0xa4c14c81130375) (w 0xa4c0c081e08227 0xd3e3c4884104c2 0xea21a8c2450379 0x33c0bb43578df6)) (q (w 0x10521d4c9fd1372 0x27ec2c7823b15b2 0x19ec1d483431442 0xc845df812b0c96) (w 0x1dbc0e082d30ae2 0x1eec5c587570f6a 0x11e21a1c791076a 0x2a82158c76f0562))) (q (q (w 0x11c154833b035a 0x27ec3c284e51252 0xc842b889631396 0x8ec08f82b0808f) (w 0x1bec5d284b9008e 0x186c13f85ab0b9a 0x4ac1698bbf0696 0x1ee41a187910642)) (q (w 0x1eec3da876f0382 0x10542c74047876a 0xc845df812b008e 0x1dbc16985710f22) (w 0x11e1da87bb0f6a 0x71418580cb0f21 0x15c4023875705a2 0x119a023c3b50f76)))) (q (q (q (w 0x283407240cb82ba 0x1ecc0c482a30ede 0x7061da87bb008e 0x11c3d9856d06ad) (w 0x4f412187b8838b 0x114418b846f1582 0x5ac2b8858d0972 0xb242b680e1053a)) (q (w 0x1eec0e0876f01ca 0x90e02387b3076a 0x1ffc1e981af0169 0x16ac22882430046) (w 0x39416480430ada 0x11c3d9876f01c2 0x4ca021c3b50f76 0x25f44fd8b0b043e))) (q (q (w 0x163c2c68369028e 0xe9405e40b58ae2 0xbf411a81f5056a 0xe3c1fa81450bf2) (w 0x31fc133826917be 0x2d43d88043049a 0xb342c7847f06d2 0x7040e280e50b1a)) (q (w 0x1eec2b887b50ede 0x86a021c047076a 0x1ed43b782d1033e 0x1eec0218757008e) (w 0x1ec0784043876a 0x88c35580d1054a 0xbb408e811f13aa 0x9fc3af404785de)))))) (q (q (q (q (q (w 0xb3c02340b58086 0x33436680b50eae 0x29b41eb8be0808f 0x52c02582ed1326) (w 0x6ea05ac2cf049e 0xd3a08fc1890936 0x5640af818715f2 0x1ec424e81bd0376)) (q (w 0x1ec08f87b3124a 0x8a411387b90d56 0x1bec11082050402 0x1e4078415f8546) (w 0x9341318ad70046 0x384149880d030e 0xbcc176811d0592 0x29da0afc2a302be))) (q (q (w 0x23640c18119110e 0xc4c6668c050b06 0x1eca0c1c46d08d6 0x60c225845108fa) (w 0x1e4403586ab07f6 0x21b402187bd076a 0x69c179811d0f62 0x4ea0cfc2ed0592)) (q (w 0x1ee42e885230806 0x254c3d9849708a2 0x1e4403586ab07f6 0x1ec40cf81a3027a) (w 0x82c07081a710fe 0xbb408e82c9040e 0x15ac0af822305e6 0x1dbc02380b50eae)))) (q (q (q (w 0x11e02187bd076a 0x4ee018802f04d5 0x57e1f5838707d1 0x29d2073c0e70645) (w 0x258c3f382f5071a 0x11c02187b50682 0x67c05187b2833f 0x15ac28b856304b6)) (q (w 0x1ec2051c0430f7a 0x1ffc4b1819f0196 0xa640c481870f66 0x78c2b585170146) (w 0x10c3de82a3069e 0x62459040a38df6 0x1ef2065c49b09fe 0x67e06880431016))) (q (q (w 0x67c0b5892b0145 0x34406587b30642 0x28e15180430f7a 0x5ac0c482d50f65) (w 0x18740f889b8835f 0xd5433f81e30c46 0xf2c1c680e709f6 0x246455587ed09ca)) (q (w 0x1e406f40e78642 0x47c06586a30fe2 0x39c3d9849b09fe 0x1bec3b780a3035e) (w 0x11c1da87bb0f6a 0x10c3de856b0a2e 0x3e2051c7910546 0xa94447813d01de))))) (q (q (q (q (w 0x35a065c0a30eae 0x1ec43d983db1686 0x32c24e849b0f22 0x93c447884f005a) (w 0x28c3ab87b5054a 0x3fc0e582828197 0x18c19d8339021a 0x18e190813d0366)) (q (w 0x6c406fc3990045 0x2a2073c07500f2 0x3c408e82ef0502 0x39c0d9815b15fa) (w 0x277c066830d098e 0x2994031888f1462 0x1ec43d9844d12c6 0x1dbc24e849b0f22))) (q (q (w 0x1d5c28b80430f6a 0x32c1da87bb0146 0x55c074812c80c7 0x223c1e9825f08f6) (w 0x1e409e87ff0046 0x18c0dd81b500ea 0x28c3ab83b50196 0x1e40d580de80c7)) (q (w 0x258c3d940a980ea 0x127424d87910f62 0x42c1e984648197 0x1ecc0c58887083a) (w 0x56c57e879112c6 0x55c5e1815d0f62 0x3340b5836f0df6 0x1ef41da813d111e)))) (q (q (q (w 0x56c57e80f10086 0x6f409e888f019a 0x3a656c86cc81bf 0xf6c06a8921045e) (w 0x2a4355824f115a 0x1ed43b780df00f6 0x40a054c16b1562 0x248405f8417020a)) (q (w 0x213c45683db01aa 0x2a4152824f111e 0x18c0b58ab10196 0x1ed43b780a30eae) (w 0x1aaa031c3b50f76 0x1702051c22101d2 0x28a054c5310a6e 0x142031c0630492))) (q (q (w 0x23c0468563032a 0xfec08c818305ae 0x15ac0708c050252 0xed40b286ab03ee) (w 0x14603180430f7a 0x28e02182e50f79 0xda42378bdd0cd5 0x16342c7844b0972)) (q (w 0x107c1ad82b905f6 0xc8455587e701a2 0x1dbc02884970f66 0x15ac1da87bb0f6a) (w 0x1463c880430f7a 0x105c3db85a303ad 0x94c1b483f50456 0x99c1ff8be3176e))))))) (q (q (q (q (q (q (w 0x28c028813d096e 0x1eec28b804708aa 0x28e0318199076a 0x94c18684c71629) (w 0xf843c884b7176e 0x1dbc0a388590dd6 0xed43dd80470f6a 0x8ac4208294817f)) (q (w 0x9341b483f503c6 0x15ac1338be3176e 0x4f417280508197 0x1ef437d80cb00a3) (w 0x1d5c28b80470086 0x18c3d887910666 0xffa065c3b50f76 0xccc3ab80cb00a2))) (q (q (w 0x2fc3d880a30f22 0x1eec03180430f7a 0xc9c1954051876a 0x19043c887b314e2) (w 0xda433d8a9b0c96 0x127c09e87b10972 0x31fc42c858d0b1e 0x151c2a583cb04ce)) (q (w 0x1ed43b780510a9e 0xed43dd80630a2e 0x30400785f680a3 0x2ac43d48277001f) (w 0x640b587570147 0x10c3de876f1216 0x2fe028879100c6 0x10a2051c1730145)))) (q (q (q (w 0x15ac150821d140a 0x2fc3d980a30eae 0x10c3de876f0f22 0x28e02880b700c6) (w 0xafa05fc0430ebd 0x262c51a8ab10f52 0x1dbc19480bf02e6 0x18c28b80470086)) (q (w 0x32e05187b100a2 0x4bc1478bc116cd 0x17d42fc85d301aa 0x24e2060cab10182) (w 0x107c1f582c9031a 0x2dd41e680d31326 0x3040b58171001e 0xce43c8400f8ad2))) (q (q (w 0x118422584950636 0x1ea4017802702d6 0x3c3af402f8292 0x1ecc2b484ff005e) (w 0x14405187b10196 0x10c3de87b50ede 0x2ec43c8400f80c6 0x27ec165802f812e)) (q (w 0x152c1e6828d0516 0x1ed43b7854f0a8e 0x177a028c3b50f76 0xa3c2a68b671762) (w 0x5ac13b8ab1051a 0x15bc24a89fb0f22 0x18c3da876f0ab6 0x13fc2b483b50f76))))) (q (q (q (q (w 0xba04bc0430f7a 0x1fd42a6825513f6 0xb244c9828b051e 0xc6c20f8097110e) (w 0x1dbc02883eb07d2 0x18c02187bd0f6a 0xbe05f83b50f76 0xc34034844b0069)) (q (w 0x13fc2b487911762 0x6940348790806b 0xd60a4803502d6 0x50c0ba820d0511) (w 0x2d9c5dc40518346 0x22a04bc22b1442 0x25c0d3805100d6 0x17642ef87b50f22))) (q (q (w 0x1463b785d70be6 0x15d44dc8101055d 0xbb41198a21024e 0x144143828505de) (w 0x177c344860909ee 0x35401a85e30ba6 0x1dbc3d9802f01a6 0x11c02187bd0f6a)) (q (w 0xed43dd80630a2e 0x263c3c8402f817e 0xbe05f8063005e 0xc4418e8a6907cd) (w 0x15cc09384130c9e 0x16342c882f30a8e 0x1c040d1806b02aa 0x190c304860d012e)))) (q (q (q (w 0x178c2e985df0bb2 0x1e4413b87b50ede 0xd61da87bb1562 0xc6c19087df0f65) (w 0x5ac4e2846c80a3 0x22e4858451092e 0x1ecc0b988830069 0x18c19c83070116)) (q (w 0x1ec43c88051017e 0x14602187bd005e 0x5ac0b9890b0f65 0x1e440288069006a) (w 0x1ef405f802f0f62 0xfd2017c0630086 0x23cc660814706d2 0xbc13687cd072e))) (q (q (w 0x11c28b8063001e 0x49a007c3b50f76 0xc4449e871f020a 0xe3c30e86430c16) (w 0xcbc02387b50ede 0x1ec43c8817f116a 0x1eec00787b90982 0xfec244402f876a)) (q (w 0x1d5c56b840301c2 0x12e401782cb04a2 0x4742e880430f7a 0x1aac5da82c9116a) (w 0x1ee41da879102fe 0x51409e87b1001e 0x15cc1744035880a 0x16341cb8c370762)))))) (q (q (q (q (q (w 0x1ed43b78035112e 0x1ee445a8791046a 0xd61da87bb001e 0x163c0c783f71651) (w 0xba028ca7d0b22 0xffc5db826d0f6e 0x8d43c88051006a 0x3c3dc80470ede)) (q (w 0xbb2017c3b50f76 0x130c5db888f1452 0x126415e403587fe 0xc6c3d980518312) (w 0x1eec3c881fd136a 0x3c3dc851b076a 0x130c1c78643006a 0xffc5db87570a9a))) (q (q (w 0x10c3da888f04ce 0x1eec00787b9008e 0x15142c64035876a 0xc841a082b70a36) (w 0x5ac3c887b3035e 0xa8c0de81b30932 0x8841da87bb0eae 0x1ee411c86ab00f6)) (q (w 0x12c1394063801e 0xb40a9860d06b2 0x1854031824f109e 0x1ed43b781e505ea) (w 0xbc01a813d008e 0x41436640638f62 0x93c427802d094a 0xbc01a80470f6a)))) (q (q (q (w 0xbcc00787b90f62 0xd61da87bb00c6 0x157c0c48a7f0b85 0xd3c313829303a2) (w 0x1d5c2b582a301c2 0x18c17682c9006a 0x10c3de86fb005e 0xbe1da800f0ba2)) (q (w 0x1aac0d98093032d 0x11ac087849901ce 0x7440f681fb0d9a 0xa9413e845b08ce) (w 0x39c0da403582ba 0x170410982190366 0xfe401a8bc303c2 0x12141af848308b6))) (q (q (w 0x1ef437d815d054a 0x3c2e887b90086 0x1ec401780cd076a 0x24c16381d2806b) (w 0xf7c01140638d56 0x74c18182b315fa 0x334031809304ba 0xbc3c8817f0d56)) (q (w 0xd400787b9076a 0x940ba40638f62 0x148c5ba86950986 0x2ab4272841f07a6) (w 0x1ecc2b48b6b110e 0x1b3404a83d105da 0x7642c2825d036e 0x8d42e887b50ede))))) (q (q (q (q (w 0xbc3c8817f0d56 0x3c3dc83b50f76 0x1bec5e187b1006a 0x282012c0430f7a) (w 0xf741b8837b01de 0x1f9c28687b28117 0x155c2ae83c90b82 0x30142198ccd0116)) (q (w 0x17441a283fb083e 0x1bec5e18129019a 0x1aac04780430f7a 0xed4017879102fe) (w 0x1ec401a800f0f72 0x1bec01281e101d6 0x5dc45a402580c6 0x301466680c680c7))) (q (q (w 0x170c2e081f90742 0x157c2b182ed0592 0x1d5c01282350ab2 0xbc01a87b100c6) (w 0x1ef400787b90ba2 0xfea045c3b50086 0x11bc01d8ccd15fa 0x1ecc2b4845103f2)) (q (w 0xbb436682c907a2 0x474045827b03f6 0x1d5c0128163116a 0x1e440bf86ab00c6) (w 0xbc0668035046a 0x1ef43da876f0f62 0x17443dc87bb0086 0xe12012c3b5001e)))) (q (q (q (w 0x92c1528bb50286 0x15cc09e8307080a 0x24dc57d82f90b22 0x2f2c22a87b50ede) (w 0x9406687b90976 0xbe1da87bb001e 0xf6c0e480d717b5 0x2a0c017897d0dde)) (q (w 0x15242a380310f22 0x1dbc49b8afb05f2 0x2f2c22a80470f6a 0x3c3dc80250976) (w 0x67a018c3b50f76 0x1b140af87b30312 0xd942a385731056 0x16442c681c90546))) (q (q (w 0x1dbc017897d13fe 0x12ec5e580470f6a 0x1eec00787b9004a 0x3e0188757076a) (w 0x4e2012c1130371 0x16d4400893500a6 0xbe2b8844d1252 0xc6263814d08bd)) (q (w 0xd624d81850a05 0x8400e80170045 0x760ac8134802f 0x8840528373013d) (w 0x862728a770a4e 0x11e03a80790045 0x55c161405384c6 0x37406184288117)))))))) (q (q (q (q (q (q (w 0xa7c138808a811f 0x25600787a08117 0x12c204bcc210695 0x2c74377409f87e6) (w 0x27c41584e10596 0xe7a04fc24f1686 0xb2c5b384a1177a 0x28e152800c8143)) (q (w 0x25fc014802704d5 0xfd41cb40278276 0x10ec32940bf9982 0x93c0ef804f082e) (w 0x306427888f005a 0x16a061c15706a1 0x10cc00b405b8246 0x11c0d6811e818f))) (q (q (w 0x2c8429280dd05ba 0x126c0c487f10546 0xedc61a40cb89fe 0x9e13f8005004e) (w 0x126c11f81850375 0x108c1ac85f481a7 0x111a06ac02d017a 0xefc04e83ab084a)) (q (w 0x35204ec12300b6 0x37e0a680d7800e 0xb6402a805d0049 0x15a42288499057a) (w 0xdd457240558312 0x225c1b38b4680bb 0x17641db8b9d16d2 0x2d8455880290bce)))) (q (q (q (w 0x8d40b9829b14b2 0x4941de81ee81cf 0x2d840738ab10052 0x8d40b9829b14b2) (w 0x1f603e81a68053 0x59a073c0450921 0x4ca074c90b022e 0x108c44740eb828e)) (q (w 0x190419540f9909e 0x40620c801681ff 0x1b24082c12304dd 0x41406b884e8217) (w 0xd4453410f911e 0x6c27f8887031a 0x44e08286c2806b 0x4660e184791795))) (q (q (w 0x42a08fc5fb0c85 0x1d9c0854127800a 0x2b9c2228bb4825b 0x31fc42c83f48267) (w 0x190418882e0826b 0x216433d814508f2 0x9445e580cf176e 0x101c20685710386)) (q (w 0x4ee24c846a8273 0x229a0a1c01b03c1 0x6c22741498036 0x55600d896e82a7) (w 0x11da0abc01b08e9 0x6c5fd415f8036 0x59e00d820e82cb 0x31b20b8c01b03b9))))) (q (q (q (q (w 0x6c06541758036 0x6e00d834e8197 0x93c05c80bb0691 0x5bc19881a682ff) (w 0x60e47c86c282df 0x6a441581e302a9 0x5562b4841f084a 0x123209dc4510275)) (q (w 0x61622881890932 0x2220c5c1890ba9 0x21a044c14d029e 0xa8c16d40878122) (w 0xa640298024829b 0xa8c2b6849b0312 0x14e04280a6804b 0x1444122852f0379))) (q (q (w 0x157c00d8b990212 0xb9414b826304c2 0x202c0c081890ad6 0xb02042c0e10546) (w 0x10e407d407380e6 0xa2c1ea8b848213 0x10842128282829f 0x63e6218440831b)) (q (w 0x12401380e71159 0x9e05c897f1192 0x1f42024c56d0309 0x10b436c40e7875a) (w 0x65620381cc830b 0x26e20cbc31d0655 0x1bf43da41398272 0x10dc3b141998956)))) (q (q (q (w 0x68e0f48396833f 0x26545218a470c95 0x6961c181231476 0x6a62b88b0b078d) (w 0x4220d5c44d0061 0x1fb45558a7d03e2 0x4245d741ad8642 0xc844798269035f)) (q (w 0x24840d78be28363 0x6c405583210206 0x16420d9c00b035a 0xebc206833706ce) (w 0x15c41f78864836b 0x40620d8100836f 0x11fc16683690351 0x6a610d8ba510aa))) (q (q (w 0x4e607a81390c49 0x464035816f1055 0xba08cc12b0476 0x4e408c8147176e) (w 0x2efc169812b0c96 0x72c19e402f8642 0x190c19083f50656 0x43407f4119871e)) (q (w 0x7ac06784790cf6 0xc844dc8bcb03e2 0x6dc035823a819f 0x4ac01781ab027e) (w 0xbe1908bbf05a6 0x1ae111836d05d9 0x1a242c784fb02f5 0x4641c7833f03e2)))))) (q (q (q (q (w 0xbe0178321019e 0x258c42c830d1725 0x213a017c02f1132 0x1e9a067c88f05ce) (w 0x23401140ff881e 0x4ae20681788233 0x4e6212810d088d 0x7ca09fc37f0b1d)) (q (w 0x2edc5e58405027a 0x68c05f416f9372 0x8941b480ea817f 0x2dc0b740eb87c2) (w 0x2c0bf826882df 0x12e168804b049e 0x6e202ac2a300a9 0x940a880dd008e))) (q (q (w 0x126c15181890196 0x2d5463481ba804b 0x1240288c25073a 0x1264151856d0312) (w 0xa4a024c05508a2 0x62407086cb15da 0x14604a87550546 0x67a012c0250091)) (q (w 0x12604a800b0226 0x60c0cf4025804a 0x25424c80250316 0x2bb436d402580a2) (w 0xa8c0708c8b0526 0x254024818900ab 0x3b44d881a88093 0x5343ac8753033e)))) (q (q (w 0x2c0128049084e 0x4c2398095135e 0xe04060402580a2 0x27465c81de8093) (w 0x1e7400587e1076e 0x9a413389af0092 0x64401a4051849e 0x1f7c16b801d0736)) (w 0x1243f280510ad2 0x2544d7802508aa 0x1d8026 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1491011),(3,262474117966281354402810994707),(4,2555860942180513008015369606545454),(5,67),(6,125906430115892),(7,786519),(9,2072663),(10,72845455315073572302602373),(11,14631420108),(12,127008962437172),(13,9408668240540165390376),(14,8523427155643552145448),(15,8707908163813708087502),(16,594283460660927435615262089296),(17,9798992004),(18,15502589992),(19,1260130955041317867267679645839114367750283268),(20,2535581006945671984899387950555177),(23,170159794802600680485907908809427582812201),(24,563005485335617581),(25,59380405968901),(29,1062975421308510260),(30,846777896961876020),(31,16912449588),(33,8523612247),(35,9799016488),(36,309517050045350568136123260968),(37,572004435367469085),(39,28412966742138080242868228),(41,62871706577759590912499848),(42,824249999730417704),(43,17614238573116594006839822205619388460),(44,2069055869756977856147480488820776),(45,53332421566493),(46,1135039063399112893),(47,609138438975003871658649239729),(48,16107004001),(49,100612897669161),(50,7181492294),(53,56629546836009),(54,7181492262),(55,79792683087193140900184068),(57,8052379082234613485014668005416964),(58,9195020328),(60,9195003944),(61,9731907624),(62,26391030841349),(63,172882053839387663550061946579649674182697),(66,9408839377325468483624),(67,62871780490829527484792964),(68,17614319700279128350402244766807138326),(69,1139511322648936488),(71,1107986675685023796),(73,101165003055239),(74,96),(75,279806488733480985624857493553),(76,55617339782617703767531593),(77,1819516378978639904),(79,1382790498815964465889867927615443869286907910),(80,144296838723718670210980248715467390337028),(81,125899853168680),(84,77078245480487479785537713),(86,2072648),(87,4612122913222384730116),(89,15905824890),(90,391849455156371503),(95,37783064384031420385181716),(96,2535563673971511854171121753849884),(97,72846340749789057327202344),(98,423386199030833174),(99,140202699505868),(100,10000310324),(102,1220660),(103,10773348929249242087464),(105,8892371076208741384232),(106,262459913014073369969427652626),(107,2150187974379776855267828742455317),(109,1237124),(111,2150187988282497608344755736117269),(113,12282159236),(114,572025878998433854),(115,15436054630),(116,77077913371533558714646569),(117,4612140929823340404777),(118,69827377799213),(121,1148557009375502556),(122,572025878663061551),(124,34088551882780),(125,17614299425299583302691257629165535298),(126,69825498374173),(127,1015915),(128,16980353230),(129,166648580919173126),(130,68725986836509),(131,9445881521099398504670),(132,17614299425299583524083711711071748162),(133,68725986885698),(134,56630687965263),(135,2535563674575974669402844166455336),(136,1010196855158174859230102298690),(137,819723858168266806),(139,1148550411634647175),(140,80274080784516),(141,31133049948873632766033936),(143,2662677),(144,14161658060),(147,100063947530312),(149,123315045764145496264917058),(150,8389402696),(151,47832446869511),(152,1135011021490184339),(153,311995045965390006034840780841),(154,277331514832676017345067860009),(155,1148557009375502524),(156,463924093772226592),(157,1062976521021718568),(159,68725651185709),(160,68726725288027),(161,12483674284),(164,140204578291884),(165,34088551882793),(167,17614238553306833221347586552627560470),(168,17047003262),(169,139100905914420),(170,23386869869016715198364324568217461891353148866606),(171,9408979020803647176756),(172,125905692565544),(173,90718635196456),(174,125905154768936),(175,77078356138423475256852532),(176,95118829854772),(177,125905692565556),(178,12819292332),(179,77078282337941882249027756),(180,1026915284114505769),(182,11953940559863398596612),(183,8449491560009375850517),(184,132503634845841),(186,1153061708514320556),(187,12281348129),(190,563012083211083817),(192,100617059360808),(194,1015836),(195,100616522227752),(196,127005875298344),(198,20937612818534211034152289405550272578),(199,6815166954715680715542520490688545),(200,17114325164),(201,819750800901324841),(202,4612194978517702336585),(203,97926681129456858410090569),(204,69827377848407),(207,12214829110),(210,38387305919397403180761117),(214,2535563674878316944400125694328854),(215,144296839413404788143858258057688716427315),(216,170158797820749188370643610318270760394772),(217,11419163621356153660475903637317770622767724724230),(218,563003284903239750),(223,1085494519158644788),(227,17613711158656704455845517227779571716),(231,1806001728584532012),(234,67625804152854),(235,126112335646474244),(237,563003284902903825),(243,55531914272813),(252,1153061708849963198),(255,100615448461398),(264,508963389251969103),(267,56631627210784),(270,125906363392052),(278,563012081197359145),(280,6509895697),(283,1002763471934474052089535889474),(286,563003284903239712),(288,463909248687333417),(299,172884214057987323003660170750971936604192),(300,8892262976621531725960),(301,12282388532),(302,12550823988),(303,12013690932),(306,103916265316404),(314,33551454981412405790564396),(316,828760198978109492),(318,846777896022474804),(321,20937612818534210775861838628795260994),(328,4516073786916184632641059841157147779404234784),(329,855785096552431766),(333,56630687752199),(336,12416639028),(337,12416639016),(338,12415565864),(339,135801968304254),(341,436896997912944672),(342,4575346525265165926444),(349,100615448576132),(354,103916332482613),(361,572025879065714767),(363,1148550411634647246),(367,9335178533711067709628),(369,114358941220999),(373,140204713058509),(379,636374026570292702559656312968),(383,68725987041312),(384,100614239846440),(386,846777893941313576),(391,572010482681323537),(392,1459221259950268420),(396,125358017388676),(399,508963389319012425),(406,13826056326),(407,563012079385419817),(410,9408965512752000385158),(419,563017030140936269),(421,15053020595190753755202),(425,1024107),(430,37936372719621),(432,66496380887076300628025417),(437,98531217785703672605704233),(444,125899853185076),(446,508960090381541455),(448,37782510923150869070675997),(452,1139533316103979094),(453,999912929481638033),(455,1842030525603495980),(456,68727664648261),(458,572017632728244265),(460,101166076813364),(465,131949717749847),(476,16980410468),(477,2576175538225075449395465035399212),(480,819723858168496182),(487,1801492083522560018),(490,53332421566486),(493,3911164655021236592678),(495,84672462872628),(498,314474553079813667132507963450),(502,262473514794756239832709087236),(507,62128782958640),(509,9408771827179080302737),(512,262470492037476332792856182804),(516,277332120254960645426268094510),(532,9076626847211917049908),(533,17114259508),(535,828760199582089268),(543,9298019301845458124852),(553,15436906723),(556,4501460462632102674469),(557,1022418281489924148),(558,1148557009375043636),(561,101167016476724),(573,103366442246196),(576,8892375604550803234868),(579,12282265652),(581,6510264353),(583,1071984270166769830),(585,9408668240540568223894),(588,128108608659496),(589,132506789404712),(590,132506789388328),(601,572025877991931983),(603,391858250309730311),(613,37480832969660160073408558),(637,13503584177088541343790),(638,13503584176538181550126),(643,30240126902313),(658,8523251547150365376678),(668,3020234784),(688,124809335308436),(747,1769950938648330244),(749,1080989263283986504),(753,1842008532686258180),(759,3350793),(770,1842001935952134150),(776,3252517),(785,14499618272979467206722),(786,1819512527466643500),(798,3252549),(800,3318085),(803,3318087),(805,14942340130748496445506),(806,1148557009375518910),(807,14610298737421724516418),(814,3318097),(823,3318111),(844,138003474841748),(885,55529901039657),(888,490936345016475656),(894,572025879535558743),(956,1153061709319733421),(958,7584178217),(987,26391030702085),(1007,1148550411634647238),(1011,463922444504809545),(1012,69827377741886),(1014,463922444504735766),(1019,51682885394454),(1022,10134519894),(1030,1148519072331612310),(1034,69827176415287),(1045,262470492037476332793191841836),(1050,101708449873960),(1063,3691421716),(1064,68727664812061),(1065,68727060865116),(1066,8523849820),(1067,69822679760934),(1068,55528894382121),(1073,7584096273),(1074,572010484829143110),(1075,508960090515644448),(1081,53332622778385),(1094,563012082606932016),(1095,3691421732),(1099,62129655382057),(1110,30240126844950),(1114,7583637536),(1119,563012082606874641),(1123,53332488560657),(1132,1148553160883396798),(1133,9445881522749001547966),(1143,1002769214664167622103538352160),(1152,1148553160883421371),(1165,8892267488468502978696),(1172,314470321470415540720478142508),(1174,55529028624425),(1178,69827377872990),(1179,68727664943205),(1182,391853304319385607),(1193,495452589698654246),(1201,463926292795432998),(1215,508960089106317320),(1216,9445881522749001416894),(1231,463924642386993193),(1234,391843407506776071),(1239,2064491),(1240,69827377897573),(1253,495452590638293065),(1257,572013782222954537),(1259,66496380738436621734060102),(1261,56631425687559),(1265,463924644199129120),(1272,8523595835),(1299,68726255485005),(1301,3959873568),(1304,56631627382820),(1308,572025878663061559),(1309,436891499951816733),(1311,68725987065885),(1316,12913288357382778961998),(1329,68727664812118),(1330,563005485335814217),(1334,56628540227631),(1341,3020161041),(1351,120960977502356),(1352,463922444504735782),(1354,455617247499303311754627047497),(1364,68725651120160),(1371,13503584176538181550119),(1373,828744804741554312),(1374,6510067741),(1376,1085497268072390852),(1377,1148555359436914863),(1379,1139543212379906212),(1395,62129789599785),(1399,62128916865053),(1429,262460819745340580137078677510),(1433,1819512527265275936),(1434,436896997912944708),(1436,243207025671061508),(1441,55528894382125),(1443,119687567288493311217205314),(1449,572025878663061566),(1458,463901001746030614),(1459,1819512527802261548),(1460,463918595744276548),(1480,4685936917166730846270),(1486,3800452665382795665449),(1490,8523849836),(1494,495452590168531017),(1498,7583809577),(1503,572013783632502857),(1509,8389492795),(1519,1819524075560099884),(1525,9261310487120478986302),(1527,10804756496),(1540,62126098341920),(1563,62129655373872),(1573,100615448461384),(1585,9445881522749001294014),(1628,62127776047141),(1632,3959857172),(1636,29140078297108),(1638,125908712800453),(1661,9408979012556504391863),(1668,1153061708514320559),(1671,463922444773285961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2738362 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xe0442780df0091 0x8da01ac095111e 0xf5404481231476 0xa1c5b382cb01aa) (w 0x9a41ed8059000e 0x2d0c00580b504ce 0x1e743e38095049e 0x4c4d7801d006a)) (q (w 0x1b2a00ec02508e6 0x1460058049820a 0x35a02cc095003a 0x1eac1db8cb9004e) (w 0xb42368ac7060e 0x93c1338269027a 0x114423980950f4e 0x1eb43c780250932))) (q (q (w 0x43a02cc01d00b2 0x1162044c0950016 0x219c01382ad079e 0x9e0168095049e) (w 0x9c3d5864d0f5d 0x80c16482cb039e 0x35409182f3157a 0x1eb41338269000e)) (q (w 0x2541278b430112 0x1e8c23980250f4e 0x1e00e878f00b2 0x76133810304d1) (w 0x9404a80fd0309 0x11cc00580e5000e 0x1e012800705a2 0x9a4133802d009d)))) (q (q (q (w 0x4ac5134025849e 0x1094210838f0c96 0x3e401282cb16ce 0x2c53680c11686) (w 0x26bc01a8381049e 0x79406740278026 0x2d1c308888f05e6 0xedc21e83af031a)) (q (w 0x113404f40358016 0xcdc46383650212 0x2c21280350236 0xc841278a6d0536) (w 0xedc1d78008806b 0x21cc1e5811b021a 0x29b401a87e7175a 0x26bc01380e70f3a))) (q (q (w 0x4c12780070016 0x9e0288009812a 0x61201aca490891 0x2e4050404f804e) (w 0x223c016804f157a 0x1e9c127800b04d2 0xb600480070f4a 0x79417981230309)) (q (w 0x1e84013802d111e 0x41436840098012 0x1c0058095004f 0x75449b818c805b) (w 0x13e190800b0fda 0x276c00e82511655 0x258c5328209009e 0x1b2422680311396))))) (q (q (q (q (w 0x2f2018c00b020a 0x4022816d023e 0x6bc09f40018156 0x6c400081b3003a) (w 0x2c19081ad036a 0x41401886c9003b 0xb400989af0016 0x152018c0950012)) (q (w 0x212022c96302d6 0x5645488047083e 0x203400d816b04c6 0x1f1c15180e100aa) (w 0x25400987e5008a 0xc4073819f0f3a 0x6e0098009000e 0xc600d87a100a2))) (q (q (w 0x1de4162845319f5 0xe2416f812101e6 0xb244c088db18c6 0xbac2e586cb157a) (w 0x82022c57d0ad6 0xb2420f85c90252 0x1b2c0918abd10ce 0xedc43186a900f6)) (q (w 0x1d542b580450f56 0x15f4003878f0012 0x6c3d780310f5a 0x2efc4154009812a) (w 0x1d4c00e82d3098e 0x28e4016858d13e2 0x21444d780f5068e 0x15c4009800b084e)))) (q (q (q (w 0x25200dc0950012 0x1e741688b91084e 0x1c00d80e7033e 0x42a00dc0130012) (w 0x254151800b152a 0x7600d8009005a 0xa8c00480990129 0x1c00e80e70036)) (q (w 0x1e009801d0f3a 0x6e00387a100a2 0x2400d804b0309 0x1ec55d401d800e) (w 0x332411780b70d52 0x1b2c09181a505e6 0x1e9c004800b01c2 0x6c00e819f0546))) (q (q (w 0x1c3d080070f1e 0x48c29c81a4800f 0xa004c0070016 0x2d416580b90176) (w 0x2af41348539111e 0x1eb40c2892d0246 0x67c12780ff0016 0x71c0b64003800e)) (q (w 0x2ec32081a10336 0x14e4496888f0172 0x48c1348b3305e6 0xc00980ad0d96) (w 0x67c12780ff0016 0xdaa001c095000e 0xfac2c883630de2 0x4ac0a7819b033a)))))) (q (q (q (q (q (w 0x10945b288ad015e 0x40c0a2838f0c8e 0xb3c1658b67004a 0x52c4278267020a) (w 0x93c4d285070016 0xc1a98051000e 0x134302812a8037 0x94c3fb88650966)) (q (w 0x101c1f281350a9e 0x21545d28347059a 0x15c45a986fd084e 0x76003800b01ea) (w 0x94c18684b703ad 0x2164375826d0a9e 0x44a010c007028e 0x254001800b0036))) (q (q (w 0x1e9c004878e8007 0x112004c095030a 0x48c17782c90c9a 0x1eac00487af0d96) (w 0x2604a87ad0006 0x2540048aef0309 0x2c0824009800e 0x2604a86cb0012)) (q (w 0x1c04a82310d2d 0x1edc0008b388037 0x6d401780bf0456 0x9fc19081ad00d6) (w 0x1c004800b0006 0xb941fd82d68003 0x45f786d101c2 0x6c11884550d92)))) (q (q (q (w 0x61400e86db0dae 0x26bc001827f012a 0x600380090026 0x24003802101d5) (w 0x8400086ce8043 0x5bc6604001830a 0xfec1db8ccd0266 0x1b242b581f901c2)) (q (w 0xc13f801d0db6 0x1744197801b135e 0x2ed416480130a2e 0x25400088b5023a) (w 0x1b3c0c280070012 0x1e72000c1850042 0x4009800b020a 0x24f2001c0950012))) (q (q (w 0x9442f188590622 0x20ac31e80bb0172 0x88c1a5864f0802 0xbcc51d85390556) (w 0x2c02d8123135e 0x2540008013000e 0x24a2000c0030012 0x175a001c9cb177e)) (q (w 0x1fc2fe822b00fa 0xc9412a80b101b2 0x274c2798857051e 0x2c1ca84f102e6) (w 0x8541c5400785a2 0x205400f8143083e 0x15bc2bf858117d6 0x9943fe83d90b4e))))) (q (q (q (q (w 0x6fc5638ac10076 0x1c073849708a2 0x3fc168830f0d52 0x133c04a8517033e) (w 0x28c056800d0542 0x1e000803f0026 0x3cc0a98d090201 0x1c3d785cb026e)) (q (w 0x1e000803f0026 0x26168848b05e1 0x19bc1f883f70861 0x48c59988670892) (w 0x2b41db80090d96 0x2600987ab046a 0xa840cf8007012a 0x4c07f80a3001a))) (q (q (w 0x28a003c001007e 0x1204163400d8002 0x1a00dc001093a 0x15c4531401d9472) (w 0x10a00fc7a1000e 0x102200ec01f003a 0x174236401f86c2 0x1c2c484990276)) (q (w 0x49a010c00102ba 0x1c04a802584fe 0x1408286d6805b 0x1624231825d0036) (w 0x3340ae845b04fa 0x40038095054a 0xcec03383ec805f 0x8445b4811b036a)))) (q (q (q (w 0xedc13f80050642 0xb40178195004e 0x9fc0028455135e 0x6c01080950146) (w 0x1c2c4846304ba 0x3340ae845b04fa 0x122013c001054a 0x1c13f802d800a)) (q (w 0x94003402f8f42 0x19fc0da8622804b 0x108412082cf09f6 0xc840368953084a) (w 0x9fc0028173173a 0x59c059853c8063 0x13fc1c983350ade 0x1f7c08b80e90ad2))) (q (q (w 0x424b81bf05ae 0x41401886d10db6 0x1c017827f000a 0x2d9c039403b8a2e) (w 0x25fc327864b00d2 0x10e13f8005166a 0xdf418e840513ad 0x10c1ae83ed084a)) (q (w 0x65411688970982 0x41436b8235076e 0x33413f800508aa 0xbc012803b00c2) (w 0x4003801d004e 0xe42007c02f001e 0x2da44cf80fb0a8a 0x9fc0028321173a))))))) (q (q (q (q (q (q (w 0x19040cb401d876e 0x225c5b382750982 0x96165822d15ce 0x1d4a013c0010731) (w 0xbe000815d090e 0x2da40da802b07d9 0x8440ca83210676 0x843b0875b076e)) (q (w 0x25412e801b0eba 0x121c231827d08b6 0x162422a80cd106a 0x2c000815d000e) (w 0xde2006c00d005e 0x25200dc00f0002 0x3c00580218226 0x23bc5ef402b800e))) (q (q (w 0x4e417f82ef0f3e 0x58c0bb84930a72 0x312c15087970f2a 0x96c00c8487043a) (w 0x340058001000e 0x101c031801e8033 0x26442a8347080a 0x15c437e80f5084e)) (q (w 0x7e00082a1019a 0x15ac249808f0575 0xa840b1801f02a2 0x96c0038487043a) (w 0x2c04a80190002 0x6c007802b001a 0x1b5c3c18104800f 0x3e0008160801b)))) (q (q (q (w 0x32200cc00104f1 0x412f401b8002 0xae000825a803f 0x10a2017c00104b9) (w 0x4215403b8002 0x116000842e8087 0x54a023c001087d 0x422e404b8002)) (q (w 0xf6000803c809b 0x55a027c00107bd 0x40af40518002 0x166000847a80ab) (w 0x121a02dc0010199 0x401f405d8002 0x18600082a0807f 0x56a033c0010549))) (q (q (w 0x40bb40698002 0x1b6000830480d7 0x22a031c00100c5 0x406140738002) (w 0x6000830080f7 0x1b2a03ec01f0045 0x189203fc75501fa 0x1e82042c23d0522)) (q (w 0xf4011407f80fe 0x1a400c403d80b2 0x214265401b8036 0x117c0f3878f0612) (w 0x85c17982cd1462 0x15b43d2844d05de 0x1e9c00081ff0076 0x16c3d1876b00d6))))) (q (q (q (q (w 0x1c02e813d00c2 0x38455d86a880d3 0x5a417980370466 0x174030804500d2) (w 0x1c035802b00b6 0x61c025803c80c3 0x1cc0b282930302 0x1fa01ec2a30056)) (q (w 0xf2030c7a100c2 0x26c4000803f03fe 0x1c3d1806b116a 0x8a000c06100fe) (w 0x201ec05900da 0x202cc03f0026 0x110a030c0591472 0xeec001865d031e))) (q (q (w 0x13c4076834717be 0x1fa449a82cd0956 0x2c3678571084e 0xe0038427147e) (w 0xac0c480470a49 0x162402d86c30da2 0xc0338427147e 0xe030800100b2)) (q (w 0x95a023ca3f0d9d 0x15c41a380f50a72 0x1ac1e04061884e 0x109c51c819900c2) (w 0x164001800b0002 0x18602281688007 0x1a600383b90f8d 0x26c40038427008d)))) (q (q (q (w 0x602c80030002 0xe00380630eb1 0x13a000c0010129 0x16c01180450262) (w 0x62022c01b007a 0x1b3a00cc00700c2 0x1c03487b1020a 0x10d40634047800a)) (q (w 0x16c3d7805505d6 0xc7c01a40558002 0x19bc3c783b710ce 0x2543d581230136) (w 0x1d543d386cb00aa 0x40338047089a 0x14201ac03f0026 0x5d408080170866))) (q (q (w 0x13617585cb009a 0xb63d0802d0069 0x1462038a7b1055 0x1442218aa900ad) (w 0x28ac10b89e303b6 0x343a028c125089a 0xe9c1db8283031a 0x113453280510236)) (q (w 0x4b4000832100ca 0xb401a8005012a 0x41404a402d808e 0x140168020808f) (w 0xa9c01d4021806a 0x6c02d805d01c6 0xae00082a30056 0x43d740218042)))))) (q (q (q (q (q (w 0xd608286da805b 0x400987e5012a 0xf2016c005005a 0x1aa4561804b0126) (w 0x1eac4338863083e 0x1e3c04a8123009a 0x843d2857d0d96 0xee016805b00ce)) (q (w 0xec3d680490129 0x2fbc078403b800a 0x6c20f80db10e6 0x1ec0a1802f1202) (w 0x15a402d806701a6 0x11200dc4ff0936 0x1d406d8023003e 0x31200fc06700f2))) (q (q (w 0x8a404b80d102aa 0x2fbc446840d01e2 0xedc0ca88531796 0x1b5c2e884bb117e) (w 0x1b3c369801f0036 0x1401086d10d92 0x19c01d8013007e 0x254003802d00b6)) (q (w 0x6c00280468037 0xac01d8013007e 0x7e01a803e8037 0x1eaa010c0010f3d) (w 0x1341d1402b809a 0x86010803f0056 0x86010812d0129 0x7a006c00d0745)))) (q (q (q (w 0x1ef43c587af0026 0x12401f401f8002 0x8a015c00b009a 0x3bc03b8071004e) (w 0x1c403e8018804f 0x6600d80ef00ee 0x1a642b080a900bd 0xb8c0468377014a)) (q (w 0xf1427f856900b6 0x5c41bb80a6805b 0xf4c02780f707ba 0x36c078802d0046) (w 0x13a016c3c500b6 0x29c011817101ee 0xf14016837b05c6 0x13fc2b488d9002e))) (q (q (w 0xf14029402381b6 0x46408a402d848e 0x10cc54783fd009e 0x6440168319002e) (w 0x1c06d805b0046 0xd341e180868047 0x9e01380238046 0xb618a80830081)) (q (w 0x64c04082f7091d 0x2b0c083819102e2 0x10cc2c188d91202 0x13fc2b4832d002e) (w 0x5200bc01b0022 0xf0c21a80911202 0x9c03b802d002e 0x5627f856900b6))))) (q (q (q (q (w 0x6602d80190045 0x64c0a480a9091d 0x5c1e2891b014e 0x4427f8569065a) (w 0x3c12c801b0322 0x5400c80370072 0x1b44118869717de 0x4c01f81050062)) (q (w 0x7c00580950056 0x1b0c000801b0042 0xac009803f020a 0x10c005801f012a) (w 0x343d5400b803e 0x1ba005c00b0f72 0x30240d3812f0066 0x17bc34384fd156e))) (q (q (w 0x30dc1d981110c96 0x176c446817d0282 0x8d428b80290f26 0x1df4009803f000a) (w 0x400d80950f1e 0xfc08286c3000e 0x2c04a878f0026 0x22d40054001800a)) (q (w 0x3600d800580d6 0x600d80050001 0x22002c0070f45 0x145c01f801b01fe) (w 0x2c04a80130eaa 0x12004c00d007e 0x2541db8235111a 0x945da40058036)))) (q (q (w 0x1df44468759003a 0x400583b7046a 0x2400280070036 0x16000800b012a) (w 0xedc11a888d0005 0x9fc00d80010016 0x48095000a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h28 h30 h32 h44 h52 h58 h59 h64 h76 h78 h79 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u76 Z2253 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2262 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2264 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2265 76) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2738362 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1130 21),(R u101 Z2322 101),Z3427⟩,⟨Z285,Z1352,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3821⟩,⟨Z675,(R u101 (R u65 Z1698 65) 101),Z2838,Z4003⟩,⟨Z967,(R u37 Z1959 37),(R u121 Z3138 121),Z4094⟩⟩,⟨⟨(R u65 Z32 65),Z1182,Z2383,Z3521⟩,⟨Z401,(R u76 Z1423 76),(R (R Z2697 u100 100) u124 124),Z3902⟩,⟨Z792,Z1773,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4022 u100 100)⟩,⟨Z1001,(R u101 Z1998 101),(R Z3205 u122 122),(R (R Z4124 u107 107) u112 112)⟩⟩,⟨⟨Z87,Z1218,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨(R (R Z483 u12 12) u42 42),Z1533,Z2767,(R Z3944 u78 78)⟩,⟨Z895,(R u37 Z1874 37),Z2910,Z4042⟩,⟨(R u21 Z1045 21),Z2035,Z3259,Z4142⟩⟩,⟨⟨Z139,(R u121 Z1274 121),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨(R u79 (R u76 Z544 76) 79),(R u79 Z1596 79),Z2802,Z3983⟩,⟨Z926,(R u37 Z1907 37),(R u121 Z2942 121),Z4061⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2183,Z3326,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1142 21),Z2333,Z3469⟩,⟨Z300,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2639,Z3825⟩,⟨(R (R Z695 u30 30) u142 142),Z1724,Z2842,Z4007⟩,⟨Z971,(R u37 Z1970 37),Z3158,Z4100⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1191 32),Z2390,Z3546⟩,⟨Z406,Z1447,(R u37 (R u21 Z2710 21) 37),(R Z3908 u107 107)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1785,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4027⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2017,(R Z3210 u122 122),(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),Z1227,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u76 Z499 76),Z1553,Z2776,(R (R Z3949 u78 78) u100 100)⟩,⟨Z899,(R u37 Z1882 37),(R u57 Z2925 57),Z4046⟩,⟨(R u21 Z1050 21),Z2064,Z3263,Z4147⟩⟩,⟨⟨Z157,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2588 u122 122),Z3749⟩,⟨(R u108 (R u76 Z600 76) 108),(R Z1601 u96 96),Z2812,Z3989⟩,⟨Z932,(R u37 Z1913 37),(R u121 Z3036 121),(R Z4080 u100 100)⟩,⟨(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),Z2345,Z3491⟩,⟨(R u79 Z335 79),Z1375,Z2644,Z3868⟩,⟨(R u79 Z768 79),(R Z1737 u42 42),Z2855,Z4013⟩,⟨Z982,(R Z1983 u167 167),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R Z4105 u100 100) u112 112)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1197 32),(R Z2408 u15 15),Z3608⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),(R u101 (R u85 Z2736 85) 101),Z3912⟩,⟨(R u21 (R u1 Z847 1) 21),Z1822,Z2892,Z4032⟩,⟨Z1031,Z2023,Z3231,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),(R u121 Z2516 121),Z3666⟩,⟨Z512,(R u32 Z1560 32),Z2791,(R Z3954 u78 78)⟩,⟨Z904,(R u101 Z1894 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4052⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3316 u96 96) u112 112) u124 124),Z4152⟩⟩,⟨⟨(R u76 Z172 76),Z1325,(R Z2593 u122 122),Z3756⟩,⟨(R u76 Z612 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2823,(R Z3993 u100 100)⟩,⟨Z944,(R u101 Z1933 101),(R u57 Z3106 57),(R Z4086 u112 112)⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3372,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R u106 Z2361 106),Z3505⟩,⟨(R Z349 u69 69),Z1391,Z2677,Z3898⟩,⟨(R u79 Z775 79),(R Z1761 u100 100),Z2862,Z4017⟩,⟨Z989,(R u101 Z1988 101),Z3198,(R Z4109 u100 100)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1202 32),Z2437,Z3613⟩,⟨Z465,(R u85 Z1488 85),Z2753,Z3917⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2906,Z4037⟩,⟨Z1039,Z2029,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1256,Z2551,Z3690⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1579 u15 15),Z2796,(R Z3959 u78 78)⟩,⟨Z922,(R u101 Z1901 101),(R u121 Z2938 121),Z4057⟩,⟨(R u85 Z1066 85),(R u108 (R u106 Z2154 106) 108),Z3321,Z4158⟩⟩,⟨⟨(R u76 Z181 76),(R Z1338 u122 122),Z2613,Z3811⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1672 1) 37),Z2829,(R Z3999 u112 112)⟩,⟨Z956,(R u101 Z1939 101),(R u57 Z3118 57),Z4090⟩,⟨(R u85 Z1110 85),(R u37 Z2290 37),Z3418,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1131 21),Z2325,Z3428⟩,⟨Z286,Z1353,(R (R Z2620 u59 59) u179 179),Z3822⟩,⟨Z682,(R u101 (R u65 Z1703 65) 101),Z2839,Z4004⟩,⟨Z968,(R u37 Z1960 37),(R u121 Z3143 121),Z4095⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1187 32),Z2385,Z3522⟩,⟨Z403,(R u76 Z1428 76),(R (R Z2698 u100 100) u124 124),Z3904⟩,⟨(R u32 Z793 32),Z1774,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4024 u107 107)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R Z3206 u122 122),(R Z4125 u107 107)⟩⟩,⟨⟨Z88,Z1220,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u76 Z488 76),Z1544,Z2768,(R Z3945 u78 78)⟩,⟨Z896,(R u37 Z1875 37),Z2911,Z4043⟩,⟨(R u21 Z1046 21),Z2047,Z3260,Z4143⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3743⟩,⟨(R u76 Z546 76),Z1597,Z2803,Z3984⟩,⟨Z927,(R u37 Z1908 37),(R u121 Z2943 121),Z4063⟩,⟨Z1076,Z2185,Z3327,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1144 21),Z2339,Z3470⟩,⟨(R (R Z321 u5 5) u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2641,Z3854⟩,⟨(R u79 Z754 79),Z1725,Z2849,Z4008⟩,⟨Z972,(R u37 Z1971 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4101⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1193 32),Z2394,Z3547⟩,⟨(R u1 Z408 1),(R u21 Z1458 21),(R u37 (R u21 Z2716 21) 37),(R Z3909 u112 112)⟩,⟨Z830,Z1788,Z2886,Z4028⟩,⟨Z1018,Z2019,Z3211,(R Z4129 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1230 u96 96),Z2488,Z3661⟩,⟨(R u106 (R u76 Z500 76) 106),(R u32 Z1554 32),Z2777,(R (R Z3951 u78 78) u107 107)⟩,⟨Z900,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4048⟩,⟨(R u21 Z1052 21),(R u57 Z2076 57),Z3292,Z4148⟩⟩,⟨⟨Z160,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2589 u122 122),Z3752⟩,⟨(R u108 (R u76 Z601 76) 108),(R u32 Z1614 32),Z2813,Z3990⟩,⟨Z936,(R u37 Z1915 37),(R u121 Z3038 121),(R Z4083 u107 107)⟩,⟨(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),Z2349,Z3495⟩,⟨(R u79 Z343 79),Z1388,Z2645,Z3870⟩,⟨(R u79 Z771 79),(R u106 Z1755 106),Z2856,Z4014⟩,⟨Z983,(R u101 Z1985 101),Z3187,(R Z4106 u100 100)⟩⟩,⟨⟨(R Z61 u130 130),(R u32 Z1199 32),(R u79 Z2424 79),Z3610⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),(R u101 (R u85 Z2742 85) 101),Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),Z1825,Z2896,Z4033⟩,⟨Z1036,Z2025,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),Z2537,Z3668⟩,⟨Z528,(R u32 Z1562 32),Z2792,(R Z3955 u78 78)⟩,⟨Z906,(R u101 Z1895 101),(R u121 Z2935 121),(R Z4053 u100 100)⟩,⟨(R u85 Z1061 85),(R u121 (R u106 Z2100 106) 121),Z3317,Z4153⟩⟩,⟨⟨Z173,Z1331,Z2594,Z3773⟩,⟨Z618,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2824,(R Z3994 u100 100)⟩,⟨Z945,(R u101 Z1935 101),(R u57 Z3111 57),Z4087⟩,⟨(R u85 Z1107 85),(R u37 Z2281 37),Z3384,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1170 85),(R u106 Z2372 106),Z3506⟩,⟨Z369,Z1392,Z2680,Z3899⟩,⟨(R u79 Z776 79),Z1765,Z2863,Z4018⟩,⟨Z990,(R u101 Z1995 101),Z3199,(R Z4110 u100 100)⟩⟩,⟨⟨(R u65 Z68 65),Z1205,Z2439,Z3632⟩,⟨Z476,(R u85 Z1490 85),Z2764,(R Z3941 u78 78)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2907,(R Z4038 u100 100)⟩,⟨Z1040,Z2030,Z3245,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2560,Z3692⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1591 79),Z2797,(R Z3960 u78 78)⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z4058⟩,⟨(R u85 Z1068 85),(R u106 Z2161 106),Z3322,Z4159⟩⟩,⟨⟨(R u76 Z184 76),(R Z1339 u122 122),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3816⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1677 1) 37),Z2830,(R Z4000 u112 112)⟩,⟨Z957,(R u101 Z1940 101),Z3129,Z4091⟩,⟨(R u85 Z1111 85),(R u101 Z2304 101),Z3420,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1133 21),Z2329,Z3430⟩,⟨Z289,Z1355,Z2625,Z3823⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),Z2840,Z4005⟩,⟨Z969,(R u37 Z1961 37),(R u121 Z3144 121),Z4096⟩⟩,⟨⟨Z35,Z1189,Z2387,Z3524⟩,⟨Z404,(R u76 Z1434 76),(R (R Z2699 u100 100) u124 124),Z3905⟩,⟨(R u32 Z797 32),Z1775,(R (R Z2883 u64 64) u184 184),(R Z4025 u112 112)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,(R Z3207 u122 122),(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),Z1221,(R (R Z2459 u64 64) u176 176),Z3645⟩,⟨(R u106 (R u76 Z489 76) 106),(R (R Z1547 u78 78) u96 96),Z2770,(R Z3947 u78 78)⟩,⟨Z897,(R u37 Z1878 37),(R u57 Z2923 57),Z4044⟩,⟨(R u21 Z1048 21),Z2053,Z3261,Z4144⟩⟩,⟨⟨Z151,Z1288,Z2579,Z3746⟩,⟨(R u79 Z550 79),(R u79 Z1598 79),Z2806,Z3985⟩,⟨Z929,(R u37 Z1910 37),(R u121 Z2944 121),Z4064⟩,⟨(R u21 Z1077 21),Z2188,Z3328,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1154 u151 151),Z2343,Z3488⟩,⟨(R u79 Z331 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2642,Z3865⟩,⟨(R u79 Z757 79),Z1728,Z2850,Z4009⟩,⟨Z980,(R u37 Z1972 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4102⟩⟩,⟨⟨(R u1 Z43 1),Z1195,Z2399,Z3551⟩,⟨(R u1 Z414 1),(R u21 Z1462 21),(R u37 (R u21 Z2719 21) 37),Z3910⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1813 u100 100) u107 107),Z2887,Z4029⟩,⟨Z1019,Z2020,Z3225,(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),Z1235,(R u57 Z2490 57),Z3663⟩,⟨(R u106 (R u76 Z501 76) 106),(R u32 Z1557 32),Z2778,(R (R Z3952 u78 78) u112 112)⟩,⟨Z901,(R u101 Z1889 101),(R u57 Z2927 57),Z4049⟩,⟨(R u21 Z1057 21),(R u57 Z2080 57),(R (R (R Z3313 u96 96) u112 112) u124 124),Z4149⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2591 u122 122),Z3753⟩,⟨(R u108 (R u76 Z610 76) 108),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2814,Z3991⟩,⟨Z941,(R Z1931 u166 166),(R u121 Z3040 121),(R Z4084 u107 107)⟩,⟨(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3357,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),(R Z2351 u42 42),Z3500⟩,⟨(R u79 Z344 79),Z1389,Z2646,Z3872⟩,⟨(R u79 Z772 79),(R u106 Z1756 106),Z2858,Z4015⟩,⟨Z985,(R u101 Z1986 101),Z3188,(R Z4107 u100 100)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1200 32),(R u79 Z2428 79),Z3611⟩,⟨Z455,(R u85 Z1482 85),(R u101 (R u85 Z2745 85) 101),Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),Z1831,Z2902,Z4034⟩,⟨Z1037,Z2026,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),Z2541,Z3670⟩,⟨Z532,Z1566,Z2793,(R Z3956 u78 78)⟩,⟨Z908,(R u101 Z1896 101),(R u121 Z2936 121),(R Z4055 u107 107)⟩,⟨(R u85 Z1062 85),(R u108 (R u106 Z2144 106) 108),Z3318,Z4154⟩⟩,⟨⟨(R u76 Z175 76),(R Z1336 u122 122),Z2606,Z3774⟩,⟨(R (R Z640 u5 5) u15 15),Z1659,Z2827,(R Z3997 u107 107)⟩,⟨Z946,(R u101 Z1937 101),(R u57 Z3112 57),Z4088⟩,⟨(R u85 Z1108 85),(R u37 Z2284 37),Z3412,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1171 85),(R (R Z2379 u78 78) u112 112),Z3517⟩,⟨Z389,Z1393,Z2686,Z3900⟩,⟨Z777,Z1770,Z2869,Z4020⟩,⟨Z992,(R u101 Z1996 101),Z3200,(R Z4112 u100 100)⟩⟩,⟨⟨(R u65 Z69 65),Z1214,Z2444,Z3635⟩,⟨(R (R Z481 u12 12) u42 42),(R u85 Z1493 85),Z2765,(R Z3942 u78 78)⟩,⟨Z883,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2908,(R Z4040 u107 107)⟩,⟨Z1041,Z2031,Z3252,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3694⟩,⟨(R u76 Z541 76),Z1592,Z2798,Z3981⟩,⟨Z924,Z1905,(R u121 Z2940 121),Z4059⟩,⟨(R u85 Z1069 85),(R (R u106 Z2168 106) u122 122),Z3323,Z4160⟩⟩,⟨⟨Z261,(R Z1340 u122 122),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3817⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1678 1) 37),Z2832,Z4001⟩,⟨Z959,(R u101 Z1941 101),(R u121 Z3132 121),Z4092⟩,⟨(R u85 Z1112 85),(R u101 Z2311 101),Z3424,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),Z2332,Z3449⟩,⟨(R (R Z298 u69 69) u78 78),Z1358,Z2630,Z3824⟩,⟨(R (R Z692 u30 30) u142 142),Z1712,Z2841,Z4006⟩,⟨Z970,(R u37 Z1969 37),Z3155,Z4099⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1190 32),Z2388,Z3525⟩,⟨Z405,(R (R Z1442 u96 96) u124 124),Z2700,(R Z3906 u100 100)⟩,⟨(R (R Z799 u12 12) u15 15),Z1782,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4026⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2016,(R Z3209 u122 122),(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1224,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u106 Z495 106),(R (R Z1550 u78 78) u96 96),Z2771,(R Z3948 u78 78)⟩,⟨Z898,(R u37 Z1879 37),(R u57 Z2924 57),Z4045⟩,⟨(R u21 Z1049 21),(R (R Z2058 u100 100) u112 112),Z3262,Z4146⟩⟩,⟨⟨Z154,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2583,Z3747⟩,⟨(R u79 Z555 79),(R u79 Z1599 79),Z2811,Z3986⟩,⟨Z930,(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122),(R Z4079 u100 100)⟩,⟨(R u21 Z1080 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),Z2344,Z3489⟩,⟨(R u79 Z334 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2643,Z3866⟩,⟨(R u79 Z765 79),(R Z1734 u42 42),Z2852,Z4010⟩,⟨Z981,(R u37 Z1974 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R Z4104 u100 100) u107 107)⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1196 32),(R Z2406 u15 15),Z3560⟩,⟨(R u1 Z415 1),(R (R Z1470 u30 30) u157 157),(R u37 (R u21 Z2720 21) 37),Z3911⟩,⟨(R u21 (R u1 Z842 1) 21),Z1819,Z2890,Z4030⟩,⟨Z1020,Z2022,Z3227,(R Z4132 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),Z2511,Z3665⟩,⟨(R u106 Z505 106),(R u32 Z1558 32),Z2790,(R Z3953 u78 78)⟩,⟨Z903,(R u101 Z1890 101),(R u57 Z2928 57),Z4051⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2086 u42 42),(R (R (R Z3315 u96 96) u112 112) u124 124),Z4150⟩⟩,⟨⟨(R Z163 u12 12),Z1319,(R Z2592 u122 122),Z3755⟩,⟨(R u108 (R u76 Z611 76) 108),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2815,Z3992⟩,⟨Z943,(R u101 Z1932 101),Z3105,(R Z4085 u112 112)⟩,⟨(R u85 Z1105 85),Z2276,Z3359,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),(R Z2354 u42 42),Z3501⟩,⟨(R u79 Z346 79),Z1390,Z2674,(R Z3896 u78 78)⟩,⟨(R u79 Z773 79),(R u106 Z1758 106),Z2859,Z4016⟩,⟨Z988,(R u101 Z1987 101),Z3194,(R Z4108 u100 100)⟩⟩,⟨⟨(R u65 Z64 65),Z1201,(R (R Z2429 u107 107) u112 112),Z3612⟩,⟨Z459,(R u85 Z1487 85),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2903,Z4036⟩,⟨Z1038,Z2028,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2548,Z3689⟩,⟨(R (R Z533 u12 12) u15 15),Z1571,Z2794,(R Z3957 u78 78)⟩,⟨Z920,(R u101 Z1898 101),(R u121 Z2937 121),(R Z4056 u112 112)⟩,⟨(R u85 Z1064 85),(R u106 Z2152 106),Z3319,Z4155⟩⟩,⟨⟨(R u76 Z178 76),(R Z1337 u122 122),Z2607,Z3810⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),Z2828,(R Z3998 u107 107)⟩,⟨Z954,(R u101 Z1938 101),(R u57 Z3117 57),Z4089⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),Z3417,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1180,Z2382,Z3519⟩,⟨Z400,Z1422,(R (R Z2694 u100 100) u124 124),Z3901⟩,⟨(R u32 Z791 32),Z1771,Z2875,Z4021⟩,⟨Z995,(R u101 Z1997 101),Z3204,(R Z4113 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),Z1215,Z2450,Z3637⟩,⟨(R (R Z482 u12 12) u42 42),Z1496,Z2766,(R Z3943 u78 78)⟩,⟨Z894,(R u37 Z1873 37),Z2909,(R Z4041 u112 112)⟩,⟨(R u21 Z1044 21),Z2034,Z3258,Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3703⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1595 79),Z2799,Z3982⟩,⟨Z925,(R u37 Z1906 37),(R u121 Z2941 121),Z4060⟩,⟨(R u85 Z1073 85),Z2181,Z3325,Z4161⟩⟩,⟨⟨(R Z270 u5 5),Z1341,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3820⟩,⟨Z672,(R u101 (R u65 Z1692 65) 101),Z2837,Z4002⟩,⟨Z962,Z1958,(R u121 Z3137 121),Z4093⟩,⟨Z1129,(R u101 Z2317 101),Z3425,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
