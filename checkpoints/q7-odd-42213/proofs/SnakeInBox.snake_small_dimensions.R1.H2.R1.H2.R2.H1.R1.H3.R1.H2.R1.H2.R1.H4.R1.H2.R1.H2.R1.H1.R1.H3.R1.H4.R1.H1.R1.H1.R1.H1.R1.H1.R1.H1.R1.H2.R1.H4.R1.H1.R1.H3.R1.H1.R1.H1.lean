import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 468400752277372936) (lf 15906480325) (lf 16577650871)) (node (lf 13892722831) (lf 35737416572945) (lf 9076770979996205891734) (lf 3309861)) (node (lf 12282159239) (lf 4501284810151336230938) (lf 14967038159) (lf 3219847)) (node (lf 1319069) (lf 35738154827808) (lf 128108608659625) (lf 1884262))) (node (node (lf 11074084997) (lf 1532077) (lf 16040845519) (lf 69826438225983)) (node (lf 1543675923) (lf 11879653521) (lf 8255135771) (lf 3309873)) (node (lf 118757994446996) (lf 11658617006051033448476) (lf 1013431976714698912) (lf 117658213859356)) (node (lf 1351717) (lf 125908377247941) (lf 69826438094895) (lf 1351717))) (node (node (lf 9597689991) (lf 12684992677) (lf 5839167571) (lf 3227907)) (node (lf 46732801187861) (lf 32988906012708) (lf 123709890977949) (lf 3195211)) (node (lf 33537319477269) (lf 69823350956087) (lf 1062977070778040484) (lf 136351522422836)) (node (lf 99517413499013) (lf 127008023109831) (lf 130857723298000) (lf 99517413499013))) (node (node (lf 9731907717) (lf 4058562945784431820814) (lf 46734747664404) (lf 3227927)) (node (lf 99516339626117) (lf 34088551759894) (lf 69825364418639) (lf 3162467)) (node (lf 12819062927) (lf 140200551866551) (lf 8781695141208057757862) (lf 139650862661696)) (node (lf 10847144912193109417990) (lf 181425459019852) (lf 2056419) (lf 10847144912193109417990)))) (node (node (node (lf 1106053) (lf 128104447385737) (lf 8707854109071898083468) (lf 16712122584)) (node (lf 927837190414786694) (lf 11879702697) (lf 136904298930391) (lf 3227943)) (node (lf 14429642899) (lf 12819325083) (lf 1843297) (lf 85771570872336)) (node (lf 1319057) (lf 869299194305052832) (lf 16712016101) (lf 1319057))) (node (node (lf 13221601413) (lf 3288703013) (lf 6510223439) (lf 69826371108926)) (node (lf 3025491222364862709779) (lf 3959857203) (lf 9224371956933029675162) (lf 3277117)) (node (lf 1270046982634954770) (lf 103916399665309) (lf 6913040483) (lf 1277980)) (node (lf 55528894308389) (lf 116561924366468) (lf 17114718439) (lf 55528894308389))) (node (node (lf 11208351879) (lf 15906349229) (lf 5839151123) (lf 3318163)) (node (lf 10537312403) (lf 103366241173668) (lf 123709890863261) (lf 3342667)) (node (lf 51131384569869) (lf 11732417495893935570990) (lf 1892455) (lf 116560447045686)) (node (lf 810742502202318980) (lf 126457663250566) (lf 129757943038128) (lf 810742502202318980))) (node (node (lf 756683911430455428) (lf 12819226791) (lf 972894631594852500) (lf 3162395)) (node (lf 1237015) (lf 1107989974220161174) (lf 140202833862875) (lf 3178861)) (node (lf 999903581619568790) (lf 17114325175) (lf 1908841) (lf 126458065109076)) (node (lf 100616656707719) (lf 14631420108) (lf 1859763) (lf 100616656707719)))) (node (node (node (lf 1089541) (lf 1044928033423917192) (lf 6375989319) (lf 8523833435)) (node (lf 2951695242168969035784) (lf 106114751766697) (lf 16711885013) (lf 3162411)) (node (lf 118209782145159) (lf 35738222026805) (lf 53332555735073) (lf 116557896908816)) (node (lf 15101075617) (lf 5704884293) (lf 200118431744044) (lf 15101075617))) (node (node (lf 7231862348606289805445) (lf 4094009381) (lf 6510223377) (lf 1148555360443547838)) (node (lf 14161207443) (lf 12282405043) (lf 51133398294557) (lf 3211583)) (node (lf 10537361555) (lf 103915996946589) (lf 55531981545509) (lf 125355600674856)) (node (lf 10773348923201055662084) (lf 6912860231) (lf 17114718383) (lf 10773348923201055662084))) (node (node (lf 7305658333200028598407) (lf 3288719399) (lf 14698602707) (lf 3211529)) (node (lf 117108525670547) (lf 103366241058964) (lf 995415378645057692) (lf 3277149)) (node (lf 121508719730843) (lf 140200686117051) (lf 56631493189671) (lf 126456051843126)) (node (lf 25841275035655) (lf 5436383241) (lf 811091) (lf 25841275035655))) (node (node (lf 112710479126669) (lf 16040452239) (lf 52232641372183) (lf 3326235)) (node (lf 1252047976952643590) (lf 1531963) (lf 15101321431) (lf 3211631)) (node (lf 35736342732817) (lf 35738356260913) (lf 66527500754985) (lf 1753174)) (node (lf 819750800968704134) (lf 7315529805) (lf 16712130791) (lf 819750800968704134)))) (node (node (node (lf 4630683653) (lf 483373) (lf 14966989007) (lf 17114816731)) (node (lf 7674638256168252850316) (lf 12953460909) (lf 6241869907) (lf 3309867)) (node (lf 14563844233) (lf 35738221977629) (lf 53332488618016) (lf 92369446043676)) (node (lf 106113677893777) (lf 6778560517) (lf 130307497500845) (lf 106113677893777))) (node (node (lf 4764803079) (lf 11879686309) (lf 15101206733) (lf 3162371)) (node (lf 46731190509587) (lf 12282388627) (lf 51132995575837) (lf 3342661)) (node (lf 14698373275) (lf 1564735) (lf 468429893160960036) (lf 105565196386356)) (node (lf 125905692598437) (lf 6912794631) (lf 1144045712428351662) (lf 125905692598437))) (node (node (lf 2751602697) (lf 3154436111) (lf 46734814781461) (lf 3227925)) (node (lf 14295474325) (lf 34638307581975) (lf 53332690001999) (lf 3277151)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 468430992672604198) (lf 123158187999296)) (node (lf 56627600613383) (lf 57179973910536) (lf 2056439) (lf 56627600613383))) (node (node (lf 1216014783430647814) (lf 26941189333009) (lf 51682885550102) (lf 3277089)) (node (lf 14429642899) (lf 8254890043) (lf 140202699612375) (lf 3309935)) (node (lf 1297071879269613584) (lf 292768064666468384) (lf 7047258153) (lf 139653010145376)) (node (lf 26940786663461) (lf 14027432133) (lf 17114783959) (lf 26940786663461))))) (node (node (node (node (lf 155653) (lf 468400752277356552) (lf 13758931085) (lf 2039929)) (node (lf 11745222791) (lf 11215841098488869093392) (lf 9076798002144061472918) (lf 3326245)) (node (lf 14429642887) (lf 12819341499) (lf 17114587351) (lf 3277179)) (node (lf 10805813393) (lf 106115557105825) (lf 16712016103) (lf 139653412798566))) (node (node (lf 13221568645) (lf 1532079) (lf 14966972559) (lf 69827176546398)) (node (lf 3422724115) (lf 12953460881) (lf 4501428942933745877018) (lf 3326257)) (node (lf 118757323341960) (lf 11658630518499183001628) (lf 1013431976446263456) (lf 123155772080156)) (node (lf 29140078370853) (lf 117111747289221) (lf 1648386740300070990) (lf 29140078370853))) (node (node (lf 10134560903) (lf 11611185293) (lf 6107603027) (lf 3252619)) (node (lf 46732801122309) (lf 32988906012692) (lf 121510733455517) (lf 3244363)) (node (lf 51129505521685) (lf 69823350956079) (lf 1044961022799544484) (lf 1474612)) (node (lf 125906229502117) (lf 118211393151111) (lf 130857723297968) (lf 125906229502117))) (node (node (lf 92918464454789) (lf 11879702695) (lf 50583239688212) (lf 3277079)) (node (lf 117108525670533) (lf 100617327796375) (lf 12913288357932669026382) (lf 3228003)) (node (lf 14966513807) (lf 17114325179) (lf 9076843046387410583718) (lf 117661971955796)) (node (lf 100617059377319) (lf 1695949) (lf 2056403) (lf 100617059377319)))) (node (node (node (lf 1204357) (lf 792726454291169416) (lf 5436465223) (lf 136905708339416)) (node (lf 2951695233922430500872) (lf 106114751783057) (lf 15101272279) (lf 3260711)) (node (lf 118209782145171) (lf 16845889723) (lf 53332690051153) (lf 98965710602256)) (node (lf 1581217) (lf 106115624206496) (lf 15638241449) (lf 1581217))) (node (node (lf 11074183301) (lf 4094042157) (lf 53331750412305) (lf 572024230268092478)) (node (lf 10134659219) (lf 3557187603) (lf 1810525) (lf 3309885)) (node (lf 1270064574820999186) (lf 106115557138605) (lf 194620404039779) (lf 139648446742556)) (node (lf 55528088969221) (lf 125358017388676) (lf 16040911055) (lf 55528088969221))) (node (node (lf 13355835527) (lf 15906218125) (lf 14430150867) (lf 3326211)) (node (lf 12147925139) (lf 103366241173652) (lf 121510330736797) (lf 3211601)) (node (lf 2213753419977885646860) (lf 11732696719620923932718) (lf 61029942616135) (lf 117659958689846)) (node (lf 1026915284316102788) (lf 5436399685) (lf 1007715) (lf 1026915284316102788))) (node (node (lf 86321394720901) (lf 11745419407) (lf 990909030104334484) (lf 3244315)) (node (lf 47832446984211) (lf 1107986125593821334) (lf 15101321435) (lf 3244397)) (node (lf 999903581619568782) (lf 17114325167) (lf 7047274597) (lf 1736788)) (node (lf 127005875314855) (lf 1679437) (lf 1728691) (lf 127005875314855)))) (node (node (node (lf 1409359877) (lf 1044931881915957384) (lf 7449731143) (lf 8523833403)) (node (lf 79724190736521) (lf 97318390276241) (lf 16711950553) (lf 3195179)) (node (lf 14563942551) (lf 35738222026781) (lf 53332622934096) (lf 126453501706256)) (node (lf 10805813393) (lf 6778626117) (lf 15906676941) (lf 10805813393))) (node (node (lf 1105927) (lf 3020201997) (lf 12396644407632502292496) (lf 1148555359906676926)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 53332555767885) (lf 3326271)) (node (lf 12550643867) (lf 864795044787683500) (lf 57731139018789) (lf 126455112319016)) (node (lf 10773348927599370608644) (lf 5302181895) (lf 140203773452495) (lf 10773348927599370608644))) (node (node (lf 1122313) (lf 4228259887) (lf 14430134419) (lf 3244303)) (node (lf 117110136283283) (lf 1499191) (lf 1826911) (lf 3293533)) (node (lf 103914386137229) (lf 106115691372719) (lf 61029808136231) (lf 1490998)) (node (lf 56628003282983) (lf 57179973926980) (lf 811059) (lf 56628003282983))) (node (node (lf 95118293049477) (lf 8781505959783715618958) (lf 51682885648454) (lf 3178785)) (node (lf 1252047979033059334) (lf 4228358203) (lf 140202833862863) (lf 3244399)) (node (lf 53328528777233) (lf 35738356260897) (lf 7047274537) (lf 139652339056726)) (node (lf 1035923583082487942) (lf 6241755205) (lf 16712130775) (lf 1035923583082487942)))) (node (node (node (lf 4630814725) (lf 483375) (lf 14966972615) (lf 17114816699)) (node (lf 7674638256168252850312) (lf 11879686289) (lf 8255152219) (lf 3326251)) (node (lf 14563942537) (lf 35738221912093) (lf 1013431976714764496) (lf 100066027552796)) (node (lf 12953329809) (lf 55531042086981) (lf 1957999) (lf 12953329809))) (node (node (lf 2617434119) (lf 12685025453) (lf 14027432081) (lf 3187075)) (node (lf 46732801122323) (lf 12550824083) (lf 12839366271999406604316) (lf 3211591)) (node (lf 981886983818403986) (lf 35738356244535) (lf 486445941139210276) (lf 123157382692916)) (node (lf 99517145063557) (lf 56630687948871) (lf 16040960177) (lf 99517145063557))) (node (node (lf 9740061023700435124228) (lf 7449468967) (lf 51132995510293) (lf 3326229)) (node (lf 12147925125) (lf 34088551858214) (lf 69825498701911) (lf 3293535)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 495453140528185382) (lf 125357211287616)) (node (lf 56628540203047) (lf 647245) (lf 2023651) (lf 56628540203047))) (node (node (lf 9731956871) (lf 35737416622097) (lf 9076798002144061571270) (lf 3178789)) (node (lf 1237127) (lf 4228341787) (lf 14967070935) (lf 3342703)) (node (lf 1297089471455658000) (lf 35738289143856) (lf 8121032745) (lf 126459138850916)) (node (lf 22542605918217) (lf 14832771277) (lf 17114783927) (lf 22542605918217))))) (node (node (node (node (lf 155655) (lf 92919941079177) (lf 15906611405) (lf 136905708339416)) (node (lf 13892706439) (lf 11215908654132681342992) (lf 9076798001593970114710) (lf 3162407)) (node (lf 14429905047) (lf 12685107355) (lf 17114587343) (lf 3309947)) (node (lf 12953329821) (lf 869299194305052832) (lf 15638257833) (lf 2031736))) (node (node (lf 10000375941) (lf 12483674284) (lf 16040714383) (lf 69827176546366)) (node (lf 1812127763) (lf 1466419) (lf 14967087323) (lf 3178813)) (node (lf 118757994446984) (lf 106115557187765) (lf 1013430876934635680) (lf 125354795368476)) (node (lf 55528357437477) (lf 125907840311429) (lf 1648378493358686254) (lf 55528357437477))) (node (node (lf 11208302727) (lf 15906218149) (lf 5704933395) (lf 3260675)) (node (lf 10182836931262867980292) (lf 29140413874196) (lf 123709890928845) (lf 3260747)) (node (lf 51131384602653) (lf 69823216705591) (lf 1062975421309026468) (lf 139650057355316)) (node (lf 125905692565637) (lf 127008023044231) (lf 1071986469257216176) (lf 125905692565637))) (node (node (lf 11342520453) (lf 12819243183) (lf 990910679573217476) (lf 3293463)) (node (lf 117110136283269) (lf 855784546461073558) (lf 12913288357382577635406) (lf 3309923)) (node (lf 855771900466610318) (lf 12819292335) (lf 9076870068535266164902) (lf 123159530176596)) (node (lf 96218610196615) (lf 1794253) (lf 2056371) (lf 96218610196615)))) (node (node (node (lf 1204359) (lf 1044931881915957412) (lf 6376005711) (lf 16712007896)) (node (lf 2951695242168969052172) (lf 12953460911) (lf 16711885015) (lf 3309863)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 53332690051105) (lf 100065222246416)) (node (lf 1843361) (lf 106115489988768) (lf 136904835899561) (lf 1843361))) (node (node (lf 13221666949) (lf 3288702989) (lf 6510223437) (lf 1148555360443678942)) (node (lf 10403094675) (lf 3959873587) (lf 53332555817045) (lf 3326269)) (node (lf 1270064576834273307) (lf 106115557138589) (lf 15504023779) (lf 98967321215016)) (node (lf 55528894341157) (lf 1630279) (lf 16040911023) (lf 55528894341157))) (node (node (lf 13355901063) (lf 8707709976289488437388) (lf 14698586323) (lf 3350935)) (node (lf 14295408787) (lf 99517749035156) (lf 1008927827197329612) (lf 3178845)) (node (lf 3394471143134332141580) (lf 106115691405495) (lf 57731273252903) (lf 123157516910646)) (node (lf 1368103) (lf 7047012421) (lf 1007699) (lf 1368103))) (node (node (lf 95117487743109) (lf 12819226767) (lf 990910679573102740) (lf 3277083)) (node (lf 47832446984199) (lf 1107989974220062870) (lf 123710025162959) (lf 3309933)) (node (lf 999903581619536014) (lf 9371810785588751548590) (lf 57731273498665) (lf 139652204838996)) (node (lf 127005875364007) (lf 5436448837) (lf 1126035161941164210) (lf 127005875364007)))) (node (node (node (lf 4630585349) (lf 1044931881915941000) (lf 7449862223) (lf 8255135803)) (node (lf 6493974569610265067656) (lf 11879686313) (lf 1117015867454570708) (lf 3244331)) (node (lf 14563860617) (lf 33539064504349) (lf 53332622934048) (lf 1179664)) (node (lf 12953329821) (lf 6778691653) (lf 15906676909) (lf 12953329821))) (node (node (lf 1543577607) (lf 7315234853) (lf 15101206735) (lf 1148553160883421374)) (node (lf 1220629) (lf 12148170899) (lf 53332555767837) (lf 3350935)) (node (lf 14698127515) (lf 864795044787617948) (lf 486445941139456068) (lf 1376296)) (node (lf 99517413531813) (lf 6912925767) (lf 140203773452463) (lf 99517413531813))) (node (node (lf 1140924423) (lf 7449485359) (lf 1744981) (lf 3178773)) (node (lf 10537312389) (lf 34638307680279) (lf 53332690034775) (lf 3342685)) (node (lf 6936696433977169445004) (lf 12953575607) (lf 495453140528414790) (lf 116561118134336)) (node (lf 30239321546759) (lf 57179302821896) (lf 679987) (lf 30239321546759))) (node (node (lf 918828891648401540) (lf 1450033) (lf 51682885648406) (lf 3211553)) (node (lf 1237139) (lf 4094124083) (lf 15101321423) (lf 3260783)) (node (lf 53330676293661) (lf 35738356162593) (lf 8121032805) (lf 125359358771296)) (node (lf 1035927981531652230) (lf 7315628109) (lf 16712130743) (lf 1035927981531652230)))) (node (node (node (lf 9463472261) (lf 163831125229612) (lf 16040714439) (lf 2089087)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 6376087635) (lf 3178801)) (node (lf 87970997764232) (lf 33538661785629) (lf 8302034753247350751392) (lf 105563585773596)) (node (lf 15100813457) (lf 55531042021381) (lf 69826438291535) (lf 15100813457))) (node (node (lf 4764917767) (lf 11879686285) (lf 15101206673) (lf 3195139)) (node (lf 29139004465157) (lf 1482805) (lf 12839352759550854397980) (lf 3227975)) (node (lf 1286173) (lf 69823350956091) (lf 128108474179749) (lf 125356405981236)) (node (lf 125906229469349) (lf 56630687883271) (lf 16040927409) (lf 125906229469349))) (node (node (lf 9731907719) (lf 4228243471) (lf 50583239802948) (lf 3162391)) (node (lf 14295408773) (lf 34088551858198) (lf 69825498701903) (lf 3318163)) (node (lf 8117414157133615890572) (lf 17114341567) (lf 9076870068535266394310) (lf 126456722931776)) (node (lf 56628540137479) (lf 745549) (lf 2023635) (lf 56628540137479))) (node (node (lf 113809185431687) (lf 35737416605737) (lf 8191327264458147414166) (lf 3195173)) (node (lf 1499287) (lf 8254906427) (lf 17114587355) (lf 3252619)) (node (lf 1297089473536073756) (lf 35738289143840) (lf 15638257893) (lf 1867876)) (node (lf 468400752277372964) (lf 15906513101) (lf 16577781975) (lf 468400752277372964))))) (node (node (node (node (lf 141838207991812) (lf 97318121808009) (lf 14832738445) (lf 16712122600)) (node (lf 13892968591) (lf 106114751783081) (lf 14564384981) (lf 3211559)) (node (lf 12282159251) (lf 16845873339) (lf 9371954918371161194702) (lf 3342715)) (node (lf 15100813469) (lf 106115624304800) (lf 136904835915945) (lf 2080894))) (node (node (lf 11074117765) (lf 1417261) (lf 1712209) (lf 69827176415294)) (node (lf 3422740499) (lf 3691421747) (lf 14967070875) (lf 3244349)) (node (lf 118757994430600) (lf 106115557187741) (lf 1859683) (lf 126454307012636)) (node (lf 29139809902597) (lf 125908377182341) (lf 1648386740299874350) (lf 29139809902597))) (node (node (lf 13355786375) (lf 12684992653) (lf 6107619411) (lf 3293443)) (node (lf 10182981046450943836164) (lf 32988905898004) (lf 123709890928797) (lf 3293515)) (node (lf 51131384569877) (lf 69823216672815) (lf 1062977070777794724) (lf 105565330604086)) (node (lf 125906229436549) (lf 117661570228358) (lf 130857454665904) (lf 125906229436549))) (node (node (lf 11342585993) (lf 11879702671) (lf 990910679573217428) (lf 3326231)) (node (lf 7822230220957683957892) (lf 1107989974220161190) (lf 123710025195735) (lf 3342691)) (node (lf 999887088542466190) (lf 140200551833775) (lf 9076870067985174806694) (lf 125358553464916)) (node (lf 127005338443943) (lf 1794255) (lf 1859795) (lf 127005338443943)))) (node (node (node (lf 9798992004) (lf 8560081976655523119240) (lf 7449747535) (lf 2056315)) (node (lf 2951695242168969052168) (lf 11879702673) (lf 15101272277) (lf 3326247)) (node (lf 14429905047) (lf 1548349) (lf 53332689952801) (lf 105562780467216)) (node (lf 12953329809) (lf 1613893) (lf 16712016041) (lf 12953329809))) (node (node (lf 13221798021) (lf 7315267629) (lf 53331750395921) (lf 1148555360443678910)) (node (lf 14161191059) (lf 3691405331) (lf 53332555816989) (lf 3162431)) (node (lf 1270064576834265106) (lf 106115557073053) (lf 1876069) (lf 105564391079976)) (node (lf 55528894275589) (lf 5839118407) (lf 17114718415) (lf 55528894275589))) (node (node (lf 13356032135) (lf 1433647) (lf 14295916691) (lf 3178761)) (node (lf 99516339626131) (lf 846776247694688404) (lf 1008927827197264028) (lf 3244381)) (node (lf 103914386186381) (lf 12953575611) (lf 61029808365607) (lf 125356540198966)) (node (lf 30239724216359) (lf 4765294601) (lf 1007667) (lf 30239724216359))) (node (node (lf 95118293082253) (lf 16040583343) (lf 1761367) (lf 3293467)) (node (lf 1252030384766599174) (lf 9076653868811560468630) (lf 140202833862871) (lf 3342701)) (node (lf 1318945) (lf 1581121) (lf 8121032807) (lf 136353804124246)) (node (lf 127005875298439) (lf 6241787981) (lf 17114800375) (lf 127005875298439)))) (node (node (node (lf 2483200005) (lf 385069) (lf 14027448519) (lf 1702429936633724986)) (node (lf 7674566190327676371080) (lf 106114751766673) (lf 6376104027) (lf 3260715)) (node (lf 14563942549) (lf 35738221977645) (lf 53332622835744) (lf 139647641436176)) (node (lf 15100813469) (lf 5704818693) (lf 15906480301) (lf 15100813469))) (node (node (lf 2617319431) (lf 7315365933) (lf 14027448465) (lf 9408965512754617893054)) (node (lf 29139004465171) (lf 12550856883) (lf 53332555702301) (lf 3227973)) (node (lf 12550627475) (lf 851282596235411612) (lf 486445941139456036) (lf 139649252048936)) (node (lf 95119098552453) (lf 5839052807) (lf 140203773255855) (lf 95119098552453))) (node (node (lf 2751537159) (lf 4228243495) (lf 51132995625029) (lf 3195157)) (node (lf 12147990677) (lf 30239992635415) (lf 69825498701915) (lf 3211615)) (node (lf 8117288054694580748428) (lf 140200686117047) (lf 495453140528414758) (lf 117660629778496)) (node (lf 56628540153895) (lf 57179973926920) (lf 67076786634802) (lf 56628540153895))) (node (node (lf 918828892453707908) (lf 35737416622121) (lf 47834259308566) (lf 3244321)) (node (lf 12282159251) (lf 4094124059) (lf 17114603743) (lf 3285391)) (node (lf 53330676293649) (lf 35738221944865) (lf 66527500738601) (lf 1835104)) (node (lf 1384489) (lf 6241755149) (lf 17114783975) (lf 1384489)))) (node (node (node (lf 10000343173) (lf 1433773) (lf 13893165199) (lf 69827243532351)) (node (lf 1204243) (lf 12953460905) (lf 8255168603) (lf 3260721)) (node (lf 972865490509791368) (lf 11658630518499585654812) (lf 1013431976714764448) (lf 116558702215196)) (node (lf 15101075617) (lf 11953940565911115702276) (lf 69826438291503) (lf 15101075617))) (node (node (lf 4765048839) (lf 15906250925) (lf 1728595) (lf 3219847)) (node (lf 46731190509573) (lf 33538661720085) (lf 123709890978005) (lf 3162443)) (node (lf 51131384569883) (lf 35738356211759) (lf 1062977070778040516) (lf 126455917625396)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 15906513073) (lf 125905424130181))) (node (node (lf 11342520455) (lf 7449600047) (lf 50583239802900) (lf 3211543)) (node (lf 14295670933) (lf 30239925518358) (lf 69825364451415) (lf 3342687)) (node (lf 14966841505) (lf 12819325111) (lf 9076870068535266394278) (lf 1572928)) (node (lf 10847144907794660253702) (lf 745551) (lf 2023603) (lf 10847144907794660253702))) (node (node (lf 11745239183) (lf 26941055115281) (lf 9076798002144061571222) (lf 3227941)) (node (lf 1761431) (lf 8254873627) (lf 140202699579599) (lf 3187075)) (node (lf 1297089473536073744) (lf 35738289045536) (lf 136904835916005) (lf 139653278580836)) (node (lf 468396903785332744) (lf 14832738501) (lf 16577781943) (lf 468396903785332744))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ca3c4c3b508e5 0xbb23c5c3bb09b2 0xba2172c2e50bbe 0x6ec16842ed8562) (w 0x110423a40e181c2 0xd441ad82248f1b 0xd6e2e6862686a3 0xb2a3c7c40300e9)) (q (w 0xed423c4791865a 0xd1c0e782da8f27 0x19ec34a81b1043a 0x18e4320863b0c86) (w 0x9c40444795800e 0x177c2f4855e8f2f 0x1e6e2e782dc8f33 0xdb23cec2a705b9))) (q (q (w 0x117a3cfc2bb0572 0x17e423f47a18882 0x3a3d2c0ff0f47 0x120a3d3c0f501f6) (w 0x1a2a23ec47d0bba 0x6443af44838dee 0x4923d4c7770d17 0xd6411247ab831a)) (q (w 0x62c092434f869e 0x1eb6220847286b3 0x8923d7c7010d81 0xd643ac47b186d6) (w 0x14e23d9c125031a 0xda417447b58ba2 0xbfc09747b78bf6 0x180417442ff8942)))) (q (q (q (w 0x1ee6278847e8943 0x189a3ddc5cd0c45 0x197c07747bd8682 0x1f060c081648f7f) (w 0x8923e1c65f01e1 0x96416d47c58522 0x6040b3425984ba 0x1f2615382c48f8f)) (q (w 0x1d0a324c6490cc9 0x1b1a332c76b01be 0x8741f086990dba 0x1f362fa86088f97) (w 0x34c3e7c2b50595 0x1f4e19c82e88fa3 0x1f560c5835d0715 0x1a6e10e864d0d35))) (q (q (w 0xba23ebc44b08cd 0x7a417247d98bf6 0x1f761ae816c8fb7 0x1e923efc5d30a71) (w 0x60408f47a58a06 0x198637e86608fc3 0x199a3f1c2b10595 0x1f9607786678c9a)) (q (w 0xb923f3c2390449 0xd8411247e983c6 0x1cec0cf87388fd7 0x65c0ca87588fdb) (w 0x1fc622084608fdf 0x189a3f9c4f108f9 0x17ac17547f58c22 0x62c08e47f78bba))))) (q (q (q (q (w 0x1fee2fd82ea8ff3 0x8723fec5d508c1 0x17bc30446998d32 0x200614f838a8fff) (w 0x1f760c884f70fb9 0xbaa401c35b08e9 0x3dc00748058c02 0xc6416148078202)) (q (w 0xb0a405c2a71013 0x5bc1c0480d854e 0x20461a082da901f 0x141a409c0d5024d) (w 0x175416144a7894e 0x205e19c82da902b 0x1bc240cc4db08e5 0x169440dc3e10f5e))) (q (q (w 0x20442e787bc903b 0xc641c047bd89b6 0x20860bb8516903f 0x1a54411c6fd0c81) (w 0x208c3614825800e 0x1efa411c3e1000e 0x18fe003863d0c7e 0xb323dfc2a70581)) (q (w 0xe5422e48278562 0x20ae22088189053 0x14e2416c2a705b5 0xc241b6482f8352) (w 0x192a1b6c16d02ce 0xad4059464b8c9a 0x11742e885348c9b 0xd7c12082249063)))) (q (q (q (w 0xac417682cd0596 0x1f3e06787ce9067 0x89241ac1a903f9 0xd044164837856e) (w 0x12d4060845e9073 0x20f62e782da9077 0x14e241fc1a10589 0xe1a420c1a90af2)) (q (w 0xe543ad4843869a 0x105c2cb83e8908b 0x17022cbc5c70b86 0x89211fc5c7047e) (w 0x13ec23f48478c36 0x212e197834e9093 0x21360c2838d0716 0x1a427c57903fd))) (q (q (w 0x117a320c6430c82 0xe5423146438baa 0x190e32182c490a3 0xf52429c13302d1) (w 0xe5439e4855872a 0x215e34d86fa8e7b 0xba242cc3950e9d 0xb2242dc1ed106e)) (q (w 0x79c112485d8562 0x2186099815a90bf 0x1462412c8250439 0x173c16148638862) (w 0x1a5634a821c90cb 0xf82433c5d305b5 0xc9411246c38d86 0xcc4194822490d3)))))) (q (q (q (q (q (w 0x13f409a84a88653 0x90416543318c32 0x21b62e7862690d7 0x1a437c4b308b9) (w 0x117a31cc63b0c72 0x21c6394863b896a 0x11e2439c4b50a29 0x13f431b487581d2)) (q (w 0x110423b48778c32 0x169419e885690f3 0x21ee311862704be 0x213a43ec2a705bd) (w 0xe9c2a1484f8352 0x21fe0378098874f 0x19a2440c2a50585 0xa9417446698dfe))) (q (q (w 0x221614d80989107 0x1c54410c4311041 0x2226074816c910f 0x222e22782b90bd9) (w 0x344446c1310165 0x22461b18636911f 0x182a449c4910c15 0x3f408e460b891a)) (q (w 0x225e2f88606912b 0x59a44cc13502b1 0x112c23f489b815a 0x227e1408380913b) (w 0x13941f087af0dad 0xcce182833289cb 0x2223d7c61b1121 0x8f4112489184d6)))) (q (q (q (w 0x21a619588689143 0x1472451c4930c19 0x112c23448a5882e 0x22a607e82e8914f) (w 0x14de16285d30a6d 0x22ae2e383fd0b85 0x22b623b85d10aa9 0xe2c1c3828b10d1)) (q (w 0x22c62c48606915f 0xe2a459c1c3069d 0x21c0b548b5851a 0x22e603f809a916f) (w 0x120245dc5b50449 0x22f6300810b08a6 0xc9e193832f0449 0xe3245fc2990449))) (q (q (w 0x72c16448c18532 0x572110c2210566 0x167c3e548c38486 0x17442ac48c58b3a) (w 0x23262c1860c918f 0x36c09380210599 0xe341a983269197 0xc9c42148cd8716)) (q (w 0x233414c828d044a 0x230619588c09087 0xe1c1c68299069d 0x110439e8460919b) (w 0x234621a8522919f 0x148a469c4f10a45 0x147a46ac43509da 0x159a46bc4e70982))))) (q (q (q (q (w 0x236e2cd88d9875a 0x2376092801f0241 0xe2a46fc4ab08d9 0xcac434834f04c6) (w 0xe3414b834e91c3 0x1fc13948e3870e 0x21a4470834f0516 0x22fa139c8e30656)) (q (w 0xe1c1c6834d06a6 0x23864638476917f 0xb42186c1330619 0x56200fc01f0042) (w 0xed423b48e58266 0x99613287e691cf 0x11a23f3c0470ac5 0xd4445a48e981be))) (q (q (w 0x23ae1c783d8916b 0xb32476c5a90c59 0x112c47448ef8bd2 0x192e325800691e3) (w 0x158a479c4ef08f9 0x23d6296857d0bfa 0x156a47bc05907b1 0x1fc0b648f9876a)) (q (w 0x23f603d809a91f7 0xcd21b3c3670fd5 0x71c16642238446 0xbb413482ea8fd7) (w 0x17fc17648ff8562 0x21ae43582cc9203 0x5b23d1c4ef0f45 0x240e1b282e504d6)))) (q (q (q (w 0x1562482c36705d9 0x20ca483c3b50a52 0x17ec482483391fe 0x24161da83d491ff) (w 0xe2a484c8470c5d 0x24360c8890b869e 0x1572487c3b510f1 0x8c23449118a5a)) (q (w 0x177406e81271227 0x245e1aa82e4922b 0x18d431885b1108d 0xac407e87b69233) (w 0x1ebc3d889189237 0x151248ec5f70b52 0xd8c318491f8bc2 0x18d2490c847044a))) (q (q (w 0x1df2319c6330bb2 0x90c0e54635872a 0x10943cb4923804e 0x1e3e014878e8f2f) (w 0x181a448c0491121 0x121c47849258bea 0x1e4606b879091e3 0x22a2493c5df0595)) (q (w 0x15ac48348a98bea 0x216e2ff885a920f 0x9ca471c18f11c5 0x191c0034273831e) (w 0x18f631e80068c8f 0x872003c645000d 0x1a4c10e46458d22 0x87634b821c8d23))))))) (q (q (q (q (q (q (w 0xf82349c6bf07c1 0x1b141f046978d82 0x1b0636383e08d7f 0x14aa1f0c6c907c1) (w 0x1b9c29546c58dc6 0x1b26372852a8d8f 0x185a295c6e10a55 0x1c1c30b46e18e06)) (q (w 0x185e38286168dc7 0x1972357c6ff0d5d 0x1bfc342465d8dfe 0x191637f86448d0b) (w 0x14aa349c6ff0d25 0x1c0432b452b8dfe 0x19f6380867c8caf 0x1a4231ec7010c79))) (q (q (w 0x1c0434b46918e02 0x196637e86588d2f 0x1a2233fc6fd0cfd 0x1bf435b46898dfa) (w 0x1af637e86bc8d6f 0x1bd2362c6fd0d89 0x1bdc34f46e58dee 0x1e37b80068d3f)) (q (w 0x1afa10ec6f70439 0x1b7433746bf8dee 0x1b4e36e86d28cdf 0x191a36dc6dd0db5) (w 0x1b7436046478dba 0x1ace35a86b28d83 0x19c2341c6b50d05 0x1ad434746718d6a)))) (q (q (q (w 0x196e35a865a8d1f 0x1a8a356c6b50d59 0x216c17246a38d6a 0x1b762e982c48d6b) (w 0x14ea29bc1a90a6d 0x1f7c16046e78352 0xc6439446f58352 0xaac15488248def)) (q (w 0xb1c16181a70dfb 0x21ac01081ca8dff 0x17fc2b14701859a 0x165419a470383d6) (w 0xb4416685410566 0x1c162c581bd11de 0x17062c984390b81 0x1c1e43583350595))) (q (q (w 0xb3242dc5e50c36 0x24ae0de8929856a 0x170a496c3670fb1 0x1902497c5850b52) (w 0x11d423c8449076e 0x24ce0dd82cc9263 0x15d43a749358562 0x24de0f4800e8e9f)) (q (w 0x24e627984350a35 0x1df249dc44f001d 0x79c423493d8aea 0x24bc317855f0b2a) (w 0x162c29685f70b52 0xacc01582c8925f 0x248c0ae42218442 0x110c411492385a2))))) (q (q (q (q (w 0x1ff4161493f888a 0x74c0ec88249283 0xacc11082ca9287 0xa5c14582248443) (w 0x251619c8384852f 0x4aa3fac4d70fe9 0xacc18640a5814a 0x114c08480b28257)) (q (w 0x33c09882b50167 0x42625683e0819f 0x1182186c2af05b9 0x12b422e4947816a) (w 0x252e26b85149293 0x874354494d895a 0x252a4a7c3210d53 0x100c03b494b895e))) (q (q (w 0x254e0eb855892a3 0xe224aac1d505bd 0x954312495786ba 0x954314495984a6) (w 0x2576142895b84a6 0x257e34986e90b21 0x20f44ac4961845e 0x14ea41ec25304a2)) (q (w 0x8bc2c849638032 0x259e2e9855892cb 0x25a6088810b001d 0x15624b5c25305b5) (w 0x10542aa496d807a 0xcb4394496f8822 0x25b601d896c92e3 0x1e1a4b9c3f112c9)))) (q (q (q (w 0xbf41a549758a06 0x171e2d485c68697 0x258a4bbc5290a69 0xfd429d49638356) (w 0x1a6c377497987e6 0x184c313497b92ca 0x14d24bfc33d12fb 0x16a4319498187ea)) (q (w 0xce4187837c9307 0x145c2078622930b 0x10a41eb498789ba 0x262e017800e9313) (w 0x18da4c6c01703fd 0xce4313498f8b52 0xfb41f888309323 0x20c6309862487e3))) (q (q (w 0x264e23483ff099d 0x265604084370131 0x24644cbc2990711 0x16924ccc35d030a) (w 0x9f434c499b8df6 0xd0c1bf499d84ee 0x16b40f6855e933f 0x268e21685189343)) (q (w 0x18da4d2c33f06fd 0xc4c1be49a78bc2 0x26ae21f845c9353 0x24224d6c97f0f95) (w 0x242614c828d06a2 0xeaa4d7c5290a71 0x26c6233846907fe 0x1572005c00b01a6)))))) (q (q (q (q (q (w 0x24624d9c62d0bc2 0x135c36049b586d6 0x9dc4d249b789ba 0x137426b86c2934b) (w 0x26ee21485169373 0x25224dec4ab0a31 0x12cc4d149498886 0x13ec28083e89347)) (q (w 0x270608787b6937f 0x21a24e1c41d0c6d 0x238c13988af04de 0xa34112426f831e) (w 0x114c00742738532 0x238e038815c915f 0x145a302c5ef0c09 0x271621483d30822))) (q (q (w 0xf4a4e3c40d09c9 0x25bc28b49c98762 0x83e0fa820e92df 0x272e19f81db05b5) (w 0x2736207840b0aa9 0x1ac007496f92de 0x273e04d809d00f6 0x11ea4e8c6f10b4d)) (q (w 0x12fc1f449d389f2 0x17cc246860893ab 0x26c00e807693af 0x5d443940778132) (w 0x59c136808893b3 0x124c3e649db82d2 0x17dc2d4890893bb 0x277e02383c89213)))) (q (q (q (w 0x278623f848109da 0x1ee624580ff0f71 0x1ffa3f3c0450fcd 0x41423f49e38926) (w 0x279e03f816493cb 0x1fde08287f70901 0xf224f4c4d30a25 0x12044f5c47f0836)) (q (w 0x3ec09249ed88a6 0x18324f7c05d0312 0xd441c349f18b12 0x15bc39949f39182) (w 0xbc29e81ca8e67 0x48402181268397 0x27d607f81208a7b 0x18da4fbc8ef0a85))) (q (q (w 0x17fc0f947978f2e 0x113423549f984d6 0x226044816c93f7 0x1e223cbc5e50f2d) (w 0xb940e688c7918e 0x27f63c9833901d2 0x27fe2ca81c30a81 0x17c4500c5830c0d)) (q (w 0x22a61b288a89407 0x20aa502c52d0a81 0x11043c44a07876a 0x354030811c9413) (w 0x1fc13180949417 0x112c2404a0d83e2 0x28460e68906941f 0x181a509c5ef1161))))) (q (q (q (q (w 0x257a2bfc5f10afe 0x21ac0e54a15846a 0x285e1ca85388397 0x117a50cc111141d) (w 0xb7a24ec497093a 0xad44c54a1b83ae 0x287623582d10596 0x5b250fc4db13b1)) (q (w 0x1482510c63304e2 0x17dc4c74a23887a 0x28960de82d0931f 0x1e92476c5f711d9) (w 0x2523d2c44b090e 0xa9c2eb4a27851e 0x229627688a49453 0xa9c515c0c11011))) (q (q (w 0x28be2fe8480945b 0x1f52122c2450391 0x62c0904a31853e 0x28d60c581269467) (w 0x18ca51bc4f70c65 0xdea51cc5af0a0a 0x106c2404a3b8682 0x67c0904a3d88fe)) (q (w 0x624033811c947f 0x290e1a0837c9483 0x11a623383ff08d1 0xdfa4c9c99308cd) (w 0x13423f4a458502 0xf0c23e447b88f6 0x17cc30543c3821a 0x291e21c85248c17)))) (q (q (q (w 0x84a3dec1d70f79 0xd3c1c24a4980be 0x293607d811c9497 0x7d2527c4f70a41) (w 0x294610a82110512 0x119a529c4ef0a35 0x13b41e14a55889e 0x13b629685428787)) (q (w 0x295e27486190951 0x183252cc19f0a45 0xd0416e4a5b8b1e 0x11ee228847a94bb) (w 0x297e21d80710139 0x562530c17506f9 0x1f5a531c19501ae 0x21223ebc0df090e))) (q (q (w 0xce4177484988a2 0x299e228847e94cb 0x9162a182450a7d 0x482534c0b5107d) (w 0x16542a34947928e 0x1edc2f2863094d7 0x7342ac4a6d86d2 0x29c6248860894df)) (q (w 0xbaa539c35705c9 0x37c1664a7583d6 0x29e60c6812094ef 0x29ee011802d0245) (w 0x180402280470fed 0x29f62fa88928fef 0xba244ec6011139 0x17d453848819102)))))))) (q (q (q (q (q (q (q (w 0x6f406582cc94e3 0x2a062ca854094ff 0x4aa413c1bd104d 0x36c007412b86c6) (w 0xf144574a838196 0x22be2fe847d08fe 0x324542c0d5001d 0xcec0508824950f)) (q (w 0x2a2616d89cb05be 0xb260de82b30591 0x84a143c2870f89 0xb9a3e2c1e70512) (w 0x17dc2ae4a8b8bfe 0xfd424b83e08abb 0xd141a387ca951b 0x2a4601781c8951f))) (q (q (w 0x2a4e10a82630421 0x192a54ac52d0e05 0x193254bc0bb0186 0x226a54cc44f01a6) (w 0xc2409d489b8156 0xc2618182248277 0x224454dc0fd05c9 0x9c00e820a953b)) (q (w 0x1bf637e82c2803b 0x274e2fc845113a5 0x59a3f0c0fb0fc1 0x1254090413b8276) (w 0x2a861e58512953f 0x160454a4aa388e6 0x3b44aa81b0952b 0x1a6434a86470cfe)))) (q (q (q (w 0xb7c01f8476954b 0x136c4014aa781da 0x62408e48038682 0x2aae06d87ea9553) (w 0x23a2556c33906f9 0x3944994aaf8922 0x24ce08782ea81cb 0x2ac621e819d0135)) (q (w 0xb323ddc7bb08e9 0x134c3194ab38bd6 0x163c3034ab58b36 0x2ae620083a8956f) (w 0x18dc55dc5e30909 0x2afe0cf838a957b 0x29da560c5ef0c0d 0x1932561c8930bbe))) (q (q (w 0x22ba562c44f0262 0x2b1e0c680ff11ba 0x15042a185930751 0x292e0c58a4a9593) (w 0x21a2164c3250591 0x22d64f988c1116a 0xf1a4f9c81b0b4d 0x472565c55f083a)) (q (w 0x1c0a566c10100be 0x12443064acb9596 0x2b4630885d6959f 0x2802569c05307b1) (w 0x180450c4a018bee 0x1f162c287c49433 0x273a531c32d14c5 0x176c2b249cf8306))))) (q (q (q (q (w 0xad453f45618ac2 0x2e227800a8acb 0x1f221f8c3ef07e1 0x42422e4a7f8352) (w 0x10a402b893f152e 0x30c1e983d5085a 0x12b425983e08213 0x20be294882e95ab)) (q (w 0x2092399c57b0e65 0x94c17980a112da 0xb7c0fe82c50582 0x20960eb82a7105a) (w 0x20940fe822b0581 0xb12412c1d7054e 0x7fc15388250026 0x6a429481d70ada))) (q (q (w 0x209636385d68adb 0x20a24b6c1af0589 0x61c0ae4ad78882 0x2b6e0c6812695b3) (w 0x29da56ec1d7120d 0x17742ef88e90396 0x72e24880df0c12 0x20a42308a9715a9)) (q (w 0x24962c7892491d3 0xbd617982f505b5 0x95412988670aad 0x2b7e02f800e90cf) (w 0x14a4570c3b50aa9 0x2b962e8845e95c7 0x1d0c3a9891b0f0d 0x17c0f4821095cf)))) (q (q (q (w 0x40c07c800e95d3 0x3400480e695d7 0x1a5c36b84e295db 0x3ac15782de95df) (w 0x18e432a80c495e3 0x1eb420683d695e7 0x8a40d94af5875e 0x123c0cf812695ef)) (q (w 0x2bee0b9851895f3 0xb44195834f1001 0x2bf606f818b0376 0x1e9a57fc0f5001d) (w 0x37c3fc4b0195fa 0x46c48547f99602 0xcac19282870ff2 0x6d414f8a4a8237))) (q (q (w 0x46e06f811b05a2 0x3a0f2c1e50415 0x49a3fccafd1492 0x1fe2103c383040e) (w 0x46c10381bd0016 0x794112420781be 0xad4007805f050e 0xb44166832b064a)) (q (w 0x28d20f2cafd01be 0x79408d80df040a 0xb2c2f589b0840b 0x6f408d8afd01be) (w 0x82451a428783ca 0x7941028287040e 0x159a08dc11b01be 0x16420f2c5f71176)))))) (q (q (q (q (q (w 0x174429c8535046a 0x3ac0768af2840b 0x10e42648520840f 0x8d61b588b68413) (w 0x56413682470611 0x9b60b487c702ae 0xb7416d803b01e1 0x34c495800a850f)) (q (w 0x10c023847c8017 0x184426f862281a7 0xe0e3cd86248613 0x1e6e26f84e10f95) (w 0x1dba3e3c5e708d5 0x84a3b7c491090e 0x1d8a3fcc05f03d2 0x1a340ef4763891a))) (q (q (w 0x1afc36848b78c8e 0x180c3b787629177 0x1dbe3cc82ea8ec7 0x14b40f585810abd) (w 0x24ae21887149217 0x1a022dcc5b90b89 0x18224d8c1b10c8e 0x136c31444898912)) (q (w 0x285e2948a16946b 0xdf41c0833b1339 0x10a41d783d29493 0x1804085847e95fb) (w 0x6a41624b0188a6 0x67c24585249607 0x92c124815c8a4b 0x40c069811e8497)))) (q (q (q (w 0x2276082889c960b 0x2c1e45783c908f9 0xb0416180171361 0x118415f853a9613) (w 0x11ca585c3950aea 0x1b1a586c4e1075e 0x2c3e1da83b7152e 0x2bca588c1ad0581)) (q (w 0x13543614b138142 0x9542d24b1589b2 0x24b40f18836962f 0xff428e483785ca) (w 0xe444114405880a 0x29d62ff8a749633 0x210616285d31081 0xf1a485c5ff1215))) (q (q (w 0x15f42af4b1b808e 0x2c7e1ca8460963b 0xb6a590c3c70acd 0x75c1004b2383ae) (w 0x2c8e1538b22964b 0x2be2593c4b50a31 0x1a6c4cd4af981ba 0xbbc1d688749653)) (q (w 0x1504548853e90eb 0x2cae06a811c9523 0x482596c0eb08e9 0x134428f4b2f819a) (w 0x2cce08281249663 0x1a4259ac86d05b5 0xb8259bc6870462 0x3a44734b3988e2))))) (q (q (q (q (w 0x2cf607f811c9677 0xb9259fc3691535 0xc5c34d4b41821e 0xd6c3c44b438622) (w 0xaa41558942968b 0x75c4b388109287 0x112c30087b892cf 0x20be1ca882e8f73)) (q (w 0x231a3e1c63d0f85 0x3b447048c7876a 0x75c46343bd877a 0x2d1e33f869491c3) (w 0x277e24089df023d 0x2cd25a4c0bb0c7d 0x75c1a089671672 0x2d2e02783c89673))) (q (q (w 0x2b825a6c1a90581 0x237a570c7890ba2 0x12c1e448df871e 0x2d3e1aa838a8097) (w 0x2d4626e859d0c45 0x80a5a9c6471339 0x223a5aac1a504fa 0x223e22782b9020e)) (q (w 0x14e60d5839d0a71 0x10b41ec83f30a31 0xe4c4c0851896af 0x7543204b59885a) (w 0x1341e34b5b8d2a 0xe4e1c983d296bb 0x1a1a17dc2fb0259 0x1a625afc1df0d22)))) (q (q (q (w 0x2c5a5b0c343067a 0xe5c325481b9036 0x80c0d18b6096c7 0x2d96140805906f6) (w 0xb025b3c41307c1 0x1c0408e4b698452 0x2dae06b8a9e8e03 0x207a5b6c3950de9)) (q (w 0x172c2ab4b6f8502 0x2dce02c83d696e3 0x1f2a595c0651655 0x7d25bac4d909aa) (w 0x7d610a820b0b0a 0x2dde1bd81f91059 0x155a5bcc1dd0779 0xb022abc25704be))) (q (q (w 0xa9c1bd882d03f2 0xa1c003866283f3 0x6a41ca884096f7 0x20fe152883e9083) (w 0x1ed25bec2b91119 0x29123dac829072a 0x175441d4a4582ee 0x30c3204b7f9456)) (q (w 0x2e0e0d087c89703 0x2e161c0831b16c1 0x1e34239803d1625 0x6ac1014b878882) (w 0x5041bd4b898026 0x9ac0f9414186fe 0x260422e4b8b8092 0x126c2eb49818736))))))) (q (q (q (q (q (q (w 0x1afc36884ba971b 0x2e461ef84ba971f 0x18ca5c9c4f71445 0x1e1c2d484f706d2) (w 0x2c5c4184b958ea6 0x1a545b084e1172f 0x1bcc5cb86949733 0x2e5e1cd845c8de7)) (q (w 0x1d7c2ff835505d9 0x7825cdc7810ea6 0x2e760ff820304a2 0x7825cfc03f03fd) (w 0x2bdc0d98201042e 0x245c3a94ba1973a 0x2e8e1f68518922f 0x2e825d2c6170bad))) (q (q (w 0x18f432386870d02 0x2ea61c883e0974f 0x110423b841109be 0x2c9457b81fe9757) (w 0x2bdc1004bad83ae 0x2e141bf4baf83fe 0x6a418c82c6970b 0x1aa6354831e9763)) (q (w 0x8dc2c84bb38456 0x24625dbc2c7176b 0x1c2a5dcc999065e 0x6b4163470b9446) (w 0x126c5b34bbb862e 0x191c5b086270c52 0x35c196892296cf 0x2efe2208b1e977b)))) (q (q (q (w 0x1b0c33d86891741 0xb5c5d74bc18d26 0x1a3c5d04bc38bae 0x14ae29586c70cf6) (w 0x14ac2eb849b1781 0x2f0a053cba7014e 0xf8436386810936 0x29c075864b0c8e)) (q (w 0x11041d783cf076a 0x3ba053c03d07e6 0xe5c053452b8c92 0x29e22084730f1a) (w 0x2f061cb83af1045 0x110422f80a708c1 0x1f543c340a7977e 0x2d9e3258b66977f))) (q (q (w 0x2f0e1dd81d30f95 0x2ef25e2c2f90bad 0xd5c1744bbd832a 0x2f265de8728978f) (w 0xba25e5c1ef0ac5 0x26462ec860f1322 0x2fc25884b91045 0x26325e6c3af1047)) (q (w 0x2fc31f498d8026 0x4c00b8202979f 0x9f442b8b1697a3 0x96c4118b8717a2) (w 0xd043148b350826 0x11cc01e80a11672 0x215e4bf878d0882 0x2845e8852b1339))))) (q (q (q (q (w 0x215c295c63f007a 0x29c050875f12fe 0x1e342208473007a 0x1ec02e8050962f) (w 0x1e1c15887fa97a7 0x7fc0e687fb8ea6 0x3a45c38013002e 0xf40508bcf0f1a)) (q (w 0x2f563c6844108e6 0x1ddc38a818d1725 0x2f5e14087871727 0x2f662558b8717a2) (w 0x1a540d283bb0d8d 0x185c0fe85d71046 0xcec19f82d505b2 0x51c0a1844106f2))) (q (q (w 0x191c320864b0962 0x2f5c01e80a1017e 0x2c5c3af8bd517b2 0x11cc3c684ab014e) (w 0x3a43fd42d58882 0xeee3438b9c86f3 0xb445de88b30709 0x9d44b887290f52)) (q (w 0x12ac05a8b8717a2 0xaf416a836f014e 0x284239803d179a 0xaf405384410f1a) (w 0x11cc01e863e962f 0x11cc1e7845c979b 0x18445e04bd58882 0xb5c36383910bae)))) (q (q (q (w 0xe5457b81ff03ae 0x191c340864b08ba 0x1e342208473007a 0x16943154af797aa) (w 0x2f025ebc3df0c22 0xf458b845d0142 0x29c3c6844108e6 0xb645eb8391057a)) (q (w 0x2bdc1008b25039e 0x2f3432586fb17aa 0x117400c8473007a 0x29c3c680a1162e) (w 0x2f3257bc441057a 0x1a5258bc78d0882 0xb645eb427984f2 0xed45d78bc1039e))) (q (q (w 0x192c37d83950722 0x11cc01e86470d02 0x14c5e6c78d0882 0xc5c1634bd5823a) (w 0xdc44364bd98346 0x6c16282c70406 0x30c5a44bdb802a 0xfcc5ed8b669693)) (q (w 0x28ea5b3c46117b2 0x191c34a899d062e 0xf42954bdb8c82 0x2f52295c97f0142) (w 0x215c22e818d0032 0x1ce405a80a10a56 0x3a457b80a70e76 0x14ae3c6844108e6)))))) (q (q (q (q (q (w 0x215e0d1822b058d 0x104c5eac61107c1 0x1a6c5eec6290c4e 0x2e3a5efc27706e2) (w 0x189c31486110826 0xed40f0820097c3 0xd0c34a8689079e 0x25fc5158bdf17c2)) (q (w 0x86c1a28bd697bf 0x1bec1da87951782 0x1f2432581a90346 0x11cc01e82a701d6) (w 0x117c23083f30f1a 0x2c3c5684bd78882 0x11041ca83911782 0x25cc1014be18176))) (q (q (w 0x175c58781a90a76 0xf641f784bb0936 0x4740298be108ba 0x2d4220871d0fde) (w 0x2a5c37786d50182 0x20e40e78bda8fdf 0x3a415387ef12fe 0x1e342208473007a)) (q (w 0x14ae29580bb0186 0x1fbe00c8395174d 0x75c4b9c4130b49 0xab430982db0c56) (w 0x2f32315c21b068a 0x2e9e2208473079e 0x2ede0d48bb70a6d 0x2f363e481a717ad)))) (q (q (q (w 0x6a415381a30f29 0x14c24a811e8f2b 0x2bde57b874297af 0x11cc01e8bdf0ebd) (w 0x117c23083f30f1a 0x2c5c15582c30882 0x1d7a5edc1a70346 0x2f6c16282ab16ce)) (q (w 0x117c3c68473007a 0xf3c1004bdb8882 0xe141728275039a 0xdbc3a987a906aa) (w 0x3a415582c3061e 0x110423084730f1a 0x12c418f4bdf97b6 0x1a243528b9d1786))) (q (q (w 0x94442b86950c8a 0xb1c0ff82030552 0xf40d38015058a 0x11841f9878d08e6) (w 0x2c5a42bc44108be 0x2f6c1b7885717be 0x1104239803d1692 0x14ac5e64bc38f1a)) (q (w 0x142295caf71786 0x4c4035800f00f6 0x1c54255815902ba 0x7341e7805908ba) (w 0x8ac10181fd00a6 0x14ac0cf836f063e 0xb0418787770e52 0x1bec353862b0f2a))))) (q (q (q (q (w 0x3040618a970c82 0xa9c0758bcd016a 0xeb401e8af71786 0x11043c680e908e6) (w 0x2bde0508bce8a57 0x1a5c241878b1739 0x12cc077865f0cc6 0x6400b845d1292)) (q (w 0xf457b8b870026 0x1e34050844108e6 0x12d45d3845c8f17 0x1104239803d1626) (w 0x2bde3c5878d0142 0x12cc31484131035 0x11744a482d903ae 0x6400b8bd103fe))) (q (q (w 0x29c3c58af70026 0x14ac22084730f1a 0x184c17986268f17 0x2d8412d862885e7) (w 0xf3c4ad831f0402 0x2b5436087cb0d5a 0xebc17984b3095a 0x68c58b82ab0586)) (q (w 0x118441d8473034e 0x2c5a40dc44108be 0xb141558b6710ae 0x11cc01e845f1036) (w 0xf45a4878d0882 0x206e3c6844108e6 0xb6418f822b03f9 0x73c4b948578682)))) (q (q (q (w 0x215c591882d0c52 0x1a9c31587950582 0x30c54b86410df6 0x206c15380eb179a) (w 0x11cc01e878b1076 0x14ae295878d0882 0x15f42d4852d0ab9 0x1e2e2fd8bc68c57)) (q (w 0x1ddc1da8b950f01 0x1b341d786929037 0x1b22349c3f30976 0xebc1da88578d82) (w 0x25cc3608ba492e7 0x206c2394af7875e 0x1bd240dc52b0882 0x17ec1774b13976a))) (q (q (w 0x9e613f8278962f 0x1fba13fc2d50e85 0x2e4216ac3b5079e 0x28431f47ef87b6) (w 0x2f043648b8c96cf 0x117c23081a907e6 0xed422082a70f92 0x2e560fd83d89723)) (q (w 0xcec1f78ba7905a 0x175c24d86e30976 0xa9c22081a9161e 0x1a525e1c45b0daa) (w 0x9825e3c1fd039e 0x267419f81cf04b2 0xe445e08615154a 0x2f0c587845d0bae))))))))) (q (q (q (q (q (q (q (q (w 0xebc1da85a31722 0x192c37d86470882 0x68c0d482a71456 0x2f0e17c86e28b47) (w 0x69c3e44bcd8936 0x191c5c84bcf8186 0x2f3c2d14bdb979e 0x2f1a2d1c0eb01da)) (q (w 0xb0418b8311133a 0x191c32085a3054e 0x168e07580ed179e 0x1b8c1f782fd174d) (w 0x1b5422d849b0976 0x94c100449b8182 0x185455281cf105a 0x11741e7839107c2))) (q (q (w 0xa9c22081a30936 0xf3c101449b875e 0x2f3418f845d0456 0x110424d82c105f2) (w 0x117224dc0c1054e 0x126c2eb4ba79752 0x1a9c22082a7161e 0x1b9c4bc8bb48937)) (q (w 0x6a41ca882916da 0x1bbc22085a30936 0x2f6c5e786410c96 0x1e224dc0eb01da) (w 0x208c22e45a384ba 0x20a2353c203079e 0xdbc13f4b6d9046 0x5fc17f814c976b)))) (q (q (q (w 0xb6416b837b0bae 0xf3c1e58baf0116 0x85c03c882308ba 0x1a9c0d982310466) (w 0x190433b866b0ca6 0x2f0203cc6470d02 0xb5c2eb899d0c2a 0x11741e78391175e)) (q (w 0x1e4340836f04fe 0xebc32383b50d92 0x14ac24d80a7170e 0x1e3407580ed08e6) (w 0x532045c4411036 0x9e4115822d02fe 0x175c17f86150d2a 0x2f045d781cf05ae))) (q (q (w 0x208c22e83cf0722 0xed436480790116 0x126c0538b87075e 0x19ac295844108e6) (w 0x191c34086410cee 0x206c3c680ed01d6 0x11041d78b6c80f3 0x3b40758b8700f2)) (q (w 0x1104239849b014e 0x1e6295881b0f1a 0x1e400c8bb508b9 0x1e34239849b014e) (w 0x22e220881b0a56 0x9d40458bbf0ebd 0x126c053807917a2 0x206c295878d08e6))))) (q (q (q (q (w 0x2a8422e40798882 0x2bdc5e282c28117 0x11044b98bc10556 0x2b5454b8461029b) (w 0xebc22084ad0966 0x11cc01e808b02ff 0x1e429584410f1a 0x175c17c8a488117)) (q (w 0x2bdc4b986c10a22 0xde416b83af07b2 0x7fc23981cd0e86 0x1e345c38013002e) (w 0x12cc256852b0882 0x29c22d8079096a 0x65439441b38116 0x1d0c3af8971071a))) (q (q (w 0x4c00b820304ea 0x6cc04580a7170e 0x1172045c079096a 0x1e40d9c4411546) (w 0x1bbc5db408b8116 0x12cc1ce82ab0c96 0x6a422f8461058a 0x116c58986e6842f)) (q (w 0x85c54b86ef0966 0x1104239878d007a 0x8b60ca8842842f 0x110403c82171051) (w 0xddc28b42178116 0xb6405283010646 0x19a434286ad03c2 0x25ec20586e90dde)))) (q (q (q (w 0x94401e896112ca 0x174c2e58529045e 0x2e2429c896303fe 0x12d45c38013002e) (w 0x22c03c84ad0966 0x11cc3c68217014e 0x110404588290882 0x1c542138b7280f3)) (q (w 0x634045ca230a42 0x12ac26984710eee 0x29e154899c814b 0x11dc0a6c3b70299) (w 0xfcc24e80a503c3 0x296220846108be 0x16a458b804903e5 0x18c431985e50b62))) (q (q (w 0x2dcc38a42178bf6 0x2f5c1eb422f80f6 0x4c4117800f01aa 0xda40c0816902da) (w 0x3a423887530e52 0x1424269846f08aa 0x29441d81e10a16 0x117c1f9849d0c06)) (q (w 0xf5a052c44108c2 0x2943c341e1806a 0xe441db8bc0814b 0xda410b816c845f) (w 0x134c0cb821781fa 0x24aa13cc0c10e52 0x1041eb800f00c2 0x8bc24a811f00a6)))))) (q (q (q (q (q (w 0x2d43bb846f08aa 0x2a5c1db810884ff 0x4c413f845d15aa 0xda40c0816902da) (w 0x1ddc26c84d501fa 0x180c3a9872904f2 0x2ec06084d30882 0x2963c38079014a)) (q (w 0x1bb426c86d30fdd 0x25e42c8895f0632 0x14dc24e8bd9058e 0x4260d4844108be) (w 0x7fa13fc039173d 0x14bc31a42f9806a 0x25e418b895e85ff 0xbfc22e86e70dea))) (q (q (w 0x9e43bb84d909aa 0x4240d484410ea6 0xec17c427980f2 0x1e1a13fc27f08ee) (w 0xdea052c0a504f2 0x12ec18c8a2b014e 0x1b0435f8b610da2 0x117c2308bd907e6)) (q (w 0xafc5b28432814f 0x8bc02b827f07ae 0x1b0434b8a970d96 0x9e605d844107c2) (w 0xdec1be828102f5 0xbe60d182bf16c2 0x2e6213cc39104f1 0x7f4180c27704fa)))) (q (q (q (w 0x15f42b182f9039a 0x19cc37d852d0bfe 0x192c32086470f02 0x15c1d683b50c72) (w 0xfbc26d83d907a6 0x1d4c13c845d171e 0x30406180bb0efa 0x137c26d8441014e)) (q (w 0x29e052807909c2 0x192c1f08979172d 0x42413f80c30176 0x137c27080a70352) (w 0x29603c8441014a 0x1d7c3a9818b042d 0x5b2053c4d30f0e 0x3f421e8435153a))) (q (q (w 0x1ddc3d4852106aa 0x117c255875f0ea6 0x1ea442187288213 0x424060875f0ea6) (w 0x134c22080a709b6 0xb1a052c079014a 0x18e2053c1a3063a 0x1a4c366847701d6)) (q (w 0x2a2084c3f30976 0x156c364421781d6 0xf840e785d7082a 0x1e5455286e11722) (w 0x85c00386470c96 0x2a9c5e78315027e 0xfcc15382c3093a 0x68c220845f08c2))))) (q (q (q (q (w 0x3ac23b42798f92 0x2c54320814d05f3 0xfcc13c810909b6 0x2f3c22f8461093a) (w 0x42622082a7154e 0x2c8c2ad825f0b4d 0x175c58786c903ae 0x110415383df093e)) (q (w 0xbf4371414d8df6 0x20b42ad86c70bae 0x2f0c2eb4279854e 0x75c0fd86c70582) (w 0x103420a83d704f2 0x1b7c15384e30822 0x191c54b814d05fb 0x2ea20a6c4410176))) (q (q (w 0x2a5c0a684df09c2 0x2a5c22082fc829b 0x75c30f882485fb 0xf4a191c2df05ba) (w 0xfbc17e832308e2 0x53422e84970976 0x42454b86d50182 0xa9c5538bcf00f2)) (q (w 0x11720a6c0a50882 0x136458a8ad50722 0x2ec54b8641029a 0x2a9c5e780790212) (w 0x4260528441054e 0x20a44bc84970975 0x1b5406081a90882 0x2b545cb414d952e)))) (q (q (q (w 0x19040a684d9162a 0x6a43e480bb152e 0xa9c5e78aa70212 0x29603c8441014a) (w 0x104420681e108ed 0x14b42d48b1c8213 0x3bc23b414d8bee 0x1c1f086630822)) (q (w 0x2ec0618441152e 0xedc02b83d4800f 0xbf60eb855a83c3 0x11dc47383cf1741) (w 0xde6080800e8647 0x126e14081711709 0x26742a98b611061 0x80c0ff847704fa))) (q (q (w 0x6c00a80ef173a 0x228225dc68d0006 0x5b404d835f06ca 0x3c02e807b012e) (w 0xac407e843d1556 0x1d4c3bb8715031a 0x192c04f87430efa 0x2e3c32f849b0976)) (q (w 0x1384360869707c2 0x127405284d315ce 0x117c23083f300f2 0xec23b449b8882) (w 0x1a041db8057175e 0x12ee00081090d82 0x245c176804913f1 0x1ea41aa80fd02da))))))) (q (q (q (q (q (q (w 0x134c3a187530ebe 0x117c1f984bb0936 0x1e40528461093a 0x136c57342ed8882) (w 0x29403c82ed0937 0x21ac40388fe85db 0x1d4c3c382b10fd6 0xc8a295c7430efa)) (q (w 0xc8e05086810d1a 0x110431f82d508ed 0x2d429542d58032 0x1b0419182d48a6f) (w 0x110400c83910976 0xc8e05c882285ab 0x17fc16a89050f01 0x63408e80531066))) (q (q (w 0x1d0c3a9877701fa 0x2d429b84df09c2 0x126c17680a500f2 0x175a176c0a500f2) (w 0x3ac18645378c3e 0x14de1578537061b 0x14e622086c916c6 0x192c00d801503fd)) (q (w 0x75c29c461595e2 0x14e636083e10c2a 0x134c57784110115 0x14e2045c777031a) (w 0xfcc25d808b09c2 0x117c230849d0956 0x4c1ec45398882 0x75c0a687808d0b)))) (q (q (q (w 0xe45d74693839a 0x18f407681d508ee 0x205c319467d8cfa 0xbf42ac859b0ba6) (w 0x75432546a783ae 0xd041868bab05c2 0x191c18081408d9b 0x1b3407682070c82)) (q (w 0x110400c867d0de2 0x50659c8341061a 0x1bc45e8827d0d21 0x73c19185a515e6) (w 0xb841c182ad03aa 0xdf2180c34105ba 0xdf20a3c1470286 0x8744a7867902f6))) (q (q (w 0x1bcc36285d70c26 0x9dc13e828105ae 0x4c00b8bd103fe 0x11741808147040e) (w 0xd041868b390282 0x50629c844109c2 0x2ebc0bdc1cd0299 0xedc1e786390cf6)) (q (w 0x2bc2366c77d0f0e 0x1e1c3be86cd02f6 0x5ec473878082f7 0x150a0bdc44108e2) (w 0x26740fe81a10afa 0x14b42eb82ad05ae 0xb5e3be87810d8e 0x1b5c271849f0d4e))))) (q (q (q (q (w 0x3b433e864b0c8e 0x11040bd84770142 0xe3c0a0878709a6 0x29417685390032) (w 0x183c316417b80f2 0x191c2fb85a905ae 0xbf405087810c96 0x104420a810908ee)) (q (w 0x11041c7801902f6 0x5043c3853909a6 0x42603c80a505da 0x22c1f788f71725) (w 0x42422e84ab092e 0xbb422081410f0e 0x1a12084c079014a 0xfbc1e9414187de))) (q (q (w 0x2e3c0a08af282f7 0x175a0a0c1e10646 0x263406242d78696 0x2e8c1f0434b95e2) (w 0x64579864b02ea 0x28c16b830c8c1f 0x6430a864b039e 0x2c5436284bb0d66)) (q (w 0x135426d84d907c2 0x29403c84410722 0x136405282d503ee 0xb560fb807909aa) (w 0x12d439489711331 0x1e043c385f708ba 0x136c16a87430ebe 0x1e426980a50882)))) (q (q (q (w 0x7dc17642d583ee 0x3b41db847685af 0xe1c2da88688cfb 0x14da359c35d0c66) (w 0xf84361864b0d8a 0x1e1c26f84e10976 0x1d7c3c087a90d66 0x134c05284410e86)) (q (w 0xb5c16a81f700f2 0x50216bc3910032 0x125c0528b8f0172 0x7dc03c844108ba) (w 0x1d414b8a4a8a6f 0xb4409980270486 0x1d0c4b88a6302ba 0x14dc1f584b90e52))) (q (q (w 0x7dc052875f0f52 0x117425582d5016a 0xf4a16ac44105ae 0xb54208840d05ae) (w 0x31216ac1f700f2 0xf8432d88e70142 0x62c45a42d78032 0x1d0c3af87870a6f)) (q (w 0x7dc052807909b6 0x14c59d811c8d67 0xef431c867b175e 0x1ea40eb8af1131a) (w 0x2d416a86b305da 0xb560fb80a50882 0x117c25a8971070d 0x1e1c29c818b06ba)))))) (q (q (q (q (q (w 0x1e422082ed0e86 0x1d7c16a81f7014a 0x136c29c82ec877b 0x29403c82d5077a) (w 0x75430742d583ee 0x1a621dec30d05c2 0x12ec3074539867e 0x117c22e83ed0172)) (q (w 0x11040ba84b50a32 0x1e426a84d9014a 0x183e16a81f70212 0x136c11780a315ed) (w 0x81c1de833b08ee 0x117c22e860f0032 0x1e426a84d90882 0x7dc17680a50212))) (q (q (w 0x110422e839105aa 0x1b16349877c877b 0x12ec30a46cd8f0e 0x196c366834b08c2) (w 0x183c1de84b315aa 0x42426c84db09aa 0x1e422082d505da 0x20a4084c1f7014a)) (q (w 0x1fb438542d58882 0xef6196838685db 0x1e6a25dc3950211 0xab417081a5068e) (w 0x3b455381d504fe 0x5b42a48b8a855b 0x3f41aa8b9b122e 0x183e3a1818b0ea6)))) (q (q (q (w 0x63423080b50e01 0x1d1c3ac82b101fa 0x126c17f860f0e72 0x1e426980a50882) (w 0xbfe084852f03ee 0x22a24dc32308c1 0x14bc5e4860f8972 0x1acc0848079092e)) (q (w 0x18560fb82d50956 0x109c39e88f705d9 0x134c0cf86150a42 0x1ddc084852f00f2) (w 0x29416a84ab0d66 0xc8a176c75f03ee 0x12e431a8461055a 0x14bc2208bbd0e52))) (q (q (w 0x42417f82d50956 0x7dc03c82ed09c2 0x2e3c0fd8978855b 0x233c0a0832315e2) (w 0x109c39e81e107b2 0x62c156873b0a42 0x12ac29784d3014a 0x42417f82d5092e)) (q (w 0x1e417684e10d66 0x2b9a0a0c75f03ee 0x1e426d82ad814a 0x25944b142ed83ee) (w 0x8dc19042ff9712 0xc340fd833b0a76 0xd2c17f80c507b2 0x1bb452484bb08c2))))) (q (q (q (q (w 0x2b54360865b0d5a 0x12d4285850d0966 0x136426a82ed05aa 0x42405280790882) (w 0xab2176c1f70282 0x2b4c08e42ad83ee 0x1ca41cd83f101ae 0x3f43a18497171e)) (q (w 0xbfe3bb818d0ea6 0xbfc31a81e10935 0x42429780a50882 0x1e427082d505da) (w 0x1b62156c2ad03ee 0x138c19f833b043a 0x11842e9820705ba 0xe6c4c081ab034a))) (q (q (w 0x2942208b8f12f2 0xab417681410212 0x6960fb8079092e 0x692045c3db0115) (w 0x12ac24b808b0c1e 0xbb40fb807905aa 0x81c00b89788117 0x11841808147171e)) (q (w 0x2ce418684bb08ba 0x22c26f84e10682 0x11040a082ed055a 0x4240fb80a500f2) (w 0x61c1ae83bc80f3 0x22e3af87770e52 0x2a5c052c2a7154d 0xa7c460890c8213)))) (q (q (q (w 0xe3419783508283 0x27da0d2c29f0716 0x2a020d5c1bd0b16 0x14fa10ec58b0372) (w 0xc9c4ab85bb0b7a 0x2ee431985db0b62 0x6541c784d306ba 0x14dc39680c10e32)) (q (w 0x1cdc398845f08ba 0x28c456b80790882 0x162c0dc8a6a855b 0xab6156878685ab) (w 0x29b2176c369106d 0x1d7a17fc5fb01fa 0x19410a42ad855a 0x1e5c0b643018752))) (q (q (w 0x3f41b487b71482 0x138a190c5fb159a 0x243a1a5c3db07ba 0x4ec0b6435181d2) (w 0x422042c0fb010a 0x6ac31a41098882 0xe3c05a87350277 0x110422e87a100f2)) (q (w 0xcfc16b81de8357 0x314002830d15e2 0x136458a86590d12 0xb5e0ba801909aa) (w 0x1d0a1cdc06b0061 0xf6e3d087530212 0x2dfc39481810641 0xfb41f083db0e86)))))))) (q (q (q (q (q (q (q (w 0x2d426a84d909a6 0x110422e87a10e6a 0x125409343db80f2 0x2d422a870d00ce) (w 0xfc408482d687e3 0x1424301846f07c2 0x110422e84d509b2 0x1cd41c8817702de)) (q (w 0x5bc190844108ba 0x6ac39a83db0a32 0x1e8405a84d300f2 0x2bd20d5c787055a) (w 0x63416bc11d00a6 0x1104208847701d2 0x239c09e820687b7 0xacc1248781066a))) (q (q (w 0x150c16685450b02 0x18d40de8a2511de 0xdbc03c87350ea6 0xe3c05a82bd055a) (w 0x1e84220845d0032 0x12ee2c084ec87e3 0xb04584822906f5 0x175c0ed86c889db)) (q (w 0xc4418b86170d2a 0x14bc13c82d909da 0x104420a84770c6a 0x190403c844115de) (w 0x1b7c153834b0c8e 0xd2e2a881de84f3 0x11c416e82df067e 0xb642d3855a8a6f)))) (q (q (q (w 0x1a622a8c2a709da 0x15442d3c311062e 0x18d429786c91396 0x127c2eb853708ee) (w 0x191c346827907be 0x42405282a70df6 0x1e43a987430176 0x117c22e80190356)) (q (w 0x9e622082ad07e2 0x9e403c891b0e6d 0x2b5c48d877e855b 0x1e8405a82ad104e) (w 0x65c19042ad84f2 0x117c05a80c10e52 0x1e1c3bb82ad0e86 0x11040d582790e6a))) (q (q (w 0x2e920d5c4d300f2 0xc3423b85370676 0x31410380050146 0x3161b58a208147) (w 0x9e60c0818d0e45 0xab60c081890e11 0x1d7a1efc181153d 0x44070832d0146)) (q (w 0x2a7c07a80fb001e 0x1cd439487530302 0x115405a860308de 0x12d428480790882) (w 0x1a3c25984970d82 0x13640d58ad50cb6 0x99c448801c8023 0x1ac1b5823502d6))))) (q (q (q (q (w 0x3840188329029e 0x3ec00780650376 0x35c0c08a9f01ea 0x11841c787350e52) (w 0x110423784550022 0x142426980790c06 0x2b9a008c1ab096a 0x46008801d85a6)) (q (w 0x22c23086850145 0x1b6436d86570906 0x138c1f783f30dae 0x125c03c844115de) (w 0x22e00887530356 0x3a413c80d705ad 0x151a051c41110f2 0x162c29082150b7e))) (q (q (w 0xe5439280e1837a 0x1fc4007838f00be 0xb5c05a80cb01b6 0x3a405187190e46) (w 0x12ac269807910f2 0x6ac045841104f2 0x38431a408b8022 0x134c39a800f00be)) (q (w 0xe3c06d80cb00f2 0x11041ed80b508c2 0x12e45778777031a 0x6ac24b84ab0116) (w 0x6f425d40118022 0x4600e80108117 0x1d0a00ec07f0129 0x4043ed40118022)))) (q (q (q (w 0xa2414a82248147 0xc3417d821681c3 0xb14230801b0c82 0x110405282a70212) (w 0xc8439a41018ce2 0x1b0c0808752846b 0x12d426c8ad50966 0x99e00881ab092e)) (q (w 0x8d405182b91509 0x3f40c083690f6e 0x1e426982670e6a 0x8d60d584b50e52) (w 0xfcc36f8a9708c1 0x99e24b8aef09c6 0x1fbc36a81010d9d 0x1104052849704ce))) (q (q (w 0x8d611a877684cf 0x1c7216bc67b0361 0x1d4a17dc19f032e 0x1cd2190c4d305fe) (w 0xd2c2eb432d80f2 0x142413381aa8697 0x8d60088321046a 0x19ec2eb85310361)) (q (w 0x85c32586390dc6 0x6c18a813f063a 0x3043e482c308c2 0xc8405282a7046a) (w 0x125c03c84410022 0x6f442e40118356 0xd941af8224827f 0x4600887868357)))))) (q (q (q (q (q (w 0x2a7a10bc39502fd 0x2d428a823582de 0x180c23784550f42 0x99e3c680e90a12) (w 0x192c2988bcd0bad 0xebc10b88e88643 0x6045b5417f82fe 0x5fe220817e842f)) (q (w 0xb14161896d0641 0x85c3a1432188c2 0x1154074846f0e52 0x12d43c685090c06) (w 0x2d2210bc0110366 0x85a1edc473007a 0x11cc01e81b302fe 0x5fe00884410f1a))) (q (q (w 0x85e39d88270ee9 0x293a136c13104d9 0x47402983d9084e 0x4c400743f181d2) (w 0x1e042c085428907 0x18d40de83b511de 0x2d439a849f871e 0x110422f845d08e6)) (q (w 0x12e63a1801100f2 0x1e021bcc3790ea5 0x1fec0e681eb120e 0x3a419687530a56) (w 0x1fea271c0110f1a 0x32c06d8753126e 0xcb43c680e909c6 0x127c1f844e38022)))) (q (q (q (w 0x63403c84ab0e6a 0xfcc2588bc087e3 0x2d406b84610e52 0x3b4239844107e2) (w 0x1ddc271878d01d6 0x12e4008817f0882 0xebc117849a87e3 0x1d0a24dc4b10882)) (q (w 0x5fc3bb43f187e2 0x12c618b8b10893f 0x12e631a8a950f01 0x574271c4c907d1) (w 0x4d41c48225047a 0x18cc21283270266 0xd743ee80c502d2 0x8f6397871909ee))) (q (q (w 0x1d7a295c2b914e9 0x8f439482fb034a 0x30417d878d01d2 0xfc40088079016a) (w 0xa441c541a5893e 0x3a4176875f06ae 0x1cd434587530f1a 0xc844d8423d80f2)) (q (w 0x117c230801b0462 0x1e3407587c90586 0x69411e82a7014a 0xfc400880790882) (w 0xa542e141a5893e 0x248412585850b52 0x8f627b85f7018a 0xe3c31a81b90975))))) (q (q (q (q (w 0x248411e84ab08ba 0x1e042fb84f7018a 0x1cd40748441076a 0x11cc13c80b500f2) (w 0x443c6849f0882 0x1ca40bf83f10182 0x1d4a062c3f10182 0x5fe1d683b50972)) (q (w 0x11cc196844108c2 0x8f622080c50022 0xc8400d83171361 0xa9c07587c90586) (w 0x31422f8461047a 0x6943c68473007a 0x4403c844107e2 0x3161a682248023))) (q (q (w 0x1e1a0d2c4b50e55 0x67c0a040118022 0x17a42c28702847b 0x95c0ef429194ea) (w 0xc86578830d05f7 0xd2a056c0ad02d1 0xb7416f861f068e 0xc8c3258ba68697)) (q (w 0x5060a08776869b 0x1dda1f8c18b1199 0xcb400884db047a 0x127e02f8a4c847b) (w 0xd32136c0f504d9 0x1d7a05cc0bf0172 0x31211ec743047a 0x2dac39440c586a6)))) (q (q (q (w 0x99c3c684b501d2 0x180c23784550a12 0xcb411e818b0282 0x77a0a0c7430ebe) (w 0x1a3c4cd423d84b6 0x96c01f826783be 0x11dc1c182e10aa6 0x441a084e10882)) (q (w 0x4c1ea42e180f2 0x2c621a6c39708c2 0x96c1334353872e 0x18a459a84130aa6) (w 0x11cc01e80790682 0x99e008878d0882 0x1d4a1c1c2290701 0x14c08e84b981fa))) (q (q (w 0x9e45c783ef07b2 0x11dc01a83d48977 0x12ec19183b7876e 0x137c26d844108b6) (w 0xcb2191c01109c2 0xc8c22e838f0276 0x209c31a413b8882 0x47459d87508647)) (q (w 0x3c2a180650b02 0x127c0de856511de 0xc8c3a68859031a 0x4ec230838f0882) (w 0xcb400884db0882 0x82c11d81aa8277 0x4fc02f80a303d2 0x36c3be800f037a))))))) (q (q (q (q (q (q (w 0x11841ca87530196 0x4ec09fc441016a 0x2e4103413b865a 0x11041a9834d08c2) (w 0x5040088341061a 0x4ec170847101da 0x440a084df09c2 0x4ee12f85a48173)) (q (w 0x1b941ee830917ba 0x198c333845d0976 0x18fc0778397017e 0x28423983b5007a) (w 0x442208b0d0f1a 0x1f9456a40bf8172 0xf405080bf0366 0x2c3405c878d08e6))) (q (q (w 0x3a05fc0110882 0x47424f80ef80ca 0x81e10b874c8367 0x18fc04f818d0365) (w 0xf601e820701d2 0xf428482350a2d 0x11841cb83950796 0x180c2378455017e)) (q (w 0x1e34074844108e6 0xcb409f832d0172 0x2fe3638ad0807b 0x50405c82670079) (w 0x14c44a403d8e86 0x1c13c83ef07b2 0xedc23080b50182 0x137c26d803d0882)))) (q (q (q (w 0x1e02003c7530022 0x2e61d683b50522 0x1e220800708b9 0x2d406082790239) (w 0x6ac4298224827f 0x5c421983d68283 0x8cc23b814b006a 0x6c41a9822f025e)) (q (w 0x28ac16382ab0552 0xf403c84410632 0x1a5c365845b09b6 0xf8434186bf0cda) (w 0x4427084df07e6 0x222097c395072e 0x14c08e8aed0356 0x109c21a843d07ae))) (q (q (w 0x3f448182d50a42 0x3f405c877d031a 0x2e616a82248113 0x2e3c09e84d30111) (w 0xf415e8455072a 0xfcc255838f09b6 0x1c00884e109be 0x52e0c685208113)) (q (w 0xb5409881ab02d1 0x3f41c78635001e 0x194394818d159a 0x1e8405a80c1027e) (w 0x136c26980fd007a 0x22600880070112 0xd5403280ad01cd 0x1d643d98a330316))))) (q (q (q (q (w 0x11bc22a812f092a 0x134c01e82bd0c06 0x4f400884db01fa 0x138426f83f3171e) (w 0x2a7a056c01109b6 0x1e8405a80c104f2 0x115404480fd015a 0x136c01e860308de)) (q (w 0x2132003c0070022 0x1c3a94089853e 0x1182003c0790e6a 0xf4220878d07b6) (w 0x5fc23940ad800e 0x1e05680070882 0x1cd2056c0c9001d 0x2c42003c079000e))) (q (q (w 0x2a342eb86c71616 0x95c30f83450d22 0xb7c16e86870d1e 0x110423883b50696) (w 0xf82097c4e1054e 0x3ac325835302f6 0x1e40978477069a 0xf40038441014a)) (q (w 0x4be00884e109be 0x2f7418483470b49 0x18a20bfc6fb171e 0x2da20d9c82d047a) (w 0x168c34a808d0456 0x16c0d98347068a 0x5fc1f783f707b2 0x19dc327868702fa)))) (q (q (q (w 0x190431c863d0ca6 0x1e423080c30212 0xed45868267054e 0x2943d6849b0022) (w 0xf43c680eb0882 0x192c05f4079800e 0x2361cb839506a6 0x4458683b500f2)) (q (w 0x1eb422080a5054e 0x1c01e878d01d6 0x12b408086c280f3 0x126c03c8ad50966) (w 0x4422080a5161a 0xf43c680eb0f5a 0xd4a03cc12f000e 0x117400884df09c2))) (q (q (w 0x1e422f80bb014a 0x2fe01e80070882 0x117c05f8be10f59 0x294153807908ba) (w 0x1c01e80110882 0x4607e8a78800f 0x296a01ec0fd1065 0x2fe3a080798926)) (q (w 0x225a080cb1b0425 0x12ac56b412f8b0e 0x5fe2d6855e82fb 0x4ae11288470255) (w 0x1e120d9c17710c5 0x162c10a4207800e 0x17c07d87aa842f 0x8be03c82068457)))))) (q (q (q (q (w 0x2ada119c58f1525 0x19456f42358bde 0xca415a8233047b 0x8ce06b82d1059a) (w 0x68450b812f0f01 0x12d441442338466 0x1ddc11982678e52 0x8ce1038441045e)) (q (w 0x163416685df0c0d 0x2ae42a042e1837a 0x35c19482d08613 0xcb62c688a28647) (w 0x2d4196863b0eed 0x98c191872905c2 0x159411e82150422 0x8cc3be858d037a))) (q (q (w 0x2ae2119c2070882 0xb862a18541005a 0xc8e2ed85df059a 0xb4415981b50449) (w 0xcb619481b58596 0x2fe0038233017d 0x136c504812f0e7d 0x2fc39d80070e82)) (q (w 0x8d43a240bf8466 0x8cc0038741017e 0x8ce2db8636817f 0x297211ac9b51241) (w 0x384080434b854e 0xa4415b8799083a 0x1582080c1eb14ea 0x6c4a042918b36)))) (q (q (q (w 0xede2ed8542869b 0x118454b8afd15a9 0x1d4c22083950cfa 0xdc2ac40bf817e) (w 0x60459543cb87aa 0xf760e682de87b7 0x2d3a1f7c30f1289 0x4d40ab43f78316)) (q (w 0x11de49282068867 0x8bc3bb80bf15ad 0x281c3c340bf88ee 0x4bc30387810bde) (w 0x81c05f877d0b1a 0x2c5205fc22f0eee 0xa7c1fb412f8d12 0x8be1d68290840f))) (q (w 0xb0c16283170361 0xfde09680a88523 0x89223bc33b0a71 0x8c4354449582fe) (w 0x12ee098815a8937 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(5,972894629648474259),(8,123709555138708),(14,6494042131851214160008),(15,103366240837765),(30,135252212621460),(37,126457663250575),(59,515044718053547161499015979150),(60,16711950505),(66,67103426701361150826791047),(68,12953395357),(69,1040457421158785193),(70,2576118585124475645575046105284614),(81,104465886945415),(82,391858251249393671),(83,238715522013962260),(86,86321663099012),(89,968371786755506323),(92,1031432079291039913),(95,92915712581717),(98,106115691372716),(103,118209647976595),(105,999917878961578119),(112,12483698857),(114,959366238378991749),(119,92918531563654),(128,8560329699375181013142),(132,15089828512194930057237),(141,117110941851817),(149,9408686253839297642653),(151,1328615222764298316),(157,1648378493358686271),(159,5534635764444450693141),(160,67102135280663800793243798),(163,418870503634346005),(165,123709958095056),(166,140203236565158),(189,468425493705179204),(190,121502813577301),(191,9076843046387410395302),(210,9371648620262064889941),(213,12819292332),(217,53332488495121),(218,846776247426293908),(229,1121524414615560360),(240,468422194566078471),(242,77077544414117043620905126),(250,55012618830098828113281158),(252,2398355985748178935849),(258,13429698115552707969092),(259,12953510057),(260,1013431975707672733),(263,4706088535477877643381044008779910),(267,1031421083033829512),(270,125909249401001),(272,1026924081684324520),(273,864795044049420444),(277,123709555024007),(278,12953510045),(279,1044962118283944007),(281,77078245480477032680243375),(282,140204243140780),(286,11342594185),(287,130857454665901),(290,70126147164355531113824388),(293,8744747577974843482260),(300,30239925592079),(306,105015844151461),(307,702617073717256274),(310,8191345248616529952915),(311,12953493649),(313,12953534641),(316,10805313564),(319,3837314625581896466439),(323,10256777048639016419346),(328,722987208486467894123423760388),(331,106115355779217),(342,10804756496),(356,1031430430090764457),(362,125907236135081),(363,14315123785353289572356),(368,8560320698774942154901),(370,104465886920854),(374,1148518521837527190),(377,69825297096763),(378,33539064520742),(380,391858252256043027),(381,10847144917140509089798),(382,4058752127206894788649),(383,17114579127),(384,70125519875978382674305188),(388,70126147164364328347664516),(390,47832917008403),(400,88859811269309687924940806),(401,9113736533434378395812),(403,106115557081245),(404,103915996954781),(406,815247201408360596),(408,1148538865957093533),(409,864795044384964763),(421,571992890495377430),(422,3136216737647807332357),(423,12953575596),(424,83020040822869),(425,3320796782121629925382),(428,118760209039496),(429,69825297276990),(435,140200551833772),(438,628940642424331266672850813070),(444,83022926872630),(449,292766964148117536),(457,468429891953074246),(461,59243416400319521383055493),(467,8560320698775009263749),(475,1112516666678870180),(477,970576426634427123838486642694),(478,869299193835159709),(481,1013428677844263047),(485,3837386691973973835783),(493,92919269867653),(494,91812912316438),(495,74961665921338909738057876),(496,224306412503116),(503,869291495843684413),(504,1581244),(507,5719862362221961777610431102353427),(514,8744770122914773704864),(537,8117553768722064375948),(564,972894631594926228),(571,1819489987813892140),(573,9076798003793396162695),(574,999917878962077846),(577,86322065752196),(580,136905708282071),(586,74357498236005666696560806),(589,2361457992901016723484),(590,52232909922324),(591,92919471177863),(592,968378385771675798),(595,9371954918370892693659),(600,454899300049502253),(604,1237046),(605,8117414157133615882380),(625,1013431426824650909),(626,4649007398023202455628),(630,2028401911310838193864330094723078),(658,1013430876867526849),(661,1040432130579153043),(670,118757994430599),(683,468430992672546863),(686,9408911461862038323398),(688,1071984270166769830),(690,125906229469331),(694,463926290647785513),(703,16711999717),(715,8781695134059420057773),(723,1819489987679658030),(732,628944875140655635248625090734),(736,1071984270032773325),(739,1148545463832150192),(770,140204444549336),(773,16712007895),(789,140203236565190),(793,140203706269886),(794,15301517381),(796,213856219611140),(798,216055242866692),(800,218254266122244),(801,414377898519330836),(802,213858904293420),(803,222652312633348),(804,3318039),(805,224851335888900),(806,7748447747163028619411),(814,3186967),(816,3252503),(818,9999908916),(819,3350807),(820,3186971),(823,3318043),(824,3350811),(830,47834259185671),(831,3252517),(833,3350821),(836,3252519),(839,3350823),(840,216057927548972),(841,1148543802752180263),(842,217707194990636),(843,216060075294796),(844,222105241501740),(845,224854020571180),(847,3285297),(849,3350833),(851,77077211823232327721869353),(854,3350845),(855,3187007),(858,1040435979809554582),(859,3252549),(862,3252551),(864,222657145061452),(865,217709342736460),(866,1148472884252188711),(867,224307217989731),(870,567508532321394727),(878,54429382639636),(890,3837377668281373466665),(891,85766269542453),(894,18135842856281024290144260),(895,18135842856281025699545094),(898,8449473576404574765204),(899,7084387493352907702420),(921,126455112474729),(935,1026920778719633462),(945,136903760986196),(951,74357719601440899416244374),(964,56631157776466),(965,1148524020133937302),(966,51682885672982),(967,108313439240333),(968,106115020243101),(969,56631157776406),(970,2576009637333004807194080471728132),(972,1071984270166614182),(974,34088551882774),(975,9371810785588281720979),(977,9408852906269715611798),(978,17114521813),(979,1237124),(981,123709554868360),(982,51682885673030),(983,1148553160883421371),(984,140200551858348),(985,972859992011702336),(986,468429892758446116),(987,140200014921878),(988,123709488275639),(989,572017632124526614),(990,38387195238940657437827113),(991,32989040255012),(992,855770251199168654),(993,387322213545590788),(994,127005338443912),(995,1022438075987951764),(996,30240126828564),(997,3320765255823988736044),(998,16711876791),(999,103366241001619),(1000,117110606307475),(1001,1107986125593690175),(1002,17114341552),(1003,120960709206197),(1004,1148522370866495638),(1007,468429891147554852),(1008,972863841108033671),(1009,103366375415956),(1011,9076843046387410083975),(1012,855784546259771542),(1013,1031423832416747653),(1016,47834460618772),(1017,1013428677844189334),(1018,69825498669118),(1019,972895729294057607),(1020,1044935730676441223),(1022,46733808001044),(1023,17114800344),(1024,106115624149152),(1025,4685909891719199383574),(1026,968374537145335958),(1027,12282159236),(1028,292763116192899092),(1029,292764215905853460),(1030,32989040254996),(1031,88515048603696),(1032,571992890495352870),(1033,972865490979455109),(1034,45633759518740),(1036,572010484829143110),(1038,4095636601008770613294),(1039,292763116058705949),(1040,53332622712849),(1045,572010484829167686),(1046,34088551882790),(1047,3837386693624247787561),(1048,69826370846779),(1049,1107986125795016852),(1050,3837377660034230853670),(1052,571992890495377446),(1053,436895898602479645),(1054,69822679752751),(1055,98417364082708),(1056,454910295165706260),(1058,1026926273861558336),(1059,140204578291884),(1060,1108005919353659542),(1061,106115691421853),(1062,12953452701),(1063,454892702174330888),(1064,55531511914516),(1066,468429892288561160),(1067,3763586205431351590988),(1069,9408969986663605567636),(1071,1040433780048076967),(1072,8117414171977224265868),(1074,67623992074260),(1075,3837386668333064380454),(1076,106115557138606),(1077,99517749108884),(1078,69825297104947),(1079,436895898602676292),(1080,702614873888669716),(1081,436900846605959197),(1082,609126650398519927660924878935),(1083,1148553160883396798),(1084,47834460635158),(1085,38387896237737305700835372),(1086,30240126844950),(1087,62870636653085369849487502),(1088,74355948493288903081893908),(1089,1107989974219931699),(1090,7674624745369370738828),(1091,79171347529793),(1092,999903581619470359),(1093,9224480046622218576019),(1094,7748434238013413949587),(1095,117110270566547),(1097,136905708339413),(1100,8117553784115428565140),(1101,999887088206897294),(1102,999917878962200759),(1103,292766963879641105),(1106,68010194893611054185111712),(1107,972895731307806868),(1108,136901480038575),(1109,130857454641328),(1110,4058752127208035762198),(1111,8523395679932774531204),(1112,16712122597),(1113,1031430430359199909),(1114,140200686035104),(1115,30829305680793252013326340),(1116,7674638264415596716168),(1117,191870819483724),(1118,972895730301067411),(1119,106115490046112),(1121,66497856833789775383339156),(1122,38387490413869084560539692),(1123,468430992404308006),(1124,16711999704),(1125,972877037261029509),(1126,12953551008),(1128,1013431976446255264),(1129,1013428677844271264),(1130,1013428677844263072),(1131,8302021240249377882269),(1132,9076870067985174544455),(1133,9076838540034976899143),(1134,118757994446981),(1135,972894627433259077),(1136,3837386689776091324457),(1137,66498484090639526938181777),(1138,8117414171977224265876),(1139,56630687973398),(1141,108308875313160),(1142,140204511650014),(1143,124806717800596),(1144,118211795779765),(1145,9408852906269715513494),(1146,1040457422433992870),(1147,468418346275381265),(1148,495453140528324646),(1149,8191210148874247389329),(1150,7674638256168252801159),(1152,1040435979809628310),(1153,999899734335553686),(1155,56631627538470),(1156,140203236270257),(1157,1071983720276615337),(1160,9076870068535266418886),(1161,7969952822021810364549),(1162,1112507869511811205),(1164,1148553159809417388),(1165,17114259637),(1166,140203236507820),(1167,1130533264211607716),(1169,564567155771003225575670390932),(1171,135802303979668),(1172,99516809379987),(1173,9664471121),(1174,1148518522240204950),(1175,9408879935012627415209),(1176,1787980734951243780),(1177,1108003718115508390),(1178,824258248953725061),(1180,1148541614803321039),(1181,117112149426308),(1182,15301812329),(1183,3136320334185749331972),(1185,31131795439656287464644612),(1186,869298093987987519),(1187,7969714098251982585924),(1188,53332421550148),(1189,572010485097168925),(1190,572010485097603104),(1192,887303695062114436),(1193,3837386691973973729321),(1194,247725470047715335),(1195,1148524020469465248),(1196,69827176046639),(1197,69825296998447),(1198,91883048187080092137390096),(1199,490941842641748012),(1203,38387232159441056772317225),(1204,118209782145156),(1205,247725470584791078),(1206,454892702778163205),(1207,3837386691975785865248),(1208,106115557138460),(1210,14967038078),(1211,486445941273698372),(1214,69825297104955),(1215,69825297129531),(1217,140203236507838),(1218,105016044560416),(1219,572024229395554336),(1220,468427692862652424),(1221,108312969494662),(1222,468396903785209861),(1223,1148555359436914878),(1224,9261089781600605954142),(1225,67707889651730002742575252),(1226,932341890627543180),(1227,869299194305028256),(1230,1819489987478298665),(1231,571992890025566240),(1232,9076843046387410460847),(1233,53332018831392),(1234,292764215503298592),(1235,9408947493957323702462),(1236,292768064599228445),(1237,116004651442244),(1238,314465183056012789434441646124),(1239,468430992873914404),(1241,77078097870501145153880262),(1243,1824027674583752780),(1244,1783495277937418316),(1245,53332622827552),(1246,121502545084448),(1247,14967038156),(1248,140202162446514),(1249,77078245480477032680317118),(1250,468427692862636064),(1251,4649007398023202480204),(1252,468430991464718404),(1253,463906499438460975),(1254,468430992672694351),(1255,7674638254519052542088),(1256,1765480330611507246),(1257,1148538315999994054),(1258,1013431426489106636),(1259,2040023),(1260,436900846606229533),(1261,67102983767830900373586054),(1262,16711950519),(1263,4990042280206309504228330138943636),(1264,609136020865042665328319053961),(1265,17114800353),(1266,9076798002144061571255),(1267,7010550965915685666961),(1268,122602056810576),(1269,609136020532996765652402487430),(1270,74357424381469327717720198),(1271,14496702599),(1272,16711983320),(1273,4649079455616703496238),(1274,118761685516436),(1277,990912328840544404),(1278,55312193634059060834254911),(1279,1044961022799421613),(1280,17114800359),(1281,2040039),(1282,1062977070912282788),(1285,720662262109577349),(1286,450660955346235410771977764998),(1287,9076770979996407218326),(1288,91816133959767),(1289,17114800357),(1290,490941842641748005),(1292,7969961830873688367239),(1293,463901001544704022),(1294,66498779337639292866560134),(1295,4685909891720541642781),(1298,1031427680908943508),(1299,6457081081462845964424),(1300,549493036112338997),(1302,382841706145816605),(1303,8523368657784919343254),(1304,17114341545),(1305,118760209039508),(1306,572017632325853246),(1307,140203706294462),(1308,17114456254),(1309,571992890830938160),(1310,9076770979996205965462),(1311,1013428676367401108),(1312,92918800089233),(1313,571992890830938144),(1314,436884902143926289),(1315,1013430876934611104),(1316,14905261978522136944672),(1317,106115489988780),(1320,70126183859670450447646854),(1321,9408852908468806017232),(1322,990910679572709523),(1323,9408852908469007302810),(1324,1013431976446263489),(1325,16711876777),(1326,571992890495352854),(1327,7563957791726800871560),(1328,436884902144081949),(1330,9076622340864584368191),(1331,9076798003793396162710),(1332,90719708946482),(1335,752158319288533062),(1336,16711852215),(1337,1148524020133838998),(1339,117110136520868),(1340,123709554868372),(1341,118760477474949),(1342,136904768659639),(1343,454893802491289620),(1345,12147925126),(1347,10537312390),(1348,2089249138005804045390101610545156),(1349,1040435979809603750),(1351,38386715538020300621275180),(1352,71335183677961894102401192),(1354,1040457421293019305),(1355,1842018980395655174),(1356,959366236768223379),(1357,12752183462),(1359,74961665921338909939384468),(1362,16617114660564635238629881849370001412),(1364,82473305383048),(1366,105007723020320),(1367,1121513419298078901),(1368,1013406682913554568),(1369,116010624778388),(1370,140200484135007),(1373,9261373532570748764310),(1374,631423777755100336306609701014),(1375,123708011692208),(1376,17114800360),(1377,1121523864859746468),(1378,7859128213254553370771),(1379,1040455223880646871),(1380,8560320698774942154884),(1381,4990047236500344315675665480597638),(1383,16712007893),(1386,1837521980522930254),(1387,55531511930965),(1388,8302025728451950051468),(1389,123709554851976),(1390,463926292795285545),(1392,495453140528382039),(1393,495453140528439383),(1394,54432000286740),(1395,8456159284),(1396,1044935730206638215),(1397,14429642884),(1398,954862087519248519),(1400,47832447107091),(1404,1013427027099844741),(1405,436899746758762513),(1407,10134536324),(1408,999917878961954963),(1409,454892702778335252),(1410,8191327264454791561351),(1411,67103352950438941372235908),(1412,247606143699950350403966746630),(1414,69824827506767),(1418,1783478785128718412),(1423,55531042127892),(1424,609138438938087858917432672390),(1425,463904850171043881),(1426,3837386668332997222408),(1427,436895898468089885),(1428,4095636594410358423596),(1430,423386199232012307),(1431,972894628239032467),(1432,557140121105163045842602688668),(1433,972895729294246024),(1434,572008833883758630),(1435,1328595429071634469),(1438,118208238616712),(1439,17114259622),(1440,118210252169382),(1441,1842007985816510510),(1442,572013783833829438),(1443,161082346160172),(1445,126457663250599),(1446,454896551270432809),(1448,572024229798355023),(1449,19647184611749197334495236),(1450,3837377666631099293704),(1451,468427692728123400),(1452,3837377684776531107872),(1453,143617668984422448746939432964),(1454,117661570228375),(1455,30829748429675369062522886),(1456,1819524072808636460),(1459,243207025671061508),(1463,2398315442904628437009),(1464,554003234286264358),(1466,29319956398883715217211436),(1467,19647332235249081842475045),(1468,468430991934283783),(1469,25994192765705135744663556),(1470,7748456756011550802067),(1471,436895897461628957),(1472,14647097629632178044934),(1473,90713400713236),(1478,441403896880578610),(1482,3837283092687923503141),(1494,5922721126927988574507789111590916),(1496,3726535066004918345748),(1497,2361457992901218123804),(1500,9408947485158948716701),(1501,454899300049461268),(1509,74357498236005667501957255),(1511,382836208453361669),(1512,468400752277233669),(1513,891803995751981191),(1514,1837538475210555468),(1516,292763115857453076),(1518,15053115172981817532478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e52270cb3703bd 0x10c447b4521834e 0x14de05386fe8a63 0x203229cc5b50abd) (w 0x15cc41745438182 0x89442f85388aa3 0x15bc3ae45398bee 0x161e14788b88aa7)) (q (w 0x2c8a2c6c5ff0edd 0x8e42a045a38682 0x98c2e245a59522 0x8be0e6822e8b5b) (w 0x1ec22dac1cd109d 0x1fc513436386c6 0x16f607e811e8b6f 0x1ad22dfc57d1409))) (q (q (w 0x3f409245c38356 0x180e29082c08bdf 0x1022303c2a90f95 0x21b4161460f80e2) (w 0x185e02b82008c2b 0x2c8231dc05d001d 0x20e043808304e2 0x1222043c02912a1)) (q (w 0x121c44e42718be6 0x17ce2ff89a08913 0x4aa31fc5711649 0x15dc0fe412b8652) (w 0x193e2788ac68aef 0x20a042c00d0109 0x76c433408384d6 0x194e2f2899084d7)))) (q (q (q (w 0xc8232bc35d1771 0xd144184321800a 0x4062c281008cb3 0x193a32dc56b15c5) (w 0xf9c042464f8916 0x9b6064826c810b 0x2a54080841d16b9 0x23ec0a041019216)) (q (w 0xbdc09641418356 0x198e1b1863285ef 0x8ca336c13502d1 0x532119c50506d6) (w 0x18408f436b84d2 0x15ec2ba87308d0b 0x1a361b988648d17 0x206459a822f0c51))) (q (q (w 0x17a4174422f89b6 0x165c29c46a98bb6 0x15bc3bd453981c2 0xbbc19c86288d67) (w 0x158c2b085e90b36 0x206423a83ad01d2 0x1cfa35fc4db0bfe 0x29427646c98ade)) (q (w 0x1d42052c341054e 0x15d435946cb8ade 0xb1c0d786fc8d67 0xce444146cf9776) (w 0x267a368c37d0586 0x2040b646d384ee 0x5b420c809a8dab 0x17fc56544198102))))) (q (q (q (q (w 0x1e6443a46d783d6 0x188c19c859b0ac2 0x136c35f85cd06b6 0x169c36745618bfe) (w 0xc4c18d86988d7f 0xc5418e86988d9f 0x25b41cc87de8db3 0xaac05446db835e)) (q (w 0x159c2f48a8a8dbf 0xd6c1d6859b0672 0x17fc23a84790f76 0xc5c1c182c68dc3) (w 0x136c1ad822e8707 0xb7c01f8478845f 0xa04101447981da 0x1b961d083e88dc7))) (q (q (w 0xeea373c1eb0ac1 0x68c55243bb8c7a 0xcf44ce46e98352 0x1ba2377c38106fa) (w 0x68c34a46e9854e 0x111c23a46f18582 0x18e432a80c68de7 0x1bfc00b82c08dff)) (q (w 0x1c0e2248b2c8e03 0x1bfc5b3844908e9 0x1c6602b81fe8e17 0x1cb61a381cf1059) (w 0x16f2397c8db08e5 0x3dc29545bd8046 0xd6c39786288a57 0x33406e800e8e5f)))) (q (q (q (w 0x1cde03d80968e63 0x2a6a39cc0ed12a9 0x31435a473b83d6 0x2dc05e86468d6b) (w 0xa9c5a646d98db2 0x1cfe1878b4c8e7b 0x286a0e5c1cb0c19 0x1744239460d854e)) (q (w 0xe4e216839288e7 0x5b23a0c57311c1 0x1fc20c8165094e 0x129e1ee85628833) (w 0x23b20e5c4910395 0xd7451c44e989d2 0x1d1655a88ac8ac7 0x1e4c3c482d906b5))) (q (q (w 0x2ecc5e8476f918e 0x1b3c52447758dfe 0x10b425b85188d9f 0x1b3e4d286ce8ef7) (w 0x26a2371c0590dc5 0xce4530477f867a 0x1c0c1a286028f2b 0x1482301c2a70e72)) (q (w 0x180c160873912fa 0x1da290c2a70e06 0x89203bc099048e 0x62c1c44099851e) (w 0x1c0c37f438986ba 0x1e5e0cd838a8c07 0x11aa3cdc1ef1515 0x37c01e47a181be)))))) (q (q (q (q (q (w 0x12f645d84bc807b 0xe023d4c05d0239 0x188a3d8c31b04fa 0x17341ad813b8276) (w 0x135425785148f77 0xa3e14784188fb7 0x50e0a281431019 0x20320a2c0bd0db5)) (q (w 0x96c4e844198e02 0x196e32d89070d2e 0xf5c1e98015073d 0x1c0619d86908db7) (w 0x1f7636d86b71629 0x194431e844905f1 0x11c4253405b80b6 0x5402d42f9875a))) (q (q (w 0xed45bc83d307ae 0x16e1b4873a802b 0x1062238c0b50da1 0x15d43ad4419854e) (w 0xff41fc853e894f 0x14fe1a0822e87fb 0x1e0a328c5750e49 0x113419846d18ade)) (q (w 0x22b416c855a889b 0x1d6e05086fe8e77 0x1f7e58186d91699 0x1a723f2c3411689) (w 0x145a141c2830c8a 0x1c2234ec43102e6 0x189a384c17502ee 0xb023f6c613068a)))) (q (q (q (w 0x1a1c0d786910622 0x3b425881df116e 0xa9c416830d05ba 0x1f9626d87e48fdf) (w 0x15523fdcb4b05c9 0x5dc44f45558ae2 0x278240dc30f102f 0x16ac488482388a6)) (q (w 0x205640a845e8b57 0x1472412c1cf16b5 0x11ca413c4eb097e 0xf22206c9cd081a) (w 0x25da239c4810a02 0x11aa414c3950ad6 0x5c45b7482f91d6 0xbbe02782ee9063))) (q (q (w 0x24241bc39512ed 0xc740d840918292 0x149621c85248293 0x1572226c4c30899) (w 0x12822d9c5b30782 0x13c0a644a186aa 0x17ac234404f8c56 0x180e301870a9087)) (q (w 0x2a6409881370669 0x2844172433581ea 0x214e07e83390e17 0x2d12385c0fd0e15) (w 0x1c2c1b4876d09b6 0x1da4458876710a6 0x1f342fa87631406 0x16e2385c9dd0eca))))) (q (q (q (q (w 0x3ba2dcc3e307f2 0x14ac0f5821115d2 0x9162c4824481df 0x12220bdc3f302f5) (w 0x112c300810508e6 0x27344e44473890e 0xeae23483aa8a57 0xa9c05d80c316f5)) (q (w 0x107c2128abc8ec7 0x2e02212c16d0bf2 0xee42ad48538176 0x111422f485983ba) (w 0x105c1e4485d8176 0x218e263846c882f 0x147a432c3fb0a3d 0x3fc3f944bf897e))) (q (q (w 0x90446147f38916 0x218a120c24b0a8a 0x6340424863891e 0x14e42ae408589ea) (w 0x16142f086190c36 0x6c229cc8ed0b52 0xaa416082c30186 0x37c165455d8622)) (q (w 0x219e030863a8c37 0x4be190812f0e05 0xeae24883ab155d 0x16aa43ac4d90d81) (w 0x108423e45ab8782 0xa9c1ee441d883a 0x132c26183e887bb 0x220e2628a468843)))) (q (q (q (w 0x572136c18104d9 0x299a0abc1570666 0x13ec372415d89ce 0x83614f820c8667) (w 0x1db2273c0d910c5 0x1e1a431c76513c6 0x1ffe43184910ffe 0x75c48389f10ef9)) (q (w 0x1cd430485f10f02 0x49409080cd047a 0x3ec2f8c493031a 0x33400789d70ee2) (w 0x2c8c39a486381ba 0xd044648a5b0f02 0x124c28484550ffe 0x119c011893a8fff))) (q (q (w 0x131c273853d024e 0x1f343a94467832e 0x2b6a3ffc4930ffe 0x1d0c249800b047a) (w 0x2e22a87ff0cca 0x2c3ff81cb0e85 0x17c429e8afe8017 0x1dc43a9891510c6)) (q (w 0x275c3e6819f0c12 0x2e249800b0ebe 0x133e1f183e7099d 0x14f628f843513a9) (w 0x28622f8c59b146d 0x140c32b4609878a 0x233414683268caf 0x16aa332c84d030a))))))) (q (q (q (q (q (q (w 0x11ec1e445ab8bfa 0x1804242447b93a6 0x18044f247cd821e 0x18ac02783c68fff) (w 0x218e14b8094909b 0x1da448c17706fd 0x1de145818f00fe 0xb8e2f582e30909)) (q (w 0x21ba44ac08107d1 0x15f42d5486f8722 0x4ee09d86268b57 0x10a4311841307a5) (w 0x17439b462789ba 0xf6401c83be8e6f 0x10a4289489787a6 0xf14517489d89ba))) (q (q (w 0xae408582ea913f 0x37448948a18c02 0x66c151809c81bb 0x22de2fe847e9147) (w 0x2ca086c10d113d 0x8c429d489f826e 0x155e2ab86249173 0xdfa219c4c30865)) (q (w 0x218245dcb6112b6 0xa2e1458297064e 0x291232bc5f90cad 0x100c1d448618682) (w 0x179417340298052 0xd62173c5fb0c6e 0x102c206440381fe 0xf1c20d89c28817)))) (q (q (q (w 0x14b40e18ac8878f 0xac418182ca881b 0x18dc05889008c6f 0x2ac48040af815e) (w 0x17b4183830b0fc6 0xac429685ff015e 0x7b44ff8224815f 0xbaa058c0af0a5a)) (q (w 0x17fc05882b10156 0x150412482ce8157 0x2c405584950386 0xac429685ff015e) (w 0x71c17087ea8157 0x3c062879a815f 0xac405780ab081a 0xf145e540ab8a5a))) (q (q (w 0xe942a240af8bfe 0xadc13240b1838e 0x70e0c68826818b 0x7b61f183e50a0d) (w 0x9263bf877b0f95 0x1c142af81e70651 0x6f41708323144a 0x1ea2132c5850a5a)) (q (w 0xbec16f42cf81f6 0xaec44f42e185ba 0xbee0c5849e8577 0x2152183c10f0941) (w 0x1414212430b8aea 0x5060c181408647 0xeaa1f2c4010b71 0x66414543ab81be))))) (q (q (q (q (w 0xa2e51e89de8333 0x1e02016c02d0b79 0x1e3c0ab440d8ade 0xb2442f820c884b) (w 0x83629689ff037a 0x2462164c61909d1 0x157a24ac5fb06ce 0x17dc2f0884704c6)) (q (w 0x127e21c83e884c7 0x16a4164823f086a 0x10e418044a18ad2 0x165416a81b90b92) (w 0x128439986b3052a 0x13dc24a43018ad2 0x125622a80070602 0x18cc345836b108d))) (q (q (w 0xdae2d4853911da 0x198a250c0b515b1 0x1c22a830109ee 0x14e62b7872689d3) (w 0x1c22a830106c5 0x1f2406085388aeb 0x1b2409c8a570982 0x1acc39981a1037a)) (q (w 0x16c411284950d96 0xdac27485af07d2 0xc042ba89190bba 0x4e600384f708aa) (w 0x8c2dd8009041d 0x4e41db85410752 0x15a42ba89190bb6 0xdac3598733092a)))) (q (q (q (w 0x1c22a830109ee 0x52a09cc4e90b62 0x52e27b81390872 0x6f436480c10f91) (w 0xffc29c85470342 0x4e42c9814b0992 0xdac39986b30d96 0x1154180849509ee)) (q (w 0x175a09cc0070ad2 0x6f4184414b90ae 0x1d4a107c52d0116 0x1fc2080c46f0202) (w 0x1a3c0848321011a 0x2362208b0d054e 0x1d4150843d11f9 0xbec02f872902ae))) (q (q (w 0x2d406084ab031a 0xea43f8845d05aa 0x18441f083eb0722 0x2c3404686c71452) (w 0xcc004844108aa 0x83c2a481f70a5e 0x115400385690012 0x1d0c09c87870202)) (q (w 0x1c2b48455041e 0x15ec39a40758012 0x1d600380750203 0x1d4084c93d000d) (w 0xf8426f813a80eb 0x16ec10a41578df6 0x83c13285410046 0x834296808b037a)))))) (q (q (q (q (q (w 0x22e5ea81568047 0x56401481330171 0x77c187824f0942 0x14bc3af8839014a) (w 0x117425580b5031a 0x18f434380c10e52 0xe443f880bb0186 0x19f42bd808d0116)) (q (w 0x14b423786d70ea6 0x1e1c2208b0d00ea 0x40401187430a92 0x1c2b481390212) (w 0x304394808908aa 0x23404583910fe2 0x152422a80230e86 0x4e43c38b0d0af6))) (q (q (w 0x40436b87530cfa 0x15a4084852d08de 0x1d62208075000e 0x1d4044c40d000d) (w 0x22e10f822280eb 0x2952046c96b03f9 0x219446940a581a2 0x87411240b989e2)) (q (w 0xba415b86a90fd2 0x95c12f855a81a3 0x55e0c0866c8273 0x136425e420d89fa) (w 0x1d43b8420f89aa 0x123c245876b043b 0x88e27584be843f 0x18d43c680e9128d)))) (q (q (q (w 0x63424984d313e2 0x2c3b542578882 0x18d41ec425784ae 0x147c0be877c84cb) (w 0x124c12b818d13e2 0x9c43b8800b0ed6 0x95e0698b0682fb 0x9c609a84c10951)) (q (w 0x1ddc1f489bd13f5 0x265410f84270876 0x1c540c48127013a 0x79216ac2750502) (w 0x1e1c2f285e9078e 0xce430d89270442 0x1e041bf830f1006 0x15dc3bb81d70702))) (q (q (w 0x6245068127043e 0x7040d082d30012 0x1c3b582d50efa 0x9c0e3868b0ee2) (w 0xbe06d8735005e 0xba110c21f15b5 0x62408e80e901fe 0x1b8c38a402f81b6)) (q (w 0x1a2c0d08735005e 0x4aa017c743038e 0x1dc440187870b6e 0x5dc394871501fe) (w 0x87c074877702ea 0xbc0b78127023a 0x1d0c06d81c1004e 0x8ec1238094805f))))) (q (q (q (q (w 0xf1c4c781e502c6 0x286c0e683390f02 0x179415982df05ba 0x1e1c53b85df054a) (w 0x1dc400388030ed6 0x62408e80e901fe 0xb4418788170e2a 0x2439a802f11de)) (q (w 0x1c52017c0db057a 0xbc030801f1036 0x1294266401f8e6a 0xfa2017c15b02ce) (w 0x10dc21d802f026a 0x3643a1880d061e 0x25c28480b501ae 0x1dc2017caa90312))) (q (q (w 0xd040b486e912ea 0x2ddc19c833f0676 0x1d0c40687bf002e 0x4c40aa830f0652) (w 0x19c0078735013e 0x1fc0c48aa900c2 0x1d43c2409780f6 0x15a4373412b82fa)) (q (w 0x4ac3bb8785000e 0x1e143c380070202 0x28c0568a9e82b7 0x28d419c818107b6) (w 0x287c2a580e90e52 0x1154237882b0f1a 0x1cd4095877709b6 0x1e043c280070ae2)))) (q (q (q (w 0x1eb2051c78702b6 0x14fc59a87810a9a 0x15a405187530682 0x1e143c384db000e) (w 0x1e12051c12b0eee 0xc943a140898112 0xe2c18782730a42 0x62c4008735070e)) (q (w 0x1c2b4822f0672 0x4ac3bb878509b6 0x1ca2044c7530112 0x2ac3a1883b045a) (w 0x1cd434585710f02 0x28c3af8089040e 0x1c2b4844108aa 0x4ac3bb87850f0e))) (q (q (w 0x1d0c5c182148113 0x2d406480d7047a 0x4ac3bb844110e2 0x2d43c280070ad2) (w 0xc5c5a340a38ea6 0x6c1c0833f0522 0x1fc40bb88910a66 0x1d7c38a82f10f92)) (q (w 0xa9c14f82a101c2 0x1e14003812b0eee 0x21c2055c27503ee 0x2ac3a1815b81ae) (w 0x1ddc22087530146 0xbb2051c0b50256 0xde457487f90472 0x1032055c2d3001e)))))))) (q (q (q (q (q (q (q (w 0x15a4055802b01de 0x3dc15c87b68057 0x1e1400380a30056 0x21bc097402b8112) (w 0x3ac57888790a9a 0x1e12051c0070882 0xf7c39440ab8212 0x11bc3c689d901d2)) (q (w 0x4ac3bb802b08aa 0xd4c22e40ef8ebe 0x2a7c0c08729096a 0x115423780e901da) (w 0x28c26a802b0882 0x1ddc26c878503ee 0x1172051c0ef0256 0x60439484b5079a))) (q (q (w 0x110422a846f153e 0x28c43c802b000e 0xae3c2812b0eee 0x1940df862b14a1) (w 0xeb401587a701f6 0xb4c05580a310f2 0x1e1404480070ad2 0xda406886b28057)) (q (w 0x1d4c2fd80fd00b6 0x2243c280070056 0xa7c1ae892e8057 0x1c044802b081a) (w 0x1e14003893d0f0a 0xae3c280070202 0x1cd202dc5730f01 0x15fc02d40898af2)))) (q (q (q (w 0x1cd401580890efa 0x1e04501802a80b7 0x28e25589228113 0x1cd2055c0b502b5) (w 0x16e02d808911c2 0x1df2068ca1f0e51 0x2240eb8a13120e 0x136c3c3802b0e6a)) (q (w 0x16e095877700b6 0x1ddc220822d04cd 0x17d4458877d0256 0x1d7c015805b0ea6) (w 0x35c1a888328113 0x1e0456b84b50e52 0x1ddc4588a030efa 0x1d4c3a185f50256))) (q (q (w 0x12e2077c02b00b6 0x11404a410980b6 0x7cc024829b00de 0x1aa417588a90356) (w 0x1262fa85e90a5a 0x2744c587e707c9 0x16942a0890304da 0x10041ff81ed07f2)) (q (w 0x12412280290752 0xbaa024ca0b0bea 0x17400782b90b6a 0x64c505811d00a6) (w 0x1c5405a80c10e52 0x1df431a882108c2 0x221c3bb412f8bea 0x1220adc0890256))))) (q (q (q (q (w 0xaf422a846f0326 0x3bc084812f02b6 0xac39a805b0ea6 0x136c044861d0882) (w 0x1ddc068812b0eee 0x1df2024c0890256 0x284c02dc7810aa2 0x1cd402487871402)) (q (w 0x16a024c0ef0056 0x3bc02485830b12 0x1e02024c7350056 0x136c3c4805b9406) (w 0xac09587770882 0x1e042b580be8113 0x1e1c5098a010efa 0xae01580490112))) (q (q (w 0x12649a80f706f1 0x2b0c2ee81bb0755 0x46c2c787051126 0x1d4a044c02b0ed6) (w 0x3840fa40498092 0x39416882b30116 0x1e9c07d80650376 0x1dac02482d30236)) (q (w 0x26140da40498056 0x216c3c087c5131e 0x136c26c87870cb6 0x12bc25b851709a6) (w 0x8843bb892b0a32 0x2243c287050efa 0x124520871502e2 0xcd2024c7290ebe)))) (q (q (q (w 0x8f415a87d110d6 0x126015876b0092 0x21ac182808b0449 0x113c15a864d0fa2) (w 0x22e10f8a3e8113 0xac3b5811b0091 0x136c45a87868093 0x1c5449581730a2e)) (q (w 0x1fc0f6816c817f 0x109c45a8077069e 0x1e8203bc86908de 0xf64289838f0956) (w 0x134c1a788fa81a3 0x21ac434807701a2 0x3c22782b50fa2 0x14c05f806100ba))) (q (q (w 0x1ddc080818b023a 0x1ca4015876b0116 0x72c3c240778092 0xac3b5807701a3) (w 0x17ac46540778092 0x49c070c7a701ba 0x1dc015876b01df 0x24ac57d40fb8316)) (q (w 0x9bc39481098e2a 0x1c5208dc7770956 0x21c041853110c6 0x11ac434832b071e) (w 0x286c3c0811b143a 0x17ac15882b30ea6 0x11bc2ef82a50bd2 0x3a439a802b0ed6)))))) (q (q (q (q (q (w 0x2600487770202 0x9c05f82970039 0xb2c1668869064a 0x1240c587290012) (w 0x87c3bb8077022a 0x34403b87a701f6 0x26024802b0ed6 0x146203bc0ef0241)) (q (w 0x24ac14088170122 0x1cd4007805d0e2a 0x1ca4024808902ea 0x83a041c75f00a6) (w 0x21e28b851916ae 0x40438a892b02ee 0x174562800e8113 0x1d7c02984550112))) (q (q (w 0x20ba044c083027a 0x1934495893d02a2 0x19c22785650f9e 0x14c0418089047a) (w 0x1efc36c87c88107 0x88407081208113 0x1e1424780df031a 0x1da048c77702fa)) (q (w 0x1240e5407781be 0x60406f80ff0ee2 0x40400f40bf80ee 0x1d4c02480bf0f0a) (w 0x1e9c07f80fd0ee2 0x1d7c0c0809101be 0x2aca05fc0770316 0x34606f80dd0042)))) (q (q (q (w 0x145c24b84b710e9 0x1f6c3e540e18a32 0x384217842b01df 0xc4c52286cf067e) (w 0x5bc04883810636 0x12439a82810e52 0x62c3af818101be 0x3ee03b81890e2a)) (q (w 0x17d406880830f09 0x3ec3a9803d0246 0x1dc0c5809101be 0x29ec12b40d1817e) (w 0x133c47880bf0246 0x14242258993094a 0x1dc0c080df0122 0x1de06887710fae))) (q (q (w 0x38413b842901dd 0x1b3c3bd837f0626 0x2fe0ba8a610f62 0x1f2a017c097005d) (w 0x1ec428a8429095e 0x25e0ba86cf01c2 0x1e9c068c0830239 0x37c080801f0302)) (q (w 0x2441b784870ee2 0x3be03b84910f0a 0x24406f83db01a1 0x121c3b884910f0a) (w 0x1e82068c18100ee 0x3ee07283a30bd6 0x3bc07d87a701a1 0x2dd207dc36f0996))))) (q (q (q (q (w 0xcfc19d80970f62 0x1240ba8735017e 0x37c1f580fb0e52 0x1dc04884870ee2) (w 0x2fe0c4892a812f 0x20c367811d01c2 0x1cd4080801f0f4e 0x37c394804902ea)) (q (w 0x2441b784870ee2 0x12603b84910f0a 0x1794226823307d1 0x200c07287870bbe) (w 0x24406880e90f4e 0x1dc1b784870ee2 0x37c077832d012e 0x65445a40498092))) (q (q (w 0x37c24387710012 0x20e03b80490ebe 0x166c40c88d90f01 0x28d41ad8b45039a) (w 0xef426d833905b6 0xa942f480830f0e 0x243c881950bbe 0x24406f80490ebe)) (q (w 0x2603b84870ee2 0xf6004803d0ea5 0xed426d89fd1689 0x17fc3c0840d0093) (w 0x121c3b88787007a 0x1e1404880090ea6 0x2b9a01ec0770922 0x2415e803d0c3a)))) (q (q (q (w 0xf649886948013 0x15a449e80230819 0x9d410b40238012 0x1de2b2823d037a) (w 0x27643bd89c70a31 0x1ca422184b502ea 0x1dac01580d70156 0xc3c40740838012)) (q (w 0x8f403b82d1023a 0x1dc407f8565037a 0x1de004876b0056 0x145c4a489c509c9) (w 0x1dc0bb86351346 0x20c52087151256 0xac3b8802301fe 0x28a03bc0090ed6))) (q (q (w 0x14540c48729061e 0x139438a86cf1492 0x25244e285310d82 0x40439a802b0c6a) (w 0x246004876b1346 0x193409b80cf0e0d 0xb3a04bc2b508a6 0x1b3410040a38312)) (q (w 0x28c38a828100b2 0x2442978097001e 0x1dc080801f0e6a 0x246c3a9875f0c3a) (w 0x1dac015877101fe 0x33c433401f8012 0x5d408e87150e52 0x3fc00f816f02ee))))))) (q (q (q (q (q (q (w 0x243b5802b0ee2 0x1d7c30e80830ebe 0xac07f8770803f 0x8f203bc0090ed6) (w 0x1dc407f81231252 0x20e004876b0056 0x8f4495856504c9 0x1dac011805300ce)) (q (w 0xac3b88b3d0012 0x1ca2011c0090ed6 0x29040c0892b164e 0x8c004876b02de) (w 0x1ddc01181130123 0xac3b880830916 0x242011c0090ed6 0x1dac015877115d6))) (q (q (w 0x20e01181bb0012 0x20c3bb848b14f1 0x1dc401181bb15d6 0x8e004876b0056) (w 0x8c3c2858f0c15 0x243b5802b0ee2 0x5bc05f85188047 0x1ca4004876b096a)) (q (w 0x3a041c02301ae 0x45c06d80cb0456 0x20e04187770046 0x1ddc00fc8b5003d) (w 0x49424687850916 0x8f406d8aeb0106 0xac3b880230196 0xd4a048c0090ed6)))) (q (q (q (w 0x227404bc443088a 0x2443c380ab08c6 0x4942458777096a 0x8f400780330106) (w 0x36c065872915d6 0x1dc401180b501ae 0x8e004876b0056 0x20e231809708bd)) (q (w 0x25c40b688b305a1 0x5dc0b984d30ebe 0x14c428c85130c6a 0x219c02087151256) (w 0x227404180b5023a 0x1e1c01181010e6a 0x1dc40818033001a 0x106004876b0056))) (q (q (w 0x34a048c41307ad 0x1ddc245812509e2 0xac3b881030082 0x1dda020c0090ed6) (w 0x35c2458729096a 0xac3b8811d024a 0x1e0204bc0090ed6 0x2012051c3b111ea)) (q (w 0x2eb41df40ab8562 0x2b5436186830d7a 0x18d41ca83970146 0x12cc495853107ae) (w 0x1c540158771095a 0x28c3f987768147 0x11c02280ab0ea6 0x10404b805310ce))))) (q (q (q (q (w 0x8c0808735057a 0x1dc40818033001a 0x36004876b0056 0xc2c3be85930161) (w 0x179c1f4811f00a6 0xf0423f8a6701b6 0x259c3c085fd115e 0xac3b8847d075a)) (q (w 0x1dac01181010e6a 0x15f43be40418012 0x1df2051c0530616 0x28c185855f0a5a) (w 0xac3b885fd0b36 0x179c24040a380a6 0x47c05183ad0ace 0x75c2cd87810bfa))) (q (q (w 0x134c59a8629039a 0x2a0c01587710082 0x1dac0118735001a 0x1063c383410012) (w 0x137436987b10491 0xba051c9d902ea 0x33c007886700d6 0x1fd438a80a30e52)) (q (w 0x104245877710c2 0x34541802b0ee2 0x243b580230e6a 0x1dc407f87870682) (w 0xbe004876b0056 0x33c08e8021001d 0x1ca44b882d101fe 0x243b5802b0ee2)))) (q (q (q (w 0x422010c00d1506 0x243b584b504de 0x3fc04540218042 0xac3b880210eee) (w 0x243b5800d1506 0x20ca010c02f0ebe 0x843a981050c02 0xac3b8800d1506)) (q (w 0x7c006c0090ed6 0x114c3d1401f8eee 0x18b2010c48b01f2 0x1e8c2f184ef083a) (w 0x7c2fc848b00ee 0x1dac0158771001a 0x2c43be402f8012 0x14c43380690616))) (q (q (w 0x84011811f160a 0x23cc1d687a30bce 0x57401783e9080a 0x3427785f900ee) (w 0x1dac01587710916 0x25a011c01f0012 0x2d4541845f008e 0x1e8c21f88f30046)) (q (w 0x1dc4245800d00ee 0x7c004876b0056 0x24ac25a89e8801b 0x2a0c02e872901a6) (w 0x1ddc090812501ae 0x343c2848d02fa 0x243b5802b0ee2 0x1dac015877101fe)))))) (q (q (q (q (q (w 0x12d4084400d8012 0x6040c487770e52 0x243b5800d031a 0x2c7c1fa893e8013) (w 0xa1a006c39508c6 0x11141f08a8f0cce 0x260a00fc5d50886 0xebc4c4402386ba)) (q (w 0x1061d1846c805f 0x133202ec29b0131 0x1812034c3e307ce 0x10fc06e40778b12) (w 0x25e26c89ba8117 0x26636086f90275 0x1a12051c06f1109 0xcfc32240ab81aa))) (q (q (w 0x2fe2c985c48163 0x27404d80711129 0x12e20f804a80e3 0x188c18e840f151d) (w 0x110c1f6880d06b6 0x30441d84630b9a 0x23204dc4b50a26 0x13cc468408d839e)) (q (w 0x33e25a876a8197 0x482068c4790c05 0x66400e40d3890e 0x130c44c401d864e) (w 0xd8c282816a81af 0x376074879c81b7 0x60c0a789e7064d 0x386015876a81bf)))) (q (q (q (w 0x13ac13840e58ee2 0x76c135826081df 0x3e61a382590b3e 0x3ee0b4842302c9) (w 0x116022804305c9 0xd5407e89970b85 0x42635883488203 0xa34139832711c9)) (q (w 0x1a440844113830a 0x1b4c2d386ee8213 0x45e27e866c822b 0x18ea08ac6c10229) (w 0x1bca055c11f0156 0x1084020411b89aa 0x9443f7404187d2 0x3b400b86468257))) (q (q (w 0xb0416184b108ee 0xa9c41682df15e2 0x4de01d8762825f 0xd041a58839058a) (w 0x4dc16d414f854e 0x1f7a09bc2a705ba 0x6a4153808d0e72 0x56e0d487b482a3)) (q (w 0x1c420b1c1890e6d 0x125c25e416790c2 0x1fd43e5416b8a2e 0x2e60c880b882e3) (w 0x13420bec391151d 0xf8c28d8523032e 0x131c052419187ce 0x2c619d80b0814b))))) (q (q (q (q (w 0x1f520ccc0ff1465 0x36406941b59212 0x6ee28286d481a7 0x21fc04a8047082d) (w 0x26204ac04b00de 0x8d204cc4290a16 0x13e423d41bd8a06 0x181c16141c187ce)) (q (w 0xdf41c082530706 0x39e15e80e6838f 0x7220e5c2bd066d 0xaf457641c9857a) (w 0x76e15e8424839f 0x25b2004c0090e85 0x7020f2c39d0ffa 0xd3416341c18916))) (q (q (w 0x3541cd41ed8186 0x7d6247846683e7 0x18b20c3c1870411 0x81e2fc861909f2) (w 0x4dc3df80b105ad 0x97c41642098186 0x131c3bb420f84b6 0x13417742178dee)) (q (w 0x87e2ed89a6809b 0x238a01cc0390c95 0x8a43df42218996 0x8ce24587fe8457) (w 0x8d61c8842d07a5 0x2dc211cc0c11029 0x121211dc95904a2 0x42e30084530216)))) (q (q (q (w 0x8f6416803b0f39 0x2982122c8530105 0x30c0f2424796c2 0x79611b88b88187) (w 0x1aec2e58099112d 0x257c34b88370a6a 0x214c37540998966 0xf4c29a83b30b22)) (q (w 0x26431384290b96 0x15ec30b40998966 0x1a1c19f8700846f 0x1405082e10f3a) (w 0x11244734005854e 0x6f62fc81bc8143 0xf641e980130071 0xe609880b28027))) (q (q (w 0x1d2a059c0cf0e51 0x1d63a6874900ea 0x1cd2067c1890da9 0xa7c39a4215842a) (w 0x9460c58b3c8493 0x1cd202fc05f0e69 0x163c39a42579462 0x1e603c873484b3)) (q (w 0xfc212fc4c90a49 0x1cd43be873d061e 0x2b3c3a98a5b0b12 0x24072849114e2) (w 0x3640fa426193ae 0x846108873483eb 0x13fc2d985e111d9 0x4ae095882c84cb))))))))) (q (q (q (q (q (q (q (q (w 0xe0419e827d0d35 0x99e3698b4306fa 0x1d6a126c2990499 0x1e7411e826b802e) (w 0x59603d816484df 0x9c6247819f0445 0x2b543e586830ab9 0x282a139c4ad0966)) (q (w 0x8f4041427d8326 0x1804532428d826e 0x360068828852f 0x8141be82bf08c1) (w 0x257c37684770a76 0x25244d189c50d82 0x81615384b1072a 0x2df214dc5df05c5))) (q (q (w 0x38c0204107820e 0x18603081f28083 0x702071c18b0201 0x212c06f41018bf2) (w 0x70612a823a81bf 0x2aa00ec18f0039 0x1e7c44640ab8326 0x69e0d386e8831f)) (q (w 0x1cd20f9c2930e69 0x6dc39a423b852a 0x95614e8734836f 0x1cd2149c58b0e69) (w 0x161439a42958b02 0xa7e1508734853b 0x1cd2144c2890e69 0x19439a406780ce)))) (q (q (q (w 0x18e031873480cb 0x1cd20f1c1e30e69 0x7ac39a41e783ce 0x6e60dc873483d7) (w 0x1cd20dfc1bf0e69 0x82c39a41e983d2 0x84e10987348417 0x7220f8c1f703e1)) (q (w 0x167c2ab41c983ee 0x72e18181ca83ef 0x2d4a0f8c26903e1 0x78c193426980ae) (w 0x43c1aa82e5070a 0xa0e4ac82828543 0xac603288a1001d 0x142159c6011265))) (q (q (w 0x3c22883e900fa 0x25a4300810b090a 0x7cc031809c80a3 0x9843ae406380da) (w 0xa24112406d9406 0x9a441a407d8476 0x6c2134c579109e 0x1914078867b0006)) (q (w 0x169c18883170c92 0xb740ee82c3058a 0xe15382db026e 0x102412180270391) (w 0x19457c40278a8a 0x72607b8b2e81e3 0x1162f78045001d 0xbac19c85e90e5d))))) (q (q (q (q (w 0x7ac37080e905ca 0x5c0d841dd8bfe 0xa2602f84028487 0x4460f4811105c9) (w 0x112c5078a3d0ff5 0x1fdc05642b58c02 0xaf608281250242 0xad2083c453020d)) (q (w 0x27ac50742b5820a 0x14b40df83a68597 0x100c3ac41bf852a 0x11f4025816c859b) (w 0xb3e20d8b4a82db 0x283a165c44b0595 0xac2021c043008e 0x314109404783d6))) (q (q (w 0x892062c2e505d6 0xd9c15b82e503c6 0x4ac27642d1925a 0x8f41bd830d1396) (w 0x4ae19f82a703f2 0x84e0f5829d0425 0x1f2216ac2b90f15 0x18ba00cc01b0032)) (q (w 0x17940e688f90b36 0x17ec1ab878b14e6 0xb5607b82d48037 0x2b02062c0c50421) (w 0x14ac50a421184b2 0xb5e2948829135e 0xed435384d30e81 0x8e4ba802285b7)))) (q (q (q (w 0xb76109805f008d 0xb3e45e82cf1601 0x5fe14e81e702fd 0x4045298939093d) (w 0x1bdc11c41e78916 0x10d40c842df8e52 0x1ca40c383e88323 0x1dac060848b0322)) (q (w 0x15f42e0418781ca 0x171c11f826285c3 0xe9448f423f8b52 0xe320e2c599038a) (w 0x32c1f44263833e 0x67c44182710197 0x123c52c4271891e 0xb8c441853c85c7))) (q (q (w 0xfa2171c48f033e 0xfa2176c22309ea 0x67c46a88d704be 0xb8c44182ec84bf) (w 0x16fa176c19f091e 0x3a177c1b90b2a 0xae4178c05f00ca 0xc0628182fe85f7)) (q (w 0xe54061852b0019 0x272c006c0030a52 0x4a061c137054e 0x30a181c0bb08b6) (w 0x1df2182c339047a 0xe3c149894905ae 0x1cc0db8031042a 0xae4178800f01aa)))))) (q (q (q (q (q (w 0xb4411d87d90222 0x1e043948369020a 0x1d4c07289a316fe 0xa6c4e040318012) (w 0x19c52f827d00a2 0x1ca438a8975012a 0x414168823b0c3a 0x5dc0ba875301ca)) (q (w 0xc6206803102de 0x822028ca5f07d1 0x1efc40683810452 0x6c436e4073800e) (w 0x27144b7839708b6 0x19c028409584e6 0x3fc08b8323053e 0xab4001892b0672))) (q (q (w 0x19fc04a85190366 0x1cc18b83110d2a 0x1e0439482051396 0x1c1538a2d01ca) (w 0xfa2001c0310012 0x297c1828323022e 0x1c5414f806701fe 0x39400387810e52)) (q (w 0x5d40bb816f0062 0xe20680090006 0x1afa018c4991719 0x1b0425e833b028e) (w 0xa9c25880310f96 0x1d7c001876a8063 0xbc408c81068007 0xe001877680a3)))) (q (q (q (w 0x17ac0b78aad05d1 0x122c08282331666 0x17e4277802105e2 0x13bc08081868043) (w 0xc0108753101a 0x644271402181ca 0x13bc245810103ce 0x39400180210dee)) (q (w 0x17c439d40038012 0xc3af40218672 0x6ec1f4400384ae 0x1f6a039c189041a) (w 0x11c062409582ea 0x14b405781eb020a 0x7142414101852a 0x60442383e902d2))) (q (q (w 0x25d4394898f041a 0x20b451680e90672 0x45e30e875310fa 0x14b40bf85ab009e) (w 0x5340f581cd0bee 0x1e6415941198006 0x4dc428414783d6 0x114419883390956)) (q (w 0xa7c52f83e900e6 0x1c5407f826500ce 0x1ca4102816f02ee 0x28b43be8777127a) (w 0xa742d481470ea6 0x1d7c08c846f0006 0xbc403e82128233 0x163454580f706c2))))) (q (q (q (q (w 0x16a414e81eb0f32 0x46608c80e481ef 0x178411f85b3093d 0x87416484ef11da) (w 0x466001829d0232 0x3d609380f505e1 0x16a4103826507d1 0x16a414e88ab01ca)) (q (w 0x2408c80030492 0x1bc0f9809c8007 0x17dc4d941198306 0x9bc0588654824f) (w 0x165a058c017018e 0x1ebc48e812700fa 0xa742d485f709ee 0xc3b540c78592))) (q (q (w 0x49e0ec82368007 0x3a41d68abb0c61 0x2c8c30686a70672 0x214c37e41478bf2) (w 0xb0422d8b94830f 0xabc22285d68323 0xa9c0468088836f 0x6ee46e8044811b)) (q (w 0xa0e2c3570f2d 0xc043a941e78af6 0xac102c77103e7 0x2fe1fe80be840f) (w 0xf3c28b841505f9 0xdcc2308ad507a2 0x1f0c0c3844510ba 0x68c34a869b1512)))) (q (q (q (w 0x18340eb803503fa 0x2f3c19f833b0c7e 0x164c2d64035854e 0x15f41f483fd022e) (w 0x1a4c2d5804f029a 0x25d43be8877043e 0x187401a87810b52 0x81c16983390006)) (q (w 0x209201ac5f908de 0x29fc41a84b10176 0xc01a82a7179e 0x79c00482070676) (w 0x195c3af403581ca 0xac3b885430e52 0x1d7c14c8388822f 0x1dc408b830f037a))) (q (q (w 0x2410380350056 0x178c11940358eee 0x17e427786310ea6 0x45e07280350672) (w 0x13bc3c081470011 0xc27786330b52 0xd408b833901ca 0x2c0c362403583ce)) (q (w 0x24153882d026e 0x7cc01a8003000e 0x45e1b48752806b 0x6f63a983570ebd) (w 0x7c20ebc05706a5 0x1e02027c14d009e 0x1d7a0a6c0031646 0x2430e814d0046))))))) (q (q (q (q (q (q (w 0x1c01a87708047 0x5360038204806b 0x8e00380230ee1 0xd6001857b0069) (w 0x7c6001857b0299 0xc3c08503028d 0x79c0f880e50012 0x21dc05f83e8828f)) (q (w 0x15f4296804f0b56 0x17dc01a82750006 0x53416981470b52 0x29fc1b88136817f) (w 0x2fc3be80090e7a 0xc0a68007006a 0x25d4319403581ca 0xd401187710672))) (q (q (w 0x1c0a385a90c3a 0x1dac001857b029a 0x8e07e80728007 0x16a416482e107d1) (w 0x1ce24382b4806b 0x146205fc7a50005 0x5fc423414782d6 0x5362d4898f043e)) (q (w 0x1d843b68b7f0e55 0x6960d2876c82d7 0x79e0f583551681 0xbc41eb83ad0215) (w 0x7045a141f180a6 0xe0c5b0837d06fe 0x7f61aa811083e7 0x1e1a0dbc54f036d)))) (q (q (q (w 0x173c1414205817e 0xe541bf827b0522 0x2d8418885a7072e 0x7cc1c181c7112e) (w 0x268c4a683e10606 0x6dc0ef41f38a32 0xbd432c8287047a 0xc7c547821b0c26)) (q (w 0xa9c3e4880d0462 0x9241508752836f 0x6040db875f03bf 0x1af4355830303e6) (w 0xf84330867f0d12 0x4f423789b9136e 0x146426e89a3129a 0xe0c0d8864283e7))) (q (q (w 0x41408e41b190a2 0x8261a0828c840f 0x83615682070ea5 0x19c17881070e19) (w 0x6c405a8209041a 0x19fc218813d08de 0x268c4dc82450002 0x41e0f9850b09ba)) (q (w 0x161c11280c90575 0x19c14f8119139e 0x46609e82ad0e1e 0x4f423781b703bd) (w 0x26e4344866109ba 0x276a0d8c9b70d56 0x3fc136813100d2 0x2d4128806705e2))))) (q (q (q (q (w 0xcc08381190362 0x253428489b9048a 0x109c26e84d31346 0x7cc21882ad0a16) (w 0x26b2034c205027a 0xf2a083c6c11176 0x173c2e9813b0772 0x2a5c22d82290582)) (q (w 0x41c18b83830702 0x1b0437c83e10a2a 0x268c4a685170852 0x1f2424d880c820f) (w 0x4740a9838c8363 0x19c451806b15d6 0x46412481950e2a 0x10c40838517084e))) (q (q (w 0x1dac10280690a2e 0x1c60c1807080d3 0x205208cc0b30a31 0x30442886430292) (w 0x142c12280010e52 0x1b044dc86810232 0x81426b84dd1346 0x21cc394400180d2)) (q (w 0x63b580690002 0x297c038843707d1 0x2b41034069853e 0x2032056c06704fa) (w 0x4dc061820f09c2 0x20e41a0803b0c52 0x25fc1538a5d029e 0x3c06a82068077)))) (q (q (q (w 0x44417482b905e2 0x2b438940c38c02 0x82a056c1eb03d2 0x2284178820714d2) (w 0x1f411388c5015a 0xd7c0d5886d0c52 0x3fc3a980c30672 0x12b4259897f0076)) (q (w 0x5dc0b7846f0a1a 0x20c019800e80fb 0x2b605a80c901aa 0x1d4c10380510241) (w 0x11bc10480ff015a 0x81403e889d02de 0x4c4178407d8002 0xd1c1078628815b))) (q (q (w 0x1f4332875e8223 0x4660f8820680fb 0x52a056c0ad02d1 0x21641c8839508b2) (w 0x4e1538a970026 0x30a0a4c2f10239 0x6431e415386aa 0xa1c09b865f08c6)) (q (w 0x6642e82a7047a 0x14343f681110361 0x1f603e876a836f 0x40431288c50e4d) (w 0x8c418885cd0722 0x118c321872506e6 0x135c428881508be 0x2d430081750a1a)))))) (q (q (q (q (q (w 0x5bc3848067040e 0x188c346862883bf 0xc5c0d5888083e3 0xa7c10941f3844e) (w 0x12b425988c50e4e 0x25fc384806702ea 0xdcc1ad420d83e2 0x7cc106881508be)) (q (w 0x180410380b503be 0x1c2438d80ff00ce 0x77e102816f02ea 0x180442281010eb9) (w 0x1c4c06783c883e7 0x15640f981e706aa 0xeb41eb8055006e 0x118c041843f0f9a))) (q (q (w 0x2d40e78ae508be 0x134c0b7810f0232 0x1434287875309ba 0x1f4000820503be) (w 0xd6c15c87d2806f 0x2d4012845f01ce 0x4140338207013a 0x96387829f0c02)) (q (w 0x3c11280631255 0x2d0415c82b703c6 0x941aa830703fa 0x2cc2898431084e) (w 0x77c01b875302de 0x96000807d040a 0xd0401d850d0031 0x2fc237836f02d6)))) (q (q (q (w 0xde012807d0002 0xc3c19c82550709 0x5cc2a180190e2e 0x11bc39581a502d6) (w 0x94201dc16f017e 0x2d422d83d900a6 0x50c288871d036e 0x1f4012803b006e)) (q (w 0xc740be40378002 0x150c14684630886 0x7a02ac0c11076 0x154394401f8722) (w 0xec01b84dd08de 0xde000807d004a 0xec01b809b0e51 0x1dac000807d004a))) (q (q (w 0x962fe81008003 0x31410381e9150d 0x114c0c740378c02 0xd9402f82f1150e) (w 0x3fc3a980c3006e 0x42b480bf0302 0x4042a9403786de 0x151a01dc601094e)) (q (w 0x16540dc824d0052 0x14b40bf83271496 0x1d1c12485fd0053 0x1562b4874f0d96) (w 0x41401d819502a5 0xde01b800100aa 0x194429c80250e35 0xb74206402596fe))))) (q (q (q (q (w 0x943a9803b0492 0x7c2012c001006e 0x20f412d837f0a1a 0xc44206854916be) (w 0x4dc0a7880d0462 0xd0441c823d0032 0x94000846f040a 0xa449e40378ebe)) (q (w 0x10342fe82490ad2 0x1ca2000c001006e 0x62c1f74029945a 0x1d7c00c85430492) (w 0x11bc01480b30e52 0x63b580250002 0x66152829710d9 0x1f2a012c30317b1))) (q (q (w 0xf5c24e841104ba 0x23c15f8311062e 0x16421888211346 0xa0440b8a450dc6) (w 0x99c56a402982ee 0x2b5201bc4dd0a1a 0x12b42ce88c5004a 0x6445b840258966)) (q (w 0x188c0f883730b9e 0x25fc28880250c52 0x49a012c037020e 0xee40a808306ee) (w 0xf641eb83b906a5 0xec05a811d00a6 0x45201dc85d0a32 0x15626b842d0a1e)))) (q (q (q (w 0x17e1e981d707ad 0xea031c3531355 0xee44e84d700aa 0x1b0c4ce81270489) (w 0x914335407d8d82 0x128c1ba8129024e 0x1f422186110fea 0x41c4bf8513085a)) (q (w 0x9442e889d0076 0x1c5201dc029055a 0x2a2014c0010052 0x173c11b835301e6) (w 0x1eec44b87cb04b6 0x4b45ec81f10276 0xc0c37c899d0d76 0x1b0434b86710cce))) (q (q (w 0x25fc25984ad15aa 0x1f601b81070a22 0x1904079812d0dbd 0x115c02b86490cde) (w 0xf5c34c8695072e 0x7c420985a107a6 0x214c378408f97b2 0xecc2e7834306e6)) (q (w 0xc0c1e9862717ba 0x144403e808f08b6 0x12cc01b810712fe 0x684030407d895a) (w 0xcc01f800f03fe 0x11741c78353079e 0xeb4242810b087e 0x134c26b805500be)))))))) (q (q (q (q (q (q (q (w 0x26b202ac1050c02 0x15c0e882030346 0x1b0c4ce8245046e 0x80a030c97f0d82) (w 0x21ec1ba83d10346 0x18430887f51292 0x1540838513085a 0xa403e885d113a)) (q (w 0x4f423780010076 0xa63a98105040a 0x155201dc1a3063d 0x2d442ce83b10b96) (w 0x15c0ec81fe80ab 0x2a417b82c280c3 0xee432580f30556 0x14c41eb839708ae))) (q (q (w 0x199c33884ad00b2 0x61a03ec4310606 0xbcc14281ed024e 0x72047c2190436) (w 0xe1415c80df10ce 0x1d7c1518355060e 0x2b540c0807d0e2a 0x41409e846f0956)) (q (w 0x81402a80290ea6 0x18c242401d8002 0xa12031c3ad0772 0x49c03082290382) (w 0x26e421886a1048a 0x18c11a805f136e 0x217402a84d309ae 0xee409c834880bf)))) (q (q (q (w 0x1a7c12287f5011e 0x19e433b86970d5e 0x10b40bc86750ce6 0x17c28985150862) (w 0x4f40008055003a 0x1d4c0828601040a 0xc9c071401d8052 0x14b42be875f0be6)) (q (w 0x210402fc77d0f02 0x18656a850b0606 0xee161803b0589 0x7fc10081a312b9) (w 0x15c1ea803f0a62 0x184c01d845b152e 0x1be4030813b0b9e 0x2b5436086ad0d46))) (q (q (w 0xfe25984ad027a 0x9f403784bb001d 0x15f435a80af065e 0x4143af87810a5a) (w 0x2640f286f480c3 0x18e25683951082 0x19a431c80f307ed 0x184c01d86a50cba)) (q (w 0x104c1d986230b9e 0xf5c1cb845b08ae 0x18438a80590a62 0x145c0b780630efa) (w 0x12b401f84dd0852 0x4f423780010956 0x740148753040a 0xa402f87528077))))) (q (q (q (q (w 0x401d815b003a 0xb7a014c0b3003b 0x1e0201dc029003a 0xc5407187cb03ee) (w 0x17342218391061e 0x20ec231881515ca 0x1ca43af80c1014e 0xa401d8753113a)) (q (w 0x2fc000801d0f0e 0x20742888090803b 0x9431481fb020e 0xd0441c8037029e) (w 0x423782050e5a 0x9625984ad003a 0x2c8c11e893f0295 0x6dc3098345130e))) (q (q (w 0x12b45e782a70362 0x1c62014c72d0966 0x2b540d1864b03aa 0xde25984ad151e) (w 0x5e402b88530ced 0xdc21489c507b2 0x2ec09b845b0a62 0x1e1c5e780630052)) (q (w 0x405f846f004a 0x822012c13d003a 0xa62378205113a 0x6c404181d505e9) (w 0x4c1f04037901a 0x144c26b86210c3e 0x14c42188391113a 0x4c443380708027)))) (q (q (q (w 0x24c038403b826a 0x1fc27d832702aa 0x3fc01d87c102d2 0x134c0ab403f8546) (w 0x10dc21d851307d2 0x61407f803f084e 0xce4009875f0e2a 0x11bc01b80b5026e)) (q (w 0x814396889d10ba 0x40128029027a 0x4cc07d4013803a 0xa600980b2804b) (w 0x29c41d801f08c5 0x1e1c394889d0182 0x7405f846f0052 0x1dac009c0130002))) (q (q (w 0x7e0c18068803b 0xcca014c0d90e4d 0x176407740378a02 0x97a01fc45102ba) (w 0x33417840578916 0x3fc1ac819900bf 0xa943e9886c80c3 0x2e44248b3080c7)) (q (w 0x67c24584f101fe 0x2dc05e8b7a80d3 0xc645214071854e 0x324178407d82ea) (w 0xf0a03fc1250242 0xce40b640838916 0x1c2c3a4408f89e2 0x24e40587288123)))))) (q (q (q (q (q (w 0xf204cc9d70f09 0x71201ec1ad035e 0x1084089409b8546 0x31204ec9570ac6) (w 0xa740f582eb05f6 0x1ec39840a98bfe 0x604447814880f7 0xa3a057c0d901fa)) (q (w 0x19c00f40b386ca 0x2b6056811e803f 0x19c558807b0241 0x1ee0c6848f053e) (w 0x634008805f0bdd 0x29405540b9891e 0x123c0cb802d100e 0x112016c0d909ce))) (q (q (w 0xb12022c2d506ae 0x1c2a052c2c10db2 0x9843b040ab94e2 0x30613087548177) (w 0x12440c080f500fd 0xa609e8a030052 0x3165aa89431699 0xa43a8807d0e4d)) (q (w 0x1b43c1876914fa 0xa63c282591406 0x1e1412c8acf0181 0x1e1412c8ace819b) (w 0x1db43f28090819f 0x1dc401480cd019e 0x1b2014c7850132 0x1dc426d87850e82)))) (q (q (q (w 0x29c43a3406d8132 0x2ec3c2826100da 0xa43c280c10f0a 0x16e02d878480db) (w 0x2643b887bd0ea5 0xa402d878514e2 0x1ef404840bb80da 0x1e1405d8a030ed2)) (q (w 0x2643b8806d0052 0x1b628587dc8053 0x1062014c0290f0d 0xa205dc0eb01da) (w 0x196a066c7850422 0x1df2067c4d509b2 0xa43c2849100ee 0xa456e87528053))) (q (q (w 0x1e1404c87710156 0x264072805b019a 0x1ddc00587848053 0x1dc3b6400b8052) (w 0x30456e85a30ece 0x1dc450187690122 0x1e1403c84930132 0xac01487770016)) (q (w 0x2d7a005c0990ee2 0x4c3b64029847a 0x1d143c9402b8016 0x4c3b9405b876a) (w 0x2c001876d0ef2 0x1e1c05f87708007 0x2c009876880ef 0x24600e800a80f3))))) (q (q (q (q (w 0x2663b080bf0ead 0x252c4db89bb0d81 0x8c43e440ab8ef6 0x5d405540c1901a) (w 0x28ea055c319048e 0x2032066c3170456 0xb0a06fc7bf0486 0x20e2073c2a9062a)) (q (w 0xe1a014c3410052 0x2dc431140eb861e 0x1c82076c59f03a6 0x98a077c72b017e) (w 0x9240fa8abf0396 0x3d611f88ec81e7 0x1e043b8864f0eed 0x40607e80a881f7))) (q (q (w 0x8f415380711011 0x19440940718682 0x3d2032c07f100e 0x2a203fc43509e6) (w 0x123c0e140a9900e 0x1ddc05c875281eb 0x41c0808074820f 0x1d600580fb08de)) (q (w 0x3640ac81610159 0x1bdc10b84d306da 0x4ac08880e9061e 0x1fbc0c6834b049e) (w 0x18741b783410efa 0x3ec3bb848f05a6 0x2b4176875e815b 0x3ea03ac0750eee)))) (q (q (q (w 0x1e1a03ac07501c2 0x31c3c340ad81ee 0x24a03ac77700ea 0x2a2049c0b501b2) (w 0x3640ed40a9837e 0x13b437b821709ce 0x1e9c03d823d061a 0x1d4c1538341031a)) (q (w 0x14bc3bb82ef0152 0xdbc03a81bf01f6 0xbbc079875e80f7 0x1ee03d877700ea) (w 0xa543c3807f0069 0xd603d877700ea 0x17e090805f0249 0x1e0407d803501c1))) (q (q (w 0x1d6080874a806b 0x11e08280470245 0x208438681890241 0x11c07f847f09a6) (w 0x121c225810d0e62 0x152401a80750bfa 0x1bdc3ca872a808f 0x3f40578b3f05ca)) (q (w 0x1ee056875280eb 0x136c03fc1dd0ea5 0x11c2a4803500f6 0x106c1b1814c808f) (w 0x17dc315884d05de 0x21d203dc46f0f0e 0x46c01e81750ef6 0xb6423b833b0162))))))) (q (q (q (w 0xb0c09787ef000a 0xa9c258812b0582 0x149c17c4005806a 0x25c0a38b5902f6) (w 0x24ac0bb81b31042 0x113414e801f0e2a 0x17dc00283190dee 0x1ec3c3893d0efa)) (q (w 0x2c22a8549006a 0x2c03b8047054e 0xb0413582c2800b 0x121c22588b6803f) (w 0x18a42698771007b 0x7c188802904b6 0x1f40668811047a 0x152401a879d01d2))) (q (q (w 0x11c1a082a708aa 0xa741174029800a 0xd400283410052 0x482002c0470a92) (w 0x95410a402981ba 0x3a41ee404780ce 0x19c12a811d0416 0x1d7c0da878680cf)) (w 0x7b800a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7933054781343073214504),(1,8265096177419094245429),(2,1040448616273453096),(3,66527433515093),(4,52),(5,983093),(6,1159778960949688950461905772901964770034483206),(8,123709555138708),(9,64987584768766307017072693),(10,31435871731116694447652880),(12,64986515060297305875529779),(13,77076142267886263935492183),(14,7933054781343543337013),(15,25389656059914327735590918),(16,631417425950283949016290418743),(17,9408758316381741752465),(18,7637807833260030664854),(19,4787215711312213236697871264686121),(20,7969714097150927233077),(21,76774722600313044916248629),(22,1013427026428928145),(23,468427693399597064),(24,137490361165479595101709386700888878727174),(26,56081535901736),(27,1031446924644491461),(28,968371786956832915),(29,936845490053669009),(30,1040453574143418518),(31,8302021240249377857686),(32,8043753310768690602117),(33,9076770979996406718599),(34,9408812361226537664644),(35,1044941227429077032),(36,6752080345311889596503),(37,15436669071),(38,9076694405056833142919),(39,9408879935012694573097),(40,8006855302525681213480),(42,4686017986908496977961),(43,123709488111773),(45,9408695218702589288470),(46,12483698833),(47,972894628239032360),(48,972895731307782184),(49,9076622325468803874867),(50,972878135564673064),(51,477894427026385701957416689704),(52,9076811512392986402972),(54,2109618216107587226056855999053894),(56,4685860340027999297565),(57,1035946126090944695),(58,527417771216705905747066003496),(59,8456708182),(60,69521167682613175105888309),(61,1040448620367093800),(62,4685909879623900373021),(63,8522967770889374318632),(65,123709488226439),(66,123708950937735),(67,257520847832596567113278390280),(68,2029380564179484909574),(69,972894626695389267),(70,31434100690541789248200710),(71,69521536635570074594492479),(72,968390475097317429),(73,959348638608711733),(74,436899197473005597),(75,53332153065504),(76,864760405808562240),(77,140200686051473),(78,77076880182706103070728340),(80,56630687481875),(81,7674624745370176069774),(82,1955580077085764591622),(83,238715522013962260),(85,4685909879623766081565),(89,5152286701149407783977300964548744),(92,123709353812008),(93,26297235899868785523523607),(95,17114521721),(96,30240126902292),(97,64986773391281031046414376),(98,17282053283476617663866713772241518596),(101,9408852907369294299296),(102,571992890495377453),(103,38084963802056898225299532),(104,232759024621528839717965176836),(105,968391028611719318),(107,8080633274370245238932),(109,9408771817283475685518),(111,88255274450928889432997928),(113,127006546559159),(114,1753300),(115,32439150026772),(117,106115624075325),(118,4685941425714630090793),(119,702630819223224348),(120,1013427027099820072),(122,123709756711120),(124,4685941425712012869679),(125,6845890646),(132,2361467000100808409132),(134,1040450275608510599),(139,17114325046),(149,3210026235790281318447),(155,3173222820734921252885),(159,5534635764444450693141),(160,8191178622027387027601),(162,468429890140741637),(168,31435797944126655579889693),(174,9076811514592278274198),(177,114358941220999),(178,7010483408622471749767),(179,524930102672417253277450035241),(182,69521425955105634350530710),(184,314466089307646627740987539500),(204,118761685786772),(210,9371900838335818244189),(211,215419098289421144135301373970),(213,12819292332),(217,53332488495121),(221,7969849224387779281042),(222,140200550858806),(227,222852783929048800919285923860),(228,972894629782618259),(237,4462617919213631675222523984871477),(240,468422194566078471),(244,100616522227752),(252,2398355985748178935849),(258,14429438073),(259,968374535937228936),(261,792724804889280552),(272,64382863906313925882445969),(273,1013430327178862752),(278,12953510045),(279,70126220505421030774784055),(284,414377898989232157),(285,11879686184),(286,34088551882759),(288,567044850418962585529831628948),(292,12953460776),(293,8744747577974843482260),(308,250083535120276579126809346052),(312,140202833780929),(316,10805313564),(318,86321730297989),(319,3837314625581896466439),(323,10256777048639016419346),(324,972895729965129768),(325,609136020532996765649785241748),(334,15638257704),(342,10804756496),(344,7932924201695576113192),(345,118209782366374),(350,7969961814378463600772),(357,74357424381469331945603206),(358,8265114240748018729024),(359,8486475169635688046739),(365,9408307908583805607977),(367,702612125109461045),(369,123709958037697),(371,9408911456361728368806),(374,15101239489),(376,9799016488),(383,17114579127),(387,118210453495986),(421,571992890495377430),(444,83022926872630),(457,468429893093924934),(477,2109623154869799301617614323761156),(496,224306412503116),(517,468430991934496847),(518,15436030057),(524,25389656068923176257732614),(528,121510330744989),(537,8080633258976881049740),(550,140202431127709),(564,972894631594926228),(568,609121813219348758730610483232),(569,1035946126090887302),(572,423386197420032007),(580,122060220833975),(591,123709689569486),(627,123709353918621),(667,18135842856279375626797062),(688,70126220757660545743331415),(694,463926290647785513),(721,4685936901221664596009),(723,1819489987679658030),(735,129757876101284),(759,118759538032776),(772,8523368657785120546951),(775,71334740861516989099909265),(778,4685896367176086364180),(789,140203236565190),(800,218254266122244),(804,3318039),(805,224851335888900),(807,15503990999),(809,1130504121851306078),(831,3252517),(841,1148543802752180263),(846,53332622417937),(859,3252549),(865,217709342736460),(872,1144040757646008425),(877,97926828761958442332684358),(878,54429382639636),(881,468410098126192657),(882,1031444175731146949),(890,3837377668281373466665),(891,85766269542453),(895,3099179116718851145732),(897,51682885427219),(918,571987392802971689),(920,14295408774),(924,391843407506776071),(926,454896551404675113),(927,851235858467405865),(951,4685941425714630418487),(954,141571422831291403267050719721793901445126),(957,53331481591837),(964,56631157776466),(969,56631157776406),(974,34088551882774),(979,1237124),(981,123709554868360),(983,1148553160883421371),(984,292758717542432797),(985,972859992011702336),(988,123709488275639),(991,32989040255012),(995,1022438075987951764),(996,30240126828564),(997,3320765255823988736044),(1008,972863841108033671),(1014,69825297080375),(1017,15101255878),(1019,972895729294057607),(1028,292763116192899092),(1034,414377898989232148),(1039,292763116058705949),(1040,53332622712849),(1041,609136020865042665324292497545),(1048,292763115588919313),(1052,571992890495377446),(1055,98417364082708),(1057,972894631259168916),(1060,1108005919353659542),(1062,1148544913942167758),(1072,4685909879623900274705),(1075,9799082121),(1086,30240126844950),(1089,1013428677710028960),(1092,999903581619470359),(1093,9224480046622218576019),(1095,117110270566547),(1101,999887088206897294),(1106,68010194893611054185111712),(1107,972895731307806868),(1110,4058752127208035762198),(1119,106115490046112),(1123,468430992404308006),(1134,118757994446981),(1135,972894627433259077),(1139,56630687973398),(1166,140203236507820),(1173,9664471121),(1186,869298093987987519),(1193,3837386691973973729321),(1222,468396903785209861),(1247,14967038156),(1253,463906499438460975),(1270,74357424381469327717720198),(1271,14496702599),(1273,4649079455616703496238),(1274,118761685516436),(1287,9076770979996407218326),(1306,572017632325853246),(1310,9076770979996205965462),(1328,436884902144081949),(1335,752158319288533062),(1347,10537312390),(1362,16617114660564635238629881849370001412),(1392,495453140528382039),(1400,47832447107091),(1412,247606143699950350403966746630),(1418,1783478785128718412),(1425,463904850171043881),(1428,4095636594410358423596),(1433,972895729294246024),(1441,1842007985816510510),(1442,572013783833829438),(1445,126457663250599),(1446,454896551270432809),(1468,468430991934283783),(1496,3726535066004918345748),(1513,891803995751981191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb0c160801701a1 0x251411740a9854e 0x2a4187829d0492 0xd422a818b09b6) (w 0x1524002807b0ebe 0x6841a38088815b 0xa9c23c8047045e 0xa742a4803509b6)) (q (w 0xd426d869d0e2a 0x143af80ad0a92 0xd426d807f00f6 0x182023c07b0a92) (w 0x143af4061890e 0x140308770800b 0x40728005808e 0x2c2a48035000a))) (q (q (w 0xe0411480de800b 0xf8433f8b430f7e 0x143c21680cf162a 0x135426c82a71396) (w 0x1b42948030808f 0x541e981b307e6 0x272c5bc84d9008e 0x27ca018c3b5054e)) (q (w 0x111c00a840b085a 0xc43c48ae11042 0x10343c0875f1396 0x2c1538455000a) (w 0x6340108028802b 0x1d7c3c38093076a 0xd40058005081a 0x5600a8777091e)))) (q (q (q (w 0x1062010c0050f01 0x15bc5bc80bb0142 0x2c5434e40318016 0x190458487150726) (w 0x68400b80b700ce 0xb0c3df8031016a 0x62c5bc82a701d6 0x11e3c383b506ba)) (q (w 0x1ae40b9877b0db5 0x19c325892b0e2a 0x68400b81ad016e 0x2d407587bf0062) (w 0x62c1ae80470182 0x10343c38b79076a 0x2c22a80050042 0x9c43684017802a))) (q (q (w 0x16a010c0050016 0x843c3879d0672 0x67c247805f01d2 0x5400b80350eee) (w 0x220c06540158ee2 0x5e247818d0446 0x73446384d305fd 0x1dda010c78700ea)) (q (w 0x1d7c01080318172 0x1420687810ea6 0xb9a010c00b002a 0x134c2e8859b14de) (w 0xed43c988e7115a 0xd4074801a806b 0x1e043a98787037a 0x2c00a8005081a))))) (q (q (q (q (w 0x563b8802106de 0x1ddc247818d0051 0x24c1a08b4509b6 0x143c087530ebe) (w 0x136c3b7401b802a 0x3c43d3805e8043 0x62c0108777091e 0x6c20687810ea6)) (q (w 0x6e0058015000a 0x6c00a80490061 0x2c002840d0f02 0x12200ac0e50ee2) (w 0x81400a401b8ade 0x177c01c40218016 0x60408f828b05e2 0x112c24380930e52))) (q (q (w 0xd2c074846f00e2 0x1d7c0108005002a 0x400a40218ea6 0x32014c0210016) (w 0x8f4237876b026e 0xa9c1a080f9002a 0x11bc01480fb0042 0x1dc3af8753002a)) (q (w 0x3600a846f0016 0x143c0856f0015 0x184000400d801a 0x86005800d002a) (w 0x1eac025889b05e1 0x1fcc0cc80ff09e2 0x62c00a80050eee 0xc624587768053)))) (q (q (q (w 0x3401080150052 0x1cc0af8488801b 0x14000848700be 0x5400681050016) (w 0x1441182f08043 0x5400681050c02 0xacc41f820a8053 0x81c09f8a8703d2)) (q (w 0x122c08280d30eca 0x54006818100ca 0x340288014806b 0xe411d80348073) (w 0x60406180650356 0x54010800d020a 0x48c0b78470806b 0x3408286011666))) (q (q (w 0x27b41784039802a 0x1c8c18c80390fee 0x41430080050eb2 0xd40108015001a) (w 0x9e418c8038806b 0xd40148b330f66 0x8400a800d020a 0x8600a80210062)) (q (w 0x2c000828908e5 0x840068015000a 0x541b782cc8063 0xb3c15840358042) (w 0xc401a87f705e2 0x1600a800d000a 0x540cf80291665 0x160028021001a)))))) (q (q (q (q (q (w 0x121c24580010eed 0x60058015000a 0x1c6c38e85a30e4d 0x59c3aa40058002) (w 0x1f43aa400d8e92 0x1d5200ac71f0e92 0x1e400987490b46 0x34a010c00b0002)) (q (w 0x1ec405540298302 0x3fc014800502ea 0xa63af80210002 0x5bc28a88df07a9) (w 0x48426983ad00a6 0x17f401e8a0f0246 0x3fc225810d0e62 0x27bc54340298052))) (q (q (w 0x5407f81930242 0x40148013001a 0x2c05f87870016 0x3c1e28bd28053) (w 0x169c3248287013e 0x3fc13e81cd03f2 0xa9c41c872d0682 0x1d243aa800d002a)) (q (w 0x121c009802b0042 0x11bc00087770052 0x1f82006c00b017e 0x57c026401381b2) (w 0x283c244828b1086 0x28f442483e90596 0x5630081050896 0x5405a86f70585)))) (q (q (q (w 0x2d2c02180190026 0x112c51e8a0f0596 0x12242698601020a 0x223c020800e8033) (w 0xa623483e88043 0x6430487311092 0x1804082844b147a 0x4240b84019801a)) (q (w 0x2d438e80a701ce 0x26fc00a801307d6 0x1d7402180ed00aa 0x2c00082d30596) (w 0x12242698601020a 0x26fa009c019001a 0x4c304873108d2 0x244006844b0912))) (q (q (w 0x10c51e80208027 0x5630088490896 0x8e2009c0130eed 0x205200cc76d034a) (w 0xa010c76d034a 0x4140c0811f002a 0xe006801308de 0x112c00aca3d0051)) (q (w 0xc6400c81050c02 0x2fc3bc800301de 0x2c23780991092 0x3430081050026) (w 0x60406a82bc8007 0xe0412985368033 0x4398803306fa 0xc640108319016a))))) (q (q (q (q (w 0x2d400c80ef02ea 0x4c04c87790006 0x3400580bf08de 0xc24380908007) (w 0x122c4fa40038eee 0x1472006c003032e 0x1fcc24588a5093e 0xfa4264801389e2)) (q (w 0x3c0418103007e 0x65c00680c901aa 0x2006c0030916 0x1c43a940199062) (w 0x34237864f000a 0xb7c3b540058006 0x1ee40ae80130956 0x3424580050c02))) (q (q (w 0x1dc001818d01fe 0x15ec3af800b08de 0x1df2001c0010016 0x1600087810ada) (w 0x1cc428981631255 0x229c255840707f6 0xdc3bb83e908ca 0x134c278850109f6)) (q (w 0x14591833902da 0x62c07f80010f02 0x2c8a006c44b0006 0x2443c08777011e) (w 0xc0c580ff0002 0x2443bb400d801a 0x34009c4870916 0x212400a400d8ea6)))) (q (q (q (w 0x43439885fd01fe 0x56243800d0896 0x1dda00ec00b003a 0x17f43bb806900ae) (w 0xc00a801d001a 0xae400981ba801b 0xd54082818b060e 0x42bd800d0006)) (q (w 0xbc59440038016 0x14c0018771146a 0xab406c8311023a 0x1ca40ea80e9003e) (w 0x20e41a5834110c2 0x1cb42d1807d019a 0x3615384550002 0x1b74052898d0dfd))) (q (q (w 0x2bc419d8953034e 0x1a4c59189cb076a 0x1dc439c80050f02 0x1600082a70006) (w 0x141420f888910f9 0x21343158693009e 0x4e00187530002 0x28c02e803b01b5)) (q (w 0x141421b80810f5e 0xc3c38a822107d2 0x1df40d4873d0dc6 0x24c0c0844d0026) (w 0x1d7c00285a90bee 0x1600084550ea6 0xcec05b80bd1549 0x20243d8808d0256))))))) (q (q (q (q (q (w 0x1bdc0a8817514c2 0x1e1c39c80050e52 0x1d7c00682a70ee2 0x1600080030ea6) (w 0x48418c80d90e51 0xd2c1a080e903f2 0x5c3c3400d8002 0x1ddc247818d001a)) (q (w 0x163a9875f000a 0x1efc3e480a50ee9 0x136c3f68703034e 0x439682a70e72) (w 0xc22a836f0ee2 0x2a4269891c801b 0xb6c187832f0f02 0x62c22a8001013a))) (q (q (w 0x3643b8800d0f0e 0x1e0200ac0030e52 0x1d4c00082db0026 0x1df43c380030ee2) (w 0x43b8801502a2 0x1d4c002800d0316 0xbb43bb400d8006 0x1bfa002c005001a)) (q (w 0x1754155839904fe 0x6a45a686f5058e 0x14072400d8002 0xc3b840058006) (w 0x6ac01282248027 0x5604084370146 0x5e06b822107d1 0x1ac0d58165001d)))) (q (q (q (w 0x223c09a843300de 0x5043e38240801f 0x108400785070dca 0x1c5443380b3002a) (w 0x208407e888f0302 0x364002878709b6 0x3e00980030eee 0x24ac0bb8059010d)) (q (w 0x4c00080070e2a 0xe84307401d8016 0x8c265843b0b26 0xb4c007801d022e) (w 0x3e3bb8729000a 0x7600081a90dc5 0x5c43380b30029 0xc06c80fd111e))) (q (q (w 0x45c01140038326 0x3418782210006 0x1df400e87150326 0x1c00282d3001e) (w 0x2c39480d90026 0xed42df87808007 0x6840d483d50efa 0x76c12586e300b2)) (q (w 0x3641b780010e2a 0xe3c26381970026 0x14001802d09ce 0x8b43af40038e52) (w 0xe3948003000a 0x192c5a6839f03c1 0x1adc05e80b70552 0xf8436181c70f96))))) (q (q (q (q (w 0x1dec3d8809704ee 0x25418c8175103e 0x1ddc0018001000e 0x363af800b0026) (w 0x134c26d82ff0f0d 0x3e00287770026 0x194c08e888b10cd 0x15840f7873101fa)) (q (w 0x1e042ff857d0a5a 0x1c540cd80050036 0x1ddc001800f0d3a 0x56006800b0026) (w 0x1cfa00bc09b0f0d 0x17fc07e80e300c6 0x6c00a87810efa 0x3c34e8715002e))) (q (q (w 0x4c3bb80030002 0x360058005001a 0x164c23285e7004d 0x41f486e5098a) (w 0x1cc4008400f891e 0x1409e800f010a 0x1c5421e848f01ea 0x3e00680030032)) (q (w 0x9fc02980c50775 0x1754154811f04d2 0x2ec45a680b5016e 0x3c3be81a9028a) (w 0xc6438a819d01fa 0x400282d30032 0x4c006848f0006 0x2d419c86148007)))) (q (q (w 0x3e00281210376 0x3a41bc808b08e9 0x3c02287868023 0x140cf81c911ba) (w 0xc3c008800d091e 0x17bc0e488bf09a6 0xc3af819f05c6 0x34247800505a6)) (w 0x4c003876b0026 0x4005857b0016 0x12 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h81 h92 h100 h120 h122 h126 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1014 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨(R u79 Z335 79),Z1199,Z2220,Z3495⟩,⟨(R u76 Z546 76),(R Z1470 u157 157),(R u79 Z2426 79),Z3868⟩,⟨(R u79 (R u76 Z804 76) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2677,(R (R Z4152 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1062 85),(R u101 Z1998 101),Z3231⟩,⟨(R u1 Z408 1),(R u120 Z1227 120),(R u37 Z2296 37),Z3550⟩,⟨(R (R u76 Z614 76) u92 92),(R Z1525 u62 62),(R Z2485 u128 128),Z3951⟩,⟨Z883,Z1755,Z2826,Z883⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1107 85),(R u57 Z2067 57),Z3321⟩,⟨Z478,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2359,Z3663⟩,⟨Z683,Z1560,(R Z2589 u122 122),Z4047⟩,⟨Z926,Z1808,(R (R u120 Z2906 120) u128 128),Z926⟩⟩,⟨⟨(R u76 Z178 76),(R Z1154 u151 151),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3425⟩,⟨Z502,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z3765⟩,⟨(R u79 Z764 79),Z1592,Z2643,Z4078⟩,⟨(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2939 121),(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1031,Z1957,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R Z349 u69 69),(R u120 Z1215 120),Z2255,Z3501⟩,⟨(R u79 Z551 79),(R u85 Z1487 85),Z2435,Z3896⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1656 u128 128),(R u120 Z2684 120),(R u79 (R u76 Z808 76) 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1077 21),(R u36 Z2016 36),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),(R u57 Z1242 57),Z2325,Z3602⟩,⟨(R (R Z639 u5 5) u15 15),Z1532,(R u57 Z2490 57),(R (R Z3959 u62 62) u126 126)⟩,⟨Z898,(R (R Z1760 u97 97) u100 100),(R u120 Z2837 120),Z898⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),(R u57 Z2080 57),Z3326⟩,⟨(R u76 Z486 76),(R (R Z1336 u92 92) u122 122),Z2370,Z3670⟩,⟨Z691,(R Z1574 u15 15),Z2594,Z4054⟩,⟨(R Z930 u81 81),(R (R Z1814 u97 97) u100 100),(R (R u120 Z2911 120) u128 128),(R Z930 u81 81)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1166 85),(R Z2167 u122 122),Z3441⟩,⟨Z512,(R Z1390 u92 92),Z2411,Z3810⟩,⟨(R u79 Z773 79),(R u79 Z1598 79),Z2647,Z4117⟩,⟨Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2943 121),Z970⟩⟩⟩,⟨⟨⟨Z35,(R Z1039 u92 92),(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨(R Z379 u136 136),Z1219,(R u76 Z2265 76),Z3517⟩,⟨Z558,Z1501,Z2450,Z3907⟩,⟨(R u79 Z813 79),(R u36 Z1723 36),(R (R (R Z2777 u53 53) u56 56) u62 62),(R u79 Z813 79)⟩⟩,⟨⟨Z87,(R u21 Z1081 21),(R u36 Z2029 36),(R Z3260 u128 128)⟩,⟨(R u65 Z447 65),(R u121 Z1265 121),Z2336,Z3608⟩,⟨(R u79 Z645 79),Z1543,Z2551,Z4026⟩,⟨(R Z906 u17 17),(R u36 Z1771 36),(R u120 Z2841 120),(R Z906 u17 17)⟩⟩,⟨⟨Z139,(R u21 Z1130 21),(R u121 Z2102 121),Z3352⟩,⟨Z492,(R (R Z1340 u92 92) u122 122),(R Z2380 u126 126),Z3746⟩,⟨Z707,Z1583,Z2610,Z4058⟩,⟨Z942,(R u36 Z1831 36),(R u57 Z2926 57),Z942⟩⟩,⟨⟨Z288,(R u85 Z1171 85),Z2188,Z3449⟩,⟨(R (R Z534 u12 12) u15 15),Z1447,(R u79 Z2415 79),Z3820⟩,⟨Z791,Z1608,Z2656,(R (R Z4131 u62 62) u126 126)⟩,⟨(R Z983 u81 81),(R u37 Z1908 37),(R u121 Z3027 121),(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z3143 121)⟩,⟨Z403,(R u120 Z1223 120),(R u37 Z2281 37),Z3524⟩,⟨(R u76 Z606 76),Z1512,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3943⟩,⟨Z817,(R u36 Z1728 36),Z2798,Z817⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1103 85),(R u120 Z2051 120),Z3317⟩,⟨Z466,(R u121 Z1277 121),Z2347,Z3641⟩,⟨(R u79 Z660 79),Z1553,(R (R Z2565 u58 58) u178 178),Z4035⟩,⟨Z922,(R u36 Z1775 36),(R Z2858 u117 117),Z922⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1141 21),Z2126,Z3415⟩,⟨(R u76 Z498 76),Z1358,Z2387,Z3754⟩,⟨Z720,(R u79 Z1587 79),(R (R Z2618 u59 59) u179 179),Z4070⟩,⟨Z946,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2935 121),Z946⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1188,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3472⟩,⟨(R u76 Z542 76),(R u21 Z1456 21),Z2420,Z3824⟩,⟨(R (R Z798 u12 12) u15 15),(R (R Z1627 u28 28) u160 160),(R u36 Z2663 36),Z4140⟩,⟨Z990,(R u101 Z1932 101),(R u121 Z3037 121),Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1015 u28 28) u148 148),(R u101 Z1938 101),Z3052⟩,⟨(R u79 Z343 79),(R Z1205 u56 56),Z2221,Z3496⟩,⟨(R u76 Z547 76),(R u85 Z1475 85),(R u79 Z2427 79),Z3870⟩,⟨(R u79 Z805 79),Z1646,(R u120 Z2678 120),Z4153⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1066 85),(R u101 Z1999 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),(R u120 Z1228 120),(R Z2299 u173 173),Z3551⟩,⟨(R (R u76 Z615 76) u92 92),(R Z1526 u62 62),(R Z2486 u128 128),Z3952⟩,⟨Z894,Z1756,(R (R Z2827 u53 53) u56 56),Z894⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),(R u57 Z2070 57),Z3322⟩,⟨Z479,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2362,Z3665⟩,⟨Z684,Z1562,(R Z2591 u122 122),(R (R Z4048 u62 62) u126 126)⟩,⟨Z927,Z1809,(R (R u120 Z2907 120) u128 128),Z927⟩⟩,⟨⟨Z179,(R u85 Z1156 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427⟩,⟨Z503,Z1381,(R Z2406 u15 15),Z3769⟩,⟨(R u79 Z768 79),(R u79 Z1595 79),Z2644,Z4114⟩,⟨Z967,(R u101 Z1889 101),(R u121 Z2940 121),Z967⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1036 u92 92),(R u37 Z1959 37),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z376 u136 136),Z1216,(R u76 Z2256 76),Z3503⟩,⟨Z554,(R u85 Z1488 85),Z2437,Z3901⟩,⟨(R u79 (R u76 Z809 76) 79),(R (R Z1657 u92 92) u128 128),(R u120 Z2686 120),(R u79 (R u76 Z809 76) 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1078 21),Z2020,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),Z2329,Z3603⟩,⟨(R (R Z640 u5 5) u15 15),Z1537,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3960⟩,⟨Z899,(R (R Z1761 u97 97) u100 100),(R u120 Z2838 120),Z899⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R u121 Z2093 121),Z3327⟩,⟨(R u76 Z488 76),(R (R Z1337 u92 92) u122 122),Z2373,Z3690⟩,⟨(R Z692 u142 142),(R Z1577 u15 15),Z2600,Z4055⟩,⟨(R Z932 u81 81),(R u36 Z1819 36),(R u57 Z2923 57),(R Z932 u81 81)⟩⟩,⟨⟨Z284,(R u85 Z1167 85),(R Z2168 u122 122),Z3445⟩,⟨Z528,(R Z1391 u92 92),(R u79 Z2412 79),Z3813⟩,⟨(R u79 Z774 79),(R u79 Z1599 79),(R u36 Z2650 36),(R (R Z4122 u62 62) u126 126)⟩,⟨Z971,Z1905,(R u121 Z2944 121),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1040 u92 92),(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨Z380,Z1220,(R u76 Z2268 76),Z3519⟩,⟨(R u76 Z598 76),Z1503,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u76 Z814 76),(R u36 Z1724 36),(R u120 Z2791 120),(R u76 Z814 76)⟩⟩,⟨⟨Z88,(R u21 Z1082 21),(R Z2035 u56 56),(R Z3261 u128 128)⟩,⟨Z455,(R u121 Z1268 121),Z2340,Z3612⟩,⟨(R u79 Z647 79),(R Z1548 u126 126),Z2557,Z4027⟩,⟨(R Z908 u17 17),(R u36 Z1772 36),Z2849,(R Z908 u17 17)⟩⟩,⟨⟨Z141,(R u21 Z1131 21),(R u121 Z2106 121),Z3385⟩,⟨Z495,Z1341,Z2382,Z3747⟩,⟨Z714,Z1584,Z2613,(R (R Z4063 u62 62) u126 126)⟩,⟨Z943,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2927 57),Z943⟩⟩,⟨⟨Z290,Z1180,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3469⟩,⟨(R (R Z537 u12 12) u15 15),(R u21 Z1449 21),Z2416,Z3821⟩,⟨Z792,Z1609,(R u36 Z2657 36),Z4132⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),(R u121 Z3028 121),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1050 21),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨Z404,(R u120 Z1224 120),(R u37 Z2284 37),Z3525⟩,⟨(R u76 Z609 76),Z1514,(R Z2482 u128 128),Z3945⟩,⟨(R u76 Z820 76),Z1729,Z2806,(R u76 Z820 76)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1104 85),(R u120 Z2053 120),Z3318⟩,⟨Z469,(R u121 Z1280 121),(R Z2353 u62 62),Z3644⟩,⟨(R Z669 u69 69),Z1554,(R (R Z2567 u58 58) u178 178),Z4041⟩,⟨Z923,Z1782,(R u120 Z2889 120),Z923⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1142 21),Z2135,Z3420⟩,⟨(R u76 Z499 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3755⟩,⟨Z721,Z1588,(R (R Z2619 u59 59) u179 179),Z4071⟩,⟨Z954,(R u37 Z1873 37),(R u121 Z2936 121),Z954⟩⟩,⟨⟨(R u79 Z331 79),Z1190,Z2217,Z3488⟩,⟨(R u79 (R u76 Z543 76) 79),(R u21 Z1461 21),(R u79 Z2421 79),Z3825⟩,⟨(R (R Z799 u12 12) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u36 Z2667 36),Z4141⟩,⟨Z992,(R u101 Z1933 101),(R u121 Z3038 121),Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1018,(R u101 Z1939 101),(R (R Z3099 u122 122) u128 128)⟩,⟨(R u79 Z344 79),(R Z1206 u56 56),Z2222,Z3498⟩,⟨(R u76 Z548 76),(R u85 Z1481 85),(R u79 Z2428 79),Z3871⟩,⟨(R u79 Z806 79),(R Z1653 u92 92),(R u120 Z2680 120),(R (R Z4165 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z66 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2000 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),Z1235,(R u101 Z2304 101),Z3598⟩,⟨(R (R u76 Z616 76) u92 92),Z1527,(R Z2487 u128 128),Z3953⟩,⟨Z896,Z1757,(R (R Z2829 u53 53) u56 56),Z896⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),(R u57 Z2074 57),Z3323⟩,⟨(R Z480 u12 12),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2366,Z3666⟩,⟨Z687,Z1566,(R Z2592 u122 122),Z4049⟩,⟨Z928,Z1811,(R u120 Z2908 120),Z928⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1157 85),(R Z2164 u122 122),Z3428⟩,⟨Z505,(R Z1388 u92 92),(R Z2408 u15 15),Z3773⟩,⟨(R u79 Z771 79),(R u79 Z1596 79),Z2645,Z4115⟩,⟨Z968,(R u101 Z1891 101),(R u121 Z2941 121),Z968⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1037 u92 92),(R u37 Z1960 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R Z377 u136 136),(R u120 Z1217 120),(R u76 Z2259 76),Z3505⟩,⟨(R u79 Z556 79),Z1496,Z2439,Z3902⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R Z1658 u92 92) u128 128),Z2688,(R u79 (R u76 Z810 76) 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1079 21),(R u36 Z2022 36),(R Z3258 u128 128)⟩,⟨(R u65 Z437 65),(R u57 Z1248 57),Z2330,Z3604⟩,⟨(R (R Z642 u5 5) u15 15),Z1538,(R u121 Z2516 121),Z4017⟩,⟨Z901,Z1765,(R u120 Z2839 120),Z901⟩⟩,⟨⟨(R u65 Z129 65),Z1128,(R u121 Z2096 121),Z3328⟩,⟨(R u76 Z489 76),(R (R Z1338 u92 92) u122 122),(R Z2376 u126 126),Z3742⟩,⟨(R Z695 u142 142),Z1580,Z2604,Z4056⟩,⟨Z936,(R u36 Z1821 36),(R u57 Z2924 57),Z936⟩⟩,⟨⟨Z285,(R u85 Z1169 85),(R Z2169 u122 122),Z3446⟩,⟨Z532,(R Z1392 u92 92),Z2413,Z3816⟩,⟨(R u79 Z775 79),Z1601,Z2651,Z4123⟩,⟨Z980,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122),Z980⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1041 u92 92),(R u37 Z1972 37),(R u57 Z3124 57)⟩,⟨Z400,(R u120 Z1221 120),(R Z2270 u100 100),Z3521⟩,⟨(R u76 Z600 76),Z1506,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3916 u62 62) u126 126)⟩,⟨(R u76 Z815 76),(R u36 Z1726 36),(R u120 Z2792 120),(R u76 Z815 76)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1083 21),(R u120 Z2045 120),(R Z3262 u128 128)⟩,⟨Z459,(R u121 Z1271 121),Z2342,Z3613⟩,⟨(R u79 Z648 79),(R Z1550 u126 126),(R (R Z2562 u58 58) u178 178),(R (R Z4032 u62 62) u126 126)⟩,⟨Z920,(R u36 Z1773 36),Z2850,Z920⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1133 21),Z2117,Z3412⟩,⟨(R u76 Z496 76),Z1353,Z2383,Z3749⟩,⟨Z718,(R u79 Z1585 79),(R (R Z2615 u59 59) u179 179),Z4068⟩,⟨Z944,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2928 57),Z944⟩⟩,⟨⟨(R Z296 u69 69),Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3470⟩,⟨(R u79 (R u76 Z539 76) 79),(R u21 Z1452 21),(R u79 Z2417 79),Z3822⟩,⟨Z793,Z1614,(R u36 Z2661 36),Z4133⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),(R u121 Z3029 121),(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),Z3211⟩,⟨Z405,Z1225,(R u37 Z2287 37),Z3545⟩,⟨(R (R u76 Z612 76) u92 92),Z1517,Z2483,Z3946⟩,⟨(R u76 Z821 76),Z1732,Z2823,(R u76 Z821 76)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1105 85),(R u120 Z2057 120),Z3319⟩,⟨Z476,Z1288,(R Z2354 u62 62),Z3645⟩,⟨Z671,Z1557,Z2583,Z4042⟩,⟨Z924,Z1785,(R u120 Z2892 120),Z924⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1143 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3422⟩,⟨(R u76 Z500 76),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3756⟩,⟨Z723,(R u79 Z1589 79),Z2641,Z4072⟩,⟨Z956,(R u37 Z1875 37),(R u121 Z2937 121),Z956⟩⟩,⟨⟨Z333,Z1193,Z2218,Z3489⟩,⟨(R u79 (R u76 Z544 76) 79),(R u21 Z1462 21),(R u79 Z2424 79),Z3854⟩,⟨(R (R Z800 u12 12) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2674 120),(R (R Z4146 u62 62) u126 126)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1934 101),(R u121 Z3039 121),(R (R Z1011 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1027,(R u101 Z1940 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨(R u79 Z346 79),Z1213,(R u76 Z2253 76),Z3500⟩,⟨(R u79 Z550 79),(R u85 Z1482 85),Z2429,Z3872⟩,⟨(R u79 Z807 79),(R (R Z1655 u92 92) u128 128),Z2682,(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z67 65),Z1076,Z2011,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z420 1),(R u57 Z1239 57),(R u101 Z2317 101),Z3601⟩,⟨(R (R u76 Z617 76) u92 92),Z1529,Z2488,Z3954⟩,⟨Z897,Z1758,(R (R Z2830 u53 53) u56 56),Z897⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),(R u57 Z2076 57),Z3325⟩,⟨(R Z481 u12 12),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2368,Z3668⟩,⟨Z690,Z1571,(R Z2593 u122 122),Z4050⟩,⟨Z929,(R (R Z1813 u97 97) u100 100),(R (R u120 Z2910 120) u128 128),Z929⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1158 85),(R Z2166 u122 122),Z3430⟩,⟨Z510,(R Z1389 u92 92),Z2409,Z3774⟩,⟨(R u79 Z772 79),Z1597,Z2646,Z4116⟩,⟨Z969,(R u101 Z1895 101),(R u121 Z2942 121),Z969⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1038,(R u37 Z1961 37),Z3105⟩,⟨(R Z378 u136 136),(R u120 Z1218 120),(R u76 Z2262 76),Z3506⟩,⟨(R u79 Z557 79),Z1500,Z2444,Z3903⟩,⟨(R u79 Z811 79),Z1712,(R u120 Z2691 120),(R u79 Z811 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1080 21),Z2026,(R Z3259 u128 128)⟩,⟨(R u65 Z441 65),(R u57 Z1251 57),Z2333,Z3606⟩,⟨(R (R Z644 u5 5) u15 15),Z1540,Z2541,Z4019⟩,⟨Z903,(R u36 Z1770 36),(R u120 Z2840 120),Z903⟩⟩,⟨⟨(R u65 Z130 65),Z1129,(R u121 Z2100 121),Z3351⟩,⟨Z491,(R Z1339 u122 122),(R Z2379 u126 126),Z3745⟩,⟨Z705,(R u79 Z1582 79),Z2607,Z4057⟩,⟨Z941,(R u36 Z1822 36),(R u57 Z2925 57),Z941⟩⟩,⟨⟨Z287,(R u85 Z1170 85),Z2170,Z3447⟩,⟨(R (R Z533 u12 12) u15 15),Z1393,Z2414,Z3817⟩,⟨Z777,Z1606,(R u36 Z2655 36),Z4130⟩,⟨Z982,(R u37 Z1907 37),(R u121 Z3026 121),Z982⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1044 21),(R u101 Z1985 101),(R (R Z3129 u53 53) u62 62)⟩,⟨Z401,Z1222,(R u37 Z2278 37),Z3522⟩,⟨(R u76 Z604 76),Z1511,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3917⟩,⟨(R u76 Z816 76),(R u36 Z1727 36),(R u120 Z2795 120),(R u76 Z816 76)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1085 21),(R u120 Z2047 120),Z3263⟩,⟨Z465,(R u121 Z1274 121),Z2344,Z3635⟩,⟨(R u79 Z656 79),(R Z1551 u126 126),(R (R Z2563 u58 58) u178 178),Z4033⟩,⟨Z921,(R u36 Z1774 36),Z2852,Z921⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1140 21),Z2122,Z3413⟩,⟨(R u76 Z497 76),Z1355,Z2385,Z3752⟩,⟨Z719,Z1586,(R (R Z2616 u59 59) u179 179),Z4069⟩,⟨Z945,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z945⟩⟩,⟨⟨(R Z298 u69 69),Z1187,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3471⟩,⟨(R u76 Z541 76),(R u21 Z1455 21),(R u79 Z2418 79),Z3823⟩,⟨Z797,Z1620,Z2662,(R (R Z4139 u62 62) u126 126)⟩,⟨Z989,(R u37 Z1914 37),(R u121 Z3036 121),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1060 85),(R u101 Z1997 101),Z3227⟩,⟨Z406,(R u120 Z1226 120),(R u37 Z2290 37),Z3548⟩,⟨(R u76 Z613 76),(R Z1524 u62 62),(R Z2484 u128 128),Z3950⟩,⟨(R u76 Z822 76),(R Z1737 u33 33),Z2824,(R u76 Z822 76)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1106 85),Z2064,Z3320⟩,⟨Z477,Z1305,Z2356,Z3661⟩,⟨Z681,Z1558,(R Z2588 u122 122),Z4043⟩,⟨Z925,(R Z1791 u33 33),(R u120 Z2901 120),Z925⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1144 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3424⟩,⟨(R u76 Z501 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3757⟩,⟨(R u79 Z760 79),(R u79 Z1591 79),Z2642,(R (R Z4077 u62 62) u126 126)⟩,⟨(R Z959 u17 17),(R u37 Z1879 37),(R u121 Z2938 121),(R Z959 u17 17)⟩⟩,⟨⟨(R u79 Z334 79),Z1194,Z2219,Z3491⟩,⟨(R u79 (R u76 Z545 76) 79),(R u21 Z1467 21),Z2425,Z3866⟩,⟨(R (R Z802 u12 12) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2675,Z4147⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1936 101),(R u121 Z3040 121),(R (R Z1013 u28 28) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
